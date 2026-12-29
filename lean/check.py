"""Build all project modules against prebuilt dependencies and run the axiom audit."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def imports(path):
    return set(re.findall(r"^(?:public )?import (?:all )?(Hubbard[\w.]*)\s*$",
                          path.read_text(encoding="utf-8"), re.MULTILINE))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=1, help="maximum number of concurrent Lean processes")
    parser.add_argument("--audit-only", action="store_true", help="use the existing build")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("-j must be positive")
    os.chdir(Path(__file__).resolve().parent)
    start = time.monotonic()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if Path("lean-toolchain").read_text().strip().split(":v")[-1] + "," not in version:
        sys.exit("Unexpected Lean version")
    sources = {"Hubbard": Path("Hubbard.lean")}
    sources.update({"Hubbard." + f.stem: f for f in Path("Hubbard").glob("*.lean")})
    graph = {name: imports(f) for name, f in sources.items()}
    audit = set(re.findall(r"^import all (Hubbard[\w.]*)\s*$",
                           Path("Audit.lean").read_text(encoding="utf-8"), re.MULTILINE))
    if sources.keys() != audit:
        sys.exit("Audit import mismatch: " + str(sources.keys() ^ audit))
    ranks = {}

    def visit(name, depth, ancestors):
        if name in ancestors or name not in sources:
            sys.exit(f"Invalid import: {name}")
        if depth <= ranks.get(name, -1):
            return
        ranks[name] = depth
        for dep in graph[name]:
            visit(dep, depth + 1, ancestors | {name})

    visit("Hubbard", 0, set())
    if sources.keys() != ranks.keys():
        sys.exit("Unreachable modules: " + str(sources.keys() - ranks.keys()))
    base = Path(".lake/build/lib/lean")
    libs = sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
    if not Path(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").exists():
        sys.exit("Prebuilt mathlib required; see README.md.")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [base, *libs])))
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
    (base / "Hubbard").mkdir(parents=True, exist_ok=True)

    def build(name):
        src = sources[name]
        obj = base / src.with_suffix(".olean")
        result = subprocess.run([*lean, "-o", obj, src], env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            obj.unlink(missing_ok=True)
            print(result.stdout, file=sys.stderr, flush=True)
            result.check_returncode()
        return result.stdout.count("warning:")

    if not args.audit_only:
        todo = set(graph)
        complete = set()
        running = {}
        warnings = 0
        with concurrent.futures.ThreadPoolExecutor(args.j) as pool:
            while todo or running:
                ready = sorted((n for n in todo if graph[n] <= complete), key=lambda n: (-ranks[n], n))
                for name in ready[:args.j - len(running)]:
                    todo.remove(name)
                    running[pool.submit(build, name)] = name
                done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
                for task in done:
                    warnings += task.result()
                    complete.add(running.pop(task))
                if len(complete) % 25 == 0:
                    print(f"{len(complete)}/{len(graph)} modules", flush=True)
        print(f"{len(complete)} modules compiled in {time.monotonic()-start:.1f} s, "
              f"{warnings} warnings", flush=True)
    audit_start = time.monotonic()
    result = subprocess.run(["lean", "-j1", "Audit.lean"], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        print(result.stdout[-10000:], file=sys.stderr)
        result.check_returncode()
    Path("audit-output.txt").write_text(result.stdout, encoding="utf-8")
    print("\n".join(result.stdout.splitlines()[-4:]))
    print(f"Audit: {time.monotonic()-audit_start:.1f} s; total: {time.monotonic()-start:.1f} s")


if __name__ == "__main__":
    main()
