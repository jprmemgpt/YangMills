#!/usr/bin/env python3
import os, re, subprocess, sys, time
from pathlib import Path

ROOT = Path("/home/monty/YangMills")
OLEAN_ROOT = ROOT / ".lake/build/lib/lean"
IMPORT_RE = re.compile(r"^\s*import\s+(YangMills(?:\.[A-Za-z0-9_']+)+)")

def mod_to_lean(mod: str) -> Path:
    return ROOT / (mod.replace(".", "/") + ".lean")

def mod_to_olean(mod: str) -> Path:
    return OLEAN_ROOT / (mod.replace(".", "/") + ".olean")

def get_local_imports(lean_file: Path) -> list[str]:
    imports = []
    with lean_file.open("r", encoding="utf-8") as f:
        for line in f:
            m = IMPORT_RE.match(line)
            if m:
                imports.append(m.group(1))
    return imports

def topo_sort(root_mod: str) -> list[str]:
    visited, order = set(), []
    def dfs(mod: str):
        if mod in visited:
            return
        visited.add(mod)
        lean_file = mod_to_lean(mod)
        if not lean_file.exists():
            sys.exit(f"Missing source file: {lean_file}")
        for dep in get_local_imports(lean_file):
            dfs(dep)
        order.append(mod)
    dfs(root_mod)
    return order

def main():
    t0 = time.time()
    target = sys.argv[1] if len(sys.argv) > 1 else "YangMills.FullComposite"
    if target.endswith(".lean"):
        target = target[:-5].replace("/", ".")
    order = topo_sort(target)
    rebuilt = 0
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:{env.get('PATH', '')}"

    for mod in order:
        src = mod_to_lean(mod)
        out = mod_to_olean(mod)
        deps = [mod_to_olean(d) for d in get_local_imports(src)]
        needs_build = (not out.exists()) or (
            src.stat().st_mtime > out.stat().st_mtime
        ) or any(
            d.exists() and d.stat().st_mtime > out.stat().st_mtime for d in deps
        )
        if needs_build:
            out.parent.mkdir(parents=True, exist_ok=True)
            print(f"[BUILD] {mod}", flush=True)
            r = subprocess.run(
                ["lake", "env", "lean", "-o", str(out), str(src)],
                cwd=ROOT, env=env
            )
            if r.returncode != 0:
                sys.exit(f"[FAIL] {mod} (exit {r.returncode})")
            rebuilt += 1

    dt = time.time() - t0
    print(f"[OK] {target}: {len(order)} modules checked, {rebuilt} rebuilt in {dt:.2f}s")

if __name__ == "__main__":
    main()
