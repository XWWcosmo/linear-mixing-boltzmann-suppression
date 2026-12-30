"""Build only the modules of this paper, then check every declaration's axioms."""
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent.parent
os.chdir(root)
def fingerprint():
    digest = hashlib.sha256()
    for path in sorted(Path("Nilpotent").glob("*.lean")):
        digest.update(path.name.encode()+b"\0"+path.read_bytes()+b"\0")
    return digest.hexdigest()

stamp = fingerprint()
print("Lean source tree SHA-256",stamp,flush=True)
for filename in sorted(Path("Nilpotent").glob("*.lean")):
    hit = re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|skipKernelTC|implemented_by)\b",
                    filename.read_text())
    if hit:
        raise RuntimeError(f"Disallowed token {hit.group()!r} in {filename}")
print("Source scan passed. Unproved terms and local axiom declarations are disallowed.",flush=True)
mods = {p.stem:p for p in Path("Nilpotent").glob("*.lean") if p.stem != "Audit"}
deps = {n:re.findall(r"^import Nilpotent\.(\w+)", p.read_text(), re.M) for n,p in mods.items()}
graph = TopologicalSorter(deps)
graph.prepare()
env = os.environ.copy()
path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], text=True).strip()
deps_only = [p for p in path.split(os.pathsep) if p and
             Path(p).resolve() != (root / ".lake/build/lib/lean").resolve()
             and not (Path(p) / "Nilpotent").exists()]
print("No previous project oleans on the build search path.",flush=True)
flags = ["lean","-DwarningAsError=true"]
print(subprocess.check_output(["lean","--version"],text=True).strip(), flush=True)
with tempfile.TemporaryDirectory(prefix="clock-") as tmp:
    out = Path(tmp)
    (out/"Nilpotent").mkdir()
    env["LEAN_PATH"] = os.pathsep.join([tmp, *deps_only])
    def build(n):
        p = mods[n]
        args = [*flags,"-o",str(out/p.with_suffix(".olean")),str(p)]
        result = subprocess.run(args,env=env,capture_output=True,text=True)
        if result.stdout or result.stderr:
            print(result.stdout+result.stderr,flush=True)
        result.check_returncode()
        return n
    with futures.ThreadPoolExecutor(max_workers=int(os.getenv("JOBS","5"))) as workers:
        running = set()
        while graph.is_active():
            running.update(workers.submit(build,n) for n in graph.get_ready())
            done,running = futures.wait(running,return_when=futures.FIRST_COMPLETED)
            for task in done:
                n=task.result()
                graph.done(n)
                print("OK",n,flush=True)
    print("Built",len(mods),"modules in a fresh output directory.",flush=True)
    audit=Path("Nilpotent/Audit.lean")
    entries=set(re.findall(r"^import Nilpotent\.(\w+)",audit.read_text(),re.M))
    if entries != set(mods):
        raise RuntimeError(f"Audit imports out of date: {entries.symmetric_difference(mods)}")
    subprocess.run([*flags,str(audit)],env=env,check=True)
if fingerprint() != stamp:
    raise RuntimeError("Lean sources changed during verification")
print("PASS: all proof modules built and audited, source fingerprint unchanged.")
