"""Check the locked Lean project on the verification host. See README.md."""
from pathlib import Path
import os
import subprocess
import re
import json
import hashlib
import sys
from datetime import datetime, timezone

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS", "3")

def run(*args, stdin=None, cwd=root):
    process = subprocess.run(args, cwd=cwd, text=True, input=stdin,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if process.returncode:
        print(process.stdout, flush=True)
        raise SystemExit(f"{args} failed with code {process.returncode}")
    return process.stdout

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def declarations(path):
    """Public, explicitly named theorem/lemma declarations in this project's syntax."""
    code = re.sub(r"/-.*?-/|--[^\n]*", "", path.read_text(), flags=re.S)
    prohibited = (r"\b(sorryAx|sorry|admit|axiom|native_decide|trustCompiler|ofReduceBool|ofReduceNat|trustEvalAsAxioms|"
                  r"implemented_by|extern|unsafe|opaque)\b")
    if re.search(prohibited, code):
        raise SystemExit("Prohibited declaration in "+str(path))
    stack = []
    for line in code.splitlines():
        line = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", line.strip())
        start = re.match(r"^(namespace|section) ([\w.]+)$", line)
        end = re.match(r"^end ([\w.]+)$", line)
        decl = re.match(r"^(?:public )?(?:theorem|lemma) ([^\s:({]+)", line)
        if start:
            stack.append(start.groups())
        elif end:
            if not stack or stack.pop()[1] != end[1]:
                raise SystemExit("Review namespace in "+str(path)+": "+line)
        elif decl:
            yield ".".join([s for tag,s in stack if tag == "namespace"]+[decl[1]])
    if stack:
        raise SystemExit("Unclosed scope in "+str(path))

def main():
    stamp = datetime.now(timezone.utc).isoformat()
    replay = "--no-replay" not in sys.argv[1:]
    files = [Path("FlatSpectrum.lean"), *sorted(Path("FlatSpectrum").rglob("*.lean"))]
    modules = [".".join(f.with_suffix("").parts) for f in files]
    sources = files + [Path(x) for x in ("lean-toolchain","lake-manifest.json","lakefile.toml",
                                          "verify.py","contracts.lean.in","checks/TopCheck.lean")]
    hashes = {x.as_posix():digest(x) for x in sources}
    version = Path("lean-toolchain").read_text().strip().split(":v")[1]
    lean = run("lake", "env", "lean", "--version").strip()
    if "version "+version+"," not in lean:
        raise SystemExit("Wrong Lean version.")
    print(lean, flush=True)
    manifest = json.loads(Path("lake-manifest.json").read_text())
    for p in manifest["packages"]:
        package = root / ".lake/packages" / p["name"]
        rev = run("git", "rev-parse","HEAD",cwd=package).strip()
        if rev != p["rev"]:
            raise SystemExit("Wrong package revision: "+p["name"])
        if p["name"] == "mathlib":
            print("Mathlib",p["inputRev"],rev,flush=True)
    names = [n for path in files for n in declarations(path)]
    core = ['prime_cyclic_sets', 'primeFourier', 'matching_exact', 'harmonic_frames', 'turan_linear_asymptotic', 'turan_linear_witnesses', 'welch_bound', 'power_lower', 'FourierSet.trace_le',
            "cyclic_min_asymptotic","FourierSet.attained","welch_coherence","turan_lower","turan_attained",
            "flat_spectra","prime_theorem","graph_energy_sequence","graph_energy","one_sixth",
            "matchingInput","matching_strict","Gauss.high_order_equidistribution","gaussInput_of_rojasLeon","fractional_kernel",
            "fractional_theorem","signingInput","preliminary_theorem","pathInput",
            "half_regular","half_regular_budget","regular_from_preliminary",
            "regular_reduction","regular_bounds","trace_lower_bound","regular_energy_limit",
            "fixed_density_sequence","half_density_explicit","half_density_sequence",
            "paley_regular_bound","energy_of_two_inputs","budget_of_seeds",
            "Discrepancy.discrepancy_real","Repair.repair_littleO",
            "Examples.matching_test","Examples.singleton_test"]
    if not all("FlatSpectrum."+d in names for d in core) or len(names) != len(set(names)):
        raise SystemExit("Missing or duplicate theorem: "+str(set("FlatSpectrum."+d for d in core)-set(names)))
    build = run("lake","build","FlatSpectrum")
    print(build,flush=True)
    if "warning:" in build:
        raise SystemExit("Unexpected build warning")
    audit = Path("audit")
    audit.mkdir(exist_ok=True)
    (audit/"build.log").write_text(build)
    contracts = Path("contracts.lean.in")
    list(declarations(contracts))
    commands = [contracts.read_text()]
    commands += ["#check FlatSpectrum."+x for x in core]
    commands += ["#print FlatSpectrum."+x for x in
                 ('FourierSet', 'PrimeFourier', 'cyclicMin', 'traceScale', 'rootPhase', 'harmonicFrame', 'IsHarmonicFrame', 'frameCoherence', 'welchNumber', 'turan',
                  "RojasLeon","Gauss.IndependentAt","Gauss.admissible","Gauss.point",
                  "Gauss.haarMean","Gauss.sample","Gauss.phases","energy","lambdaStar","center","spectralNorm","scale",
                  "Circulant.IsCirculant","RegularConclusion","EnergyBudget",
                  "PreliminaryInput","PathInput","MatchingInput","GaussInput","SigningInput")]
    commands += ["#print axioms "+n for n in names]
    output = run("lake","env","lean","--stdin",stdin="\n".join(commands)+"\n")
    (audit/"declarations.log").write_text(output)
    if "warning:" in output:
        raise SystemExit("Unexpected warning in declaration checks")
    print("Statement checks passed with one explicit external parameter: FlatSpectrum.RojasLeon.",flush=True)
    approved = {"propext","Classical.choice","Quot.sound"}
    top = Path("checks/TopCheck.lean")
    extra = list(declarations(top))
    if extra != ["Audit.nikiforov_five"]:
        raise SystemExit("Unexpected standalone test declarations")
    client = run("lake","env","lean",str(top))
    (audit/"TopCheck.log").write_text(client)
    if "warning:" in client:
        raise SystemExit("Unexpected warning in the standalone test")
    print("Standalone epsilon formulation of Nikiforov's Conjecture 5 checked.", flush=True)
    deps = set()
    for name in names + extra:
        found = re.search(r"^'"+re.escape(name)+
            r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",client if name in extra else output,re.M)
        if not found:
            raise SystemExit("No dependency report for "+name)
        deps.update(a.strip() for a in (found.group(1) or "").split(",") if a.strip())
    if not deps <= approved:
        raise SystemExit("Unapproved dependencies: "+str(deps-approved))
    print(len(names),"public theorems checked:",sorted(deps),flush=True)
    if replay:
        report = run("lake","env","leanchecker","--verbose","FlatSpectrum")
        check = {line[10:] for line in report.splitlines() if line.startswith("replaying ")}
        if set(modules) != check:
            raise SystemExit("Unexpected kernel replay module list: "+str(set(modules)^check))
        (audit/"replay.log").write_text(report)
        print(len(modules),"modules replayed successfully.",flush=True)
    if {x.as_posix():digest(x) for x in sources} != hashes:
        raise SystemExit("Files changed during verification.")
    result = dict(started_utc=stamp,finished_utc=datetime.now(timezone.utc).isoformat(),
        lean=lean,mathlib=next(p["rev"] for p in manifest["packages"] if p["name"]=="mathlib"),
        modules=modules,public_theorems=len(names),axioms=sorted(deps),kernel_replay=replay,
        standalone_theorems=extra,sha256=hashes,entry_points=core,external_parameter="FlatSpectrum.RojasLeon",
        statement_checks="contracts.lean.in",statement_count=len(re.findall(r"^example\b",contracts.read_text(),re.M)),
        scope="Main results conditional on Rojas-León (2024), Theorem 4, specialized to prime fields.")
    (audit/("verification.json" if replay else "precheck.json")).write_text(
        json.dumps(result,ensure_ascii=False,indent=2)+"\n")
    print("All requested Lean checks passed.", flush=True)

if __name__ == "__main__":
    main()
