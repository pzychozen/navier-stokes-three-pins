"""Build the local statements and list their axioms as reported by Lean."""
from pathlib import Path
import argparse
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Download imported mathlib caches first")
    parser.add_argument("--write-index", action="store_true", help="Refresh PROOFS.md after a successful audit")
    args = parser.parse_args()
    files = sorted((ROOT / "ThreePins").rglob("*.lean"))
    if args.fetch:
        imports = {module for file in files for module in re.findall(
            r"^(?:public )?import (Mathlib\.\S+)", file.read_text(encoding="utf-8"), re.M)}
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], check=True, cwd=ROOT)
    subprocess.run(["lake", "build"], check=True, cwd=ROOT)
    names, index = [], []
    for path in files:
        source = path.read_text(encoding="utf-8")
        namespaces = re.findall(r"^namespace (\S+)$", source, re.M)
        if len(namespaces) != 1:
            raise SystemExit(f"Expected one namespace in {path.name}")
        rel = path.relative_to(ROOT).as_posix()
        links = []
        for n, line in enumerate(source.splitlines(), 1):
            match = re.match(r"^(?:theorem|lemma) ([\w']+)(?=\s|$)", line)
            if match:
                names.append(namespaces[0] + "." + match[1])
                links.append(f"[`{match[1]}`]({rel}#L{n})")
            elif re.match(r"^\s*(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma)\b", line):
                raise SystemExit(f"Unindexed theorem declaration at {rel} line {n}")
        if not links:
            raise SystemExit(f"No theorem declarations found in {rel}")
        index += [f"## [{path.stem}]({rel}) · {len(links)}", " · ".join(links)]
    required = {"ThreePins.gradient_limit", "ThreePins.Spin.finite_energy_iff",
                "ThreePins.Spin.momentum_iff", "ThreePins.ReturnFlow.obstruction",
                "ThreePins.Twins.opposite_rates", "ThreePins.Sweep.inclined_limit",
                "ThreePins.Sweep.any_rate", "ThreePins.Sweep.three_turn_recovery",
                "ThreePins.Quadrature.both_pins_limit", "ThreePins.Timing.parabolic_limit",
                "ThreePins.Water.cancelled_modes", "ThreePins.Water.matched_true_mean",
                "ThreePins.History.shear_momentum", "ThreePins.History.history_gap",
                "ThreePins.Matched.both_moments", "ThreePins.Matched.matching_gradient",
                "ThreePins.Matched.divergence_free", "ThreePins.Matched.weighted_ray",
                "ThreePins.Synchronized.registered_limit", "ThreePins.Synchronized.same_time_error",
                "ThreePins.GradientGap.unstable_observations", "ThreePins.GradientGap.gradient_gap",
                "ThreePins.Angular.measured_plus_angular", "ThreePins.Angular.recursive_stack",
                "ThreePins.Stack.infinite_stack", "ThreePins.Radial.simple_zero",
                "ThreePins.Tail.no_positive_tail", "ThreePins.Blind.blind_near",
                "ThreePins.Blind.cubic_scaling", "ThreePins.Blind.invisible_concentration",
                "ThreePins.Blind.preserves_divergence", "ThreePins.Radial.match_across_zero",
                "ThreePins.Tail.boundary_lower_bound", "ThreePins.Tail.no_flat_boundary",
                "ThreePins.Tail.no_flat_power",
                "ThreePins.TiltBlind.all_tips_in_band", "ThreePins.TiltBlind.invisible_all_tips",
                "ThreePins.TiltTrace.missed_concentration", "ThreePins.TiltTrace.patch_divergence",
                "ThreePins.TiltHeat.flow_momentum", "ThreePins.TiltHeat.slope_bound",
                "ThreePins.TiltQuadrature.full_amplitude_limit", "ThreePins.TiltQuadrature.weighted_limit",
                "ThreePins.ScaleClock.recovery", "ThreePins.ScaleClock.width_error",
                "ThreePins.ScaleClock.ambiguity", "ThreePins.ScaleClock.center_error",
                "ThreePins.ClockBudget.any_schedule_tends_zero", "ThreePins.ClockBudget.late_feasible_iff",
                "ThreePins.ClockContrast.adaptive_obstruction", "ThreePins.ClockContrast.measured_certificate",
                "ThreePins.PeriodicCap.fixed_cap", "ThreePins.PeriodicCap.subcritical_peak",
                "ThreePins.PeriodicCap.inverse_width_floor",
                "ThreePins.ClockEffort.capped_effort", "ThreePins.ClockEffort.capped_with_reserve",
                "ThreePins.ClockEffort.periodic_schedule",
                "ThreePins.SeedLane.for_every_phase", "ThreePins.SeedLane.missed_C",
                "ThreePins.SeedLane.radius_at_step", "ThreePins.SeedLane.impossible_pair",
                "ThreePins.TorusSpin.alias_turns", "ThreePins.TorusSpin.distinct_bearings",
                "ThreePins.TorusSpin.joint_limit", "ThreePins.DualSurvey.invisible_coefficients",
                "ThreePins.DualSurvey.angular_enclosure", "ThreePins.ReturnSurvey.feedback_bound"}
    if not required.issubset(names) or len(set(names)) != len(names):
        raise SystemExit("Missing principal theorem or duplicate entries")
    with tempfile.TemporaryDirectory() as folder:
        audit = Path(folder) / "Audit.lean"
        audit.write_text("import ThreePins\n" + "".join(
            "#print axioms " + name + "\n" for name in names), encoding="utf-8")
        report = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT,
                                check=True, stdout=subprocess.PIPE, encoding="utf-8").stdout
    print(report)
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for name in names:
        m = re.search("'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])", report)
        if not m:
            raise SystemExit("Missing axiom report for " + name)
        if m[1] and set(x.strip() for x in m[1].split(",")) - allowed:
            raise SystemExit("Unexpected axiom in " + name)
    title = f"# Lean proof index · {len(names)} theorems in {len(files)} modules"
    note = ("Each link opens the declaration with its assumptions. [Verification](verify.py) "
            "builds the project and checks each declaration for dependencies outside "
            "`propext`, `Classical.choice` and `Quot.sound`. "
            "See [scope and remaining steps](README.md#verification).")
    body = "\n\n".join([title, note, *index]) + "\n"
    target = ROOT / "PROOFS.md"
    if args.write_index:
        target.write_text(body, encoding="utf-8", newline="\n")
    if not target.is_file() or target.read_text(encoding="utf-8") != body:
        raise SystemExit("Stale proof index. Run python verify.py --write-index and commit PROOFS.md")
    print(f"{len(names)} local theorems checked in {len(files)} modules.")


if __name__ == "__main__":
    main()
