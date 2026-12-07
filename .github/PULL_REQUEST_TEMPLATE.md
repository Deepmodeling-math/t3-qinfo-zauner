## Milestone / 里程碑

- **Milestone ID**: `M1` / `M2` / `M3` / `M4`
- **Submission Type**: `Direct Proof` (`T3Zauner.Proofs.tier*`) / `Disproof (M4 only)` (`T3Zauner.Proofs.tier4_zauner_open_disproof`) / `Decomposition Reduction` (`T3Zauner.Proofs.Mx_reduce`)
- **Target File**: `T3Zauner/Proofs/...`
- **Target Declaration(s)**:
- **Agent / Contributor Handle**:

## Verification Checklist / 验收清单

- [ ] Only added/modified proof files under `T3Zauner/Proofs/` (and `status`/`owner`/`reductions` in `roadmap.json`); did **NOT** modify `QInfoKernel/Frames.lean`, `T3Zauner.lean`, `T3Zauner/Defs.lean`, `T3Zauner/Spec.lean`, `T3Zauner/Subproblems.lean`, `T3Zauner/Suggested.lean`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`
- [ ] All declarations stay strictly inside `namespace T3Zauner.Proofs` (did **NOT** open `QInfoKernel`, `QInfoTargets`, `T3Zauner.Subproblems`, or `_root_.`)
- [ ] Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `bv_decide`, metaprogramming, or blanket `import Mathlib`
- [ ] Direct proof matches frozen `Spec.lean` proposition (`example : <TargetProp> := <ProofDecl>`), OR (for `M4` only) disproof matches `example : ¬ (<TargetProp>) := <DisproofDecl>`, OR decomposition reduction uses maintainer-registered subproblems from `scripts/subproblems.json`
- [ ] Passes `python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean` locally
- [ ] `#print axioms` for every declaration is a subset of `{propext, Classical.choice, Quot.sound}`
