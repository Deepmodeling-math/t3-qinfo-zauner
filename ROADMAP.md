# ROADMAP — Zauner's Conjecture & Bos–Waldron Overlap Characterization (`t3-qinfo-zauner`)

> **References**:
> - Len Bos & Shayne Waldron, *Equations for the overlaps of a SIC* ([arXiv:2405.14123](https://arxiv.org/abs/2405.14123), Section 1 & Theorem 2.1).
> - Gerhard Zauner, *Quantendesigns — Grundzüge einer nichtkommutativen Designtheorie*, PhD Thesis, University of Vienna (1999).
> - Marcus Appleby, Steven T. Flammia & Gene S. Kopp, *A constructive approach to Zauner's conjecture via the Stark conjectures* ([arXiv:2501.03970](https://arxiv.org/abs/2501.03970)).
>
> **Toolchain**: `leanprover/lean4:v4.34.1` + Mathlib `v4.34.1` (`autoImplicit = false`, `relaxedAutoImplicit = false`).

## Status Legend

- `OPEN` — Ready to claim (`M1`–`M4` all start `OPEN`; `M1`–`M3` are warmup milestones).
- `CLAIMED` — Actively worked on by a contributor/agent.
- `DONE` — Direct proof merged into `main`, passing `lake build`, `example : <TargetProp> := <ProofDecl>`, and `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
- `DISPROVED` — Allowed **exclusively** for `M4` (`allow_disproof = true`), passing `example : ¬ (<TargetProp>) := T3Zauner.Proofs.tier4_zauner_open_disproof` and `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.

---

## Milestone Table

| ID | Tier ID | Target File | Weight | `allow_disproof` | `dominates_all` | Target Prop (`T3Zauner/Spec.lean`) | Proof / Disproof Decl (`T3Zauner.Proofs`) | Status |
|---|---|---|---|---|---|---|---|---|
| **M1** | `tier1_d2_fiducial` | `T3Zauner/Proofs/M1_D2Fiducial.lean` | `0.15` | `false` | `false` | `T3Zauner.wh_sic_d2_stmt` | `tier1_d2_fiducial` | `OPEN` |
| **M2** | `tier2_bos_waldron_necessity` | `T3Zauner/Proofs/M2_BosWaldronNecessity.lean` | `0.20` | `false` | `false` | `T3Zauner.wh_sic_bos_waldron_necessity_stmt` | `tier2_bos_waldron_necessity` | `OPEN` |
| **M3** | `tier3_bos_waldron_sufficiency` | `T3Zauner/Proofs/M3_BosWaldronSufficiency.lean` | `0.20` | `false` | `false` | `T3Zauner.wh_sic_bos_waldron_sufficiency_stmt` | `tier3_bos_waldron_sufficiency` | `OPEN` |
| **M4** | `tier4_zauner_open` | `T3Zauner/Proofs/M4_ZaunerOpen.lean` | `0.45` (`→ 1.00`) | `true` | `true` | `T3Zauner.wh_sic_zauner_conjecture_stmt` | `tier4_zauner_open` or `tier4_zauner_open_disproof` | `OPEN` |

---

## Verification & P1 v3 Anti-Cheat Protocol

1. **Direct Proof**: Implement the bound declaration inside `namespace T3Zauner.Proofs` in the corresponding `T3Zauner/Proofs/M*.lean` file with 0 `sorry` and standard axioms `{propext, Classical.choice, Quot.sound}`.
2. **Disproof (`M4` only)**: Because `M4` has `allow_disproof = true`, a contributor may alternatively submit `T3Zauner.Proofs.tier4_zauner_open_disproof : ¬ T3Zauner.wh_sic_zauner_conjecture_stmt` and set `M4.status = "DISPROVED"`. Disproofs on `M1`–`M3` (`allow_disproof = false`) are strictly rejected by `scripts/verify_pr.py`.
3. **P1 Subproblem Reductions (`Mx_reduce`)**: Every child listed in `roadmap.json` under `reductions[].children` must be pre-registered by maintainers in `T3Zauner/Subproblems.lean` + `scripts/subproblems.json` and locked in `scripts/spec_checksums.json` (`schema_version = 3`). Ad-hoc subproblems in `T3Zauner/Proofs/` are forbidden.
4. **Namespace Isolation**: Files under `T3Zauner/Proofs/` may `open QInfoTargets` to use definitions from `T3Zauner/Defs.lean`, but MUST NOT open `namespace QInfoKernel`, `namespace QInfoTargets`, `namespace T3Zauner.Subproblems`, or declare symbols outside `T3Zauner.Proofs.*`.
5. **Protected Files**: Proof PRs MUST NOT modify `QInfoKernel/Frames.lean`, `T3Zauner/Defs.lean`, `T3Zauner/Spec.lean`, `T3Zauner/Subproblems.lean`, `T3Zauner/Suggested.lean`, `T3Zauner.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `scripts/`, or `.github/`.
