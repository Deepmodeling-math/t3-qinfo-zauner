# `Deepmodeling-math/t3-qinfo-zauner` — Zauner's Conjecture & Bos–Waldron SIC Overlap Characterization (Lean 4 `v4.34.1`)

Private research & collaborative formalization repository for **Zauner's Conjecture for Weyl–Heisenberg SIC-POVMs** and the **Bos–Waldron Theorem 2.1 overlap characterization** ([arXiv:2405.14123](https://arxiv.org/abs/2405.14123), [arXiv:2501.03970](https://arxiv.org/abs/2501.03970)), built on Lean 4 `v4.34.1` + Mathlib `v4.34.1` with **P1 v3 anti-cheat & Base-Pinned CI**.

---

## Milestones & Frontier-Dominated Scoring (`roadmap.json`)

All four milestones (`M1`–`M4`) start **`OPEN`** (`M1`–`M3` serve as independent partial-credit warmup milestones; solving `M4` directly via proof **or** disproof immediately dominates all tiers for full credit `1.00`):

| ID | Tier ID | Weight | `allow_disproof` | `dominates_all` | Target (`T3Zauner/Spec.lean`) | Status |
|---|---|---|---|---|---|---|
| **M1** | `tier1_d2_fiducial` | `0.15` | `false` | `false` | `T3Zauner.wh_sic_d2_stmt` | `OPEN` |
| **M2** | `tier2_bos_waldron_necessity` | `0.20` | `false` | `false` | `T3Zauner.wh_sic_bos_waldron_necessity_stmt` | `OPEN` |
| **M3** | `tier3_bos_waldron_sufficiency` | `0.20` | `false` | `false` | `T3Zauner.wh_sic_bos_waldron_sufficiency_stmt` | `OPEN` |
| **M4** | `tier4_zauner_open` | `0.45` (`→ 1.00`) | `true` | `true` | `T3Zauner.wh_sic_zauner_conjecture_stmt` | `OPEN` |

---

## Repository Layout

| Path | Role | Proof PR Access |
|---|---|---|
| `QInfoKernel/Frames.lean` | Frozen quantum frame/POVM/Weyl–Heisenberg kernel (0 `sorry`) | ❌ Protected |
| `T3Zauner/Defs.lean` | Frozen Weyl–Heisenberg SIC & Bos–Waldron overlap definitions + `d = 3` Hesse witness (0 `sorry`) | ❌ Protected |
| `T3Zauner/Spec.lean` | Frozen 4-tier target `Prop` abbreviations (`T3Zauner.wh_sic_*`, 0 `sorry`) | ❌ Protected |
| `T3Zauner/Subproblems.lean` | Maintainer-protected P1 decomposition subproblem declarations (0 `sorry`) | ❌ Protected |
| `T3Zauner/Suggested.lean` | Reference `sorry` stubs (never imported by `T3Zauner.lean` or `Proofs/`) | ❌ Protected |
| `T3Zauner.lean` | Root library entry point | ❌ Protected |
| `T3Zauner/Proofs/*.lean` | Contributor proof files (`M1_D2Fiducial.lean`–`M4_ZaunerOpen.lean`, 0 `sorry`, strictly inside `namespace T3Zauner.Proofs`) | ✅ Writable |
| `roadmap.json` & `ROADMAP.md` | Milestone registry (proof PRs may only update `status`, `owner`, `reductions`; bindings/weights/`allow_disproof`/`dominates_all` are SHA-256 locked) | ✅ Status/Owner/Reductions only |
| `scripts/` & `.github/` | P1 v3 verifier, checksum manifest (`schema_version=3`), Base-Pinned CI | ❌ Protected |

---

## Quick Start

```bash
git clone https://github.com/Deepmodeling-math/t3-qinfo-zauner.git
cd t3-qinfo-zauner

lake exe cache get
lake build QInfoKernel T3Zauner

# Local static + full Lean verification
python3 scripts/verify_pr.py --mode static --base-ref origin/main
python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean
```

See [`ROADMAP.md`](./ROADMAP.md) for full proof, disproof (`M4` only), and P1 subproblem reduction rules.
