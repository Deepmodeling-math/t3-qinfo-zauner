import T3Zauner.Defs

/-!
# Target Statements (Multi-Tier, Frontier-Dominated): Zauner's Conjecture & Bos–Waldron Overlap Characterization

Source:
- Track A (`SQ-0114` / `lkm-gcn_8079f124abf041b2`, MSC2020 `81P15`)
- Len Bos and Shayne Waldron, *"Equations for the overlaps of a SIC"*,
  arXiv:2405.14123 (2024), Section 1 & Theorem 2.1 (`cvcharthm`);
  Gerhard Zauner, *"Quantendesigns — Grundzüge einer nichtkommutativen Designtheorie"*,
  PhD Thesis, University of Vienna (1999);
  Marcus Appleby, Steven T. Flammia, and Gene S. Kopp,
  *"A constructive approach to Zauner's conjecture via the Stark conjectures"*,
  arXiv:2501.03970 (2025).

All four targets are defined as pure Lean 4 `Prop` abbreviations (`abbrev ... : Prop := ...`)
with **zero `sorry` and zero assumed axioms**, so both proofs (`: stmt`) and disproofs
(`: ¬ stmt`, enabled exclusively on M4 / Tier 4) are cleanly and soundly checkable in Lean 4's kernel.

Scoring rule (`Frontier Dominance` — no path lock-in):
- **M4 / Tier 4 (`wh_sic_zauner_conjecture_stmt`, `weight = 0.45`, `dominates_all = true`, `allow_disproof = true`)**:
  Solving M4 directly by ANY method (either proving that every finite dimension `d ≥ 2`
  admits a Weyl–Heisenberg SIC fiducial vector, or formally disproving it via `¬ wh_sic_zauner_conjecture_stmt`)
  immediately awards **full credit `1.00`**, with zero requirement to submit M1–M3.
- **M1–M3 (`0.15 + 0.20 + 0.20 = 0.55` partial-credit warmup milestones, `allow_disproof = false`)**:
  Independent proved structural and low-dimensional theorems that award partial credit only
  when M4 is unsolved. They are NOT prerequisites or prescribed proof routes for M4:
  1. `wh_sic_d2_stmt` (`0.15`): exact existence of a qubit (`d = 2`) Weyl–Heisenberg SIC
     fiducial vector (`QInfoTargets.HasWHSICFiducial 2`).
  2. `wh_sic_bos_waldron_necessity_stmt` (`0.20`): forward direction of Bos–Waldron
     Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`.
  3. `wh_sic_bos_waldron_sufficiency_stmt` (`0.20`): converse direction of Bos–Waldron
     Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`.
-/

namespace T3Zauner

open QInfoTargets

/-- M1 / Tier 1 (`0.15`, warmup partial-credit milestone, `allow_disproof = false`):
Existence of an exact qubit (`d = 2`) Weyl–Heisenberg SIC fiducial vector. -/
abbrev wh_sic_d2_stmt : Prop :=
  QInfoTargets.HasWHSICFiducial 2

/-- M2 / Tier 2 (`0.20`, warmup partial-credit milestone, `allow_disproof = false`):
Forward direction of Bos–Waldron Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`:
the overlap matrix `whOverlap d v` of any Weyl–Heisenberg SIC fiducial vector `v ∈ ℂ^d`
satisfies `IsBosWaldronSICOverlap d (whOverlap d v)`. -/
abbrev wh_sic_bos_waldron_necessity_stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (v : Fin d → ℂ),
    QInfoTargets.IsWHSICFiducial d v →
      QInfoTargets.IsBosWaldronSICOverlap d (QInfoTargets.whOverlap d v)

/-- M3 / Tier 3 (`0.20`, warmup partial-credit milestone, `allow_disproof = false`):
Converse direction of Bos–Waldron Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`:
any matrix `c : Matrix (Fin d) (Fin d) ℂ` satisfying `IsBosWaldronSICOverlap d c` arises from
a Weyl–Heisenberg SIC fiducial vector `v ∈ ℂ^d`. -/
abbrev wh_sic_bos_waldron_sufficiency_stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ),
    QInfoTargets.IsBosWaldronSICOverlap d c →
      ∃ v : Fin d → ℂ, QInfoTargets.IsWHSICFiducial d v

/-- M4 / Tier 4 (`0.45`, `dominates_all = true -> 1.00`, `allow_disproof = true`):
Zauner's Conjecture for Weyl–Heisenberg SIC-POVMs: for every finite dimension `d ≥ 2`,
there exists a Weyl–Heisenberg SIC fiducial vector `v ∈ ℂ^d`. -/
abbrev wh_sic_zauner_conjecture_stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → QInfoTargets.HasWHSICFiducial d

end T3Zauner
