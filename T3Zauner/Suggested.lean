import T3Zauner.Spec

/-!
# T3Zauner.Suggested — Milestone Targets (Reference Stubs Only)

Inspired by the Tau Ceti Roadmap + Suggested pattern.
This file lists the target theorem signatures corresponding to `ROADMAP.md` (`M1`–`M4`).

IMPORTANT:
- `sorry` is ONLY allowed in this protected reference stub file.
- `T3Zauner.Suggested` is NOT imported by `T3Zauner.lean` (and importing it in
  `T3Zauner/Proofs/` is forbidden by `scripts/verify_pr.py`).
- Contributors and agents MUST implement 0-`sorry` proofs in `T3Zauner/Proofs/M*.lean`
  inside `namespace T3Zauner.Proofs`.
- Proof PRs MUST NOT modify `QInfoKernel/Frames.lean`, `T3Zauner/Defs.lean`,
  `T3Zauner/Spec.lean`, `T3Zauner/Subproblems.lean`, `T3Zauner/Suggested.lean`, or `T3Zauner.lean`.
-/

namespace T3Zauner.Suggested

/-- **M1 (`tier1_d2_fiducial`, weight `0.15`, `allow_disproof = false`)**:
Exact existence of a qubit (`d = 2`) Weyl–Heisenberg SIC fiducial vector. -/
theorem tier1_d2_fiducial : T3Zauner.wh_sic_d2_stmt := by
  sorry

/-- **M2 (`tier2_bos_waldron_necessity`, weight `0.20`, `allow_disproof = false`)**:
Forward direction of Bos–Waldron Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`. -/
theorem tier2_bos_waldron_necessity : T3Zauner.wh_sic_bos_waldron_necessity_stmt := by
  sorry

/-- **M3 (`tier3_bos_waldron_sufficiency`, weight `0.20`, `allow_disproof = false`)**:
Converse direction of Bos–Waldron Theorem 2.1 (arXiv:2405.14123) in all dimensions `d ≥ 1`. -/
theorem tier3_bos_waldron_sufficiency : T3Zauner.wh_sic_bos_waldron_sufficiency_stmt := by
  sorry

/-- **M4 (`tier4_zauner_open`, weight `0.45`, `dominates_all = true`, `allow_disproof = true`)**:
Direct proof of Zauner's Conjecture for all finite dimensions `d ≥ 2`. -/
theorem tier4_zauner_open : T3Zauner.wh_sic_zauner_conjecture_stmt := by
  sorry

/-- **M4 Disproof Alternative (`tier4_zauner_open_disproof`, `dominates_all = true`, `allow_disproof = true`)**:
Formal disproof of Zauner's Conjecture (e.g. non-existence of a Weyl–Heisenberg SIC fiducial in some `d ≥ 2`).
Submit EITHER `tier4_zauner_open` OR `tier4_zauner_open_disproof`, never both. -/
theorem tier4_zauner_open_disproof : ¬ T3Zauner.wh_sic_zauner_conjecture_stmt := by
  sorry

end T3Zauner.Suggested
