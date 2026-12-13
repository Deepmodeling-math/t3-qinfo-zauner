import T3Zauner.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A dimension-four Weyl–Heisenberg fiducial

Pair coordinates 0,2 and 1,3. Their half-sums and half-differences are
a, b(1+i), b(1+i), c. The last three have equal modulus for c² = 2b².
For each shift j, the overlap is the Fourier transform of the cyclic
products conj(v[r+j]) v[r]. Its squared modulus reduces to four polynomials
off the origin. With c² = 2b² these become (2a² - 4b²)² on the three
elements of order two and 16b²(a² + 2b²) elsewhere.
Solve 2a² + 12b² = 1 and 2a² - 4b² = t with t = √(1/5).
-/

namespace T3Zauner.Proofs.D4

open Matrix

noncomputable section

private def vec (a b c : ℝ) (r : Fin 4) : ℂ :=
  if r.val = 0 then ⟨a + b, b⟩
  else if r.val = 1 then ⟨b + c, b⟩
  else if r.val = 2 then ⟨a - b, -b⟩
  else ⟨b - c, b⟩

private lemma shift_pow (m : ℕ) :
    QInfoKernel.weylHeisenbergShift 4 ^ m =
      Matrix.of fun r s : Fin 4 => if r.val = (s.val + m) % 4 then (1 : ℂ) else 0 := by
  induction m with
  | zero =>
    ext r s
    simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt s.isLt]
  | succ m ih =>
    rw [pow_succ, ih]
    ext r s
    simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.of_apply]
    let u : Fin 4 := ⟨(s.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single u]
    · simp only [u, ↓reduceIte, mul_one, Nat.mod_add_mod, add_assoc]
      rw [Nat.add_comm 1 m]
    · intro i _ hi
      have h : i.val ≠ (s.val + 1) % 4 := fun e => hi (Fin.ext e)
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ u) h

private lemma clock_pow (m : ℕ) :
    QInfoKernel.weylHeisenbergClock 4 ^ m =
      Matrix.diagonal fun r : Fin 4 => Complex.I ^ (m * r.val) := by
  unfold QInfoKernel.weylHeisenbergClock
  rw [Matrix.diagonal_pow]
  apply congrArg Matrix.diagonal
  funext r
  rw [Pi.pow_apply, Nat.mul_comm m r.val, pow_mul]
  have h : Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (↑(4 : ℕ) : ℂ)) =
      Complex.I ^ r.val := by
    conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]

private lemma cyclic (v : Fin 4 → ℂ) (j k : Fin 4) :
    QInfoTargets.whOverlap 4 v j k = ∑ s : Fin 4,
      star (v (s + j)) * (Complex.I ^ (k.val * s.val) * v s) := by
  unfold QInfoTargets.whOverlap QInfoTargets.whOp QInfoKernel.cInner
  rw [shift_pow, clock_pow, ← Matrix.mulVec_mulVec]
  have hd : (Matrix.diagonal (fun r : Fin 4 => Complex.I ^ (k.val * r.val)) *ᵥ v) =
      fun r => Complex.I ^ (k.val * r.val) * v r := by
    funext r
    exact Matrix.mulVec_diagonal _ _ _
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s + j)]
  · simp [Fin.val_add]
  · intro r _ hr
    have h : r.val ≠ (s.val + j.val) % 4 := by
      rw [← Fin.val_add]
      exact fun e => hr (Fin.ext e)
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ (s + j)) h

private lemma unit_formula (a b c : ℝ) :
    QInfoKernel.cInner (vec a b c) (vec a b c) = ((2 * a^2 + 8 * b^2 + 2 * c^2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im] <;>
    norm_num [QInfoKernel.cInner, Fin.sum_univ_four, vec, Complex.star_def, Complex.mul_re,
      Complex.mul_im] <;> ring

private def spectrum (a b c : ℝ) (j k : Fin 4) : ℝ :=
  if j.val = 0 ∧ k.val = 0 then (2 * a^2 + 8 * b^2 + 2 * c^2)^2
  else if j.val = 2 ∧ k.val = 2 then (2 * a^2 - 8 * b^2 + 2 * c^2)^2
  else if j.val % 2 = 0 ∧ k.val % 2 = 0 then (2 * a^2 - 2 * c^2)^2
  else if j.val % 2 = 1 ∧ k.val % 2 = 1 then 32 * (b^2)^2 + 8 * a^2 * c^2
  else 16 * b^2 * (a^2 + c^2)

set_option maxHeartbeats 3200000 in
private lemma spectrum_eq (a b c : ℝ) (j k : Fin 4) :
    Complex.normSq (QInfoTargets.whOverlap 4 (vec a b c) j k) = spectrum a b c j k := by
  have hi6 : Complex.I ^ 6 = -1 := by
    rw [Complex.I_pow_eq_pow_mod]
    exact Complex.I_sq
  have hi9 : Complex.I ^ 9 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    exact pow_one _
  rw [cyclic, Complex.normSq_apply]
  fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_four, spectrum, vec, Fin.val_add, hi6, hi9,
      Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

private lemma solve (t a b c : ℝ) (ht : t^2 = 1/5)
    (ha : a^2 = (1 + 3*t)/8) (hb : b^2 = (1-t)/16) (hc : c^2 = (1-t)/8) :
    QInfoTargets.IsWHSICFiducial 4 (vec a b c) := by
  constructor
  · rw [unit_formula, ha, hb, hc]
    push_cast
    ring
  · intro j k hne
    have h : ¬ (j.val = 0 ∧ k.val = 0) := fun e =>
      hne.elim (fun p => p e.1) (fun p => p e.2)
    rw [spectrum_eq, spectrum, ite_eq_right h, ha, hb, hc]
    norm_num only [Nat.cast_ofNat]
    split_ifs <;> ring_nf <;> rw [ht] <;> ring

/-- Real radicals in the paired-coordinate construction. -/
def fiducial : Fin 4 → ℂ :=
  let t := Real.sqrt (1/5)
  vec (Real.sqrt ((1 + 3*t)/8)) (Real.sqrt ((1-t)/16)) (Real.sqrt ((1-t)/8))

theorem fiducial_spec : QInfoTargets.IsWHSICFiducial 4 fiducial := by
  let t := Real.sqrt (1/5)
  have ht : t^2 = 1/5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ t := Real.sqrt_nonneg _
  have hl : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
  exact solve t (Real.sqrt ((1 + 3*t)/8)) (Real.sqrt ((1-t)/16))
    (Real.sqrt ((1-t)/8)) ht (Real.sq_sqrt (by linarith))
      (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))

theorem hasWHSICFiducial_four : QInfoTargets.HasWHSICFiducial 4 :=
  ⟨inferInstance, fiducial, fiducial_spec⟩

/-- The orbit of the explicit vector gives a sixteen-element SIC in dimension four. -/
theorem exists_sicPOVM_four :
    ∃ v : Fin (4 * 4) → Fin 4 → ℂ, QInfoKernel.IsSICPOVM 4 v :=
  ⟨_, QInfoTargets.whSicFiducial_to_sicPOVM 4 fiducial fiducial_spec⟩

end

end T3Zauner.Proofs.D4
