import T3Zauner.Spec
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Matrix.Spectrum

/-!
# M3 (`tier3_bos_waldron_sufficiency`) — Bos-Waldron sufficiency

Converse direction of Theorem 2.1 of arXiv:2405.14123: any matrix `c` satisfying the four
Bos-Waldron overlap conditions is the overlap matrix of a Weyl-Heisenberg SIC fiducial vector.

Proof outline: the orthogonality of the Weyl-Heisenberg displacement operators in the
Hilbert-Schmidt inner product turns the four conditions into `tr(T) = tr(T^2) = tr(T^4) = 1`
for the projective Fourier reconstruction `T = whReconstruction d c`; the Hermitian matrix `T`
then has eigenvalues in `{0,1}` with exactly one equal to `1`, so that `T = u u^†` is a rank-one
projection, and pairing `c` against the Weyl operators recovers `c = whOverlap d u`.
-/

open Matrix BigOperators
open scoped ComplexOrder

namespace T3Zauner.Proofs

open QInfoTargets

noncomputable section

private lemma whRoot_isPrimitiveRoot (d : ℕ) [NeZero d] : IsPrimitiveRoot (whRoot d) d := by
  have h := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  convert h using 2
  unfold whRoot
  ring_nf

private lemma sum_pow_eq (d : ℕ) [NeZero d] (r : ℂ) (hr : r ^ d = 1) :
    (∑ k : Fin d, r ^ k.val) = if r = 1 then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : r = 1
  · subst h
    simp
  · simp only [h, ite_false]
    have hg := geom_sum_mul r d
    rw [hr, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

private lemma whRoot_normSq_pow (d n : ℕ) : Complex.normSq ((whRoot d) ^ n) = 1 := by
  rw [map_pow, whRoot_normSq, one_pow]

private lemma whRoot_pow_ne_zero (d n : ℕ) : (whRoot d) ^ n ≠ 0 := by
  intro h
  have := whRoot_normSq_pow d n
  rw [h] at this
  simp at this

private lemma star_eq_inv_of_normSq_one {z : ℂ} (h : Complex.normSq z = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, h]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma star_whRoot_pow_mul (d : ℕ) [NeZero d] (k b : ℕ) (hb : b ≤ d) :
    star ((whRoot d) ^ (k * b)) = (whRoot d) ^ (k * (d - b)) := by
  have h1 : (whRoot d) ^ (k * b) * (whRoot d) ^ (k * (d - b)) = 1 := by
    rw [← pow_add]
    have he : k * b + k * (d - b) = d * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hb, Nat.mul_comm]
    rw [he, pow_mul, whRoot_pow_d, one_pow]
  exact (star_eq_inv_of_normSq_one (whRoot_normSq_pow d (k * b))).trans
    (inv_eq_of_mul_eq_one_right h1)

private lemma geom_sum_pow (d : ℕ) [NeZero d] (m : ℕ) :
    (∑ k : Fin d, (whRoot d) ^ (k.val * m)) = if d ∣ m then (d : ℂ) else 0 := by
  have hterm : ∀ k : Fin d, (whRoot d) ^ (k.val * m) = ((whRoot d) ^ m) ^ k.val := by
    intro k
    rw [Nat.mul_comm k.val m, pow_mul]
  simp_rw [hterm]
  have hr : ((whRoot d) ^ m) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm m d, pow_mul, whRoot_pow_d, one_pow]
  rw [sum_pow_eq d ((whRoot d) ^ m) hr]
  have hp := whRoot_isPrimitiveRoot d
  by_cases h : d ∣ m
  · simp only [h, ite_true, (hp.pow_eq_one_iff_dvd m).mpr h]
  · have h' : (whRoot d) ^ m ≠ 1 := fun hh => h ((hp.pow_eq_one_iff_dvd m).mp hh)
    simp only [h, h', ite_false]

private lemma geom_pair (d : ℕ) [NeZero d] (a b : Fin d) :
    (∑ k : Fin d, (whRoot d) ^ (k.val * a.val) * star ((whRoot d) ^ (k.val * b.val)))
      = if a = b then (d : ℂ) else 0 := by
  have hterm : ∀ k : Fin d, (whRoot d) ^ (k.val * a.val) * star ((whRoot d) ^ (k.val * b.val))
      = (whRoot d) ^ (k.val * (a.val + (d - b.val))) := by
    intro k
    rw [star_whRoot_pow_mul d k.val b.val b.isLt.le, ← pow_add, ← Nat.mul_add]
  simp_rw [hterm]
  rw [geom_sum_pow d (a.val + (d - b.val))]
  have hdvd : (d ∣ (a.val + (d - b.val))) ↔ a = b := by
    constructor
    · rintro ⟨q, hq⟩
      have h1 : a.val + (d - b.val) < 2 * d := by have := a.isLt; have := b.isLt; omega
      have h2 : 1 ≤ a.val + (d - b.val) := by have := b.isLt; omega
      have hd : 0 < d := NeZero.pos d
      rcases q with _ | q
      · omega
      · rcases q with _ | q
        · omega
        · exfalso
          have hge : 2 * d ≤ d * (q + 1 + 1) := by nlinarith
          omega
    · rintro rfl
      have hh : a.val + (d - a.val) = d := by omega
      rw [hh]
  by_cases h : a = b
  · subst h
    simp only [hdvd.mpr rfl, ite_true]
  · have h' : ¬ (d ∣ (a.val + (d - b.val))) := fun hh => h (hdvd.mp hh)
    simp only [h, h', ite_false]

private lemma add_mod_self (d a b : ℕ) (ha : a ≤ d) (hb : b < d) :
    (a + (b + d - a) % d) % d = b := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : a + (b + d - a) = b + d := by omega
  rw [h1, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]

private lemma mod_add_cancel (d a x y : ℕ) (ha : a < d) (hx : x < d) (hy : y < d)
    (h : (a + x) % d = (a + y) % d) : x = y := by
  by_cases h1 : a + x < d <;> by_cases h2 : a + y < d
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1] at h
    rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h2), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt h2] at h
    rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h1), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h1), Nat.mod_eq_sub_mod (Nat.not_lt.mp h2)] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma whShift_pow_eq_of (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergShift d) ^ m =
      Matrix.of fun i j : Fin d => if i.val = (j.val + m) % d then (1 : ℂ) else 0 := by
  induction m with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt j.isLt]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [QInfoKernel.weylHeisenbergShift, Matrix.mul_apply, Matrix.of_apply]
    let k0 : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    rw [Finset.sum_eq_single k0]
    · simp only [k0, ↓reduceIte, mul_one, Nat.mod_add_mod, add_assoc]
      have : j.val + (1 + m) = j.val + (m + 1) := by omega
      rw [this]
    · intro k _ hkne
      have hk : k.val ≠ (j.val + 1) % d := fun h => hkne (Fin.ext h)
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ k0) h

private lemma whShift_pow_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    ((QInfoKernel.weylHeisenbergShift d) ^ m) i j =
      if i.val = (j.val + m) % d then (1 : ℂ) else 0 := by
  rw [whShift_pow_eq_of]
  rfl

private lemma whShift_pow_conjTranspose_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    (((QInfoKernel.weylHeisenbergShift d) ^ m)ᴴ) i j =
      if j.val = (i.val + m) % d then (1 : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, whShift_pow_apply]
  by_cases h : j.val = (i.val + m) % d
  · simp only [h, ite_true, star_one]
  · simp only [h, ite_false, star_zero]

private lemma whClock_eq_diagonal (d : ℕ) [NeZero d] :
    QInfoKernel.weylHeisenbergClock d =
      Matrix.diagonal (fun j : Fin d => (whRoot d) ^ j.val) := by
  unfold QInfoKernel.weylHeisenbergClock
  congr 1
  funext j
  unfold whRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma whClock_pow_diagonal (d : ℕ) [NeZero d] (m : ℕ) :
    (QInfoKernel.weylHeisenbergClock d) ^ m =
      Matrix.diagonal (fun j : Fin d => (whRoot d) ^ (m * j.val)) := by
  induction m with
  | zero =>
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [QInfoKernel.weylHeisenbergClock, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, whRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [hij]

private lemma whClock_pow_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    ((QInfoKernel.weylHeisenbergClock d) ^ m) i j =
      if i = j then (whRoot d) ^ (m * i.val) else 0 := by
  rw [whClock_pow_diagonal, Matrix.diagonal_apply]

private lemma whClock_pow_conjTranspose_apply (d : ℕ) [NeZero d] (m : ℕ) (i j : Fin d) :
    (((QInfoKernel.weylHeisenbergClock d) ^ m)ᴴ) i j =
      if i = j then star ((whRoot d) ^ (m * i.val)) else 0 := by
  rw [Matrix.conjTranspose_apply, whClock_pow_apply]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
  · have h' : ¬ (i = j) := fun hh => h hh.symm
    simp only [h, h', ite_false, star_zero]

/-! ## Sums of matrices applied to entries -/

private lemma matrix_sum_apply {d : ℕ} {M : Fin d → Matrix (Fin d) (Fin d) ℂ} {a b : Fin d} :
    (∑ k, M k) a b = ∑ k, M k a b := by
  rw [show (∑ k : Fin d, M k) a = ∑ k : Fin d, M k a from Fintype.sum_apply a _]
  exact Fintype.sum_apply b _

private lemma matrix_sum_smul_apply {d : ℕ} {c : Fin d → ℂ} {M : Fin d → Matrix (Fin d) (Fin d) ℂ}
    {a b : Fin d} :
    (∑ k, c k • M k) a b = ∑ k, c k * M k a b := by
  rw [matrix_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private def rankOne (d : ℕ) (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => v i * star (v j)

private lemma trace_mul_rankOne (d : ℕ) [NeZero d] (W : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    (W * rankOne d v).trace = QInfoKernel.cInner v (W *ᵥ v) := by
  rw [QInfoKernel.cInner, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [rankOne]
    ring


private lemma rankOne_trace (d : ℕ) [NeZero d] (v : Fin d → ℂ) :
    (rankOne d v).trace = QInfoKernel.cInner v v := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, rankOne]
  rw [QInfoKernel.cInner]
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (star (v i))

private lemma star_cInner {d : ℕ} (x y : Fin d → ℂ) :
    star (QInfoKernel.cInner x y) = QInfoKernel.cInner y x := by
  rw [QInfoKernel.cInner, QInfoKernel.cInner, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]

private lemma whOp_adj_eq (d : ℕ) [NeZero d] (j k : Fin d) :
    ((whRoot d) ^ (j.val * k.val) • whOp d j k) =
      (whOp d (finModNeg j) (finModNeg k))ᴴ := by
  have hSj : ((QInfoKernel.weylHeisenbergShift d) ^ (finModNeg j).val) =
      (QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) := by
    rw [show (finModNeg j).val = (d - j.val) % d from rfl, ← whShift_pow_mod d (d - j.val)]
  have hCk : ((QInfoKernel.weylHeisenbergClock d) ^ (finModNeg k).val) =
      (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val) := by
    rw [show (finModNeg k).val = (d - k.val) % d from rfl, ← whClock_pow_mod d (d - k.val)]
  have key : (QInfoKernel.weylHeisenbergShift d) ^ j.val *
        (QInfoKernel.weylHeisenbergClock d) ^ k.val *
        ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
          (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val)) =
      (whRoot d) ^ (k.val * (d - j.val)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
        (QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val))
      ((QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [whClock_pow_mul_whShift_pow, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val) *
        (QInfoKernel.weylHeisenbergClock d) ^ k.val)
      ((QInfoKernel.weylHeisenbergClock d) ^ (d - k.val))]
    rw [← Matrix.mul_assoc ((QInfoKernel.weylHeisenbergShift d) ^ j.val)
      ((QInfoKernel.weylHeisenbergShift d) ^ (d - j.val))
      ((QInfoKernel.weylHeisenbergClock d) ^ k.val)]
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le, whShift_pow_d, Matrix.one_mul]
    rw [← pow_add, Nat.add_sub_of_le k.isLt.le, whClock_pow_d]
  have e1 : whOp d j k * whOp d (finModNeg j) (finModNeg k) =
      (whRoot d) ^ (k.val * (d - j.val)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [whOp, whOp, hSj, hCk, key]
  have hmul : ((whRoot d) ^ (j.val * k.val) • whOp d j k) *
      whOp d (finModNeg j) (finModNeg k) = 1 := by
    rw [Matrix.smul_mul, e1, smul_smul, ← pow_add]
    have he : j.val * k.val + k.val * (d - j.val) = d * k.val := by
      rw [Nat.mul_comm j.val k.val, ← Nat.mul_add, Nat.add_sub_of_le j.isLt.le, Nat.mul_comm]
    rw [he, pow_mul, whRoot_pow_d, one_pow, one_smul]
  calc ((whRoot d) ^ (j.val * k.val) • whOp d j k)
      = ((whRoot d) ^ (j.val * k.val) • whOp d j k) * 1 := by rw [Matrix.mul_one]
    _ = ((whRoot d) ^ (j.val * k.val) • whOp d j k) *
          (whOp d (finModNeg j) (finModNeg k) *
            (whOp d (finModNeg j) (finModNeg k))ᴴ) := by
          rw [whOp_mul_conjTranspose]
    _ = (((whRoot d) ^ (j.val * k.val) • whOp d j k) *
          whOp d (finModNeg j) (finModNeg k)) *
            (whOp d (finModNeg j) (finModNeg k))ᴴ := by rw [Matrix.mul_assoc]
    _ = (whOp d (finModNeg j) (finModNeg k))ᴴ := by rw [hmul, Matrix.one_mul]
/-! ## The off-diagonal norm sum -/

private lemma sum_normSq_eq (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (h00 : c ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ = 1)
    (hoff : ∀ j k : Fin d, (j.val ≠ 0 ∨ k.val ≠ 0) →
      Complex.normSq (c j k) = (1 : ℝ) / ((d : ℝ) + 1)) :
    (∑ j : Fin d, ∑ k : Fin d, Complex.normSq (c j k)) = (d : ℝ) := by
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [← Fintype.sum_prod_type (f := fun p : Fin d × Fin d => Complex.normSq (c p.1 p.2))]
  have hterm : ∀ p : Fin d × Fin d, Complex.normSq (c p.1 p.2) =
      ((d : ℝ) + 1)⁻¹ + (if p = ((⟨0, NeZero.pos d⟩ : Fin d), (⟨0, NeZero.pos d⟩ : Fin d))
        then (1 - ((d : ℝ) + 1)⁻¹) else 0) := by
    intro p
    by_cases h : p = ((⟨0, NeZero.pos d⟩ : Fin d), (⟨0, NeZero.pos d⟩ : Fin d))
    · rw [if_pos h, h]
      simp only [h00, Complex.normSq_one]
      ring
    · rw [if_neg h]
      have hoff' : (p.1.val ≠ 0 ∨ p.2.val ≠ 0) := by
        by_contra hc
        rw [not_or] at hc
        exact h (Prod.ext (Fin.ext (by simpa using hc.1)) (Fin.ext (by simpa using hc.2)))
      rw [hoff p.1 p.2 hoff', one_div]
      simp
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  field_simp
  push_cast
  ring


/-! ## Modular negation as an involution -/

private lemma finModNeg_involutive (d : ℕ) [NeZero d] (j : Fin d) :
    finModNeg (finModNeg j) = j := by
  apply Fin.ext
  have hj : j.val < d := j.isLt
  show (d - (d - j.val) % d) % d = j.val
  by_cases h : j.val = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have h1 : (d - j.val) % d = d - j.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : d - (d - j.val) = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt hj]

private def negEquiv (d : ℕ) [NeZero d] : Fin d ≃ Fin d where
  toFun := finModNeg
  invFun := finModNeg
  left_inv := finModNeg_involutive d
  right_inv := finModNeg_involutive d

private lemma sum_reindex_neg {M : Type*} [AddCommMonoid M] (d : ℕ) [NeZero d]
    (f : Fin d → Fin d → M) :
    (∑ j : Fin d, ∑ k : Fin d, f (finModNeg j) (finModNeg k)) = ∑ j, ∑ k, f j k := by
  trans ∑ p : Fin d × Fin d, f (finModNeg p.1) (finModNeg p.2)
  · rw [← Fintype.sum_prod_type
        (f := fun p : Fin d × Fin d => f (finModNeg p.1) (finModNeg p.2))]
  · rw [← Fintype.sum_prod_type (f := fun p : Fin d × Fin d => f p.1 p.2)]
    exact Equiv.sum_comp (Equiv.prodCongr (negEquiv d) (negEquiv d))
      (fun q : Fin d × Fin d => f q.1 q.2)

/-! ## Entries of the Weyl operators and trace orthogonality -/

private lemma whOp_apply (d : ℕ) [NeZero d] (j k i x : Fin d) :
    whOp d j k i x = if i.val = (x.val + j.val) % d then (whRoot d) ^ (k.val * x.val) else 0 := by
  unfold whOp
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [whShift_pow_apply, whClock_pow_apply]
    by_cases h : i.val = (x.val + j.val) % d <;> simp [h]
  · intro y _ hy
    rw [whClock_pow_apply]
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma whOp_conjTranspose_apply (d : ℕ) [NeZero d] (j k i x : Fin d) :
    ((whOp d j k)ᴴ) i x =
      if x.val = (i.val + j.val) % d then star ((whRoot d) ^ (k.val * i.val)) else 0 := by
  rw [Matrix.conjTranspose_apply, whOp_apply]
  by_cases h : x.val = (i.val + j.val) % d <;> simp [h]

private lemma wh_if_pair (d : ℕ) [NeZero d] (i j l : Fin d) {A : ℂ} :
    (if (i.val + j.val) % d = (i.val + l.val) % d then A else 0) = if j = l then A else 0 := by
  by_cases h : j = l
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hc
    exact h (Fin.ext (mod_add_cancel d i.val j.val l.val i.isLt j.isLt l.isLt hc))

private lemma trace_adj_mul (d : ℕ) [NeZero d] (j k l m : Fin d) :
    (((whOp d j k)ᴴ * whOp d l m).trace) = if j = l ∧ k = m then (d : ℂ) else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hinner : ∀ i : Fin d, (∑ x : Fin d, ((whOp d j k)ᴴ) i x * (whOp d l m) x i) =
      (if j = l then star ((whRoot d) ^ (k.val * i.val)) * (whRoot d) ^ (m.val * i.val) else 0) := by
    intro i
    let x0 : Fin d := ⟨(i.val + j.val) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    have hx0 : x0.val = (i.val + j.val) % d := rfl
    rw [Finset.sum_eq_single x0]
    · rw [whOp_conjTranspose_apply, whOp_apply]
      simp only [hx0, ite_true]
      rw [wh_if_pair d i j l]
      by_cases h : j = l <;> simp [h]
    · intro y _ hy
      rw [whOp_conjTranspose_apply, whOp_apply]
      have hyv : y.val ≠ (i.val + j.val) % d := by
        intro hc
        exact hy (Fin.ext (by rw [hx0, hc]))
      simp [hyv]
    · intro h; exact absurd (Finset.mem_univ x0) h
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  have h2 : (∑ i : Fin d, (if j = l then star ((whRoot d) ^ (k.val * i.val)) *
        (whRoot d) ^ (m.val * i.val) else 0))
      = if j = l then (∑ i : Fin d, star ((whRoot d) ^ (k.val * i.val)) *
        (whRoot d) ^ (m.val * i.val)) else 0 := by
    by_cases h : j = l <;> simp [h]
  rw [h2]
  have h3 : (∑ i : Fin d, star ((whRoot d) ^ (k.val * i.val)) *
      (whRoot d) ^ (m.val * i.val)) = if m = k then (d : ℂ) else 0 := by
    rw [← geom_pair d m k]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc star ((whRoot d) ^ (k.val * i.val)) * (whRoot d) ^ (m.val * i.val)
        = star ((whRoot d) ^ (i.val * k.val)) * (whRoot d) ^ (i.val * m.val) := by
          rw [mul_comm k.val i.val, mul_comm m.val i.val]
      _ = (whRoot d) ^ (i.val * m.val) * star ((whRoot d) ^ (i.val * k.val)) := mul_comm _ _
  rw [h3]
  by_cases h : j = l
  · rw [if_pos h]
    by_cases h2' : k = m
    · rw [if_pos h2'.symm, if_pos ⟨h, h2'⟩]
    · rw [if_neg (fun hh : m = k => h2' hh.symm), if_neg (fun hh => h2' hh.2)]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

private lemma trace_mul_adj (d : ℕ) [NeZero d] (j k l m : Fin d) :
    ((whOp d j k) * (whOp d l m)ᴴ).trace = if j = l ∧ k = m then (d : ℂ) else 0 := by
  have h := trace_adj_mul d l m j k
  rw [← Matrix.trace_mul_comm (whOp d j k) ((whOp d l m)ᴴ)] at h
  rw [h]
  by_cases h' : j = l
  · by_cases h2 : k = m
    · rw [if_pos ⟨h'.symm, h2.symm⟩, if_pos ⟨h', h2⟩]
    · rw [if_neg (fun hh : l = j ∧ m = k => h2 hh.2.symm), if_neg (fun hh => h2 hh.2)]
  · by_cases h2 : k = m
    · rw [if_neg (fun hh : l = j ∧ m = k => h' hh.1.symm), if_neg (fun hh => h' hh.1)]
    · rw [if_neg (fun hh : l = j ∧ m = k => h' hh.1.symm), if_neg (fun hh => h' hh.1)]

private lemma trace_adj_zero_of (d : ℕ) [NeZero d] (j k : Fin d)
    (h : j ≠ ⟨0, NeZero.pos d⟩ ∨ k ≠ ⟨0, NeZero.pos d⟩) :
    ((whOp d j k)ᴴ).trace = 0 := by
  have h1 := trace_adj_mul d j k ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩
  rw [whOp_zero_zero, Matrix.mul_one] at h1
  rw [h1]
  refine if_neg (fun hh => ?_)
  rcases h with h | h
  · exact h hh.1
  · exact h hh.2

/-! ## Powers of the root of unity -/

private lemma whRoot_ne_zero (d : ℕ) [NeZero d] : whRoot d ≠ 0 := by
  simpa using whRoot_pow_ne_zero d 1

private lemma whRoot_zpow_mul_neg (d : ℕ) [NeZero d] (m : ℤ) :
    (whRoot d) ^ (-m) * (whRoot d) ^ m = 1 := by
  rw [← zpow_add₀ (whRoot_ne_zero d)]
  norm_num

private lemma star_whRoot_zpow_neg (d : ℕ) [NeZero d] (m : ℤ) :
    star ((whRoot d) ^ (-m)) = (whRoot d) ^ m := by
  rw [star_zpow₀, star_eq_inv_of_normSq_one (whRoot_normSq d), _root_.inv_zpow', neg_neg]

private lemma star_c_of (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (hc : ∀ j k : Fin d, c j k = (whRoot d) ^ (-((j.val : ℤ) * (k.val : ℤ))) *
      star (c (finModNeg j) (finModNeg k))) (j k : Fin d) :
    star (c j k) = (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ)) *
      c (finModNeg j) (finModNeg k) := by
  rw [hc j k, star_mul, star_whRoot_zpow_neg, star_star]
  exact mul_comm _ _

private lemma whOp_conjTranspose_eq (d : ℕ) [NeZero d] (j k : Fin d) :
    (whOp d j k)ᴴ = (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ)) •
      whOp d (finModNeg j) (finModNeg k) := by
  have h := whOp_adj_eq d j k
  have h2 := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose] at h2
  have hs : star ((whRoot d) ^ (j.val * k.val)) ≠ 0 := by
    rw [star_eq_inv_of_normSq_one (whRoot_normSq_pow d (j.val * k.val))]
    exact inv_ne_zero (whRoot_pow_ne_zero d (j.val * k.val))
  have h3 := congrArg (fun M => (star ((whRoot d) ^ (j.val * k.val)))⁻¹ • M) h2
  simp only [inv_smul_smul₀ hs] at h3
  have hs2 : (star ((whRoot d) ^ (j.val * k.val)))⁻¹ =
      (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ)) := by
    rw [star_eq_inv_of_normSq_one (whRoot_normSq_pow d (j.val * k.val)), inv_inv,
      ← zpow_natCast, Nat.cast_mul]
  rw [h3, hs2]

/-! ## The reconstruction operator: expansions and Hermitian property -/

private lemma reconstruction_expansion (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ) :
    whReconstruction d c = ((d : ℂ)⁻¹) •
      ∑ j : Fin d, ∑ k : Fin d, c j k • (whOp d j k)ᴴ := rfl

private lemma reconstruction_conjTranspose_expansion (d : ℕ) [NeZero d]
    (c : Matrix (Fin d) (Fin d) ℂ) :
    (whReconstruction d c)ᴴ = ((d : ℂ)⁻¹) •
      ∑ j : Fin d, ∑ k : Fin d, star (c j k) • whOp d j k := by
  unfold whReconstruction
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]

private lemma reconstruction_isHermitian (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (hc : ∀ j k : Fin d, c j k = (whRoot d) ^ (-((j.val : ℤ) * (k.val : ℤ))) *
      star (c (finModNeg j) (finModNeg k))) :
    (whReconstruction d c).IsHermitian := by
  rw [Matrix.IsHermitian, reconstruction_conjTranspose_expansion, reconstruction_expansion]
  congr 1
  have hpt : ∀ j k : Fin d, c j k • (whOp d j k)ᴴ =
      star (c (finModNeg j) (finModNeg k)) • whOp d (finModNeg j) (finModNeg k) := by
    intro j k
    rw [whOp_conjTranspose_eq d j k, smul_smul]
    have hm : c j k * (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ)) =
        star (c (finModNeg j) (finModNeg k)) := by
      calc c j k * (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ))
          = ((whRoot d) ^ (-((j.val : ℤ) * (k.val : ℤ))) *
              star (c (finModNeg j) (finModNeg k))) *
              (whRoot d) ^ ((j.val : ℤ) * (k.val : ℤ)) := by rw [hc j k]
        _ = star (c (finModNeg j) (finModNeg k)) := by
              rw [mul_assoc, mul_comm (star _) _, ← mul_assoc, whRoot_zpow_mul_neg, one_mul]
    rw [hm]
  rw [show (∑ j : Fin d, ∑ k : Fin d, c j k • (whOp d j k)ᴴ) =
      ∑ j : Fin d, ∑ k : Fin d, star (c (finModNeg j) (finModNeg k)) •
        whOp d (finModNeg j) (finModNeg k) from
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hpt j k]
  exact (sum_reindex_neg d (fun j k => star (c j k) • whOp d j k)).symm

private lemma reconstruction_star_expansion (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (hc : ∀ j k : Fin d, c j k = (whRoot d) ^ (-((j.val : ℤ) * (k.val : ℤ))) *
      star (c (finModNeg j) (finModNeg k))) :
    whReconstruction d c = ((d : ℂ)⁻¹) •
      ∑ j : Fin d, ∑ k : Fin d, star (c j k) • whOp d j k := by
  rw [← reconstruction_conjTranspose_expansion]
  exact (reconstruction_isHermitian d c hc).eq.symm

/-! ## Traces of the reconstruction -/

private lemma reconstruction_trace (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ) :
    (whReconstruction d c).trace = c ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ := by
  have htr : ∀ j k : Fin d, ((whOp d j k)ᴴ).trace =
      (if j = ⟨0, NeZero.pos d⟩ ∧ k = ⟨0, NeZero.pos d⟩ then (d : ℂ) else 0) := by
    intro j k
    have h := trace_adj_mul d j k ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩
    rwa [whOp_zero_zero, Matrix.mul_one] at h
  have hsum : (∑ j : Fin d, ∑ k : Fin d, c j k * ((whOp d j k)ᴴ).trace) =
      (d : ℂ) * c ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ := by
    simp only [htr]
    rw [Finset.sum_eq_single (⟨0, NeZero.pos d⟩ : Fin d)]
    · rw [Finset.sum_eq_single (⟨0, NeZero.pos d⟩ : Fin d)]
      · simp [mul_comm]
      · intro k _ hk
        rw [if_neg (fun hh : (⟨0, NeZero.pos d⟩ : Fin d) = ⟨0, NeZero.pos d⟩ ∧
          k = ⟨0, NeZero.pos d⟩ => hk hh.2)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg (fun hh : j = ⟨0, NeZero.pos d⟩ ∧ k = ⟨0, NeZero.pos d⟩ => hj hh.1)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [reconstruction_expansion, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [hsum]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

private lemma trace_adj_mul_sum (d : ℕ) [NeZero d] (f g : Fin d → Fin d → ℂ) :
    (((∑ j : Fin d, ∑ k : Fin d, f j k • (whOp d j k)ᴴ) *
      (∑ j : Fin d, ∑ k : Fin d, g j k • whOp d j k))).trace =
      (∑ j : Fin d, ∑ k : Fin d, f j k * g j k) * (d : ℂ) := by
  have h1 : (∑ j : Fin d, ∑ k : Fin d, f j k • (whOp d j k)ᴴ) *
      (∑ j : Fin d, ∑ k : Fin d, g j k • whOp d j k)
      = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        (f j k * g l m) • ((whOp d j k)ᴴ * (whOp d l m)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hinner : ∀ j k : Fin d, (∑ l : Fin d, ∑ m : Fin d,
      (f j k * g l m) * (if j = l ∧ k = m then (d : ℂ) else 0)) =
      (f j k * g j k) * (d : ℂ) := by
    intro j k
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [ite_true, true_and]
      · intro m _ hm
        rw [if_neg (fun hh : j = j ∧ k = m => hm hh.2.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg (fun hh : j = l ∧ k = m => hl hh.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, Matrix.trace_sum]
  simp only [Matrix.trace_sum, Matrix.trace_smul, trace_adj_mul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hinner j k))]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

private lemma reconstruction_trace_sq (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (hc : ∀ j k : Fin d, c j k = (whRoot d) ^ (-((j.val : ℤ) * (k.val : ℤ))) *
      star (c (finModNeg j) (finModNeg k)))
    (h00 : c ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩ = 1)
    (hoff : ∀ j k : Fin d, (j.val ≠ 0 ∨ k.val ≠ 0) →
      Complex.normSq (c j k) = (1 : ℝ) / ((d : ℝ) + 1)) :
    ((whReconstruction d c) * (whReconstruction d c)).trace = 1 := by
  have h1 : whReconstruction d c = ((d : ℂ)⁻¹) •
      ∑ j : Fin d, ∑ k : Fin d, c j k • (whOp d j k)ᴴ := reconstruction_expansion d c
  have h2 : whReconstruction d c = ((d : ℂ)⁻¹) •
      ∑ j : Fin d, ∑ k : Fin d, star (c j k) • whOp d j k := reconstruction_star_expansion d c hc
  nth_rewrite 2 [h2]
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [show ((∑ j : Fin d, ∑ k : Fin d, c j k • (whOp d j k)ᴴ) *
      (∑ j : Fin d, ∑ k : Fin d, star (c j k) • whOp d j k)).trace =
      (∑ j : Fin d, ∑ k : Fin d, c j k * star (c j k)) * (d : ℂ) from
    trace_adj_mul_sum d (fun j k => c j k) (fun j k => star (c j k))]
  have hsum : (∑ j : Fin d, ∑ k : Fin d, c j k * star (c j k)) =
      ((∑ j : Fin d, ∑ k : Fin d, Complex.normSq (c j k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.mul_conj (c j k)
  rw [hsum, sum_normSq_eq d c h00 hoff]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  push_cast
  field_simp

/-! ## Eigenvalue structure from the trace conditions -/

private lemma eigen_values_structure {d : ℕ} [NeZero d] (f : Fin d → ℝ)
    (h1 : (∑ i : Fin d, f i) = 1) (h2 : (∑ i : Fin d, f i ^ 2) = 1)
    (h4 : (∑ i : Fin d, f i ^ 4) = 1) :
    ∃ i0 : Fin d, f i0 = 1 ∧ ∀ i : Fin d, i ≠ i0 → f i = 0 := by
  have hle4 : ∀ i : Fin d, f i ^ 4 ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => f i ^ 4)
      (fun i _ => by positivity) (Finset.mem_univ i)
    rwa [h4] at h
  have hsq1 : ∀ i : Fin d, f i ^ 2 ≤ 1 := by
    intro i
    have h := hle4 i
    have h0 : 0 ≤ f i ^ 2 := by positivity
    nlinarith [h, h0]
  have hprod : ∀ i : Fin d, f i ^ 2 * (1 - f i ^ 2) = 0 := by
    have hsum : (∑ i : Fin d, f i ^ 2 * (1 - f i ^ 2)) = 0 := by
      have hpt : ∀ i : Fin d, f i ^ 2 * (1 - f i ^ 2) = f i ^ 2 - f i ^ 4 := by
        intro i; ring
      simp only [hpt, Finset.sum_sub_distrib, h2, h4, sub_self]
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => by nlinarith [hsq1 j, sq_nonneg (f j)])).mp hsum i (Finset.mem_univ i)
  have h01 : ∀ i : Fin d, f i = 0 ∨ f i = 1 := by
    intro i
    have h2i := hsq1 i
    have hp := hprod i
    have h01sq : f i ^ 2 = 0 ∨ f i ^ 2 = 1 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    -- rule out f i = -1
    have hneg : f i ≠ -1 := by
      intro hi
      have h4i : f i ^ 4 = 1 := by rw [hi]; norm_num
      have hsplit : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, f j ^ 4) = 0 := by
        have hse := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) (fun j => f j ^ 4)
          (Finset.mem_univ i)
        rw [h4, h4i] at hse
        linarith
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin d)).erase i, f j ^ 4 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsplit
      have hsumi : (∑ j : Fin d, f j) = f i := by
        have hse := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) f (Finset.mem_univ i)
        have hz : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, f j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have := hzero j hj
          exact pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0) |>.mp this
        linarith
      rw [h1, hi] at hsumi
      norm_num at hsumi
    rcases h01sq with h | h
    · exact Or.inl (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h)
    · refine Or.inr ?_
      have hm : (f i - 1) * (f i + 1) = 0 := by nlinarith [h]
      rcases mul_eq_zero.mp hm with h' | h'
      · linarith
      · exact absurd (by linarith : f i = -1) hneg
  obtain ⟨i0, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; norm_num)
  have hi0eq : f i0 = 1 := by
    rcases h01 i0 with h | h
    · exact absurd h hi0
    · exact h
  refine ⟨i0, hi0eq, fun i hi => ?_⟩
  rcases h01 i with h | h
  · exact h
  · exfalso
    have hii0 : f i = 1 := h
    have hle : (2 : ℝ) ≤ ∑ j : Fin d, f j := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ f j := by
        intro j _
        rcases h01 j with h' | h' <;> linarith
      have ha : f i0 ≤ ∑ j : Fin d, f j :=
        Finset.single_le_sum hnonneg (Finset.mem_univ i0)
      have hb : f i ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i0, f j :=
        Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)).erase i0)
          (f := f) (fun j _ => hnonneg j (Finset.mem_univ j))
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hc : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase i0, f j) + f i0 = ∑ j : Fin d, f j :=
        Finset.sum_erase_add (Finset.univ : Finset (Fin d)) f (Finset.mem_univ i0)
      linarith
    rw [h1] at hle
    linarith

/-! ## Trace of a power via the eigenvalues -/

private lemma trace_pow_eq_sum_eigenvalues (d : ℕ) [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ i : Fin d, ((hA.eigenvalues i : ℂ)) ^ m := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUdef
  set D : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) with hDdef
  have hspec : A = U * D * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, D, Unitary.coe_star, star_eq_conjTranspose, Function.comp_def] using h
  have hU1 : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using h
  have hU2 : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using h
  have htrace : ∀ M : Matrix (Fin d) (Fin d) ℂ, (U * M * Uᴴ).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
  have hpow : ∀ m : ℕ, A ^ m = U * D ^ m * Uᴴ := by
    intro m
    induction m with
    | zero => simp [hU1]
    | succ m ih =>
      have h1 : A ^ (m + 1) = A ^ m * A := pow_succ A m
      have hstep : (U * D ^ m * Uᴴ) * (U * D * Uᴴ) = U * D ^ (m + 1) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U (D * Uᴴ), hU2, Matrix.one_mul,
          ← Matrix.mul_assoc (D ^ m) D Uᴴ, ← pow_succ]
      rw [h1, ih, hspec, hstep]
  rw [hpow m, htrace (D ^ m), hDdef, Matrix.diagonal_pow, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.pow_apply]


/-! ## Pairing against a Weyl operator -/

private lemma reconstruction_trace_adj (d : ℕ) [NeZero d] (c : Matrix (Fin d) (Fin d) ℂ)
    (j k : Fin d) : ((whOp d j k) * whReconstruction d c).trace = c j k := by
  calc ((whOp d j k) * whReconstruction d c).trace
      = ((d : ℂ)⁻¹) * (∑ l : Fin d, ∑ m : Fin d,
          c l m * ((whOp d j k) * (whOp d l m)ᴴ).trace) := by
            rw [reconstruction_expansion]
            simp only [Matrix.trace_smul, Matrix.trace_sum, Matrix.mul_smul,
              smul_eq_mul, Finset.mul_sum]
    _ = ((d : ℂ)⁻¹) * ((d : ℂ) * c j k) := by
            congr 1
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single k]
              · rw [trace_mul_adj]
                simp only [ite_true, true_and]
                ring
              · intro m _ hm
                rw [trace_mul_adj]
                have h' : ¬ (j = j ∧ k = m) := fun hh => hm hh.2.symm
                rw [if_neg h', mul_zero]
              · intro h; exact absurd (Finset.mem_univ k) h
            · intro l _ hl
              refine Finset.sum_eq_zero fun m _ => ?_
              rw [trace_mul_adj]
              have h' : ¬ (j = l ∧ k = m) := fun hh => hl hh.1.symm
              rw [if_neg h', mul_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
    _ = c j k := by
            have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
            rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]

/-! ## Main theorem -/

theorem tier3_bos_waldron_sufficiency : T3Zauner.wh_sic_bos_waldron_sufficiency_stmt := by
  intro d hd c hc0
  unfold QInfoTargets.IsBosWaldronSICOverlap at hc0
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc0
  have hT : (whReconstruction d c).IsHermitian := reconstruction_isHermitian d c hc1
  have htr1 : (whReconstruction d c).trace = 1 := by rw [reconstruction_trace, hc2]
  have htr2 : ((whReconstruction d c) * (whReconstruction d c)).trace = 1 :=
    reconstruction_trace_sq d c hc1 hc2 hc3
  have h1c : (∑ i : Fin d, ((hT.eigenvalues i : ℝ) : ℂ)) = 1 := by
    have h := hT.trace_eq_sum_eigenvalues
    rw [htr1] at h
    simpa using h.symm
  have h2c : (∑ i : Fin d, (((hT.eigenvalues i : ℝ) : ℂ)) ^ 2) = 1 := by
    have h := trace_pow_eq_sum_eigenvalues d (whReconstruction d c) hT 2
    rw [pow_two, htr2] at h
    simpa using h.symm
  have h4c : (∑ i : Fin d, (((hT.eigenvalues i : ℝ) : ℂ)) ^ 4) = 1 := by
    have h := trace_pow_eq_sum_eigenvalues d (whReconstruction d c) hT 4
    rw [hc4] at h
    simpa using h.symm
  have h1r : (∑ i : Fin d, hT.eigenvalues i) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simpa using h1c
  have h2r : (∑ i : Fin d, hT.eigenvalues i ^ 2) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    simpa using h2c
  have h4r : (∑ i : Fin d, hT.eigenvalues i ^ 4) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    simpa using h4c
  obtain ⟨i0, hi0, hrest⟩ := eigen_values_structure (d := d) hT.eigenvalues h1r h2r h4r
  let u : Fin d → ℂ := fun a => (hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) a i0
  have hUU : ((hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))ᴴ *
      ((hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    have h := Unitary.coe_star_mul_self hT.eigenvectorUnitary
    simpa [Unitary.coe_star, star_eq_conjTranspose] using h
  have hu : QInfoKernel.cInner u u = 1 := by
    have hdiag := congrFun (congrFun hUU i0) i0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    unfold QInfoKernel.cInner
    rw [← hdiag]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u, Matrix.conjTranspose_apply]
  have hAeq : whReconstruction d c =
      ((hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) *
        Matrix.diagonal (fun i => ((hT.eigenvalues i : ℝ) : ℂ)) *
        ((hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    have h := hT.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Unitary.coe_star, star_eq_conjTranspose, Function.comp_def] using h
  have hArank : whReconstruction d c = rankOne d u := by
    rw [hAeq]
    ext a b
    have hmul : ∀ j : Fin d,
        (((hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun i => ((hT.eigenvalues i : ℝ) : ℂ))) a j) =
        (hT.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) a j *
          ((hT.eigenvalues j : ℝ) : ℂ) := by
      intro j
      rw [Matrix.mul_diagonal]
    rw [Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hmul j, Matrix.conjTranspose_apply])]
    rw [Finset.sum_eq_single i0]
    · rw [hi0]
      simp only [Complex.ofReal_one, mul_one, rankOne, u]
    · intro i _ hi
      rw [hrest i hi]
      simp
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hcov : c = whOverlap d u := by
    ext j k
    rw [whOverlap, ← trace_mul_rankOne d (whOp d j k) u, ← hArank]
    exact (reconstruction_trace_adj d c j k).symm
  refine ⟨u, ?_⟩
  refine ⟨hu, ?_⟩
  intro j k hjk
  rw [← hcov]
  exact hc3 j k hjk

end

end T3Zauner.Proofs
