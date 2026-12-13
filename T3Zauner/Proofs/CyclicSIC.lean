import T3Zauner.Spec
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
Cyclic quartics in the S^j Ω^k convention of QInfoTargets.
This file proves a characterization, with no existence assumption.
The displacement and orthogonality lemmas are adapted from the author's
Playground submission 160066. Character orthogonality converts the squared
overlaps into cyclic quartics. Swapping the shifts and negating one shift
then leaves only the triangle of ordered representatives. The equation at
the origin also forces normalization, including in dimension one.
-/
namespace T3Zauner.Proofs.CyclicSIC
noncomputable section
open Matrix BigOperators QInfoKernel QInfoTargets

set_option maxHeartbeats 800000
variable {d : ℕ} [NeZero d]

/- A column of a displacement has just one nonzero entry. -/
lemma shift_entry (m : ℕ) (r s : Fin d) :
    ((weylHeisenbergShift d) ^ m) r s =
      if r.val = (s.val + m) % d then 1 else 0 := by
  induction m generalizing s with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt s.isLt]
  | succ m ih =>
    let t : Fin d := ⟨(s.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single t]
    · have ht : weylHeisenbergShift d t s = 1 := by
        simp [weylHeisenbergShift, t]
      rw [ht, mul_one, ih t]
      simp only [t, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]
    · intro i _ hi
      have hne : i.val ≠ (s.val + 1) % d := fun h => hi (Fin.ext h)
      simp [weylHeisenbergShift, hne]
    · intro h
      exact (h (Finset.mem_univ t)).elim

lemma clock_powers (d : ℕ) [NeZero d] (m : ℕ) :
    (weylHeisenbergClock d) ^ m =
      Matrix.diagonal (fun s : Fin d => (whRoot d ^ s.val) ^ m) := by
  have h : weylHeisenbergClock d = Matrix.diagonal (fun s : Fin d => whRoot d ^ s.val) := by
    unfold weylHeisenbergClock whRoot
    congr 1
    funext s
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  induction m with
  | zero =>
    ext r s
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, ih, h, Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

lemma displacement_entry (j k r s : Fin d) :
    whOp d j k r s = if r = s + j then (whRoot d ^ s.val) ^ k.val else 0 := by
  have he : r.val = (s.val + j.val) % d ↔ r = s + j := by
    change r.val = (s + j).val ↔ r = s + j
    exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  rw [whOp, clock_powers, Matrix.mul_diagonal, shift_entry]
  simp only [he, ite_mul, one_mul, zero_mul]

lemma overlap_expansion (v : Fin d → ℂ) (j k : Fin d) :
    whOverlap d v j k =
      ∑ s : Fin d, (star (v (s + j)) * v s) * (whRoot d ^ s.val) ^ k.val := by
  unfold whOverlap cInner
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s + j)]
  · rw [displacement_entry, ite_eq_left rfl]
    ring
  · intro r _ hr
    simp [displacement_entry, hr]
  · intro h
    exact (h (Finset.mem_univ (s + j))).elim

/- The frequencies in the fundamental interval are distinct. -/
lemma frequency_injective (s a : Fin d) (h : whRoot d ^ s.val = whRoot d ^ a.val) :
    s = a := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have ht : τ ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold whRoot at h
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h
  have he : Complex.exp ((s.val : ℂ) * (τ / d) - (a.val : ℂ) * (τ / d)) = 1 := by
    unfold τ
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hc : (s.val : ℂ) - a.val = (n : ℂ) * d := by
    apply mul_right_cancel₀ ht
    calc
      _ = ((s.val : ℂ) * (τ / d) - (a.val : ℂ) * (τ / d)) * d := by
        field_simp [hd]
      _ = _ := by rw [hn]; dsimp [τ]; ring
  have hi : (s.val : ℤ) - a.val = n * (d : ℤ) := by exact_mod_cast hc
  apply Fin.ext
  rcases lt_trichotomy n 0 with hneg | hz | hpos
  · have hb := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) (show (0 : ℤ) ≤ d by omega)
    omega
  · rw [hz, zero_mul] at hi
    omega
  · have hb := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) (show (0 : ℤ) ≤ d by omega)
    omega

lemma finite_geometric (z : ℂ) (n : ℕ) :
    (∑ k : Fin n, z ^ k.val) * (z - 1) = z ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, ← Finset.sum_mul]
    linear_combination z * ih

lemma frequency_orthogonality (s a : Fin d) :
    (∑ k : Fin d, (whRoot d ^ s.val) ^ k.val * star ((whRoot d ^ a.val) ^ k.val)) =
      if s = a then (d : ℂ) else 0 := by
  have hu : whRoot d ^ a.val * star (whRoot d ^ a.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, map_pow, whRoot_normSq, one_pow, Complex.ofReal_one]
  have combine (x y : ℂ) (n : ℕ) : x ^ n * star (y ^ n) = (x * star y) ^ n := by
    rw [star_pow, mul_pow]
  simp only [combine]
  by_cases h : s = a
  · subst s
    simp only [hu, one_pow]
    simp
  rw [ite_eq_right h]
  let z := whRoot d ^ s.val * star (whRoot d ^ a.val)
  have hne : z ≠ 1 := by
    intro hz
    apply h
    apply frequency_injective
    calc
      whRoot d ^ s.val = whRoot d ^ s.val * (whRoot d ^ a.val * star (whRoot d ^ a.val)) := by
        rw [hu, mul_one]
      _ = z * whRoot d ^ a.val := by dsimp [z]; ring
      _ = whRoot d ^ a.val := by rw [hz, one_mul]
  have hp (m : ℕ) : (whRoot d ^ m) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, whRoot_pow_d, one_pow]
  have hz : z ^ d = 1 := by
    unfold z
    rw [mul_pow, ← star_pow, hp, hp, star_one, one_mul]
  have hg := finite_geometric z d
  rw [hz, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)

def phase (s k : Fin d) : ℂ := (whRoot d ^ s.val) ^ k.val

def fourier (f : Fin d → ℂ) (k : Fin d) : ℂ := ∑ s, f s * phase s k

lemma phase_add (s l k : Fin d) :
    phase (s + l) k = phase s k * phase l k := by
  have hp (n : ℕ) : whRoot d ^ (n % d) = whRoot d ^ n := by
    calc
      _ = whRoot d ^ (n % d + d * (n / d)) := by
        rw [pow_add, pow_mul, whRoot_pow_d, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  unfold phase
  rw [Fin.val_add, hp, pow_add, mul_pow]

omit [NeZero d] in
lemma phase_unit (s k : Fin d) : phase s k * star (phase s k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, phase, map_pow, map_pow, whRoot_normSq,
    one_pow, one_pow, Complex.ofReal_one]

lemma fourier_inverse (f : Fin d → ℂ) (a : Fin d) :
    (∑ k, fourier f k * star (phase a k)) = (d : ℂ) * f a := by
  simp only [fourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s : Fin d, f s * (if s = a then (d : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← frequency_orthogonality, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = _ := by simp [mul_ite, mul_comm]

lemma fourier_injective : Function.Injective (fourier (d := d)) := by
  intro f g h
  funext a
  apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [← fourier_inverse, ← fourier_inverse, h]

def corr (f : Fin d → ℂ) (l : Fin d) : ℂ := ∑ s, f (s + l) * star (f s)

lemma power_spectrum (f : Fin d → ℂ) (k : Fin d) :
    fourier (corr f) k = (Complex.normSq (fourier f k) : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def]
  unfold fourier corr
  rw [mul_comm (∑ s : Fin d, f s * phase s k) (star _), star_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft s) _ _ ?_
  intro l
  change f (s + l) * star (f s) * phase l k =
    star (f s * phase s k) * (f (s + l) * phase (s + l) k)
  rw [star_mul, phase_add]
  calc
    _ = f (s + l) * star (f s) * phase l k * (phase s k * star (phase s k)) := by
      rw [phase_unit, mul_one]
    _ = _ := by ring

def edge (v : Fin d → ℂ) (j s : Fin d) : ℂ := star (v (s + j)) * v s

def quartic (v : Fin d → ℂ) (j l : Fin d) : ℂ := corr (edge v j) l

lemma spectrum (v : Fin d → ℂ) (j k : Fin d) :
    fourier (quartic v j) k = (Complex.normSq (whOverlap d v j k) : ℂ) := by
  change fourier (corr (edge v j)) k = _
  rw [power_spectrum, overlap_expansion]
  rfl

def target (j l : Fin d) : ℂ :=
  (if j = 0 then 1 / ((d : ℂ) + 1) else 0) +
  (if l = 0 then 1 / ((d : ℂ) + 1) else 0)

lemma phase_sum (k : Fin d) :
    (∑ l : Fin d, phase l k) = if k = 0 then (d : ℂ) else 0 := by
  have he (l : Fin d) : phase l k = (whRoot d ^ k.val) ^ l.val := by
    rw [phase, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [he]
  simpa only [Fin.val_zero, pow_zero, one_pow, star_one, mul_one] using
    frequency_orthogonality k 0

lemma target_transform (j k : Fin d) :
    fourier (target j) k =
      if j = 0 ∧ k = 0 then 1 else 1 / ((d : ℂ) + 1) := by
  unfold fourier target
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, phase_sum]
  have hd : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
    simp [hj, hk, ite_mul, phase]
  field_simp

omit [NeZero d] in
lemma unit_of_power (v : Fin d → ℂ) (h : (Complex.normSq (cInner v v) : ℂ) = 1) :
    cInner v v = 1 := by
  let r := ∑ s, Complex.normSq (v s)
  have hp : 0 ≤ r := Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
  have he : cInner v v = (r : ℂ) := by
    unfold cInner r
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  rw [he, Complex.normSq_apply] at h
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at h
  have hr : r * r = 1 := by exact_mod_cast h
  have hr1 : r = 1 := by nlinarith
  rw [he, hr1, Complex.ofReal_one]

theorem fiducial_iff (v : Fin d → ℂ) :
    IsWHSICFiducial d v ↔ ∀ j l, quartic v j l = target j l := by
  constructor
  · intro hv j
    suffices h : quartic v j = target j from fun l => congrFun h l
    apply fourier_injective
    funext k
    rw [spectrum, target_transform]
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      have hz : whOverlap d v 0 0 = cInner v v := whOverlap_zero_zero d v
      rw [hz, hv.1, map_one, Complex.ofReal_one]
    next h =>
      have hn : j.val ≠ 0 ∨ k.val ≠ 0 := by
        by_contra! hp
        exact h ⟨Fin.ext hp.1, Fin.ext hp.2⟩
      rw [hv.2 j k hn]
      push_cast
      rfl
  · intro ht
    have hp (j k : Fin d) : (Complex.normSq (whOverlap d v j k) : ℂ) =
        if j = 0 ∧ k = 0 then 1 else 1 / ((d : ℂ) + 1) := by
      rw [← spectrum, funext (ht j), target_transform]
    constructor
    · apply unit_of_power
      have hz : whOverlap d v 0 0 = cInner v v := whOverlap_zero_zero d v
      rw [← hz, hp, ite_eq_left ⟨rfl, rfl⟩]
    · intro j k hn
      have he : ¬ (j = 0 ∧ k = 0) := by
        rintro ⟨rfl, rfl⟩
        simp at hn
      apply Complex.ofReal_injective
      rw [hp, ite_eq_right he]
      push_cast
      rfl

lemma quartic_swap (v : Fin d → ℂ) (j l : Fin d) :
    quartic v j l = quartic v l j := by
  unfold quartic corr edge
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [add_assoc s l j, add_comm l j, ← add_assoc]
  simp only [star_mul, star_star]
  ring

lemma quartic_neg (v : Fin d → ℂ) (j l : Fin d) :
    quartic v j (-l) = star (quartic v j l) := by
  unfold quartic corr
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-l)) _ _ ?_
  intro s
  change edge v j (s + -l) * star (edge v j s) =
    star (edge v j (s + -l + l) * star (edge v j (s + -l)))
  rw [add_assoc, neg_add_cancel, add_zero, star_mul, star_star]

lemma swap_iff (v : Fin d → ℂ) (j l : Fin d) :
    quartic v j l = target j l ↔ quartic v l j = target l j := by
  rw [quartic_swap v j l, show target j l = target l j from add_comm _ _]

lemma neg_iff (v : Fin d → ℂ) (j l : Fin d) :
    quartic v j (-l) = target j (-l) ↔ quartic v j l = target j l := by
  have he : target j (-l) = star (target j l) := by
    by_cases hj : j = 0 <;> by_cases hl : l = 0 <;>
      simp [target, hj, hl]
  rw [quartic_neg, he]
  exact ⟨fun h => by simpa only [star_star] using congrArg star h, congrArg star⟩

def Triangle (v : Fin d → ℂ) : Prop :=
  ∀ j l : Fin d, j ≤ -j → l ≤ -l → j ≤ l → quartic v j l = target j l

theorem compressed_iff (v : Fin d → ℂ) :
    IsWHSICFiducial d v ↔ Triangle v := by
  rw [fiducial_iff]
  constructor
  · exact fun h j l _ _ _ => h j l
  intro h
  have half (j l : Fin d) (hj : j ≤ -j) (hl : l ≤ -l) :
      quartic v j l = target j l := by
    rcases le_total j l with he | he
    · exact h j l hj hl he
    · exact (swap_iff v j l).mpr (h l j hl hj he)
  have row (j l : Fin d) (hj : j ≤ -j) : quartic v j l = target j l := by
    rcases le_total l (-l) with hl | hl
    · exact half j l hj hl
    · exact (neg_iff v j l).mp (half j (-l) hj (by rwa [neg_neg]))
  intro j l
  rcases le_total j (-j) with hj | hj
  · exact row j l hj
  · exact (swap_iff v j l).mpr ((neg_iff v l j).mp
      ((swap_iff v (-j) l).mp (row (-j) l (by rwa [neg_neg]))))

theorem zauner_iff_triangles :
    wh_sic_zauner_conjecture_stmt ↔
      ∀ d : ℕ, 2 ≤ d → ∃ (hd : NeZero d) (v : Fin d → ℂ), @Triangle d hd v := by
  constructor
  · intro h d hd
    obtain ⟨inst, v, hv⟩ := h d hd
    exact ⟨inst, v, (@compressed_iff d inst v).mp hv⟩
  · intro h d hd
    obtain ⟨inst, v, hv⟩ := h d hd
    exact ⟨inst, v, (@compressed_iff d inst v).mpr hv⟩

end
end T3Zauner.Proofs.CyclicSIC
