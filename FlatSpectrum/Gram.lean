module

public import FlatSpectrum.Theorem

/-!
# The Welch inequality and the power-sum lower bound

Expanding a squared Frobenius norm in two ways compares the Gram matrices
of the rows and columns. The same argument applies to arbitrary complex
unit vectors and to a Vandermonde matrix of unnormalised powers.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum

section Gram
variable {I J : Type*} [Fintype J]

/-- Gram matrix of a family of vectors, linear in its first index. -/
def frameGram (v : I → J → ℂ) (i l : I) : ℂ := ∑ j, v i j * conj (v l j)

theorem frameGram_diag (v : I → J → ℂ) (i : I) :
    frameGram v i i = ((∑ j, ‖v i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [frameGram, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

theorem frameGram_swap (v : I → J → ℂ) (i l : I) :
    frameGram v l i = conj (frameGram v i l) := by
  simp only [frameGram, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

variable [Fintype I]

/-- The row and column Gram matrices have equal Frobenius norms. -/
theorem frameGram_energy (v : I → J → ℂ) :
    ∑ i, ∑ l, ‖frameGram v i l‖ ^ 2 =
      ∑ j, ∑ t, ‖frameGram (Function.swap v) j t‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    frameGram, Function.swap, map_sum, map_mul, starRingEnd_self_apply, sum_mul_sum]
  simp_rw [← Fintype.sum_prod_type' (α₁ := I) (α₂ := I),
    ← Fintype.sum_prod_type' (α₁ := J) (α₂ := J)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem frameGram_lower (v : I → J → ℂ) :
    (∑ i, ∑ j, ‖v i j‖ ^ 2) ^ 2 ≤
      (Fintype.card J : ℝ) * ∑ i, ∑ l, ‖frameGram v i l‖ ^ 2 := by
  rw [frameGram_energy, sum_comm]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ))
    (fun j => ∑ i, ‖v i j‖ ^ 2)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _))
  apply le_trans _ (single_le_sum (f := fun t => ‖frameGram (Function.swap v) j t‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j))
  rw [frameGram_diag, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Welch bound for vectors of common squared length `d` and any upper
bound `L` on the absolute values of the off-diagonal Gram entries. -/
theorem welch_bound (v : I → J → ℂ) (hk : 0 < Fintype.card J)
    (hkn : Fintype.card J < Fintype.card I) {d L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ i, ∑ j, ‖v i j‖ ^ 2 = d)
    (hb : ∀ i l, i ≠ l → ‖frameGram v i l‖ ≤ L) :
    √(d ^ 2 * ((Fintype.card I : ℝ) - Fintype.card J) /
      (Fintype.card J * ((Fintype.card I : ℝ) - 1))) ≤ L := by
  let N : ℝ := Fintype.card I
  let k : ℝ := Fintype.card J
  have hk' : 0 < k := Nat.cast_pos.mpr hk
  have hn : 1 < N := by unfold N; exact_mod_cast (show 1 < Fintype.card I by omega)
  have hu (i : I) : ∑ l, ‖frameGram v i l‖ ^ 2 ≤ N * L ^ 2 + (d ^ 2 - L ^ 2) := by
    calc
      _ ≤ ∑ l : I, (L ^ 2 + if l = i then d ^ 2 - L ^ 2 else 0) := by
        refine sum_le_sum fun l _ => ?_
        by_cases h : l = i
        · subst l
          rw [ite_eq_left rfl, frameGram_diag, hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          linarith
        rw [ite_eq_right h, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb i l (Ne.symm h)) 2
      _ = _ := by simp [sum_add_distrib, N]
  have h := (frameGram_lower v).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => hu i) (Nat.cast_nonneg _))
  simp only [hd, sum_const, card_univ, nsmul_eq_mul] at h
  refine Real.sqrt_le_iff.mpr ⟨hL, (div_le_iff₀ (mul_pos hk' (sub_pos.mpr hn))).mpr ?_⟩
  change (N * d) ^ 2 ≤ k * (N * (N * L ^ 2 + (d ^ 2 - L ^ 2))) at h
  change d ^ 2 * (N - k) ≤ L ^ 2 * (k * (N - 1))
  apply le_of_mul_le_mul_left _ (show 0 < N by linarith)
  linarith only [h]

end Gram

/-- The first `m` power sums of any `k` unit complex numbers obey the
Welch obstruction obtained from the `m+1` consecutive powers including zero. -/
theorem power_lower {k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m)
    (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ L) :
    √((k : ℝ) * (1 - ((k : ℝ) - 1) / m)) ≤ L := by
  let v (a : Fin (m+1)) (i : Fin k) := z i ^ a.val
  have hd (a : Fin (m+1)) : ∑ i, ‖v a i‖ ^ 2 = (k : ℝ) := by
    simp [v, norm_pow, hz]
  have hu (a b : Fin (m+1)) (h : b.val < a.val) : ‖frameGram v a b‖ ≤ L := by
    have he : frameGram v a b = ∑ i, z i ^ (a.val - b.val) := by
      refine sum_congr rfl fun i _ => ?_
      unfold v
      conv_lhs => lhs; rw [← Nat.sub_add_cancel h.le, pow_add]
      rw [mul_assoc, Complex.mul_conj', norm_pow, hz, one_pow, Complex.ofReal_one, one_pow, mul_one]
    rw [he]
    exact hb _ (by omega) (by omega)
  have hu' (a b : Fin (m+1)) (h : a ≠ b) : ‖frameGram v a b‖ ≤ L := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h'|h'
    · rw [frameGram_swap v b a, Complex.norm_conj]
      exact hu b a h'
    exact hu a b h'
  have hw := welch_bound v (by simpa using hk) (by simp; omega) hL hd hu'
  rw [Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hw
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  convert hw using 2
  field_simp
  ring

end FlatSpectrum
