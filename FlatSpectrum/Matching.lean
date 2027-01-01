module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic and finite estimates for matching Fourier magnitudes

We prove noncollision of integer frequencies, the existence of a projection
separating a finite support, and bounds conditional on the coefficient error
estimates. The construction of the smooth cutoff and the analytic estimates
for oscillatory integrals are not assumed as axioms or proved here.
-/

@[expose] public section

open Finset Filter

namespace FlatSpectrum.Matching

variable {ι : Type*} [Fintype ι]

/-- The positive gcd of the coordinates, or zero for the zero vector. -/
def content (b : ι → ℤ) : ℕ := univ.gcd (fun i => (b i).natAbs)

theorem content_dvd (b : ι → ℤ) (i : ι) : (content b : ℤ) ∣ b i :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (mem_univ i))

/-- This includes the exceptional first harmonics ±1. -/
theorem primitive_of_unit {b : ι → ℤ} (i : ι) (hi : (b i).natAbs = 1) :
    content b = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hi]
  exact Int.natCast_dvd.mp (content_dvd b i)

/-- If the auxiliary coordinate is congruent to ±1 modulo the magnitude of
the first coordinate, the frequency vector is primitive. -/
theorem primitive_of_congruence {b : ι → ℤ} (i j : ι) {s : ℤ}
    (hs : s.natAbs = 1) (hj : b j ≡ s [ZMOD (b i).natAbs]) : content b = 1 := by
  have hd : (content b : ℤ) ∣ ((b i).natAbs : ℤ) := Int.dvd_natAbs.mpr (content_dvd b i)
  have h : (content b : ℤ) ∣ s := by
    have hsub := dvd_trans hd hj.dvd
    simpa using dvd_add hsub (content_dvd b j)
  exact Nat.eq_one_of_dvd_one (hs ▸ Int.natCast_dvd.mp h)

theorem content_scale (a : ℕ) (b : ι → ℤ) :
    content (fun i => (a : ℤ) * b i) = a * content b := by
  unfold content
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Finset.gcd_mul_left, normalize_eq]

theorem recover_scale (a : ℕ) {b : ι → ℤ} (hb : content b = 1) :
    content (fun i => (a : ℤ) * b i) = a := by rw [content_scale, hb, mul_one]

/-- Primitivity makes the factorization unique for a positive multiplier. -/
theorem frequency_unique {a a' : ℕ} {b b' : ι → ℤ} (ha : 0 < a)
    (hb : content b = 1) (hb' : content b' = 1)
    (h : ∀ i, (a : ℤ) * b i = (a' : ℤ) * b' i) : a = a' ∧ b = b' := by
  have he : a = a' := (recover_scale a hb).symm.trans
    ((congrArg content (funext h)).trans (recover_scale a' hb'))
  subst a'
  exact ⟨rfl, funext fun i => mul_left_cancel₀ (Int.ofNat_ne_zero.mpr ha.ne') (h i)⟩

omit [Fintype ι] in
/-- Choosing representatives with a positive first coordinate separates
positive and negative Fourier modes. -/
theorem frequency_ne_opposite {a a' : ℕ} {b b' : ι → ℤ} (i : ι)
    (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b i) (hb' : 0 < b' i) :
    (fun j => (a : ℤ) * b j) ≠ (fun j => -((a' : ℤ) * b' j)) := by
  intro he
  exact (ne_of_gt (lt_trans (neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr ha') hb'))
    (mul_pos (Nat.cast_pos.mpr ha) hb))) (congrFun he i)

private theorem avoid_collision (x y u v : ℤ) :
    ∀ᶠ t : ℤ in atTop, x * t + u = y * t + v → x = y := by
  by_cases he : x = y
  · exact .of_forall fun _ _ => he
  by_cases h : ∃ t : ℤ, x * t + u = y * t + v
  · obtain ⟨t₀, h₀⟩ := h
    filter_upwards [eventually_ne_atTop t₀] with t ht
    intro h'
    exact (ht (mul_left_cancel₀ (sub_ne_zero.mpr he)
      (show (x - y) * t = (x - y) * t₀ by linarith only [h₀, h']))).elim
  · exact .of_forall fun t ht => (h ⟨t, ht⟩).elim

/-- A single integer direction separates any prescribed finite support.
Include zero in the support to ensure that a nonzero mode never maps to zero. -/
theorem exists_separating_direction (S : Finset (ι → ℤ)) :
    ∃ v : ι → ℤ, Set.InjOn (fun x : ι → ℤ => ∑ i, x i * v i) ↑S := by
  classical
  have aux (I : Finset ι) :
      ∃ v : ι → ℤ, ∀ x ∈ S, ∀ y ∈ S,
        (∑ i ∈ I, x i * v i) = (∑ i ∈ I, y i * v i) → ∀ i ∈ I, x i = y i := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i I hi ih =>
      obtain ⟨v, hv⟩ := ih
      have good : ∀ᶠ t : ℤ in atTop, ∀ x ∈ S, ∀ y ∈ S,
          x i * t + ∑ j ∈ I, x j * v j = y i * t + ∑ j ∈ I, y j * v j → x i = y i :=
        S.eventually_all.mpr fun _ _ => S.eventually_all.mpr fun _ _ => avoid_collision ..
      obtain ⟨t, ht⟩ := good.exists
      have sum_eq (x : ι → ℤ) : ∑ j ∈ insert i I, x j * Function.update v i t j =
          x i * t + ∑ j ∈ I, x j * v j := by
        rw [sum_insert hi, Function.update_self]
        congr 1
        exact sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      refine ⟨Function.update v i t, ?_⟩
      intro x hx y hy he j hj
      rw [sum_eq, sum_eq] at he
      have hxy := ht x hx y hy he
      rw [hxy] at he
      rcases mem_insert.mp hj with rfl | hmem
      · exact hxy
      · exact hv x hx y hy (add_left_cancel he) j hmem
  obtain ⟨v, hv⟩ := aux univ
  exact ⟨v, fun x hx y hy he => funext fun i => hv x hx y hy he i (mem_univ i)⟩

/-- A common integer direction can also be used to choose all β_b nonzero. -/
theorem exists_nonzero_direction (S : Finset (ι → ℤ)) :
    ∃ v : ι → ℤ, ∀ b ∈ S, b ≠ 0 → ∑ i, b i * v i ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_separating_direction (insert 0 S)
  refine ⟨v, fun b hb hne he => hne ?_⟩
  apply hv (mem_insert_of_mem hb) (mem_insert_self _ _)
  simpa using he

/-- The interval widths are twice the squared magnitudes of the opposite
coefficients. The common denominator is N times |aβ|. -/
theorem leading_match (u v : ℂ) (D χ : ℝ) :
    ‖u‖ * Real.sqrt (2 * ‖v‖ ^ 2 / D) * χ =
    ‖v‖ * Real.sqrt (2 * ‖u‖ ^ 2 / D) * χ := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (norm_nonneg u)]
  ring

/-- Completing the square locates the common stationary point k/T,
independently of the interval length L. Here T = N a β. -/
theorem complete_square (L T k x : ℝ) (hT : T ≠ 0) :
    L * (T * x^2 / 2 - k * x) =
      L * T * (x - k / T)^2 / 2 - L * k^2 / (2 * T) := by
  field_simp
  ring

/-- Outside the central band the rescaled phase derivative stays away from zero. -/
theorem derivative_outside_band {T k x : ℝ} (hx : |x| ≤ 1) (hk : 2 * |T| < |k|) :
    |k| / 2 < |T * x - k| := by
  have ht : |T * x| ≤ |T| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith only [ht, hk]) (abs_sub_abs_le_abs_sub k (T * x))

/-- Pointwise comparison after discarding the phases of two leading terms. -/
theorem coefficient_error (u v F G : ℂ) (D χ r s : ℝ)
    (hf : |‖F‖ - ‖u‖ * Real.sqrt (2 * ‖v‖^2 / D) * χ| ≤ r)
    (hg : |‖G‖ - ‖v‖ * Real.sqrt (2 * ‖u‖^2 / D) * χ| ≤ s) :
    |‖F‖ - ‖G‖| ≤ r + s := by
  rw [leading_match u v D χ] at hf
  rw [abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans (add_le_add hf hg)

/-- The total central-band error is bounded by a constant over √N.
The constant A bounds the combined pointwise errors. -/
theorem band_sum (F G : ℤ → ℂ) (C N : ℕ) (hN : 0 < N) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ k ∈ Icc (-(C * N : ℤ)) (C * N : ℤ),
      |‖F k‖ - ‖G k‖| ≤ A / ((N : ℝ) * Real.sqrt N)) :
    ∑ k ∈ Icc (-(C * N : ℤ)) (C * N : ℤ), |‖F k‖ - ‖G k‖| ≤
      (2 * (C : ℝ) + 1) * A / Real.sqrt N := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hcard : (Icc (-(C * N : ℤ)) (C * N : ℤ)).card = 2 * C * N + 1 := by
    rw [Int.card_Icc, ← Int.ofNat_inj, Int.toNat_of_nonneg (by
      have : 0 ≤ (C : ℤ) * N := by positivity
      omega)]
    push_cast
    ring
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul, hcard]
  push_cast
  calc
    _ ≤ ((2 * (C : ℝ) + 1) * N) * (A / ((N : ℝ) * Real.sqrt N)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hN']) (by positivity)
    _ = _ := by
      have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      field_simp

/-- An inverse-square error estimate beyond the cutoff K gives a bound A/K
for any finite tail. The index j parametrizes the distance from the cutoff. -/
theorem tail_sum (f : ℕ → ℝ) (K M : ℕ) (hK : 0 < K) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j ∈ range M, f j ≤ A / ((K : ℝ) + j + 1)^2) :
    ∑ j ∈ range M, f j ≤ A / K := by
  let g : ℕ → ℝ := fun j => A / ((K : ℝ) + j)
  have step (j : ℕ) (hj : j ∈ range M) : f j ≤ g j - g (j + 1) := by
    have hx : 0 < (K : ℝ) + j := by positivity
    refine (h j hj).trans ?_
    unfold g
    push_cast
    rw [← add_assoc (K : ℝ) (j : ℝ) 1]
    generalize (K : ℝ) + j = x at *
    field_simp
    linarith only [hA]
  refine (sum_le_sum step).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (show 0 ≤ g M by unfold g; positivity)).trans (by simp [g])

end FlatSpectrum.Matching
