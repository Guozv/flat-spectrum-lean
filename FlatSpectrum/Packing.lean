module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A weighted pigeonhole bound for partial signings

A short-diameter fiber in the Boolean cube has exponentially small mass.
An exponential weight on the integer label vectors controls the sum over
all fibers, while the mean cost gives a lower bound from the tangent line.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace FlatSpectrum.Spencer

variable {I R : Type} [Fintype I] [Fintype R]

/-- A two-sided geometric series, counting the zero label once. -/
theorem label_weight {c : ℝ} (hc : 0 < c) (ht : Real.exp (-c) ≤ 1/2) (s : Finset ℤ) :
    ∑ k ∈ s, Real.exp (-(c * |(k : ℝ)|)) ≤ Real.exp (4 * Real.exp (-c)) := by
  let x := Real.exp (-c)
  let w (k : ℤ) := Real.exp (-(c * |(k : ℝ)|))
  have hx : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx0 : 0 < x := Real.exp_pos _
  have hg := hasSum_geometric_of_lt_one hx0.le hx
  have hnat : HasSum (fun n : ℕ => w n) (1 - x)⁻¹ := by
    refine hg.congr_fun fun n => ?_
    simp only [w, Int.cast_natCast, Nat.abs_cast, x, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hneg : HasSum (fun n : ℕ => w (-n)) (1 - x)⁻¹ := by
    simpa [w] using hnat
  have hsum := HasSum.of_nat_of_neg (f := w) hnat hneg
  apply (hsum.summable.sum_le_tsum s (fun _ _ => (Real.exp_pos _).le)).trans
  rw [hsum.tsum_eq, show w 0 = 1 by simp [w]]
  apply le_trans _ (Real.add_one_le_exp _)
  have hbound : (1-x)⁻¹ ≤ 1 + 2*x := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
    change x ≤ 1/2 at ht
    nlinarith
  change _ ≤ 4*x + 1
  linarith

/-- Enlarging any finite set of labels to the box of its coordinate
projections permits a separate geometric bound in every coordinate. -/
theorem labels_weight {c : ℝ} (hc : 0 < c) (ht : Real.exp (-c) ≤ 1/2)
    (s : Finset (R → ℤ)) :
    ∑ y ∈ s, Real.exp (-(∑ r, c * |(y r : ℝ)|)) ≤
      Real.exp ((Fintype.card R : ℝ) * (4 * Real.exp (-c))) := by
  let t (r : R) := s.image fun y => y r
  have hsub : s ⊆ Fintype.piFinset t := fun y hy =>
    Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hy
  apply (sum_le_sum_of_subset_of_nonneg (f := fun y => Real.exp (-(∑ r, c * |(y r : ℝ)|)))
    hsub (fun _ _ _ => (Real.exp_pos _).le)).trans
  simp_rw [← sum_neg_distrib, Real.exp_sum]
  rw [← prod_univ_sum t (fun _ k => Real.exp (-(c * |(k : ℝ)|))), Real.exp_natCast_mul,
    ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun r _ => label_weight hc ht (t r))

/-- Exponential generating function of the Hamming distances to a
fixed Boolean word, with each coordinate contributing a two-term sum. -/
theorem distance_weight (τ : I → Bool) :
    ∑ σ : I → Bool, Real.exp (-((univ.filter fun i => σ i ≠ τ i).card : ℝ)) =
      (1 + Real.exp (-1)) ^ Fintype.card I := by
  let g (i : I) (b : Bool) := Real.exp (-(if b ≠ τ i then 1 else 0))
  calc
    _ = ∑ σ : I → Bool, ∏ i, g i (σ i) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_boole, ← sum_neg_distrib, Real.exp_sum]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Bool) g, ← card_univ, ← prod_const]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      cases h : τ i <;> simp [g, h, add_comm]

/-- If all words in a set lie within distance h/8 of a given word,
the set occupies at most exp(-h/8) of the cube. -/
theorem fiber_bound (s : Finset (I → Bool)) (τ : I → Bool)
    (h : ∀ σ ∈ s, 8 * (univ.filter fun i => σ i ≠ τ i).card < Fintype.card I) :
    (s.card : ℝ) ≤ 2 ^ Fintype.card I * Real.exp (-(Fintype.card I : ℝ) / 8) := by
  let n := Fintype.card I
  have hone : 1 + Real.exp (-1) ≤ 2 * Real.exp (-(1/4)) := by
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    linarith [Real.one_sub_le_exp_neg (1/4)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(n : ℝ) / 8))
  calc
    _ = ∑ _σ ∈ s, Real.exp (-(n : ℝ) / 8) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ s, Real.exp (-((univ.filter fun i => σ i ≠ τ i).card : ℝ)) := by
      refine sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
      have hh : 8 * ((univ.filter fun i => σ i ≠ τ i).card : ℝ) < n := by
        exact_mod_cast h σ hσ
      linarith
    _ ≤ (1 + Real.exp (-1)) ^ n := by
      rw [← distance_weight τ]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ ≤ (2 * Real.exp (-(1/4))) ^ n :=
      pow_le_pow_left₀ (by positivity) hone n
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      unfold n
      congr 2
      ring

/-- Sum the tangent line to exp at the negative mean-cost budget. -/
theorem weight_lower (cost : (I → Bool) → ℝ)
    (hcost : ∑ σ, cost σ ≤ (2:ℝ)^Fintype.card I * (Fintype.card I:ℝ) / 32) :
    2 ^ Fintype.card I * Real.exp (-(Fintype.card I : ℝ) / 32) ≤
      ∑ σ, Real.exp (-(cost σ)) := by
  let n := Fintype.card I
  let a := (n : ℝ) / 32
  have hσ (σ : I → Bool) :
      (a - cost σ + 1) * Real.exp (-a) ≤ Real.exp (-(cost σ)) := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  apply le_trans _ (sum_le_sum (s := univ) fun σ _ => hσ σ)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [neg_div]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  unfold a n
  linarith only [hcost]

/-- A large Hamming separation in a common integer fiber, given only
an average bound on the absolute, coordinatewise label cost. -/
theorem packing {I R : Type} [Fintype I] [Fintype R] (f : (I → Bool) → R → ℤ)
    (c : ℝ) (hh : 0 < Fintype.card I) (hc : 0 < c)
    (hm : 256 * (Fintype.card R : ℝ) * Real.exp (-c) ≤ Fintype.card I)
    (ht : Real.exp (-c) ≤ 1/2)
    (hcost : (∑ σ : I → Bool, ∑ r : R, c * |(f σ r : ℝ)|) ≤
      (2:ℝ)^Fintype.card I * (Fintype.card I:ℝ) / 32) :
    ∃ σ τ : I → Bool, f σ = f τ ∧
      Fintype.card I ≤ 8 * (Finset.univ.filter fun i => σ i ≠ τ i).card := by
  by_contra! h
  let n := Fintype.card I
  let S := univ.image f
  let w (y : R → ℤ) := Real.exp (-(∑ r, c * |(y r : ℝ)|))
  let K := (2 : ℝ)^n * Real.exp (-(n : ℝ) / 8)
  have hfiber (y : R → ℤ) (hy : y ∈ S) :
      ((univ.filter fun σ => f σ = y).card : ℝ) ≤ K := by
    obtain ⟨τ, _, rfl⟩ := mem_image.mp hy
    exact fiber_bound _ τ fun σ hσ => h σ τ (mem_filter.mp hσ).2
  have lower : (2 : ℝ)^n * Real.exp (-(n : ℝ) / 32) ≤ ∑ σ, w (f σ) :=
    weight_lower (fun σ => ∑ r : R, c * |(f σ r : ℝ)|) hcost
  have upper : ∑ σ, w (f σ) ≤ K * Real.exp ((n : ℝ) / 64) := by
    have hm' : (Fintype.card R : ℝ) * (4 * Real.exp (-c)) ≤ (n : ℝ) / 64 := by
      unfold n
      linarith only [hm]
    calc
      _ = ∑ y ∈ S, ∑ σ ∈ univ with f σ = y, w y :=
        (sum_fiberwise_of_maps_to' (g := f) (fun _ hσ => mem_image_of_mem _ hσ) w).symm
      _ ≤ ∑ y ∈ S, K * w y := by
        refine sum_le_sum fun y hy => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hfiber y hy) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((labels_weight hc ht S).trans
          (Real.exp_le_exp.mpr hm')) (by unfold K; positivity)
  have hu := lower.trans upper
  unfold K at hu
  rw [mul_assoc, ← Real.exp_add] at hu
  have hbad := Real.exp_le_exp.mp (le_of_mul_le_mul_left hu (by positivity))
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hh
  linarith only [hbad, hn]

end FlatSpectrum.Spencer
