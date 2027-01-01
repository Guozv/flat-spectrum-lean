module

public import FlatSpectrum.ShortRoute
public import FlatSpectrum.Quadratic

/-! An unconditional test of the short proof at density 1/2. The sum i+j
makes the fractional matrix symmetric even when the character is odd. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum
open Matrix Finset WithLp Filter
open scoped Classical

private theorem half_scale : scale (1/2) = 1/2 := by
  unfold scale
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

variable {n : ℕ}

/-- A Gram certificate, in the same Euclidean norm as Theorem 1. -/
theorem half_norm (Y : Mat n)
    (hg : Yᵀ * Y = ((n : ℝ)/4) • (1 : Mat n) -
      Matrix.of (fun _ _ => (1/4 : ℝ))) :
    spectralNorm Y ≤ 1/2 * √(n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have length (x : Fin n → ℝ) :
      ‖toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  let x := v.ofLp
  change ‖toLp 2 (Y *ᵥ x)‖ ^ 2 ≤ ((1/2 : ℝ)^2 * n) * ‖toLp 2 x‖ ^ 2
  rw [length, length, ← vecMul_transpose Y x, ← dotProduct_mulVec,
      vecMul_transpose, mulVec_mulVec, hg, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have ht : x ⬝ᵥ (Matrix.of (fun _ _ => (1/4 : ℝ)) *ᵥ x) = (∑ i, x i)^2 / 4 := by
    simp only [mulVec, dotProduct, of_apply, ← mul_sum, ← sum_mul]
    ring
  rw [ht]
  linarith [sq_nonneg (∑ i, x i)]

theorem half_error {δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ n) :
    (n : ℝ)/4 ≤ Transfer.varianceBound (1/2) δ n * (n : ℝ)^2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h1 : (1 - δ) / (1 + δ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn')
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  unfold Transfer.varianceBound
  rw [show Transfer.sigma (1/2) = 1/2 from half_scale, mul_div_assoc]
  calc
    (n : ℝ)/4 = (1/2:ℝ)^2 * (1 - (1 - (n:ℝ)⁻¹) * 1) * (n:ℝ)^2 := by
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- All required seed estimates from the three-valued sequence. -/
theorem half_seed_of_sequence {δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ n)
    (X : Mat n) (hsym : X.IsSymm)
    (hb : ∀ i j, -1 ≤ X i j ∧ X i j ≤ 1)
    (hm : ∀ i, ∑ j, X i j = 0)
    (hgram : ∀ i j, (∑ t, X i t * X j t) =
      if i = j then (n : ℝ) - 1 else -1) : SeedAt (1/2) δ n := by
  let B : Mat n := Matrix.of (fun i j => (1 + X i j) / 2)
  have hB (i j) : B i j = (1 + X i j) / 2 := rfl
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, hB, hsym.apply i j]
  · intro i j
    rw [hB]
    constructor <;> linarith [(hb i j).1,(hb i j).2]
  · unfold total
    simp only [hB, ← sum_div, sum_add_distrib, hm, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_zero, mul_one]
    ring
  · have hv (i : Fin n) : ∑ j, B i j * (1-B i j) = 1/4 := by
      have h := hgram i i
      rw [ite_eq_left rfl] at h
      calc
        _ = ∑ j, (1 - X i j * X i j)/4 := by
          apply sum_congr rfl
          intro j _
          rw [hB]
          ring
        _ = _ := by
          rw [← sum_div, sum_sub_distrib, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    unfold varianceSum
    simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simpa only [mul_one_div] using half_error hd hn
  · have hg : (fluct (1/2) B)ᵀ * fluct (1/2) B =
        ((n : ℝ)/4) • (1 : Mat n) - Matrix.of (fun _ _ => (1/4 : ℝ)) := by
      have hY (i j) : fluct (1/2) B i j = X i j / 2 := by
        change (1+X i j)/2 - 1/2 = _
        ring
      ext i j
      rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.of_apply]
      calc
        _ = (∑ t, X i t * X j t) / 4 := by
          rw [sum_div]
          apply sum_congr rfl
          intro t _
          rw [transpose_apply, hY, hY, hsym.apply i t, hsym.apply j t]
          ring
        _ = _ := by rw [hgram]; split <;> ring
    apply (half_norm _ hg).trans
    rw [half_scale]
    have hh : 1 ≤ (1+3*δ)/(1+δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by norm_num) hh) (Real.sqrt_nonneg _)

/-- A symmetric kernel using addition rather than subtraction. -/
theorem quadratic_seed {q : ℕ} (hq : q.Prime) (hlarge : 2 < q)
    {δ : ℝ} (hd : 0 < δ) : SeedAt (1/2) δ q := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨χ,h0,hb,hm,hg⟩ := quadratic_sequence q hlarge
  let e := (Fintype.equivFinOfCardEq (ZMod.card q)).symm
  let X : Mat q := Matrix.of fun i j => χ (e i + e j)
  apply half_seed_of_sequence hd (by omega) X
  · ext i j
    simp only [X, transpose_apply, of_apply, add_comm]
  · intro i j
    change -1 ≤ χ (e i + e j) ∧ χ (e i + e j) ≤ 1
    by_cases h : e i + e j = 0
    · rw [h,h0]; norm_num
    rcases hb _ h with h1|h1 <;> rw [h1] <;> norm_num
  · intro i
    exact (Equiv.sum_comp (e.trans (Equiv.addLeft (e i))) χ).trans hm
  · intro i j
    change ∑ t, χ (e i + e t) * χ (e j + e t) = _
    rw [Equiv.sum_comp e (fun t => χ (e i + t) * χ (e j + t)), hg]
    simp

/-- An unconditional fixed-density statement, for all sufficiently large
orders n (not just primes), with no analytic existence assumption. -/
theorem half_density : EnergyBudget (1/2) := by
  apply budget_of_seeds (by norm_num) (by norm_num)
  intro δ hd
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with q hq
  exact fun hp => quadratic_seed hp hq hd

/-- Expanded statement, exposing the edge and energy assertions. -/
theorem half_density_explicit (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2/4 ∧
      (1-ε)/2 * ((n : ℝ) * √(n : ℝ)) ≤ energy G := by
  filter_upwards [half_density ε he] with n hn
  obtain ⟨G,h1,h2⟩ := hn
  rw [half_scale] at h2
  exact ⟨G, by linarith, by linarith⟩

end FlatSpectrum
