module

public import FlatSpectrum.Harmonic
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Biased real trigonometric polynomials

Smooth an arc indicator by a finite Fejér kernel. Positivity and preservation
of constants follow from a square of a geometric sum. Parseval on the additive
circle supplies the lower bound on the energy after deletion of the mean.
-/

@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical ComplexConjugate Topology
namespace FlatSpectrum.Matching
open Transfer (sigma sigma_pos)
namespace Bias
open AddCircle (haarAddCircle volume_closedBall volume_eq_smul_haarAddCircle)

abbrev Torus := AddCircle (1 : ℝ)

def arc (ρ : ℝ) := Metric.closedBall (0 : Torus) (ρ / 2)

theorem arc_measurable (ρ : ℝ) : MeasurableSet (arc ρ) := measurableSet_closedBall

def window (ρ : ℝ) := (arc ρ).indicator (fun _ => (1 : ℂ))

def coeff (ρ : ℝ) := AddCircle.fourierCoeff (window ρ)

variable {ρ ε : ℝ}

theorem arc_measure (hρ : 0 < ρ) (hρ' : ρ < 1) :
    haarAddCircle.real (arc ρ) = ρ := by
  have hv : (volume : Measure Torus) = haarAddCircle := by
    rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [Measure.real, ← hv, arc, volume_closedBall, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    min_eq_right hρ'.le, ENNReal.toReal_ofReal hρ.le]

theorem coeff_zero (hρ : 0 < ρ) (hρ' : ρ < 1) : coeff ρ 0 = ρ := by
  simp only [coeff, AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul, window]
  rw [integral_indicator_const _ (arc_measurable ρ), arc_measure hρ hρ', Complex.real_smul, mul_one]

theorem coeff_neg (ρ : ℝ) (n : ℤ) : coeff ρ (-n) = conj (coeff ρ n) := by
  unfold coeff AddCircle.fourierCoeff
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [neg_neg, AddCircle.fourier_neg, smul_eq_mul, map_mul, starRingEnd_self_apply, window]
  by_cases hx : x ∈ arc ρ <;> simp [Set.indicator, hx]

theorem coeff_parseval (hρ : 0 < ρ) (hρ' : ρ < 1) :
    HasSum (fun i => ‖coeff ρ i‖ ^ 2) ρ := by
  have hf : MemLp (window ρ) 2 haarAddCircle :=
    memLp_indicator_const _ (arc_measurable ρ).nullMeasurableSet _ (.inr (measure_ne_top _ _))
  have hp := AddCircle.hasSum_sq_fourierCoeff (hf.toLp _)
  have he : (∫ t : Torus, ‖hf.toLp _ t‖ ^ 2 ∂haarAddCircle) = ρ := by
    calc
      _ = ∫ t : Torus, (arc ρ).indicator (fun _ => (1 : ℝ)) t ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with t ht
        rw [ht, window]
        by_cases h : t ∈ arc ρ <;> simp [Set.indicator, h]
      _ = ρ := by rw [integral_indicator_const _ (arc_measurable ρ), arc_measure hρ hρ',
        smul_eq_mul, mul_one]
  rw [he, AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp] at hp
  exact hp

def box (N : ℕ) := Ico (0 : ℤ) N

def band (N : ℕ) := Icc (-(N : ℤ)) N

/-- Count pairs in a box with fixed difference. -/
theorem card_pairs (N : ℕ) (n : ℤ) :
    #{p ∈ box N ×ˢ box N | p.1 - p.2 = n} = N - n.natAbs := by
  calc
    _ = #(Ico (max 0 n) (min (N : ℤ) (N + n))) := by
      apply card_bij' (fun p _ => p.1) (fun a _ => (a, a - n))
      · intro p hp
        simp only [box, mem_filter, mem_product, mem_Ico] at hp ⊢
        omega
      · intro a ha
        simp only [box, mem_filter, mem_product, mem_Ico] at ha ⊢
        omega
      · intro p hp
        exact Prod.ext rfl (by have := (mem_filter.mp hp).2; dsimp; omega)
      · intro a _; rfl
    _ = _ := by rw [Int.card_Ico]; omega

def weight (N : ℕ) (n : ℤ) : ℝ := ((N - n.natAbs : ℕ) : ℝ) / N

def smooth (N : ℕ) (a : ℤ → ℂ) (n : ℤ) := (weight N n : ℂ) * a n

theorem weight_tendsto (n : ℤ) : Tendsto (fun N => weight N n) atTop (𝓝 1) := by
  have ht : Tendsto (fun N : ℕ => 1 - (n.natAbs : ℝ) / N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (n.natAbs : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop n.natAbs, eventually_gt_atTop 0] with N hn hN
  rw [weight, Nat.cast_sub hn, sub_div, div_self (by positivity : (N : ℝ) ≠ 0)]

theorem smooth_tendsto (a : ℤ → ℂ) (n : ℤ) :
    Tendsto (fun N => smooth N a n) atTop (𝓝 (a n)) := by
  simpa [smooth] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (weight_tendsto n)).mul (tendsto_const_nhds (x := a n))

theorem sum_band (N : ℕ) (a : ℤ → ℂ) (z : ℂ) :
    ∑ n ∈ band N, smooth N a n * z ^ n =
    (∑ p ∈ box N ×ˢ box N, a (p.1 - p.2) * z ^ (p.1 - p.2)) / N := by
  have hm : ∀ p ∈ box N ×ˢ box N, p.1 - p.2 ∈ band N := by
    intro p hp
    simp only [box, band, mem_product, mem_Ico, mem_Icc] at hp ⊢
    omega
  rw [← sum_fiberwise_of_maps_to' (g := fun p : ℤ × ℤ => p.1 - p.2)
    hm (fun n => a n * z ^ n), sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_const, card_pairs, nsmul_eq_mul, smooth, weight, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  ring

/-- The nonnegative kernel before division by the length of the box. -/
def kernel (N : ℕ) (z : ℂ) (t : Torus) : ℝ :=
  ‖∑ i ∈ box N, AddCircle.fourier (-i) t * z ^ i‖ ^ 2

theorem kernel_nonneg (N : ℕ) (z : ℂ) (t : Torus) : 0 ≤ kernel N z t := sq_nonneg _

theorem kernel_integrable (N : ℕ) (z : ℂ) : Integrable (kernel N z) haarAddCircle := by
  have hc : Continuous (kernel N z) := by
    unfold kernel
    exact (continuous_finsetSum _ fun i _ =>
      (AddCircle.fourier (-i)).continuous.mul continuous_const).norm.pow 2
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_expand (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (t : Torus) :
    (kernel N z t : ℂ) = ∑ p ∈ box N ×ˢ box N,
      AddCircle.fourier (-(p.1 - p.2)) t * z ^ (p.1 - p.2) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  rw [kernel, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Complex.inv_eq_conj (show ‖z ^ j‖ = 1 by rw [norm_zpow, hz, one_zpow]),
    show -(i - j) = -i - -j by omega, AddCircle.fourier_sub, zpow_sub₀ hn, div_eq_mul_inv]
  ring

theorem kernel_mean {s : Set Torus} (hs : MeasurableSet s)
    (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (((∫ t in s, kernel N z t ∂haarAddCircle) / N : ℝ) : ℂ) =
      ∑ i ∈ band N, smooth N (AddCircle.fourierCoeff (s.indicator fun _ => (1 : ℂ))) i * z ^ i := by
  rw [sum_band, Complex.ofReal_div, Complex.ofReal_natCast, ← integral_complex_ofReal]
  congr 1
  simp_rw [kernel_expand N hz]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    rw [integral_mul_const, AddCircle.fourierCoeff, ← integral_indicator hs]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ s <;> simp [Set.indicator, ht]
  intro p _
  exact ((AddCircle.fourier (-(p.1 - p.2))).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).mul_const _

theorem weight_zero {N : ℕ} (hN : 0 < N) : weight N 0 = 1 := by
  simp [weight, hN.ne']

theorem zero_mem_band (N : ℕ) : 0 ∈ band N := by simp [band]

theorem kernel_total {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ = 1) :
    (∫ t, kernel N z t ∂haarAddCircle) / N = 1 := by
  have h := kernel_mean MeasurableSet.univ N hz
  rw [setIntegral_univ, Set.indicator_univ, AddCircle.fourierCoeff_const,
    sum_eq_single_of_mem 0 (zero_mem_band N)] at h
  · exact Complex.ofReal_injective (by simpa [smooth, weight_zero hN] using h)
  intro i _ hi
  simp [smooth, hi]

theorem range_full (ρ : ℝ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, (r : ℂ) = ∑ i ∈ band N, smooth N (coeff ρ) i * z ^ i ∧ 0 ≤ r ∧ r ≤ 1 := by
  refine ⟨_, kernel_mean (arc_measurable ρ) N hz, ?_, ?_⟩
  · exact div_nonneg (setIntegral_nonneg (arc_measurable ρ) fun x _ =>
      kernel_nonneg N z x) (Nat.cast_nonneg _)
  · apply le_trans _ (kernel_total hN hz).le
    exact div_le_div_of_nonneg_right (setIntegral_le_integral (kernel_integrable N z)
      (ae_of_all _ (kernel_nonneg N z))) (Nat.cast_nonneg _)

def active (N : ℕ) (ρ : ℝ) :=
  ((band N).erase 0).filter fun n => smooth N (coeff ρ) n ≠ 0

theorem active_symm {N : ℕ} {i : ℤ} (hi : i ∈ active N ρ) :
    -i ∈ active N ρ ∧ smooth N (coeff ρ) (-i) = conj (smooth N (coeff ρ) i) ∧
      smooth N (coeff ρ) i ≠ 0 := by
  have hc : smooth N (coeff ρ) (-i) = conj (smooth N (coeff ρ) i) := by
    rw [smooth, smooth, coeff_neg, map_mul, Complex.conj_ofReal]
    simp [weight]
  obtain ⟨ha, hn⟩ := mem_filter.mp hi
  refine ⟨mem_filter.mpr ⟨?_, by rw [hc]; simpa using hn⟩, hc, hn⟩
  simp only [mem_erase, band, mem_Icc] at ha ⊢
  omega

theorem sum_active {M : Type*} [AddCommMonoid M] {N : ℕ} {f : ℤ → ℂ → M} (hf : ∀ i, f i 0 = 0) :
    ∑ i ∈ active N ρ, f i (smooth N (coeff ρ) i) =
    ∑ i ∈ (band N).erase 0, f i (smooth N (coeff ρ) i) := by
  refine sum_subset (filter_subset _ _) fun i hi h => ?_
  have hn : smooth N (coeff ρ) i = 0 := by
    by_contra ht
    exact h (mem_filter.mpr ⟨hi, ht⟩)
  rw [hn, hf]

theorem range_centered (hρ : 0 < ρ) (hρ' : ρ < 1) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, (r : ℂ) = ∑ i ∈ active N ρ, smooth N (coeff ρ) i * z ^ i ∧
      -ρ ≤ r ∧ r ≤ 1 - ρ := by
  obtain ⟨r, hr, hl, hu⟩ := range_full ρ hN hz
  refine ⟨r - ρ, ?_, by linarith, by linarith⟩
  rw [sum_active (f := fun i c => c * z ^ i) (by simp),
    Complex.ofReal_sub, hr, ← sum_erase_add _ _ (zero_mem_band N)]
  simp only [smooth, weight_zero hN, coeff_zero hρ hρ', Complex.ofReal_one, one_mul,
    zpow_zero, mul_one, add_sub_cancel_right]

/-- A fixed finite block of modes carries any prescribed amount strictly
below the centered variance. The Fejér weights tend to one on that block. -/
theorem energy_large (hρ : 0 < ρ) (hρ' : ρ < 1) {v : ℝ} (hv : v < ρ * (1-ρ)) :
    ∀ᶠ N in atTop, v < ∑ i ∈ active N ρ, ‖smooth N (coeff ρ) i‖ ^ 2 := by
  have ht : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖coeff ρ i‖ ^ 2) atTop (𝓝 ρ) :=
    coeff_parseval hρ hρ'
  have hlt : v + ρ ^ 2 < ρ := by nlinarith
  obtain ⟨s, hs, hs0⟩ := ((ht.eventually_const_lt hlt).and
    (eventually_ge_atTop ({0} : Finset ℤ))).exists
  have h0 : (0 : ℤ) ∈ s := hs0 (mem_singleton_self _)
  rw [← sum_erase_add _ _ h0, coeff_zero hρ hρ', Complex.norm_real, Real.norm_of_nonneg hρ.le,
    add_lt_add_iff_right] at hs
  have hconv : Tendsto (fun N => ∑ i ∈ s.erase 0, ‖smooth N (coeff ρ) i‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s.erase 0, ‖coeff ρ i‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (smooth_tendsto (coeff ρ) i).norm.pow 2
  have hsub : ∀ᶠ N in atTop, s.erase 0 ⊆ (band N).erase 0 := by
    change ∀ᶠ N in atTop, ∀ i ∈ s.erase 0, i ∈ (band N).erase 0
    rw [eventually_all_finset]
    intro i hi
    filter_upwards [eventually_ge_atTop i.natAbs] with N hn
    simp only [mem_erase, band, mem_Icc] at hi ⊢
    omega
  filter_upwards [hconv.eventually_const_lt hs, hsub] with N hN hsubN
  rw [sum_active (f := fun _ z => ‖z‖ ^ 2) (by simp)]
  exact hN.trans_le (sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ => sq_nonneg _)

end Bias
open Bias

/-- A real mean-zero Laurent polynomial of unit energy whose range has
the prescribed bias, up to an arbitrarily small multiplicative loss. -/
theorem biased_poly {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (he : 0 < ε) :
    ∃ (S : Finset ℤ) (c : ℤ → ℂ), 0 ∉ S ∧
      (∀ i ∈ S, -i ∈ S ∧ c (-i) = conj (c i) ∧ c i ≠ 0) ∧
      (∑ i ∈ S, ‖c i‖ ^ 2) = 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ r : ℝ, (r : ℂ) = ∑ i ∈ S, c i * z ^ i ∧
        -(1+ε)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+ε)*((1-ρ)/sigma ρ) := by
  have hs := sigma_pos hρ hρ'
  have h1 : 0 < 1 + ε := by linarith
  have hd := div_pos hs h1
  have hv : (sigma ρ / (1+ε)) ^ 2 < ρ * (1-ρ) := by
    have hlt : sigma ρ / (1+ε) < sigma ρ := by
      rw [div_lt_iff₀ h1]
      nlinarith
    have hsq : (sigma ρ)^2 = ρ * (1-ρ) :=
      Real.sq_sqrt (mul_pos hρ (sub_pos.mpr hρ')).le
    nlinarith
  obtain ⟨N, hE, hN⟩ := ((energy_large hρ hρ' hv).and (eventually_gt_atTop 0)).exists
  let E := ∑ i ∈ active N ρ, ‖smooth N (coeff ρ) i‖ ^ 2
  let b := Real.sqrt E
  have hEpos : 0 < E := lt_trans (sq_pos_of_pos hd) hE
  have hb : 0 < b := Real.sqrt_pos.mpr hEpos
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hsq : b ^ 2 = E := Real.sq_sqrt hEpos.le
  have hscl : sigma ρ ≤ (1+ε) * b := by
    have : sigma ρ / (1+ε) ≤ b := by change _ < E at hE; nlinarith
    rw [div_le_iff₀ h1] at this
    rwa [mul_comm]
  refine ⟨active N ρ, fun i => smooth N (coeff ρ) i / (b : ℂ), ?_, ?_, ?_, ?_⟩
  · simp [active]
  · intro i hi
    obtain ⟨hm, hc, hn⟩ := active_symm hi
    exact ⟨hm, by simp only [hc, map_div₀, Complex.conj_ofReal], div_ne_zero hn hb'⟩
  · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, div_pow, hsq]
    rw [← sum_div]
    exact div_self hEpos.ne'
  intro z hz
  obtain ⟨r, hr, hl, hu⟩ := range_centered hρ hρ' hN hz
  refine ⟨r / b, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_div, hr, sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _ |>.symm
  · apply le_trans _ (div_le_div_of_nonneg_right hl hb.le)
    rw [neg_mul, neg_div, neg_le_neg_iff, ← mul_div_assoc, div_le_div_iff₀ hb hs]
    nlinarith [mul_le_mul_of_nonneg_left hscl hρ.le]
  · apply le_trans (div_le_div_of_nonneg_right hu hb.le)
    rw [← mul_div_assoc, div_le_div_iff₀ hb hs]
    nlinarith [mul_le_mul_of_nonneg_left hscl (sub_nonneg.mpr hρ'.le)]

end FlatSpectrum.Matching
