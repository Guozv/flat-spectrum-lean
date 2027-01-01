module

public import FlatSpectrum.ChirpCoefficients
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries

/-!
# Fourier reconstruction on one time interval

A rescaled smooth cutoff times a chirp is a compactly supported function
on the line. Sampling its Fourier transform at integers gives the exact
coefficients of the periodic block, with absolute convergence and Parseval.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped FourierTransform Topology Complex SchwartzMap ContDiff

namespace FlatSpectrum.Matching

/-- Real cutoff used on each interval after rescaling to unit length. -/
structure ChirpWindow (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : Function.support χ ⊆ Ioo (0 : ℝ) 1
  range : ∀ x, χ x ∈ Icc (0 : ℝ) 1

/-- A smooth window can equal one on a closed interval of length greater
than 1 - δ, with even its closed support contained in the open unit interval. -/
theorem exists_chirpWindow_interior {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ, ChirpWindow χ ∧ tsupport χ ⊆ Ioo (0 : ℝ) 1 ∧ 1 - δ < ∫ x, χ x ^ 2 := by
  let ε := min δ 1 / 4
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 / 4 := by unfold ε; gcongr; exact min_le_right _ _
  let b : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - ε, 1 / 2 - ε / 2, by linarith, by linarith⟩
  have hsub : tsupport b ⊆ Ioo (0 : ℝ) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    apply Icc_subset_Ioo
    · change 0 < 1 / 2 - (1 / 2 - ε / 2)
      linarith
    · change 1 / 2 + (1 / 2 - ε / 2) < 1
      linarith
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, (subset_tsupport _).trans hsub,
    fun _ => ⟨b.nonneg, b.le_one⟩⟩, hsub, ?_⟩
  have hi : Integrable (fun x => b x ^ 2) :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (by rw [pow_two]; exact b.hasCompactSupport.mul_left)
  have h₀ : 0 ≤ᵐ[volume] fun x => b x ^ 2 := .of_forall fun _ => sq_nonneg _
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := Metric.closedBall (1/2 : ℝ) b.rIn) hi h₀)
  have eq : ∫ x in Metric.closedBall (1/2 : ℝ) b.rIn, b x ^ 2 =
      ∫ _ in Metric.closedBall (1/2 : ℝ) b.rIn, (1 : ℝ) := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro x hx
    simp [b.one_of_mem_closedBall hx]
  rw [eq, setIntegral_const, smul_eq_mul, mul_one, Real.closedBall_eq_Icc, Real.volume_real_Icc]
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  change 1 - δ < 1 / 2 + (1 / 2 - ε) - (1 / 2 - (1 / 2 - ε))
  unfold ε
  linarith [min_le_left δ (1 : ℝ)]

theorem exists_chirpWindow {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ, ChirpWindow χ ∧ 1 - δ < ∫ x, χ x ^ 2 := by
  obtain ⟨χ, hχ, _, h⟩ := exists_chirpWindow_interior hδ
  exact ⟨χ, hχ, h⟩

namespace ChirpWindow

variable {χ : ℝ → ℝ}

theorem complexSmooth (hχ : ChirpWindow χ) : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hχ.smooth

theorem complexCompact (hχ : ChirpWindow χ) : HasCompactSupport (fun x => (χ x : ℂ)) :=
  hχ.compact.comp_left (show Complex.ofReal 0 = 0 from rfl)

private def block (χ : ℝ → ℝ) (u : ℂ) (L t T r : ℝ) :=
  u * (χ ((r - t) / L) : ℂ) * cexp (↑(π * L * T * ((r - t) / L) ^ 2 : ℝ) * Complex.I)

private theorem block_support (hχ : ChirpWindow χ) (u : ℂ) {L : ℝ} (hL : 0 < L)
    (t T : ℝ) : Function.support (block χ u L t T) ⊆ Ioo t (t + L) := by
  intro r hr
  have hn : χ ((r - t) / L) ≠ 0 := by
    intro he
    exact hr (by simp [block, he])
  obtain ⟨hl, hu⟩ := hχ.support hn
  rw [lt_div_iff₀ hL, zero_mul] at hl
  rw [div_lt_iff₀ hL, one_mul] at hu
  exact ⟨by linarith, by linarith⟩

private theorem block_compact (hχ : ChirpWindow χ) (u : ℂ) {L : ℝ} (hL : 0 < L)
    (t T : ℝ) : HasCompactSupport (block χ u L t T) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((hχ.block_support u hL t T).trans Ioo_subset_Icc_self)

private theorem block_smooth (hχ : ChirpWindow χ) (u : ℂ) (L t T : ℝ) :
    ContDiff ℝ ∞ (block χ u L t T) := by
  have hd : ContDiff ℝ ∞ (fun r : ℝ => (r - t) / L) := by fun_prop
  have he : ContDiff ℝ ∞ (fun r : ℝ => π * L * T * ((r - t) / L) ^ 2) := by fun_prop
  exact (contDiff_const.mul (hχ.complexSmooth.comp hd)).mul
    ((Complex.ofRealCLM.contDiff.comp he).mul contDiff_const).cexp

private theorem integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (∫ x : ℝ, f ((x - t) / L)) = L • ∫ x : ℝ, f x := by
  rw [integral_sub_right_eq_self (fun y : ℝ => f (y / L)) t, Measure.integral_comp_div f L,
    abs_of_pos hL]

private theorem block_fourier (χ : ℝ → ℝ) (u : ℂ) {L : ℝ} (hL : 0 < L)
    (t T : ℝ) (k : ℤ) :
    𝓕 (block χ u L t T) (k : ℝ) = chirpCoeff (fun x => χ x) u L t T k := by
  let g (x : ℝ) : ℂ :=
    (χ x : ℂ) * cexp (↑(2 * π * L * (T * x ^ 2 / 2 - (k : ℝ) * x) : ℝ) * Complex.I)
  let e := cexp (↑(-2 * π * (k : ℝ) * t) * Complex.I)
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ r : ℝ, u * e * g ((r - t) / L) := by
      apply integral_congr_ae
      filter_upwards with r
      simp only [smul_eq_mul, block, g, e]
      have hp : cexp (↑(-2 * π * r * (k : ℝ)) * Complex.I) *
            cexp (↑(π * L * T * ((r - t) / L) ^ 2 : ℝ) * Complex.I) =
          cexp (↑(-2 * π * (k : ℝ) * t) * Complex.I) *
            cexp (↑(2 * π * L * (T * ((r - t) / L) ^ 2 / 2 - (k : ℝ) * ((r - t) / L)) : ℝ) *
              Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
          ← Complex.ofReal_add, ← Complex.ofReal_add]
        congr 3
        field_simp
        ring
      linear_combination u * (χ ((r - t) / L) : ℂ) * hp
    _ = _ := by
      rw [integral_const_mul, integral_rescale g hL t, Complex.real_smul]
      change u * e * ((L : ℂ) * ∫ x, g x) = u * L * e * ∫ x, g x
      ring

/-- Absolute summability holds at every real bandwidth, including zero. -/
theorem summable (hχ : ChirpWindow χ) (u : ℂ) {L : ℝ} (hL : 0 < L) (t T : ℝ) :
    Summable (fun k : ℤ => ‖chirpCoeff (fun x => χ x) u L t T k‖) := by
  let f := (hχ.block_compact u hL t T).toSchwartzMap (hχ.block_smooth u L t T)
  have h : Summable (fun k : ℤ => 𝓕 f (k : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have h' : Summable (fun k : ℤ => 𝓕 (block χ u L t T) (k : ℝ)) := h
  simpa only [block_fourier χ u hL t T] using h'.norm

private theorem block_zero (hχ : ChirpWindow χ) (u : ℂ) {L t : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) (h1 : t + L ≤ 1) (T : ℝ) {r : ℝ} (hr : r ∉ Ioo (0 : ℝ) 1) :
    block χ u L t T r = 0 := by
  by_contra he
  obtain ⟨hl, hu⟩ := hχ.block_support u hL t T he
  exact hr ⟨ht.trans_lt hl, hu.trans_le h1⟩

private theorem block_coeff (hχ : ChirpWindow χ) (u : ℂ) {L t : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) (h1 : t + L ≤ 1) (T : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (block χ u L t T) k =
      chirpCoeff (fun x => χ x) u L t T k := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one,
    ← block_fourier χ u hL t T, Real.fourier_real_eq_integral_exp_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with r
    rw [AddCircle.fourier_coe_apply]
    congr 2
    push_cast
    ring
  · intro x hx
    rw [hχ.block_zero u hL ht h1 T (fun h => hx (Ioo_subset_Ioc_self h)), smul_zero]

/-- Parseval for the rescaled block on a single time interval. -/
theorem energy (hχ : ChirpWindow χ) (u : ℂ) {L t : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) (h1 : t + L ≤ 1) (T : ℝ) :
    HasSum (fun k : ℤ => ‖chirpCoeff (fun x => χ x) u L t T k‖ ^ 2)
      (‖u‖ ^ 2 * L * ∫ x, χ x ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
    ((hχ.block_smooth u L t T).continuous.memLp_of_hasCompactSupport
      (hχ.block_compact u hL t T))
  simp only [hχ.block_coeff u hL ht h1 T, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · simpa only [block, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      integral_rescale (fun x => χ x ^ 2) hL t, smul_eq_mul, mul_assoc] using h
  · intro x hx
    simp [hχ.block_zero u hL ht h1 T (fun h => hx (Ioo_subset_Ioc_self h))]

/-- Fourier synthesis at any point of the half-open unit interval. -/
theorem reconstruct (hχ : ChirpWindow χ) (u : ℂ) {L t : ℝ} (hL : 0 < L)
    (ht : 0 ≤ t) (h1 : t + L ≤ 1) (T : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (∑' k : ℤ, chirpCoeff (fun x => χ x) u L t T k *
        cexp (↑(2 * π * r : ℝ) * Complex.I) ^ k) =
      u * (χ ((r - t) / L) : ℂ) * cexp (↑(π * L * T * ((r - t) / L) ^ 2 : ℝ) * Complex.I) := by
  have hend : block χ u L t T 0 = block χ u L t T (0 + 1) := by
    rw [hχ.block_zero u hL ht h1 T (r := 0) (by simp),
      hχ.block_zero u hL ht h1 T (r := 0 + 1) (by simp)]
  let F : C(UnitAddCircle, ℂ) := ⟨AddCircle.liftIco 1 0 (block χ u L t T),
    AddCircle.liftIco_continuous hend (hχ.block_smooth u L t T).continuous.continuousOn⟩
  have hcoeff : AddCircle.fourierCoeff F = chirpCoeff (fun x => χ x) u L t T := by
    ext1 k
    simpa only [F, ContinuousMap.coe_mk, AddCircle.fourierCoeff_liftIco_eq,
      zero_add] using hχ.block_coeff u hL ht h1 T k
  have hs : Summable (AddCircle.fourierCoeff F) := by
    rw [hcoeff]
    exact (hχ.summable u hL t T).of_norm
  have h := (AddCircle.hasSum_fourier_series_apply_of_summable hs (r : UnitAddCircle)).tsum_eq
  have he (k : ℤ) : AddCircle.fourier k (r : UnitAddCircle) =
      cexp (↑(2 * π * r : ℝ) * Complex.I) ^ k := by
    rw [AddCircle.fourier_coe_apply, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  have hr' : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
  rw [hcoeff] at h
  simpa only [he, smul_eq_mul, F, ContinuousMap.coe_mk,
    AddCircle.liftIco_coe_apply hr', block] using h

end ChirpWindow

end FlatSpectrum.Matching
