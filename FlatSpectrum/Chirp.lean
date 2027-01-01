module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform stationary phase for a quadratic chirp

We first take the Fourier transform of a damped Gaussian and pass to the
imaginary axis using dominated convergence on both sides. The second
absolute moment of the Fourier transform controls the uniform remainder.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped FourierTransform Topology Complex SchwartzMap ContDiff

namespace FlatSpectrum.Matching

private def gaussPair (b : ℂ) (f : ℝ → ℂ) :=
  ∫ x : ℝ, cexp (-π * b * (x : ℂ) ^ 2) * f x

private theorem gauss_bound {b : ℂ} (hb : 0 ≤ b.re) (x : ℝ) :
    ‖cexp (-π * b * (x : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg pi_pos.le hb)) (sq_nonneg x)

private theorem gaussPair_tendsto {b : ℂ} {a : ℝ → ℂ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 b))
    (ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (a t).re)
    {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun t => gaussPair (a t) f) (𝓝[>] 0) (𝓝 (gaussPair b f)) := by
  unfold gaussPair
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hf.norm
  · filter_upwards with x
    exact (((ha.const_mul _).mul_const _).cexp).mul_const _
  · filter_upwards with t using
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  · filter_upwards [ha'] with t ht
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (gauss_bound ht x)

/-- The modulation translates the evaluation point in Fourier inversion. -/
private def modSpectrum (f : 𝓢(ℝ, ℂ)) (v ξ : ℝ) :=
  cexp (↑(2 * π * ξ * v) * Complex.I) * 𝓕 f ξ

private theorem modSpectrum_norm (f : 𝓢(ℝ, ℂ)) (v ξ : ℝ) :
    ‖modSpectrum f v ξ‖ = ‖𝓕 f ξ‖ := by
  simp only [modSpectrum, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem modSpectrum_integrable (f : 𝓢(ℝ, ℂ)) (v : ℝ) :
    Integrable (modSpectrum f v) := by
  refine (𝓕 f).integrable.norm.mono' ?_ (.of_forall fun ξ => (modSpectrum_norm f v ξ).le)
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (𝓕 f).continuous.aestronglyMeasurable

private theorem modSpectrum_fourier (f : 𝓢(ℝ, ℂ)) (v x : ℝ) :
    𝓕 (modSpectrum f v) x = f (v - x) := by
  have hinv : 𝓕⁻ ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = (f : ℝ → ℂ) := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [Real.fourier_real_eq_integral_exp_smul, ← congrFun hinv (v - x), Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [modSpectrum, Real.inner_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem modSpectrum_integral (f : 𝓢(ℝ, ℂ)) (v : ℝ) :
    ∫ ξ, modSpectrum f v ξ = f v := by
  simpa [Real.fourier_real_eq_integral_exp_smul] using modSpectrum_fourier f v 0

private theorem gaussPair_eq (f : 𝓢(ℝ, ℂ)) (v : ℝ) {b : ℂ} (hb : 0 < b.re) :
    gaussPair b (fun x => f (v - x)) =
      1 / b ^ (1 / 2 : ℂ) * gaussPair b⁻¹ (modSpectrum f v) := by
  let g := fun x : ℝ => cexp (-π * b * (x : ℂ) ^ 2)
  have hg : Integrable g := by
    have hp : 0 < ((π : ℂ) * b).re := by rw [Complex.re_ofReal_mul]; exact mul_pos pi_pos hb
    simpa [g] using integrable_cexp_quadratic hp 0 0
  have hflip : (∫ ξ, 𝓕 g ξ * modSpectrum f v ξ) = ∫ x, g x * 𝓕 (modSpectrum f v) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hg (modSpectrum_integrable f v)
  simp only [modSpectrum_fourier, g, fourier_gaussian_pi hb] at hflip
  simp only [mul_assoc, integral_const_mul,
    div_eq_mul_inv] at hflip
  simpa only [gaussPair, div_eq_mul_inv, mul_assoc] using hflip.symm

private theorem gaussPair_imaginary (f : 𝓢(ℝ, ℂ)) (v : ℝ) {b : ℂ}
    (hre : b.re = 0) (him : b.im ≠ 0) :
    gaussPair b (fun x => f (v - x)) =
      1 / b ^ (1 / 2 : ℂ) * gaussPair b⁻¹ (modSpectrum f v) := by
  let a (t : ℝ) : ℂ := t + b
  have hb : b ≠ 0 := by rintro rfl; exact him rfl
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    simpa [a] using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).ofReal.add_const b)
  have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (a t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [a, hre] using (show 0 < t from ht)
  have hai : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (a t)⁻¹.re := by
    filter_upwards [ha'] with t ht
    rw [Complex.inv_re]
    exact div_nonneg ht.le (Complex.normSq_nonneg _)
  have lim₁ := gaussPair_tendsto ha (ha'.mono fun _ ht => ht.le)
    ((f.integrable (μ := volume)).comp_sub_left v)
  have lim₂ := gaussPair_tendsto (ha.inv₀ hb) hai (modSpectrum_integrable f v)
  have lim₃ := ha.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) (Or.inr him)
  have hpow : b ^ (1 / 2 : ℂ) ≠ 0 := by simp [hb]
  refine tendsto_nhds_unique lim₁ (((tendsto_const_nhds.div lim₃ hpow).mul lim₂).congr' ?_)
  filter_upwards [ha'] with t ht
  exact (gaussPair_eq f v ht).symm

/-- The second absolute Fourier moment times a numerical constant. -/
def chirpConstant (f : ℝ → ℂ) : ℝ :=
  2 * π * ∫ ξ : ℝ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖

theorem chirpConstant_nonneg (f : ℝ → ℂ) : 0 ≤ chirpConstant f := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

private theorem gauss_diff {b : ℂ} (hb : 0 ≤ b.re) (ξ : ℝ) :
    ‖cexp (-π * b * (ξ : ℂ) ^ 2) - 1‖ ≤ 2 * π * ‖b‖ * ‖ξ‖ ^ 2 := by
  let z : ℂ := -π * b * (ξ : ℂ) ^ 2
  have h : ‖cexp z - 1‖ ≤ 2 * ‖z‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le hz
    · refine (norm_sub_le _ _).trans ?_
      have he : ‖cexp z‖ ≤ 1 := gauss_bound hb ξ
      rw [norm_one]
      linarith
  refine h.trans_eq ?_
  simp only [z, norm_mul, norm_neg, norm_pow, Complex.norm_real, norm_of_nonneg pi_pos.le]
  ring

private theorem gaussPair_error (f : 𝓢(ℝ, ℂ)) (v : ℝ) {b : ℂ} (hb : 0 ≤ b.re) :
    ‖gaussPair b (modSpectrum f v) - f v‖ ≤ chirpConstant f * ‖b‖ := by
  have hi := modSpectrum_integrable f v
  have hgi : Integrable (fun ξ : ℝ =>
      cexp (-π * b * (ξ : ℂ) ^ 2) * modSpectrum f v ξ) := by
    refine hi.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hi.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (gauss_bound hb ξ)
  rw [gaussPair, ← modSpectrum_integral f v, ← integral_sub hgi hi]
  have hmoment := (𝓕 f).integrable_pow_mul volume 2
  refine (norm_integral_le_of_norm_le (hmoment.const_mul (2 * π * ‖b‖)) ?_).trans_eq ?_
  · filter_upwards with ξ
    rw [← sub_one_mul, norm_mul, modSpectrum_norm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gauss_diff hb ξ) (norm_nonneg _)
  · rw [integral_const_mul, chirpConstant, SchwartzMap.fourier_coe]
    ring

/-- The phase is exp(2π i sgn(R)/8) for every nonzero R. -/
def chirpPhase (R : ℝ) : ℂ :=
  cexp (↑(if 0 < R then π / 4 else -(π / 4)) * Complex.I)

theorem chirpPhase_norm (R : ℝ) : ‖chirpPhase R‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem chirpPhase_eq {R : ℝ} (hR : R ≠ 0) :
    1 / (-(R : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      chirpPhase R / (↑(√|R|) : ℂ) := by
  have hroot : (↑(√|R|) : ℂ) = (↑|R| : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (abs_nonneg _)]
    push_cast
    rfl
  rw [hroot]
  have aux (z : ℂ) (hz : z ≠ 0) (hn : ‖z‖ = 1) :
      1 / ((↑|R| : ℂ) * z) ^ (1 / 2 : ℂ) =
      cexp (↑(-(Complex.arg z) / 2) * Complex.I) / (↑|R| : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_mul_cpow (abs_nonneg _), Complex.cpow_def_of_ne_zero hz,
      Complex.log, hn, Real.log_one, Complex.ofReal_zero, zero_add,
      one_div, mul_inv_rev, ← Complex.exp_neg, div_eq_mul_inv]
    congr 2
    push_cast
    ring
  rcases lt_or_gt_of_ne hR with h | h
  · have he : -(R : ℂ) * Complex.I = (↑|R| : ℂ) * Complex.I := by
      rw [abs_of_neg h, Complex.ofReal_neg]
    rw [he, aux _ Complex.I_ne_zero Complex.norm_I, chirpPhase, ite_eq_right h.not_gt, Complex.arg_I]
    congr 4
    ring
  · have he : -(R : ℂ) * Complex.I = (↑|R| : ℂ) * (-Complex.I) := by
      rw [abs_of_pos h, neg_mul, mul_neg]
    rw [he, aux _ (neg_ne_zero.mpr Complex.I_ne_zero) (by simp), chirpPhase,
      ite_eq_left h, Complex.arg_neg_I, neg_neg]
    congr 4
    ring

/-- Windowed chirp with the convention e(t) = exp(2πit). -/
def chirpIntegral (f : ℝ → ℂ) (R v : ℝ) : ℂ :=
  ∫ x : ℝ, f x * cexp (↑(π * R * (x - v) ^ 2) * Complex.I)

private theorem chirpIntegral_eq (f : ℝ → ℂ) (R v : ℝ) :
    chirpIntegral f R v = gaussPair (-(R : ℂ) * Complex.I) (fun x => f (v - x)) := by
  unfold chirpIntegral gaussPair
  rw [← integral_sub_left_eq_self _ volume v]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm (f _)]
  congr 2
  push_cast
  ring

/-- Uniform stationary phase, including the complex leading factor. The
bound holds for all nonzero real frequencies and all centers v. -/
theorem chirp_schwartz (f : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    ‖chirpIntegral f R v - chirpPhase R / (↑(√|R|) : ℂ) * f v‖ ≤
      chirpConstant f / (|R| * √|R|) := by
  have hre : (-(R : ℂ) * Complex.I).re = 0 := by simp
  have him : (-(R : ℂ) * Complex.I).im ≠ 0 := by simp [hR]
  have hri : 0 ≤ (-(R : ℂ) * Complex.I)⁻¹.re := by rw [Complex.inv_re, hre, zero_div]
  rw [chirpIntegral_eq, gaussPair_imaginary f v hre him, chirpPhase_eq hR,
    ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (gaussPair_error f v hri) (norm_nonneg _)).trans_eq ?_
  rw [norm_div, chirpPhase_norm, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    norm_inv, norm_mul, norm_neg, Complex.norm_real, norm_eq_abs, Complex.norm_I]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The compact smooth windows used for matching are Schwartz functions. -/
theorem chirp_uniform (f : ℝ → ℂ) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    ‖chirpIntegral f R v - chirpPhase R / (↑(√|R|) : ℂ) * f v‖ ≤
      chirpConstant f / (|R| * √|R|) :=
  chirp_schwartz (hf.toSchwartzMap hs) hR v

/-- The magnitude estimate keeps the same error constant. -/
theorem chirp_magnitude (f : ℝ → ℂ) (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    abs (‖chirpIntegral f R v‖ - ‖f v‖ / √|R|) ≤ chirpConstant f / (|R| * √|R|) := by
  have h := (abs_norm_sub_norm_le _ _).trans (chirp_uniform f hf hs hR v)
  rwa [norm_mul, norm_div, chirpPhase_norm, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    one_div, inv_mul_eq_div] at h

/-- Direct formulation for real smooth cutoffs, with the normalized error. -/
theorem chirp_real (χ : ℝ → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R v : ℝ), R ≠ 0 →
      abs (√|R| * ‖∫ x : ℝ, (χ x : ℂ) * cexp (↑(π * R * (x - v) ^ 2) * Complex.I)‖ - |χ v|) ≤
        C / |R| := by
  let f : ℝ → ℂ := fun x => χ x
  have hf : HasCompactSupport f := hc.comp_left (show Complex.ofReal 0 = 0 from rfl)
  have hsf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hs
  refine ⟨chirpConstant f, chirpConstant_nonneg _, fun R v hR => ?_⟩
  have hr : 0 < √|R| := sqrt_pos_of_pos (abs_pos.mpr hR)
  have h := mul_le_mul_of_nonneg_left (chirp_magnitude f hf hsf hR v) hr.le
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, mul_div_cancel₀ _ hr.ne',
    ← div_div, mul_div_cancel₀ _ hr.ne'] at h
  simpa only [chirpIntegral, f, Complex.norm_real, Real.norm_eq_abs] using h

end FlatSpectrum.Matching
