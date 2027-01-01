module

public import FlatSpectrum.Chirp
public import FlatSpectrum.Matching

/-!
# Summing the errors in the interval coefficients

An integration-by-parts identity for the window and its first derivative
gives quadratic decay in the center of the chirp. This lets us estimate
the entire sum over the integer frequencies without a separate cutoff.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped FourierTransform Topology Complex SchwartzMap ContDiff

namespace FlatSpectrum.Matching

private def chirpError (f : ℝ → ℂ) (R v : ℝ) : ℂ :=
  chirpIntegral f R v - chirpPhase R / (↑(√|R|) : ℂ) * f v

private theorem chirpError_ibp {f : ℝ → ℂ} (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    (v : ℂ) * chirpError f R v = chirpError (fun x => (x : ℂ) * f x) R v +
      (2 * π * R * Complex.I)⁻¹ * chirpIntegral (deriv f) R v := by
  let E := fun x : ℝ => cexp (↑(π * R * (x - v) ^ 2) * Complex.I)
  let a : ℂ := 2 * π * R * Complex.I
  have ha : a ≠ 0 := by simp [a, hR, Real.pi_ne_zero]
  have he : ContDiff ℝ ∞ E := by
    exact ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞
      (fun x : ℝ => π * R * (x - v) ^ 2) by fun_prop)).mul contDiff_const).cexp
  have he' (x : ℝ) : HasDerivAt E (a * ((x : ℂ) - v) * E x) x := by
    have h := (((((hasDerivAt_id' x).sub_const v).pow 2).const_mul
      (π * R)).ofReal_comp.mul_const Complex.I).cexp
    convert h using 1
    simp [E, a]
    ring
  have hh : ContDiff ℝ 1 (f * E) := (hs.mul he).of_le (by simp)
  have hc' : HasCompactSupport (f * E) := hc.mul_right
  have hi : Integrable (deriv (f * E)) :=
    hh.continuous_deriv_one.integrable_of_hasCompactSupport hc'.deriv
  have hzero : (∫ x : ℝ, deriv (f * E) x) = 0 := by
    rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, Set.compl_Iic,
      hc'.integral_Iic_deriv_eq hh, hc'.integral_Ioi_deriv_eq hh, add_neg_cancel]
  have hderiv (x : ℝ) : deriv (f * E) x =
      deriv f x * E x + a * ((x : ℂ) * f x * E x - (v : ℂ) * (f x * E x)) := by
    rw [((contDiff_infty_iff_deriv.mp hs).1 x).hasDerivAt.mul (he' x) |>.deriv]
    ring
  have hi₀ : Integrable (fun x => f x * E x) :=
    hh.continuous.integrable_of_hasCompactSupport hc'
  have hi₁ : Integrable (fun x => deriv f x * E x) :=
    ((contDiff_infty_iff_deriv.mp hs).2.continuous.mul he.continuous).integrable_of_hasCompactSupport
      hc.deriv.mul_right
  have hi₂ : Integrable (fun x : ℝ => (x : ℂ) * f x * E x) :=
    ((Complex.continuous_ofReal.mul hs.continuous).mul he.continuous).integrable_of_hasCompactSupport
      hc.mul_left.mul_right
  simp_rw [hderiv] at hzero
  have hi₃ : Integrable (fun x : ℝ =>
      (x : ℂ) * f x * E x - (v : ℂ) * (f x * E x)) := hi₂.sub (hi₀.const_mul _)
  rw [integral_add hi₁ (hi₃.const_mul a), integral_const_mul,
    integral_sub hi₂ (hi₀.const_mul _), integral_const_mul] at hzero
  change chirpIntegral (deriv f) R v +
    a * (chirpIntegral (fun x => (x : ℂ) * f x) R v - (v : ℂ) * chirpIntegral f R v) = 0 at hzero
  unfold chirpError
  rw [show (2 * π * R * Complex.I : ℂ) = a from rfl, eq_neg_of_add_eq_zero_left hzero]
  field_simp
  ring

private theorem chirpError_weighted (m : ℕ) (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R v : ℝ, 1 ≤ |R| →
      |v| ^ m * ‖chirpError f R v‖ ≤ C / (|R| * √|R|) := by
  induction m generalizing f with
  | zero =>
    refine ⟨chirpConstant f, chirpConstant_nonneg f, fun R v hR => ?_⟩
    rw [pow_zero, one_mul]
    exact chirp_uniform f hc hs (abs_pos.mp (lt_of_lt_of_le zero_lt_one hR)) v
  | succ m ih =>
    have hd := (contDiff_infty_iff_deriv.mp hs).2
    obtain ⟨A, hA, h₁⟩ := ih (fun x => (x : ℂ) * f x) hc.mul_left
      (Complex.ofRealCLM.contDiff.mul hs)
    obtain ⟨B, hB, h₂⟩ := ih (deriv f) hc.deriv hd
    obtain ⟨D, h₃⟩ := (hc.deriv.mul_left (f := fun x : ℝ => (x : ℂ) ^ m)).exists_bound_of_continuous
      ((Complex.continuous_ofReal.pow m).mul hd.continuous)
    have hD := (norm_nonneg _).trans (h₃ 0)
    refine ⟨A + (B + D) / (2 * π), by positivity, fun R v hR => ?_⟩
    have hr : 0 < |R| := lt_of_lt_of_le zero_lt_one hR
    have hρ : 0 < √|R| := sqrt_pos_of_pos hr
    have hdv : |v| ^ m * ‖deriv f v‖ ≤ D := by
      simpa only [Pi.mul_apply, norm_mul, norm_pow, Complex.norm_real, norm_eq_abs] using h₃ v
    have hdi : |v| ^ m * ‖chirpIntegral (deriv f) R v‖ ≤ (B + D) / √|R| := by
      have hid : chirpIntegral (deriv f) R v =
          chirpError (deriv f) R v + chirpPhase R / (↑(√|R|) : ℂ) * deriv f v :=
        (sub_add_cancel _ _).symm
      rw [hid]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      rw [mul_add, norm_mul, norm_div, chirpPhase_norm, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, add_div]
      refine add_le_add ((h₂ R v hR).trans ?_) ?_
      · exact div_le_div_of_nonneg_left hB hρ (le_mul_of_one_le_left hρ.le hR)
      · rw [one_div, inv_mul_eq_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hdv hρ.le
    rw [pow_succ, mul_assoc, ← Real.norm_eq_abs v, ← Complex.norm_real v, ← norm_mul,
      chirpError_ibp hc hs (abs_pos.mp hr)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [mul_add, add_div, norm_mul, norm_inv, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, norm_eq_abs, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs R]
    refine add_le_add (h₁ R v hR) ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hdi (by positivity)).trans_eq ?_
    ring

/-- Quadratic decay of the normalized error, uniformly in both parameters. -/
theorem chirp_magnitude_decay (f : ℝ → ℂ) (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R v : ℝ, 1 ≤ |R| →
      (1 + v ^ 2) * abs (‖chirpIntegral f R v‖ - ‖f v‖ / √|R|) ≤
        C / (|R| * √|R|) := by
  obtain ⟨C, hC, h⟩ := chirpError_weighted 2 f hc hs
  refine ⟨chirpConstant f + C, by have := chirpConstant_nonneg f; positivity, fun R v hR => ?_⟩
  have hr := abs_pos.mp (lt_of_lt_of_le zero_lt_one hR)
  have hle : abs (‖chirpIntegral f R v‖ - ‖f v‖ / √|R|) ≤ ‖chirpError f R v‖ := by
    unfold chirpError
    refine le_trans ?_ (abs_norm_sub_norm_le _ _)
    rw [norm_mul, norm_div, chirpPhase_norm, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      one_div, inv_mul_eq_div]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  rw [add_mul, one_mul, add_div, ← sq_abs v]
  exact add_le_add (chirp_uniform f hc hs hr v) (h R v hR)

/-- The interval starts at t and has length L. The input coefficient is u
and the instantaneous frequency rises linearly from zero to T. -/
def chirpCoeff (χ : ℝ → ℂ) (u : ℂ) (L t T : ℝ) (k : ℤ) : ℂ :=
  u * L * cexp (↑(-2 * π * (k : ℝ) * t) * Complex.I) *
    ∫ x : ℝ, χ x * cexp (↑(2 * π * L * (T * x ^ 2 / 2 - (k : ℝ) * x) : ℝ) * Complex.I)

theorem norm_chirpCoeff (χ : ℝ → ℂ) (u : ℂ) {L : ℝ} (hL : 0 < L)
    (t : ℝ) {T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    ‖chirpCoeff χ u L t T k‖ =
    ‖u‖ * L * ‖chirpIntegral χ (L * T) (k / T)‖ := by
  have he (x : ℝ) : cexp (↑(2 * π * L * (T * x ^ 2 / 2 - (k : ℝ) * x) : ℝ) * Complex.I) =
      cexp (↑(π * (L * T) * (x - k / T) ^ 2) * Complex.I) *
        cexp (↑(-π * L * (k : ℝ) ^ 2 / T : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    linear_combination 2 * π * complete_square L T k x hT
  simp_rw [chirpCoeff, he, ← mul_assoc (χ _), integral_mul_const]
  simp only [chirpIntegral, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hL.le]

private theorem scale_chirpCoeff (χ : ℝ → ℂ) (u : ℂ) {L : ℝ} (hL : 0 < L)
    (t : ℝ) {T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    |‖chirpCoeff χ u L t T k‖ - ‖u‖ * √(L / |T|) * ‖χ (k / T)‖| =
    ‖u‖ * L * abs (‖chirpIntegral χ (L * T) (k / T)‖ -
      ‖χ (k / T)‖ / √|L * T|) := by
  have ht : 0 < |T| := abs_pos.mpr hT
  have h : ‖u‖ * √(L / |T|) * ‖χ (k / T)‖ = ‖u‖ * L * (‖χ (k / T)‖ / √|L * T|) := by
    rw [abs_mul, abs_of_pos hL, sqrt_mul hL.le, sqrt_div hL.le]
    have hl := sqrt_pos_of_pos hL
    have ht' := sqrt_pos_of_pos ht
    field_simp
    rw [sq_sqrt hL.le]
    ring
  rw [h, norm_chirpCoeff _ _ hL _ hT, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * L)]

private theorem center_weight (T k : ℝ) (hT : T ≠ 0) :
    (|T| + |k|) ^ 2 ≤ 2 * |T| ^ 2 * (1 + (k / T) ^ 2) := by
  rw [div_pow, mul_add, mul_one, mul_assoc, sq_abs T, mul_div_cancel₀ _ (pow_ne_zero 2 hT)]
  nlinarith only [sq_nonneg (|T| - |k|), sq_abs T, sq_abs k]

/-- For a fixed window and width, a single bound applies to all integer
frequencies. Its numerator grows as the square root of the bandwidth. -/
theorem chirpCoeff_decay (χ : ℝ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (u : ℂ) {L : ℝ} (hL : 0 < L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t T : ℝ, 1 ≤ |L * T| → ∀ k : ℤ,
      |‖chirpCoeff χ u L t T k‖ - ‖u‖ * √(L / |T|) * ‖χ (k / T)‖| ≤
        A * √|T| / (|T| + |(k : ℝ)|) ^ 2 := by
  obtain ⟨C, hC, h⟩ := chirp_magnitude_decay χ hc hs
  refine ⟨2 * ‖u‖ * C / √L, by positivity, fun t T hT k => ?_⟩
  have ht : T ≠ 0 := by rintro rfl; simp at hT; linarith
  have ht' := abs_pos.mpr ht
  have hr := sqrt_pos_of_pos ht'
  have hl := sqrt_pos_of_pos hL
  rw [scale_chirpCoeff χ u hL t ht, le_div_iff₀ (by positivity), mul_comm _ ((_ + _) ^ 2)]
  let r := abs (‖chirpIntegral χ (L * T) (k / T)‖ - ‖χ (k / T)‖ / √|L * T|)
  have h' : (1 + ((k : ℝ) / T) ^ 2) * r ≤ C / (|L * T| * √|L * T|) :=
    h _ _ hT
  calc
    _ ≤ 2 * |T| ^ 2 * (1 + ((k : ℝ) / T) ^ 2) * (‖u‖ * L * r) := by
      exact mul_le_mul_of_nonneg_right (center_weight _ _ ht) (by positivity)
    _ = (2 * |T| ^ 2 * (‖u‖ * L)) * ((1 + ((k : ℝ) / T) ^ 2) * r) := by ring
    _ ≤ (2 * |T| ^ 2 * (‖u‖ * L)) * (C / (|L * T| * √|L * T|)) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by
      rw [abs_mul, abs_of_pos hL, sqrt_mul hL.le]
      field_simp
      rw [sq_sqrt ht'.le]
      ring

private theorem sum_nat_kernel (f : ℕ → ℝ) {D A : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hf : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ A / (D + j) ^ 2) :
    Summable f ∧ ∑' j, f j ≤ 2 * A / D := by
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let b (j : ℕ) := 2 * A / (D + j)
  have step (j : ℕ) : f j ≤ b j - b (j + 1) := by
    refine (h j).trans ?_
    unfold b
    push_cast
    rw [← add_assoc]
    have hx : 1 ≤ D + (j : ℝ) := hD.trans (le_add_of_nonneg_right (by positivity))
    generalize D + (j : ℝ) = x at *
    have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
    field_simp
    nlinarith only [mul_nonneg hA (sub_nonneg.mpr hx)]
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, f j ≤ 2 * A / D := by
    refine (Finset.sum_le_sum fun j _ => step j).trans ?_
    rw [Finset.sum_range_sub']
    exact (sub_le_self _ (show 0 ≤ b n by unfold b; positivity)).trans (by simp [b])
  exact ⟨summable_of_sum_range_le hf hsum, Real.tsum_le_of_sum_range_le hf hsum⟩

private theorem sum_int_kernel (f : ℤ → ℝ) {D A : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hf : ∀ k, 0 ≤ f k) (h : ∀ k, f k ≤ A * √D / (D + |(k : ℝ)|) ^ 2) :
    Summable f ∧ ∑' k, f k ≤ 4 * A / √D := by
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have ha : 0 ≤ A * √D := by positivity
  obtain ⟨hp, hp'⟩ := sum_nat_kernel (fun j => f j) hD ha (fun _ => hf _) (fun j => by
    simpa using h j)
  obtain ⟨hn, hn'⟩ := sum_nat_kernel (fun j => f (-(j + 1 : ℤ))) hD ha (fun _ => hf _)
    (fun j => by
      refine (h _).trans ?_
      rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_nonneg (by positivity)]
      gcongr
      linarith)
  refine ⟨Summable.of_nat_of_neg_add_one hp hn, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hp hn]
  refine (add_le_add hp' hn').trans_eq ?_
  have hr := sqrt_pos_of_pos hd
  field_simp
  rw [sq_sqrt hd.le]
  ring

/-- The exchanged widths give a common leading magnitude. The total error
is bounded by a constant times the inverse square root of the bandwidth. -/
theorem chirpCoeff_match_bound (χ : ℝ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z T : ℝ, 1 ≤ |T| →
      1 ≤ |2 * ‖v‖ ^ 2 * T| → 1 ≤ |2 * ‖u‖ ^ 2 * T| →
      let F := chirpCoeff χ u (2 * ‖v‖ ^ 2) t T
      let G := chirpCoeff χ v (2 * ‖u‖ ^ 2) z T
      Summable (fun k => |‖F k‖ - ‖G k‖|) ∧
        ∑' k : ℤ, |‖F k‖ - ‖G k‖| ≤ C / √|T| := by
  obtain ⟨A, hA, hF⟩ := chirpCoeff_decay χ hc hs u (show 0 < 2 * ‖v‖ ^ 2 by positivity)
  obtain ⟨B, hB, hG⟩ := chirpCoeff_decay χ hc hs v (show 0 < 2 * ‖u‖ ^ 2 by positivity)
  refine ⟨4 * (A + B), by positivity, fun t z T hT hL hM => ?_⟩
  refine sum_int_kernel _ hT (add_nonneg hA hB) (fun _ => abs_nonneg _) (fun k => ?_)
  refine (coefficient_error u v _ _ |T| ‖χ (k / T)‖ _ _ (hF t T hL k) (hG z T hM k)).trans_eq ?_
  rw [← add_div, ← add_mul]

/-- The magnitude differences are summable for all sufficiently large N,
and their full sum over the integers tends to zero. -/
theorem chirpCoeff_match (χ : ℝ → ℂ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (t z : ℝ) {d : ℝ} (hd : d ≠ 0) :
    let F := fun N : ℕ => chirpCoeff χ u (2 * ‖v‖ ^ 2) t (N * d)
    let G := fun N : ℕ => chirpCoeff χ v (2 * ‖u‖ ^ 2) z (N * d)
    (∀ᶠ N in atTop, Summable (fun k => |‖F N k‖ - ‖G N k‖|)) ∧
      Tendsto (fun N => ∑' k : ℤ, |‖F N k‖ - ‖G N k‖|) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := chirpCoeff_match_bound χ hc hs hu hv
  have ht : Tendsto (fun N : ℕ => |(N : ℝ) * d|) atTop atTop := by
    simpa [abs_mul] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (abs_pos.mpr hd)
  have hL (w : ℂ) (hw : w ≠ 0) : ∀ᶠ N : ℕ in atTop, 1 ≤ |2 * ‖w‖ ^ 2 * (N * d)| := by
    have h' := (ht.const_mul_atTop (show 0 < 2 * ‖w‖ ^ 2 by positivity)).eventually
      (eventually_ge_atTop 1)
    filter_upwards [h'] with N hN
    rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖w‖ ^ 2)]
  have hbound := ((ht.eventually (eventually_ge_atTop 1)).and
    ((hL v hv).and (hL u hu))).mono fun N hN => h t z (N * d) hN.1 hN.2.1 hN.2.2
  refine ⟨hbound.mono fun _ hN => hN.1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp ht).const_div_atTop C)
    (.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (hbound.mono fun _ hN => hN.2)

end FlatSpectrum.Matching
