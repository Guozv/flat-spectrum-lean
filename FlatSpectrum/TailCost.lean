module
public import FlatSpectrum.SigningBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A direct entropy estimate for balanced partial signings. A centered
quantizer leaves a large zero cell. We bound the cost of the other cells
by exponential moments on the Boolean cube. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum.Spencer
open Finset Real
open scoped Classical

variable {I R : Type} [Fintype I] [Fintype R]

def sign (b : Bool) : ℝ := if b then 1 else -1
def value (v : I → ℝ) (s : I → Bool) := ∑ i, v i * sign (s i)

theorem exp_moment (t : ℝ) (v : I → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ∑ s : I → Bool, exp (t * value v s) ≤
      2 ^ Fintype.card I * exp (Fintype.card I * (t^2/2)) := by
  let f (i : I) (b : Bool) := exp (t * (v i * sign b))
  have hh (i) : ∑ b, f i b ≤ 2 * exp (t^2/2) := by
    have h := Real.cosh_le_exp_half_sq (t * v i)
    rw [Real.cosh_eq] at h
    have hs : (t * v i)^2 ≤ t^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        have := sq_le_sq.mpr (show |v i| ≤ |(1:ℝ)| by simpa using hv i)
        simpa using this)
    have he : exp ((t * v i)^2/2) ≤ exp (t^2/2) := exp_le_exp.mpr (by linarith)
    simp only [Fintype.sum_bool,f,sign,ite_true,Bool.false_eq_true,ite_false,mul_neg,
      mul_one]
    linarith
  calc
    _ = ∑ s : I → Bool, ∏ i, f i (s i) := by simp only [value,mul_sum,Real.exp_sum,f]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : I, 2 * exp (t^2/2) := by
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => hh i)
    _ = _ := by rw [prod_const, card_univ, mul_pow, exp_natCast_mul]

def bin (c t y : ℝ) : ℤ := ⌊t * y / (6*c) + 1/2⌋

theorem bin_error {c : ℝ} (hc : 0 < c) (t y : ℝ) :
    |t*y - 6*c*(bin c t y : ℝ)| ≤ 3*c := by
  have hp : 0 < 6*c := by positivity
  have hi : (bin c t y : ℝ) ≤ t*y / (6*c) + 1/2 := Int.floor_le _
  have hl : t*y / (6*c) + 1/2 < (bin c t y : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 := (le_div_iff₀ hp).mp (show (bin c t y : ℝ) - 1/2 ≤ t*y/(6*c) by linarith)
  have h2 := (div_le_iff₀ hp).mp (show t*y/(6*c) ≤ (bin c t y : ℝ) + 1/2 by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem same_bin {c t y z : ℝ} (hc : 0 < c) (ht : 0 < t) (he : bin c t y = bin c t z) :
    |(y-z)/2| ≤ 3*c/t := by
  have hy := bin_error hc t y
  rw [he] at hy
  have hz := bin_error hc t z
  apply (le_div_iff₀ ht).mpr
  rw [← abs_of_pos ht,← abs_mul]
  rw [abs_le] at hy hz ⊢
  constructor <;> linarith

theorem price {c : ℝ} (hc : 0 < c) (t y : ℝ) :
    c * |(bin c t y : ℝ)| ≤ exp (-2*c) * (exp (t*y) + exp (-t*y)) := by
  by_cases h : bin c t y = 0
  · rw [h,Int.cast_zero,abs_zero,mul_zero]
    positivity
  have h0 : 1 ≤ |(bin c t y : ℝ)| := by exact_mod_cast Int.one_le_abs h
  have hm := (abs_sub_abs_le_abs_sub (6*c*(bin c t y : ℝ)) (t*y))
  rw [abs_sub_comm,abs_mul,abs_of_pos (by positivity : 0 < 6*c)] at hm
  have hi : c * |(bin c t y : ℝ)| ≤ -2*c + |t*y| := by
    linarith only [hm,bin_error hc t y,mul_le_mul_of_nonneg_left h0 hc.le]
  apply hi.trans
  apply (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)).trans
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 (t*y) with h'|h'
  · rw [abs_of_nonneg h']; exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h',neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le

theorem price_sum {c t : ℝ} (hc : 0 < c) (ht : Fintype.card I * t^2 = c)
    (v : I → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    (∑ s : I → Bool, c * |(bin c t (value v s) : ℝ)|) ≤
      2 ^ Fintype.card I * (2 * exp (-c)) := by
  apply (sum_le_sum (s := univ) (fun s _ => price hc t (value v s))).trans
  rw [← mul_sum,sum_add_distrib]
  have h := add_le_add (exp_moment t v hv) (exp_moment (-t) v hv)
  rw [neg_sq,← mul_div_assoc,ht] at h
  apply (mul_le_mul_of_nonneg_left h (exp_pos (-2*c)).le).trans
  have he : exp (-2*c) * exp (c/2) ≤ exp (-c) := by
    rw [← exp_add,exp_le_exp]; linarith
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^Fintype.card I by positivity)]

theorem all_prices {c t : ℝ} (hc : 0 < c) (ht : Fintype.card I * t^2 = c)
    (M : R → I → ℝ) (hM : ∀ r i, |M r i| ≤ 1)
    (hm : 256 * (Fintype.card R : ℝ) * exp (-c) ≤ Fintype.card I) :
    (∑ s : I → Bool, ∑ r : R, c * |(bin c t (value (M r) s) : ℝ)|) ≤
      2 ^ Fintype.card I * (Fintype.card I : ℝ) / 32 := by
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun r _ => price_sum hc ht (M r) (hM r))).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have ha : 2 * (Fintype.card R : ℝ) * exp (-c) ≤ (Fintype.card I : ℝ) / 32 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card R)) (exp_pos (-c)).le]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)^Fintype.card I by positivity)]

theorem log_two {h m : ℝ} (hh : 0 < h) (hm : h ≤ m) : 2 ≤ log (16*m/h) := by
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h₁
  have h₂ : (2:ℝ)^4 ≤ 16*m/h := (le_div_iff₀ hh).mpr (by linarith)
  have h₃ := log_le_log (by norm_num : (0:ℝ)<2^4) h₂
  rw [log_pow] at h₃
  norm_num at h₃ h₁
  linarith

theorem price_param {h m : ℝ} (hh : 0 < h) (hm : h ≤ m) :
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ h*t^2 = c ∧ 256*m*exp (-c) ≤ h ∧ exp (-c) ≤ 1/2 ∧
      3*c/t ≤ 6*√(h*log (16*m/h)) := by
  let c := 2*log (16*m/h)
  have hm' := hh.trans_le hm
  have hc : 0 < c := by unfold c; linarith [log_two hh hm]
  have ht := Real.sqrt_pos_of_pos (div_pos hc hh)
  have ht' := Real.sq_sqrt (div_pos hc hh).le
  have ex : exp (-c) = (h/(16*m))^2 := by
    unfold c
    rw [exp_neg,two_mul,exp_add,exp_log (by positivity),← sq, ← inv_pow, inv_div]
  refine ⟨c,√(c/h),hc,ht,by rw [ht', mul_div_cancel₀ _ hh.ne'], ?_,?_,?_⟩
  · rw [ex]; field_simp; linarith
  · rw [ex]
    have hu : h / (16*m) ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ h/(16*m)) (by norm_num : (0:ℝ) ≤ 1/16) |>.mpr hu]
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,ht',mul_pow 6,Real.sq_sqrt (mul_nonneg hh.le (show 0 ≤ log (16*m/h) by linarith [log_two hh hm]))]
    field_simp
    unfold c
    nlinarith [log_two hh hm]

end FlatSpectrum.Spencer
