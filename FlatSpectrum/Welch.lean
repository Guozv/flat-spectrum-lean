module

public import FlatSpectrum.Gram
public import FlatSpectrum.PrimeFourier

/-!
# Harmonic frames at the Welch bound

A row of a partial character table has one coordinate per selected
frequency. Dividing by the square root of their number gives unit vectors.
Character orthogonality gives the tight frame identity, while closure of
the frequency set under negation makes the Gram matrix real.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum

/-- Coherence of a family of unit vectors. Zeroes on the diagonal leave
the maximum unchanged and give zero for a singleton. -/
def frameCoherence {I J : Type*} [Fintype J] (v : I → J → ℂ) : ℝ :=
  ⨆ a : I × I, if a.1 = a.2 then 0 else ‖frameGram v a.1 a.2‖

/-- The Welch lower bound for `n` unit vectors in dimension `k`. -/
def welchNumber (n k : ℕ) : ℝ :=
  √(((n : ℝ) - k) / ((k : ℝ) * ((n : ℝ) - 1)))

theorem welchNumber_pos {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    0 < welchNumber n k := by
  have hn : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hkn))
    (mul_pos (Nat.cast_pos.mpr hk) (sub_pos.mpr hn)))

theorem welch_coherence {I J : Type*} [Fintype I] [Fintype J] (v : I → J → ℂ)
    (hk : 0 < Fintype.card J) (hkn : Fintype.card J < Fintype.card I)
    (hu : ∀ i, ∑ j, ‖v i j‖ ^ 2 = 1) :
    welchNumber (Fintype.card I) (Fintype.card J) ≤ frameCoherence v := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hk.trans hkn)
  have hL : 0 ≤ frameCoherence v := by
    apply le_ciSup_of_le (Finite.bddAbove_range _) (i, i)
    simp
  have hb (a b : I) (h : a ≠ b) : ‖frameGram v a b‖ ≤ frameCoherence v := by
    apply le_ciSup_of_le (Finite.bddAbove_range _) (a, b)
    simp [h]
  simpa only [one_pow, one_mul, welchNumber] using welch_bound v hk hkn hL hu hb

section Harmonic
variable {p k : ℕ} {L : ℝ} {S : Finset (ZMod p)}

/-- The `p` rows of a partial Fourier matrix, with coordinates indexed by
the selected frequencies. -/
def harmonicFrame (S : Finset (ZMod p)) (a : ZMod p) (x : S) : ℂ :=
  rootPhase (a * x.val) / (√(S.card : ℝ) : ℂ)

/-- Unit rows, a scalar frame operator and a real Gram matrix. -/
structure IsHarmonicFrame (p k : ℕ) (S : Finset (ZMod p)) : Prop where
  prime : p.Prime
  dim : S.card = k
  pos : 0 < k
  proper : k < p
  zero : 0 ∉ S
  symm : ∀ x, x ∈ S → -x ∈ S
  unit : ∀ a, ∑ x, ‖harmonicFrame S a x‖ ^ 2 = 1
  tight :
    letI : NeZero p := ⟨prime.ne_zero⟩
    ∀ x y : S, frameGram (Function.swap (harmonicFrame S)) x y =
      if x = y then (p : ℂ) / k else 0
  realGram : ∀ a b, (frameGram (harmonicFrame S) a b).im = 0

variable [Fact p.Prime]

private theorem harmonic_product (a b : ZMod p) (x y : S) :
    harmonicFrame S a x * conj (harmonicFrame S b y) =
      ZMod.stdAddChar (a * x.val) * conj (ZMod.stdAddChar (b * y.val)) / S.card := by
  rw [harmonicFrame, harmonicFrame, rootPhase_eq, rootPhase_eq, map_div₀,
    Complex.conj_ofReal, div_mul_div_comm, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The Gram entries are precisely the normalized Fourier coefficients. -/
theorem harmonic_gram (S : Finset (ZMod p)) (a b : ZMod p) :
    frameGram (harmonicFrame S) a b =
      (∑ x ∈ S, rootPhase ((a-b) * x)) / S.card := by
  rw [frameGram, ← sum_coe_sort S, Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [harmonic_product, rootPhase_eq, (Gauss.standard_phase p).conj_eq,
    ← (Gauss.standard_phase p).add, ← sub_eq_add_neg, sub_mul]

theorem harmonic_unit (h : 0 < S.card) (a : ZMod p) :
    ∑ x, ‖harmonicFrame S a x‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [← frameGram_diag, harmonic_gram, sub_self, Complex.ofReal_one]
  simp only [zero_mul, rootPhase_eq, (Gauss.standard_phase p).atZero,
    sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast h.ne')

theorem harmonic_tight (x y : S) :
    frameGram (Function.swap (harmonicFrame S)) x y =
      if x = y then (p : ℂ) / S.card else 0 := by
  simp only [frameGram, Function.swap, harmonic_product, ← Finset.sum_div]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, (Gauss.standard_phase p).diagonal,
      Transfer.orderR, ZMod.card, Complex.ofReal_natCast]
  rw [ite_eq_right h, (Gauss.standard_phase p).cross (mt Subtype.ext h), zero_div]

theorem harmonic_real (hs : ∀ x, x ∈ S → -x ∈ S) (a b : ZMod p) :
    (frameGram (harmonicFrame S) a b).im = 0 := by
  rw [← Complex.conj_eq_iff_im, harmonic_gram, map_div₀, map_natCast, map_sum]
  congr 1
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) hs hs
    (fun x _ => neg_neg x) (fun x _ => neg_neg x) fun x _ => ?_
  rw [rootPhase_eq, rootPhase_eq, (Gauss.standard_phase p).conj_eq, mul_neg]

theorem FourierSet.isHarmonicFrame (h : FourierSet p k L S) (hk : 0 < k) (hkp : k < p) :
    IsHarmonicFrame p k S where
  prime := Fact.out
  dim := h.card
  pos := hk
  proper := hkp
  zero := h.zero
  symm := h.symm
  unit := harmonic_unit (h.card ▸ hk)
  tight := by
    intro x y
    rw [← h.card]
    exact harmonic_tight x y
  realGram := harmonic_real h.symm

theorem FourierSet.coherence_bounds (h : FourierSet p k L S) (hk : 0 < k) (hkp : k < p) :
    welchNumber p k ≤ frameCoherence (harmonicFrame S) ∧
    frameCoherence (harmonicFrame S) ≤ L / k := by
  constructor
  · have hk' : 0 < Fintype.card S := by simpa [h.card] using hk
    have hkp' : Fintype.card S < Fintype.card (ZMod p) := by simpa [ZMod.card, h.card] using hkp
    simpa only [ZMod.card, Fintype.card_coe, h.card] using
      welch_coherence (harmonicFrame S) hk' hkp' (h.isHarmonicFrame hk hkp).unit
  apply ciSup_le
  rintro ⟨a, b⟩
  by_cases hab : a = b
  · rw [ite_eq_left hab]
    exact div_nonneg ((norm_nonneg _).trans (h.bound 1 one_ne_zero)) (Nat.cast_nonneg _)
  rw [ite_eq_right hab, harmonic_gram, norm_div, Complex.norm_natCast, h.card]
  exact div_le_div_of_nonneg_right (h.bound _ (sub_ne_zero.mpr hab)) (Nat.cast_nonneg _)

end Harmonic

/-- In the unnormalised Fourier scale, the Welch bound has the same
limiting constant as the prime Fourier construction. -/
theorem welch_scale_limit {ρ : ℝ} {q k : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, 0 < k n ∧ k n < q n)
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    Tendsto (fun n => (k n : ℝ) * welchNumber (q n) (k n) / √(q n : ℝ))
      atTop (𝓝 (scale ρ)) := by
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have hi := ho.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq)
  have h := ((hk.mul (ho.sub hk)).div (ho.sub hi) (by norm_num)).sqrt
  rw [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [hadm] with n hn
  have hk' : 0 < (k n : ℝ) := Nat.cast_pos.mpr hn.1
  have hkq : (k n : ℝ) < q n := Nat.cast_lt.mpr hn.2
  have hq' : 1 < (q n : ℝ) := by exact_mod_cast (show 1 < q n by omega)
  have hw := welchNumber_pos hn.1 hn.2
  simp only [Pi.div_apply, Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by
    exact div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one (hk'.trans hkq)).mpr hkq.le)))
        (sub_nonneg.mpr ((div_le_one (hk'.trans hkq)).mpr hq'.le))) (by positivity),
    div_pow, mul_pow, welchNumber, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hkq.le)
      (mul_nonneg hk'.le (sub_nonneg.mpr hq'.le))), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp := sub_pos.mpr hq'
  have hq0 := hk'.trans hkq
  field_simp

/-- For every admissible prime sequence, the same symmetric frequency sets
give unit-norm tight harmonic frames with real Gram matrices and coherence
asymptotic to the Welch bound. -/
theorem harmonic_frames (external : RojasLeon)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (q k : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    ∃ S : (n : ℕ) → Finset (ZMod (q n)),
      (∀ᶠ n in atTop, IsHarmonicFrame (q n) (k n) (S n)) ∧
      Tendsto (fun n => frameCoherence (harmonicFrame (S n)) / welchNumber (q n) (k n))
        atTop (𝓝 1) := by
  obtain ⟨L,hL,hF⟩ := primeFourier external hρ hρ' q k hq hadm hk
  have hpos : ∀ᶠ n in atTop, 0 < k n ∧ k n < q n := by
    filter_upwards [hadm, hk.eventually (lt_mem_nhds hρ)] with n hn hd
    exact ⟨Nat.cast_pos.mp ((div_pos_iff_of_pos_right
      (Nat.cast_pos.mpr hn.1.pos)).mp hd), hn.2.1⟩
  let S (n : ℕ) : Finset (ZMod (q n)) :=
    if h : ∃ S, FourierSet (q n) (k n) (L n) S then h.choose else ∅
  have hw : ∀ᶠ n in atTop, IsHarmonicFrame (q n) (k n) (S n) ∧
      welchNumber (q n) (k n) ≤ frameCoherence (harmonicFrame (S n)) ∧
      frameCoherence (harmonicFrame (S n)) ≤ L n / k n := by
    filter_upwards [hF, hadm, hpos] with n hn ha hk'
    have : Fact (q n).Prime := ⟨ha.1⟩
    have hs : FourierSet (q n) (k n) (L n) (S n) := by
      unfold S
      rw [dite_eq_left hn]
      exact hn.choose_spec
    exact ⟨hs.isHarmonicFrame hk'.1 hk'.2, hs.coherence_bounds hk'.1 hk'.2⟩
  refine ⟨S, hw.mono fun _ hn => hn.1, ?_⟩
  have hc : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  have hu := hL.div (welch_scale_limit hq hpos hk) hc.ne'
  rw [div_self hc.ne'] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [hw, hpos] with n hn hk'
    exact (one_le_div (welchNumber_pos hk'.1 hk'.2)).mpr hn.2.1
  filter_upwards [hw, hpos] with n hn hk'
  have hq' : 0 < √(q n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hk'.1.trans hk'.2))
  rw [Pi.div_apply, div_div_div_cancel_right₀ hq'.ne', ← div_div]
  exact div_le_div_of_nonneg_right hn.2.2 (welchNumber_pos hk'.1 hk'.2).le

end FlatSpectrum
