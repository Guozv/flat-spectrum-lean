module

public import FlatSpectrum.PrimeFourier
public import FlatSpectrum.Gram

/-!
# Turán power sums in the linear range

The extremal problem allows repetitions. The upper bound uses distinct
roots of unity closed under complex conjugation. Choosing the prime strictly
above the last exponent keeps every tested Fourier frequency nonzero.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical ComplexConjugate
namespace FlatSpectrum

/-- The infimum of the maximum power sum modulus over unit k-tuples.
We take the infimum over common nonnegative bounds for exponents 1 through m. -/
def turan (k m : ℕ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∃ z : Fin k → ℂ, (∀ i, ‖z i‖ = 1) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ L}

/-- The infimum over common bounds really is attained on the compact torus. -/
theorem turan_attained (k m : ℕ) (hm : 0 < m) :
    ∃ z : Fin k → ℂ, (∀ i, ‖z i‖ = 1) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ turan k m := by
  let f (j : ℕ) (z : Fin k → Circle) := ‖∑ i, (z i : ℂ) ^ j‖
  have hc (j : ℕ) : Continuous (f j) := by
    unfold f
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_subtypeVal.comp (continuous_apply i)).pow j).norm
  let A := Icc 1 m
  have ha : A.Nonempty := nonempty_Icc.mpr hm
  have hC : Continuous (A.sup' ha f) := Continuous.finset_sup' ha (fun j _ => hc j)
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hC.continuousOn
  refine ⟨fun i => w i,fun i => Circle.norm_coe _,fun j hj hj' => ?_⟩
  apply le_csInf
  · exact ⟨k, Nat.cast_nonneg _, fun _ => 1, fun _ => norm_one, fun _ _ _ => by simp⟩
  rintro c ⟨_,z,hz,hb⟩
  let v (i : Fin k) : Circle := ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  have hmin : A.sup' ha f w ≤ A.sup' ha f v := hw (Set.mem_univ v)
  have hlo : f j ≤ A.sup' ha f := Finset.le_sup' f (mem_Icc.mpr ⟨hj,hj'⟩)
  apply (hlo w).trans (hmin.trans _)
  rw [Finset.sup'_apply]
  exact Finset.sup'_le _ _ fun i hi => hb _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

/-- The finite lower bound also holds for the infimum. -/
theorem turan_lower {k m : ℕ} (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m) :
    √((k : ℝ) * (1 - ((k : ℝ) - 1) / m)) ≤ turan k m := by
  apply le_csInf
  · exact ⟨k, Nat.cast_nonneg _, fun _ => 1, fun _ => norm_one, fun _ _ _ => by simp⟩
  · rintro L ⟨hL, z, hz, hb⟩
    exact power_lower hm hk hkm z hz hL hb

theorem turan_le {k m : ℕ} (hm : 0 < m) (z : Fin k → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {L : ℝ} (hb : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ L) : turan k m ≤ L :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨(norm_nonneg _).trans (hb 1 le_rfl hm), z, hz, hb⟩

namespace Turan

/-- A prime strictly above m, including when m itself is prime. -/
theorem primes_above :
    ∃ q : ℕ → ℕ, (∀ m, m < q m ∧ (q m).Prime) ∧
      Tendsto (fun m => (q m : ℝ) / m) atTop (𝓝 1) := by
  obtain ⟨p, hp, prime, lim⟩ := nearby_primes
  refine ⟨fun m => p (m + 1), fun m => ⟨hp _, prime _⟩, ?_⟩
  have ht := (lim.comp (tendsto_add_atTop_nat 1)).div
    (tendsto_natCast_div_add_atTop (1 : ℝ)) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' (.of_forall fun m => ?_)
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact div_div_div_cancel_right₀ (by positivity : (m : ℝ) + 1 ≠ 0) _ _

variable {ρ : ℝ} {k q : ℕ → ℕ}

private theorem admissible (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 ρ)) :
    ∀ᶠ m in atTop, 0 < m ∧ 0 < k m ∧ k m < m := by
  filter_upwards [eventually_gt_atTop 0, hk.eventually (lt_mem_nhds hρ),
    hk.eventually (gt_mem_nhds hρ')] with m hm lo hi
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨hm, Nat.cast_pos (α := ℝ) |>.mp ?_, Nat.cast_lt (α := ℝ) |>.mp ?_⟩
  · simpa using (lt_div_iff₀ hm').mp lo
  · simpa using (div_lt_iff₀ hm').mp hi

/-- Rounding the tuple length down to an even number loses at most one point. -/
private theorem even_density (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 ρ))
    (hq : Tendsto (fun m => (q m : ℝ) / m) atTop (𝓝 1)) :
    Tendsto (fun m => ((2 * (k m / 2) : ℕ) : ℝ) / q m) atTop (𝓝 ρ) := by
  have h₁ := hk.sub (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [sub_zero] at h₁
  have h₂ : Tendsto (fun m => ((2 * (k m / 2) : ℕ) : ℝ) / m) atTop (𝓝 ρ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ hk
    · refine .of_forall fun m => ?_
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [sub_le_iff_le_add]
      exact_mod_cast (show k m ≤ 2 * (k m / 2) + 1 by omega)
    · exact .of_forall fun m =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_div_le _ _)) (Nat.cast_nonneg _)
  have ht := h₂.div hq one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr hm).ne' _ _

/-- The exact lower bound, divided by √m, has the same limit as the
Fourier upper bound. -/
private theorem lower_limit (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 ρ)) :
    Tendsto (fun m => √((k m : ℝ) * (1 - ((k m : ℝ) - 1) / m)) / √(m : ℝ))
      atTop (𝓝 (scale ρ)) := by
  have h₁ := hk.sub (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  rw [sub_zero] at h₁
  have ht := (hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁)).sqrt
  refine ht.congr' (.of_forall fun m => ?_)
  dsimp only
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg _), mul_div_right_comm, sub_div]

private theorem upper_limit {L : ℕ → ℝ}
    (hL : Tendsto (fun m => L m / √(q m : ℝ)) atTop (𝓝 (scale ρ)))
    (hprime : ∀ m, (q m).Prime) (hq : Tendsto (fun m => (q m : ℝ) / m) atTop (𝓝 1)) :
    Tendsto (fun m => (L m + 1) / √(m : ℝ)) atTop (𝓝 (scale ρ)) := by
  have ht := (hL.mul hq.sqrt).add
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1)
  rw [Real.sqrt_one, mul_one, add_zero] at ht
  refine ht.congr' (.of_forall fun m => ?_)
  have hp := (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (hprime m).pos)).ne'
  simp only [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _), ← mul_div_assoc,
    div_mul_cancel₀ _ hp, add_div]

/-- For odd k, insert the zero residue. Its contribution to each sum is 1. -/
private theorem complete_set {p r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {L : ℝ}
    (hS : FourierSet p (2 * (r / 2)) L S) :
    ∃ T : Finset (ZMod p), T.card = r ∧ (∀ x ∈ T, -x ∈ T) ∧
      ∀ a : ZMod p, a ≠ 0 → ‖∑ x ∈ T, rootPhase (a * x)‖ ≤ L + 1 := by
  rcases show 2 * (r / 2) = r ∨ 2 * (r / 2) + 1 = r by omega with he | ho
  · exact ⟨S, hS.card.trans he, hS.symm, fun a ha => (hS.bound a ha).trans (by linarith)⟩
  refine ⟨insert 0 S, by rw [card_insert_of_notMem hS.zero, hS.card, ho], ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert_of_mem (hS.symm _ hx)
  · intro a ha
    rw [sum_insert hS.zero, mul_zero, rootPhase_eq, AddChar.map_zero_eq_one, add_comm L]
    exact (norm_add_le _ _).trans (add_le_add norm_one.le (hS.bound a ha))

/-- Translate a symmetric Fourier set into distinct roots of unity. -/
theorem power_witness {p r m : ℕ} (hp : p.Prime) (hm : m < p)
    {S : Finset (ZMod p)} {L : ℝ} (hS : FourierSet p (2 * (r / 2)) L S) :
    ∃ z : Fin r → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
      (∀ i, z i ^ p = 1) ∧ (∀ i, ∃ l, z l = conj (z i)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ L + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hc, hsym, hb⟩ := complete_set hS
  let e : Fin r ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let z (i : Fin r) : ℂ := ZMod.stdAddChar (e i).val
  have hψ := Gauss.standard_phase p
  refine ⟨z, ?_, fun i => hψ.unit _, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext (ZMod.injective_stdAddChar hij))
  · intro i
    rw [show z i = ZMod.stdAddChar (e i).val from rfl, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  · intro i
    refine ⟨e.symm ⟨-(e i).val, hsym _ (e i).property⟩, ?_⟩
    simp only [z, e.apply_symm_apply, hψ.conj_eq]
  · intro j hj hj'
    have ha : (j : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hj (hj'.trans_lt hm) ((ZMod.natCast_eq_zero_iff j p).mp h)
    have hsum : ∑ i, z i ^ j = ∑ x ∈ T, rootPhase ((j : ZMod p) * x) := by
      rw [← sum_coe_sort T]
      apply Fintype.sum_equiv e
      intro i
      rw [rootPhase_eq, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [hsum]
    exact hb _ ha

end Turan

variable {ρ : ℝ}

/-- The upper bound is witnessed by distinct roots of unity with orders dividing
q m, with a conjugation-closed tuple for every sufficiently large m. -/
theorem turan_linear_witnesses (external : RojasLeon)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (k : ℕ → ℕ)
    (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 ρ)) :
    ∃ (q : ℕ → ℕ) (L : ℕ → ℝ), (∀ m, m < q m ∧ (q m).Prime) ∧
      Tendsto (fun m => (q m : ℝ) / m) atTop (𝓝 1) ∧
      Tendsto (fun m => L m / √(m : ℝ)) atTop (𝓝 (scale ρ)) ∧
      ∀ᶠ m in atTop, ∃ z : Fin (k m) → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
        (∀ i, z i ^ q m = 1) ∧ (∀ i, ∃ l, z l = conj (z i)) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖∑ i, z i ^ j‖ ≤ L m := by
  obtain ⟨q, hq, lim⟩ := Turan.primes_above
  have hqt : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun m => (hq m).1.le) tendsto_id
  have hadm : ∀ᶠ m in atTop, (q m).Prime ∧ 2 * (k m / 2) < q m ∧ Even (2 * (k m / 2)) := by
    filter_upwards [Turan.admissible hρ hρ' hk] with m hm
    exact ⟨(hq m).2, (Nat.mul_div_le _ _).trans_lt (hm.2.2.trans (hq m).1), even_two_mul _⟩
  obtain ⟨B, hB, hs⟩ := primeFourier external hρ hρ' q (fun m => 2 * (k m / 2))
    hqt hadm (Turan.even_density hk lim)
  refine ⟨q, fun m => B m + 1, hq, lim, Turan.upper_limit hB (fun m => (hq m).2) lim, ?_⟩
  filter_upwards [hs] with m hm
  obtain ⟨S, hS⟩ := hm
  exact Turan.power_witness (hq m).2 (hq m).1 hS

/-- The unit-circle Turán problem when the number of points and the range
of exponents grow proportionally. The infimum allows repeated points. -/
theorem turan_linear_asymptotic (external : RojasLeon)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (k : ℕ → ℕ)
    (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 ρ)) :
    Tendsto (fun m => turan (k m) m / √((k m : ℝ) * (1 - ((k m : ℝ) - 1) / m)))
      atTop (𝓝 1) := by
  obtain ⟨q, L, _, _, hL, hw⟩ := turan_linear_witnesses external hρ hρ' k hk
  have hlo := Turan.lower_limit hk
  have ht : Tendsto (fun m => turan (k m) m / √(m : ℝ)) atTop (𝓝 (scale ρ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hL
    · filter_upwards [Turan.admissible hρ hρ' hk] with m hm
      exact div_le_div_of_nonneg_right (turan_lower hm.1 hm.2.1 hm.2.2.le) (Real.sqrt_nonneg _)
    · filter_upwards [hw, eventually_gt_atTop 0] with m hm hm'
      obtain ⟨z, _, hz, _, _, hb⟩ := hm
      exact div_le_div_of_nonneg_right (turan_le hm' z hz hb) (Real.sqrt_nonneg _)
  have hp : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  have hratio := ht.div hlo hp.ne'
  rw [div_self hp.ne'] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact div_div_div_cancel_right₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hm)).ne' _ _

end FlatSpectrum
