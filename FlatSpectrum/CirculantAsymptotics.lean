module

public import FlatSpectrum.CirculantLimit

/-!
# Actual spectral and energy limits for a family of regular graphs

The orders are allowed to repeat. The spectral majorant and trace identity
give the limit of the centered operator norm itself. The same normalization
also gives the energy asymptotic for the very same graphs.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum.Circulant

variable {ρ : ℝ} {q k : ℕ → ℕ}

private theorem lower_norm {m r L : ℝ} (hm : 0 < m) (hl : 0 ≤ L)
    (h : r * (m - r) ≤ (m - 1) * L ^ 2) :
    √(r / m * (1 - r / m)) ≤ L / √m := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [div_pow, Real.sq_sqrt hm.le,
    show 1 - r / m = (m - r) / m by rw [sub_div, div_self hm.ne'],
    div_mul_div_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ hm.le
  exact (div_le_iff₀ hm).mpr (by nlinarith [sq_nonneg L])

private theorem energy_bounds {m r L E : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hr' : r ≤ m)
    (hl : 0 < L / √m) (hlo : r * (m - r) ≤ L * (E - r))
    (hhi : (E - r) ^ 2 ≤ (m - 1) * (r * (m - r))) :
    r / m * (1 - r / m) / (L / √m) ≤ (E - r) / (m * √m) ∧
      (E - r) / (m * √m) ≤ √(r / m * (1 - r / m)) := by
  rw [show 1 - r / m = (m - r) / m by rw [sub_div, div_self hm.ne'], div_mul_div_comm]
  constructor
  · apply (div_le_iff₀ hl).mpr
    rw [div_mul_div_comm, mul_assoc, Real.mul_self_sqrt hm.le, mul_comm (E - r) L]
    exact div_le_div_of_nonneg_right hlo (by positivity)
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hm.le, sq m, mul_comm (m * m) m, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hm).mpr
    nlinarith only [hhi, mul_nonneg hr (sub_nonneg.mpr hr')]

/-- This implication also applies to regular families without circulant structure. -/
theorem limits_of_cap (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hq : Tendsto q atTop atTop) (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ))
    (H : (n : ℕ) → SimpleGraph (Fin (q n))) {L : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, k n < q n ∧ (H n).IsRegularOfDegree (k n) ∧ lambdaStar (H n) (k n) ≤ L n)
    (hL : Tendsto (fun n => L n / √(q n : ℝ)) atTop (𝓝 (scale ρ))) :
    Tendsto (fun n => lambdaStar (H n) (k n) / √(q n : ℝ)) atTop (𝓝 (scale ρ)) ∧
    Tendsto (fun n => energy (H n) / ((q n : ℝ) * √(q n : ℝ))) atTop (𝓝 (scale ρ)) := by
  have hv := hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hk)
  have hq' := hq.eventually (eventually_gt_atTop 0)
  have hop : Tendsto (fun n => lambdaStar (H n) (k n) / √(q n : ℝ)) atTop (𝓝 (scale ρ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv.sqrt hL
    · filter_upwards [hr, hq'] with n hn hp
      exact lower_norm (Nat.cast_pos.mpr hp) (norm_nonneg _)
        (regular_bounds (H n) hn.2.1 hp le_rfl).2.2
    · exact hr.mono fun _ hn => div_le_div_of_nonneg_right hn.2.2 (Real.sqrt_nonneg _)
  have hs : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  have hlow := hv.div hop hs.ne'
  rw [show ρ * (1 - ρ) / scale ρ = scale ρ from
    (div_eq_iff hs.ne').mpr (Real.mul_self_sqrt (mul_pos hρ (sub_pos.mpr hρ')).le).symm] at hlow
  have hb : Tendsto (fun n => (energy (H n) - k n) / ((q n : ℝ) * √(q n : ℝ)))
      atTop (𝓝 (scale ρ)) := by
    have hbounds := ((hr.and hq').and (hop.eventually (lt_mem_nhds hs))).mono fun n hn => by
      obtain ⟨⟨⟨hk',hreg,_⟩,hp⟩,hl⟩ := hn
      have h := regular_bounds (H n) hreg hp le_rfl
      exact energy_bounds (Nat.cast_pos.mpr hp) (Nat.cast_nonneg (k n)) (Nat.cast_le.mpr hk'.le)
        hl h.1 h.2.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hv.sqrt
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  refine ⟨hop, ?_⟩
  have he := hb.add (hk.div_atTop (Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq)))
  simpa only [Function.comp_apply, div_div, ← add_div, sub_add_cancel, add_zero] using he

/-- Both asymptotic equalities in ratio form for one family of circulants. -/
theorem prime_ratios (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hm : MatchingInput ρ) (hr : RojasLeon) (hs : SigningInput)
    (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    ∃ H : (n : ℕ) → SimpleGraph (Fin (q n)),
      (∀ᶠ n in atTop, IsCirculant (H n) ∧ (H n).IsRegularOfDegree (k n)) ∧
      Tendsto (fun n => lambdaStar (H n) (k n) / (scale ρ * √(q n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n => energy (H n) / (scale ρ * ((q n : ℝ) * √(q n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨H, L, hH, hL⟩ := exists_of_inputs hρ hρ' hm hr hs hq hadm hk
  obtain ⟨hn, he⟩ := limits_of_cap hρ hρ' hq hk H
    ((hadm.and hH).mono fun _ h => ⟨h.1.2.1, h.2.2⟩) hL
  have hpos : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  refine ⟨H, hH.mono fun _ h => ⟨h.1, h.2.1⟩, ?_, ?_⟩
  · simpa only [div_self hpos.ne', div_div, mul_comm _ (scale ρ)] using hn.div_const (scale ρ)
  · simpa only [div_self hpos.ne', div_div, mul_comm _ (scale ρ)] using he.div_const (scale ρ)

end FlatSpectrum.Circulant
