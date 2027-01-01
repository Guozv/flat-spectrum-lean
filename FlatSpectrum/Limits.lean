module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Energy at a fixed limiting density

These arguments use only the two finite energy inequalities and convergence of
the normalized spectral bound. The term from the constant vector is retained
until the last step. The degree choice below rounds down to an even integer,
which works for both even and odd orders.
-/

@[expose] public section

open Filter Topology

namespace FlatSpectrum

private theorem orders_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop m] with n hn
  exact hm.trans (Nat.cast_le.mpr hn)

private theorem orders_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Nat.cast_pos.mpr hn

private theorem normalized_lower {k n L E : ℝ} (hn : 0 < n)
    (hL : 0 < L / Real.sqrt n) (h : k * (n - k) ≤ L * (E - k)) :
    (k / n * (1 - k / n)) / (L / Real.sqrt n) ≤ (E - k) / (n * Real.sqrt n) := by
  apply (div_le_iff₀ hL).mpr
  rw [show 1 - k / n = (n - k) / n by rw [sub_div, div_self hn.ne'],
    div_mul_div_comm, div_mul_div_comm, mul_assoc, Real.mul_self_sqrt hn.le,
    mul_comm (E - k) L]
  exact div_le_div_of_nonneg_right h (mul_nonneg hn.le hn.le)

private theorem normalized_upper {k n E : ℝ} (hn : 0 < n)
    (h : (E - k) ^ 2 ≤ (n - 1) * (k * (n - k))) :
    (E - k) / (n * Real.sqrt n) ≤
      Real.sqrt ((1 - 1 / n) * (k / n * (1 - k / n))) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, mul_pow, Real.sq_sqrt hn.le,
    show 1 - k / n = (n - k) / n by rw [sub_div, div_self hn.ne'],
    show 1 - 1 / n = (n - 1) / n by rw [sub_div, div_self hn.ne'],
    div_mul_div_comm, div_mul_div_comm, sq n, mul_comm (n * n) n]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The two bounds squeeze the normalized graph energy to the same constant. -/
theorem energy_limit {k : ℕ → ℕ} {L E : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 ρ))
    (hL : Tendsto (fun n : ℕ => L n / Real.sqrt n) atTop (𝓝 (Real.sqrt (ρ * (1 - ρ)))))
    (hlo : ∀ᶠ n in atTop, (k n : ℝ) * ((n : ℝ) - k n) ≤ L n * (E n - k n))
    (hhi : ∀ᶠ n in atTop, (E n - k n)^2 ≤ ((n : ℝ) - 1) * (k n * ((n : ℝ) - k n))) :
    Tendsto (fun n : ℕ => E n / ((n : ℝ) * Real.sqrt n)) atTop
      (𝓝 (Real.sqrt (ρ * (1 - ρ)))) := by
  have hv : 0 < ρ * (1 - ρ) := mul_pos hρ (sub_pos.mpr hρ')
  have hs := Real.sqrt_pos_of_pos hv
  have hvar := hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hk)
  have hbottom := hvar.div hL hs.ne'
  rw [show ρ * (1 - ρ) / Real.sqrt (ρ * (1 - ρ)) = Real.sqrt (ρ * (1 - ρ)) by
    exact (div_eq_iff hs.ne').mpr (Real.mul_self_sqrt hv.le).symm] at hbottom
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop orders_atTop
  have htop := (((tendsto_const_nhds (x := (1 : ℝ))).sub hone).mul hvar).sqrt
  rw [sub_zero, one_mul] at htop
  have hbulk : Tendsto (fun n : ℕ => (E n - k n) / ((n : ℝ) * Real.sqrt n))
      atTop (𝓝 (Real.sqrt (ρ * (1 - ρ)))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbottom htop
    · filter_upwards [orders_pos, hL.eventually (lt_mem_nhds hs), hlo] with n hn hl hs'
      exact normalized_lower hn hl hs'
    · filter_upwards [orders_pos, hhi] with n hn hs'
      exact normalized_upper hn hs'
  have hmain := hk.div_atTop (Real.tendsto_sqrt_atTop.comp orders_atTop)
  have hsum := hbulk.add hmain
  rw [add_zero] at hsum
  refine hsum.congr' (.of_forall fun n => ?_)
  change (E n - k n) / ((n : ℝ) * Real.sqrt n) + (k n : ℝ) / n / Real.sqrt n = _
  rw [div_div, ← add_div, sub_add_cancel]

/-- An equivalent ratio form, with the full leading term in the denominator. -/
theorem energy_ratio_limit {k : ℕ → ℕ} {L E : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 ρ))
    (hL : Tendsto (fun n : ℕ => L n / Real.sqrt n) atTop (𝓝 (Real.sqrt (ρ * (1 - ρ)))))
    (hlo : ∀ᶠ n in atTop, (k n : ℝ) * ((n : ℝ) - k n) ≤ L n * (E n - k n))
    (hhi : ∀ᶠ n in atTop, (E n - k n)^2 ≤ ((n : ℝ) - 1) * (k n * ((n : ℝ) - k n))) :
    Tendsto (fun n : ℕ => E n / (Real.sqrt (ρ * (1 - ρ)) * ((n : ℝ) * Real.sqrt n)))
      atTop (𝓝 1) := by
  have hs := Real.sqrt_pos_of_pos (mul_pos hρ (sub_pos.mpr hρ'))
  have h := (energy_limit hρ hρ' hk hL hlo hhi).div_const (Real.sqrt (ρ * (1 - ρ)))
  rw [div_self hs.ne'] at h
  refine h.congr' (.of_forall fun n => ?_)
  rw [div_div, mul_comm ((n : ℝ) * Real.sqrt n)]

/-- Round down by less than two. This choice can be made even at every order. -/
noncomputable def budgetDegree (ρ : ℝ) (n : ℕ) : ℕ := 2 * ⌊ρ * n / 2⌋₊

theorem budgetDegree_even (ρ : ℝ) (n : ℕ) : Even (n * budgetDegree ρ n) :=
  (even_two_mul _).mul_left n

theorem budgetDegree_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (budgetDegree ρ n : ℝ) ≤ ρ * n := by
  unfold budgetDegree
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Nat.floor_le (show 0 ≤ ρ * n / 2 by positivity)]

theorem budgetDegree_lower (ρ : ℝ) (n : ℕ) :
    ρ * n - 2 < (budgetDegree ρ n : ℝ) := by
  unfold budgetDegree
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Nat.lt_floor_add_one (ρ * n / 2)]

theorem budgetDegree_lt {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) {n : ℕ} (hn : 0 < n) :
    budgetDegree ρ n < n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact Nat.cast_lt (α := ℝ) |>.mp ((budgetDegree_le hρ n).trans_lt
    (mul_lt_of_lt_one_left hn' hρ'))

/-- Edge count upper bound, in the convention of Conjecture 5. -/
theorem budgetDegree_budget {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (n : ℝ) * budgetDegree ρ n / 2 ≤ ρ * (n : ℝ)^2 / 2 := by
  have h := mul_le_mul_of_nonneg_left (budgetDegree_le hρ n) (Nat.cast_nonneg n)
  linarith only [h]

theorem budgetDegree_limit {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => (budgetDegree ρ n : ℝ) / n) atTop (𝓝 ρ) := by
  have hlow := (tendsto_const_nhds (x := ρ)).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop orders_atTop)
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [orders_pos] with n hn
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    exact (budgetDegree_lower ρ n).le
  · filter_upwards [orders_pos] with n hn
    exact (div_le_iff₀ hn).mpr (budgetDegree_le hρ n)

/-- For regular graphs the density relative to all unordered pairs is k/(n−1). -/
theorem edge_density_limit {k : ℕ → ℕ} {ρ : ℝ}
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => (k n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 ρ) := by
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop orders_atTop
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hone
  rw [sub_zero] at hden
  have h := hk.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [orders_pos] with n hn
  change ((k n : ℝ) / n) / (1 - 1 / (n : ℝ)) = _
  rw [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n by rw [sub_div, div_self hn.ne'],
    div_div_div_cancel_right₀ hn.ne']

/-- Turn the limit into the eventual lower bound in Conjecture 5. -/
theorem energy_eventually_ge {E : ℕ → ℝ} {ρ ε : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hε : 0 < ε)
    (hE : Tendsto (fun n : ℕ => E n / ((n : ℝ) * Real.sqrt n)) atTop
      (𝓝 (Real.sqrt (ρ * (1 - ρ))))) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (ρ * (1 - ρ)) * ((n : ℝ) * Real.sqrt n) ≤ E n := by
  have hs := Real.sqrt_pos_of_pos (mul_pos hρ (sub_pos.mpr hρ'))
  have hlt := mul_lt_of_lt_one_left hs (show 1 - ε < 1 by linarith)
  filter_upwards [orders_pos, hE.eventually (lt_mem_nhds hlt)] with n hn h
  exact ((lt_div_iff₀ (mul_pos hn (Real.sqrt_pos_of_pos hn))).mp h).le

end FlatSpectrum
