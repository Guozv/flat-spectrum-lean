module

public import FlatSpectrum.Conclusion
public import FlatSpectrum.Upper

/-! Main outputs. These are existence results for actual finite simple graphs.
No choice of graph family or upper bound is required for the half-density case. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum

/-- Section 5 for every 0 < ρ ≤ 1/2, under exactly the two analytic inputs
displayed here. Both the edge constraint and the limit use the same graphs. -/
theorem fixed_density_sequence {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (matching : MatchingInput ρ) (gauss : GaussInput) :
    ∃ G : GraphSeq,
      (∀ᶠ n in atTop, ((G n).edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  have hu : ρ < 1 := by linarith
  exact sequence_of_budget hρ hu (energy_of_two_inputs hρ hu matching gauss)
    (budget_upper hρ hρ')

/-- Unconditional half-density consequence for every large order n.
The graphs in this statement need not be regular. -/
theorem half_density_sequence :
    ∃ G : GraphSeq,
      (∀ᶠ n in atTop, ((G n).edgeFinset.card : ℝ) ≤ (n : ℝ)^2 / 4) ∧
      Tendsto (fun n => energy (G n) / ((n : ℝ) * √(n : ℝ))) atTop (𝓝 (1/2)) := by
  obtain ⟨G,hg,he⟩ := sequence_of_budget (ρ := 1/2) (by norm_num) (by norm_num)
    half_density (budget_upper (by norm_num) le_rfl)
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hg] with n hn
    linarith
  · have hs : scale (1/2) = 1/2 := by
      unfold scale
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [hs] at he
    have hc := he.const_mul (1/2 : ℝ)
    rw [mul_one] at hc
    refine hc.congr' (.of_forall fun n => ?_)
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (1/2:ℝ) ≠ 0)]

end FlatSpectrum
