module

public import FlatSpectrum.Energy
public import FlatSpectrum.Primes
public import FlatSpectrum.Seed

/-! The complete implication from the finite fractional matrix family
to the fixed-density graph energy statement. The prime numbers are
chosen here by Mathlib's prime number theorem, not by hypothesis. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum

/-- No assumption about integral graphs or their energy occurs in the premise. -/
theorem budget_of_seeds {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (seeds : ∀ δ : ℝ, 0 < δ → ∀ᶠ q : ℕ in atTop, Nat.Prime q → SeedAt ρ δ q) :
    EnergyBudget ρ := by
  obtain ⟨Q, hq, hprime, hratio⟩ := nearby_primes
  have ht : Tendsto Q atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun n hn => hn.trans (hq n)
  obtain ⟨d, hdpos, hd, hw⟩ := diagonal_tolerance (fun δ n => SeedAt ρ δ (Q n))
    (fun δ hδ => (ht.eventually (seeds δ hδ)).mono fun n h => h (hprime n))
  intro ε he
  filter_upwards [hw, scalar_margin hρ hρ' hd ht hratio he, eventually_gt_atTop (0 : ℕ)]
    with n hs hm hn
  obtain ⟨B, hsym, hb, hmass, hv, hop⟩ := hs
  obtain ⟨G, hedge, htrace⟩ := compressed_energy hρ hρ' (hq n) B hsym hb hmass hv hop
  have ha : 0 < amp ρ (d n) := mul_pos
    (div_pos (by linarith [hdpos n]) (by linarith [hdpos n]))
    (Real.sqrt_pos_of_pos (mul_pos hρ (sub_pos.mpr hρ')))
  exact ⟨G, hedge, finite_target hn (hprime n).pos ha htrace hm.le⟩

theorem budget_of_analytic {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (input : AnalyticInput ρ) : EnergyBudget ρ :=
  budget_of_seeds hρ hρ' (seed_of_analytic hρ hρ' input)

end FlatSpectrum
