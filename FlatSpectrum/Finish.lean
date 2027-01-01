module

public import FlatSpectrum.PathsLoop
public import FlatSpectrum.Conclusion

/-! Applying the proved repair theorem, with no alteration of the degree sequence. -/
@[expose] public section
noncomputable section
open Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum

def RegularConclusion (ρ : ℝ) (k : ℕ → ℕ) : Prop :=
    ∃ (G : GraphSeq) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n) ∧ lambdaStar (G n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ)) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1)

theorem finish_regular {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (k : ℕ → ℕ) (hp : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ))
    (G₀ : GraphSeq) (L : ℕ → ℝ)
    (hL : Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ)))
    (hsmall : ((fun n => ∑ i, degreeError G₀ k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2)))
    (hpre : ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ L n) :
    RegularConclusion ρ k := by
  have hbig : ∃ C : ℝ, ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ C * √(n : ℝ) := by
    refine ⟨scale ρ + 1, ?_⟩
    have hlt := hL.eventually (gt_mem_nhds (lt_add_one (scale ρ)))
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpre, hlt] with n hn hc h
    exact hc.trans ((div_lt_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn))).mp h).le
  obtain ⟨G,hg⟩ := pathInput hρ hρ' k G₀ hp hk hsmall hbig
  have hev := hpre.and hg
  let cost (n : ℕ) := spectralNorm ((G n).adjMatrix ℝ - (G₀ n).adjMatrix ℝ)
  have hcost : Tendsto (fun n => cost n / √(n : ℝ)) atTop (𝓝 0) :=
    (Repair.repair_littleO (fun n => (G n).adjMatrix ℝ) (fun n => (G₀ n).adjMatrix ℝ)
      (degreeError G₀ k) hsmall (hev.mono fun _ hn => hn.2.2)).tendsto_div_nhds_zero
  have cap : ∀ᶠ n in atTop, lambdaStar (G n) (k n) ≤ L n + cost n := by
    filter_upwards [hev] with n hn
    exact (centered_cost (k := k n) ((G n).adjMatrix ℝ)
      ((G₀ n).adjMatrix ℝ)).trans (add_le_add_left hn.1 _)
  have lim : Tendsto (fun n => (L n + cost n) / √(n : ℝ)) atTop (𝓝 (scale ρ)) := by
    simpa only [add_div, add_zero] using hL.add hcost
  have reg := hg.mono fun _ h => h.1
  exact ⟨G,fun n => L n + cost n, reg.and cap, lim, (regular_energy_limit hρ hρ' G hk reg cap lim).2⟩

theorem regular_from_preliminary {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (pre : PreliminaryInput ρ)
    (k : ℕ → ℕ) (hp : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ)) : RegularConclusion ρ k :=
  regular_reduction hρ hρ' pre (pathInput hρ hρ') k hp hk

end FlatSpectrum
