module

public import FlatSpectrum.Harmonic
public import FlatSpectrum.Paley

/-! A map of the main conditional theorems and of the sequence quantifiers. -/
@[expose] public section
noncomputable section
open Filter Topology
open scoped Classical
namespace FlatSpectrum

/-- The regular graph application, with both construction inputs explicit.
No graph or spectral lower bound is supplied by the caller for a given k. -/
theorem regular_reduction {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (pre : PreliminaryInput ρ) (paths : PathInput ρ)
    (k : ℕ → ℕ) (hadm : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ)) :
    ∃ (G : GraphSeq) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n) ∧ lambdaStar (G n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ)) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨G,L,hG,hL⟩ := flat_of_preliminary_and_paths pre paths k hadm hk
  exact ⟨G,L,hG,hL, (regular_energy_limit hρ hρ' G hk
    (hG.mono fun _ h => h.1) (hG.mono fun _ h => h.2) hL).2⟩

/-- Select a *single* graph sequence from the epsilon statement, then use
the common upper bound. The order is not restricted to a subsequence. -/
theorem sequence_of_budget {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : EnergyBudget ρ)
    (upper : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      (G.edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2 →
      energy G ≤ ρ*n + scale ρ * ((n : ℝ) * √(n : ℝ))) :
    ∃ G : GraphSeq,
      (∀ᶠ n in atTop, ((G n).edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2) ∧
      Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  let R (d : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :=
    (G.edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2 ∧
    (1-d) * scale ρ * ((n : ℝ) * √(n : ℝ)) ≤ energy G
  obtain ⟨d,_,hd,he⟩ := diagonal_tolerance (fun δ n => ∃ G, R δ n G) h
  have hc (n : ℕ) : ∃ G, (∃ G, R (d n) n G) → R (d n) n G := by
    by_cases hp : ∃ G, R (d n) n G
    · exact ⟨hp.choose,fun _ => hp.choose_spec⟩
    · exact ⟨⊥,fun hf => (hp hf).elim⟩
  choose G hG using hc
  have hs : ∀ᶠ n in atTop, R (d n) n (G n) := he.mono fun n H => hG n H
  refine ⟨G, hs.mono fun _ a => a.1, ?_⟩
  have hv : 0 < scale ρ := Real.sqrt_pos_of_pos (mul_pos hρ (sub_pos.mpr hρ'))
  have ht : Tendsto (fun n : ℕ => ρ / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hhi := (ht.div_const (scale ρ)).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_zero] at hlo
  rw [zero_div,zero_add] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with n hg hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_assoc] using hg.2
  · filter_upwards [hs, eventually_gt_atTop (0 : ℕ)] with n hg hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr := Real.sqrt_pos_of_pos hp
    apply (div_le_iff₀ (by positivity)).mpr
    apply (upper _ hg.1).trans_eq
    change _ = (ρ / √(n : ℝ) / scale ρ + 1) * _
    field_simp

end FlatSpectrum
