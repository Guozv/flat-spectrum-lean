module

public import FlatSpectrum.Graph
public import FlatSpectrum.Limits
public import FlatSpectrum.Repair

/-! The analytic conclusion of Theorem 1 and its implication for §5.
The graph-existence statements below are propositions, never axioms.
In particular the construction is an explicit input to the reductions. -/
@[expose] public section
noncomputable section
open Filter Topology Asymptotics Matrix
open scoped Classical
namespace FlatSpectrum

abbrev GraphSeq := (n : ℕ) → SimpleGraph (Fin n)
def scale (ρ : ℝ) := Real.sqrt (ρ * (1 - ρ))

/-- A spectral *upper* bound suffices. No lower estimate or simplicity of
the principal eigenvalue has to be supplied by the construction. -/
theorem regular_energy_limit {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (G : GraphSeq) {k : ℕ → ℕ} {L : ℕ → ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ))
    (hr : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n))
    (hc : ∀ᶠ n in atTop, lambdaStar (G n) (k n) ≤ L n)
    (hL : Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ))) :
    Tendsto (fun n => energy (G n) / ((n : ℝ) * √(n : ℝ))) atTop (𝓝 (scale ρ)) ∧
    Tendsto (fun n => energy (G n) / (scale ρ * ((n : ℝ) * √(n : ℝ)))) atTop (𝓝 1) := by
  have hb := (hr.and (hc.and (eventually_gt_atTop 0))).mono
    (fun n h => regular_bounds (G n) h.1 h.2.2 h.2.1)
  exact ⟨energy_limit hρ hρ' hk hL (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1),
    energy_ratio_limit hρ hρ' hk hL (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1)⟩

/-- The existence part of Theorem 1, with all sequence quantifiers. -/
def FlatExistence (ρ : ℝ) : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, k n < n ∧ Even (n * k n)) →
    Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ) →
    ∃ (G : GraphSeq) (L : ℕ → ℝ),
      (∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n) ∧ lambdaStar (G n) (k n) ≤ L n) ∧
      Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ))

/-- The conclusion with an edge budget as in §5. -/
def EnergyBudget (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    (G.edgeFinset.card : ℝ) ≤ ρ * (n : ℝ)^2 / 2 ∧
    (1 - ε) * scale ρ * ((n : ℝ) * √(n : ℝ)) ≤ energy G

theorem budget_of_flat_existence {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (exists_flat : FlatExistence ρ) : EnergyBudget ρ := by
  have hd := budgetDegree_limit hρ
  obtain ⟨G,L,hG,hL⟩ := exists_flat (budgetDegree ρ)
    ((eventually_gt_atTop 0).mono fun n hn =>
      ⟨budgetDegree_lt hρ hρ' hn, budgetDegree_even ρ n⟩) hd
  have he := (regular_energy_limit hρ hρ' G hd (hG.mono fun _ h => h.1)
    (hG.mono fun _ h => h.2) hL).1
  intro ε hε
  filter_upwards [hG, energy_eventually_ge hρ hρ' hε he] with n hr hl
  exact ⟨G n, edge_budget (G n) hr.1 (budgetDegree_le hρ n), hl⟩

theorem one_sixth_of_flat_existence (h : FlatExistence (1/6)) : EnergyBudget (1/6) :=
  budget_of_flat_existence (by norm_num) (by norm_num) h

theorem spectral_triangle {n : ℕ} (A B : Mat n) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  unfold spectralNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

theorem centered_cost {n k : ℕ} (A B : Mat n) :
    spectralNorm (center k A) ≤ spectralNorm (center k B) + spectralNorm (A - B) := by
  have he : center k A = center k B + (A - B) := by unfold center; abel
  rw [he]
  exact spectral_triangle _ _

def degreeError (G : GraphSeq) (k : ℕ → ℕ) (n : ℕ) (i : Fin n) : ℝ :=
  |((G n).degree i : ℝ) - k n|

/-- The full conclusion of Lemma 5 in sequence form. It does not ask
for an exactly regular graph. L is an upper bound, not the actual norm. -/
def PreliminaryInput (ρ : ℝ) : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, k n < n ∧ Even (n * k n)) →
    Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ) →
    ∃ (G₀ : GraphSeq) (L : ℕ → ℝ),
      Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale ρ)) ∧
      ((fun n => ∑ i, degreeError G₀ k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2)) ∧
      ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ L n

/-- The combinatorial ingredient of Lemma 6. It applies to an arbitrary
suitable input graph sequence, without a prescribed bound on the final
operator norm. The change log records the local guards on the construction. -/
def PathInput (ρ : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (G₀ : GraphSeq), (∀ᶠ n in atTop, k n < n ∧ Even (n * k n)) →
    Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ) →
    ((fun n => ∑ i, degreeError G₀ k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2)) →
    (∃ C : ℝ, ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ C * √(n : ℝ)) →
    ∃ G : GraphSeq, ∀ᶠ n in atTop, (G n).IsRegularOfDegree (k n) ∧
      Nonempty (Repair.ChangeLog ((G n).adjMatrix ℝ) ((G₀ n).adjMatrix ℝ)
        (degreeError G₀ k n) (Repair.budget (degreeError G₀ k n)))

theorem flat_of_preliminary_and_paths {ρ : ℝ}
    (pre : PreliminaryInput ρ) (paths : PathInput ρ) : FlatExistence ρ := by
  intro k hpar hk
  obtain ⟨G₀,L,hL,hsmall,hpre⟩ := pre k hpar hk
  have hbig : ∃ C : ℝ, ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ C * √(n : ℝ) := by
    refine ⟨scale ρ + 1, ?_⟩
    have hlt := hL.eventually (gt_mem_nhds (lt_add_one (scale ρ)))
    filter_upwards [eventually_gt_atTop (0 : ℕ), hpre, hlt] with n hn hc h
    exact hc.trans ((div_lt_iff₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn))).mp h).le
  obtain ⟨G,hg⟩ := paths k G₀ hpar hk hsmall hbig
  have hev := hpre.and hg
  let cost (n : ℕ) := spectralNorm ((G n).adjMatrix ℝ - (G₀ n).adjMatrix ℝ)
  have hcost : Tendsto (fun n => cost n / √(n : ℝ)) atTop (𝓝 0) :=
    (Repair.repair_littleO (fun n => (G n).adjMatrix ℝ) (fun n => (G₀ n).adjMatrix ℝ)
      (degreeError G₀ k) hsmall (hev.mono fun _ hn => hn.2.2)).tendsto_div_nhds_zero
  refine ⟨G, fun n => L n + cost n, ?_, ?_⟩
  · filter_upwards [hev] with n hn
    exact ⟨hn.2.1, (centered_cost (k := k n) ((G n).adjMatrix ℝ)
      ((G₀ n).adjMatrix ℝ)).trans (add_le_add_left hn.1 _)⟩
  · simpa only [add_div, add_zero] using hL.add hcost

end FlatSpectrum
