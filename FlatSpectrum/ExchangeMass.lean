module

public import FlatSpectrum.ChirpWindow

/-!
# Energy and magnitude error for the exchanged intervals

Each pair of positive modes has an integer time-frequency index. We sum
the exact block energies and the absolute magnitude errors over all pairs.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Finset
open scoped Topology

namespace FlatSpectrum.Matching

variable {A B : Type*}

/-- The left block uses the squared magnitude of the right coefficient for its length. -/
def leftCoeff (χ : ℝ → ℝ) (u : A → ℂ) (v : B → ℂ) (t : B → ℝ)
    (d : A → B → ℝ) (N : ℕ) (i : (A × B) × ℤ) : ℂ :=
  chirpCoeff (fun x => χ x) (u i.1.1) (2 * ‖v i.1.2‖ ^ 2)
    (t i.1.2) (N * d i.1.1 i.1.2) i.2

/-- The right block uses the same bandwidth with the interval lengths exchanged. -/
def rightCoeff (χ : ℝ → ℝ) (u : A → ℂ) (v : B → ℂ) (z : A → ℝ)
    (d : A → B → ℝ) (N : ℕ) (i : (A × B) × ℤ) : ℂ :=
  chirpCoeff (fun x => χ x) (v i.1.2) (2 * ‖u i.1.1‖ ^ 2)
    (z i.1.1) (N * d i.1.1 i.1.2) i.2

variable [Fintype A] [Fintype B]
variable {χ : ℝ → ℝ} {u : A → ℂ} {v : B → ℂ} {t : B → ℝ} {z : A → ℝ} {d : A → B → ℝ}

theorem summable_leftCoeff (hχ : ChirpWindow χ) (hv : ∀ b, v b ≠ 0) (N : ℕ) :
    Summable (fun i => ‖leftCoeff χ u v t d N i‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun p => ?_, (hasSum_fintype _).summable⟩
  exact hχ.summable (u p.1) (show 0 < 2 * ‖v p.2‖ ^ 2 by
    have := hv p.2
    positivity) (t p.2) (N * d p.1 p.2)

theorem summable_rightCoeff (hχ : ChirpWindow χ) (hu : ∀ a, u a ≠ 0) (N : ℕ) :
    Summable (fun i => ‖rightCoeff χ u v z d N i‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun p => ?_, (hasSum_fintype _).summable⟩
  exact hχ.summable (v p.2) (show 0 < 2 * ‖u p.1‖ ^ 2 by
    have := hu p.1
    positivity) (z p.1) (N * d p.1 p.2)

/-- Restoring the negative modes doubles the energy of the positive ones. -/
theorem leftCoeff_energy (hχ : ChirpWindow χ) (hv : ∀ b, v b ≠ 0)
    (hu' : ∑ a, 2 * ‖u a‖ ^ 2 = 1) (hv' : ∑ b, 2 * ‖v b‖ ^ 2 = 1)
    (ht : ∀ b, 0 ≤ t b ∧ t b + 2 * ‖v b‖ ^ 2 ≤ 1) (N : ℕ) :
    Summable (fun i => ‖leftCoeff χ u v t d N i‖ ^ 2) ∧
      2 * (∑' i, ‖leftCoeff χ u v t d N i‖ ^ 2) = ∫ x, χ x ^ 2 := by
  have h (p : A × B) :
      HasSum (fun k => ‖leftCoeff χ u v t d N (p, k)‖ ^ 2)
        (‖u p.1‖ ^ 2 * (2 * ‖v p.2‖ ^ 2) * ∫ x, χ x ^ 2) :=
    hχ.energy (u p.1) (by have := hv p.2; positivity)
      (ht p.2).1 (ht p.2).2 (N * d p.1 p.2)
  have hs : Summable (fun i => ‖leftCoeff χ u v t d N i‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun p => (h p).summable, (hasSum_fintype _).summable⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, tsum_fintype]
  simp_rw [(h _).tsum_eq, Fintype.sum_prod_type, ← sum_mul]
  have hv'' : ∑ b, ‖v b‖ ^ 2 = 1 / 2 := by rw [← mul_sum] at hv'; linarith
  simp_rw [← mul_sum, hv'', show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one]
  rw [← mul_assoc, mul_sum, hu', one_mul]

theorem summable_exchange_gap (hχ : ChirpWindow χ)
    (hu : ∀ a, u a ≠ 0) (hv : ∀ b, v b ≠ 0) (N : ℕ) :
    Summable (fun i => |‖leftCoeff χ u v t d N i‖ - ‖rightCoeff χ u v z d N i‖|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _
    ((summable_leftCoeff (u := u) (t := t) (d := d) hχ hv N).add
      (summable_rightCoeff (v := v) (z := z) (d := d) hχ hu N))
  intro i
  simpa using abs_sub (‖leftCoeff χ u v t d N i‖) (‖rightCoeff χ u v z d N i‖)

/-- The gap of the complete exchanged spectrum tends to zero. -/
theorem tendsto_exchange_gap (hχ : ChirpWindow χ)
    (hu : ∀ a, u a ≠ 0) (hv : ∀ b, v b ≠ 0) (hd : ∀ a b, d a b ≠ 0) :
    Tendsto (fun N => ∑' i, |‖leftCoeff χ u v t d N i‖ - ‖rightCoeff χ u v z d N i‖|)
      atTop (𝓝 0) := by
  let g (p : A × B) (N : ℕ) := ∑' k, |‖leftCoeff χ u v t d N (p,k)‖ -
    ‖rightCoeff χ u v z d N (p,k)‖|
  have h (p : A × B) : Tendsto (g p) atTop (𝓝 0) :=
    (chirpCoeff_match (fun x => χ x) hχ.complexCompact hχ.complexSmooth
      (hu p.1) (hv p.2) (t p.2) (z p.1) (hd p.1 p.2)).2
  have hsum := tendsto_finsetSum (f := g) (a := fun _ => (0 : ℝ)) univ (fun p _ => h p)
  rw [sum_const_zero] at hsum
  apply hsum.congr'
  filter_upwards with N
  rw [(summable_exchange_gap (t := t) (z := z) (d := d) hχ hu hv N).tsum_prod, tsum_fintype]

/-- Choose one value of N for both arrays and every pair of frequencies. -/
theorem exists_exchange_mass {δ : ℝ} (hδ : 0 < δ) (hχ : ChirpWindow χ)
    (hE : 1 - δ < ∫ x, χ x ^ 2)
    (hu : ∀ a, u a ≠ 0) (hv : ∀ b, v b ≠ 0)
    (hu' : ∑ a, 2 * ‖u a‖ ^ 2 = 1) (hv' : ∑ b, 2 * ‖v b‖ ^ 2 = 1)
    (ht : ∀ b, 0 ≤ t b ∧ t b + 2 * ‖v b‖ ^ 2 ≤ 1)
    (_hz : ∀ a, 0 ≤ z a ∧ z a + 2 * ‖u a‖ ^ 2 ≤ 1)
    (hd : ∀ a b, d a b ≠ 0) :
    ∃ N : ℕ,
      let f := leftCoeff χ u v t d N
      let g := rightCoeff χ u v z d N
      Summable (fun i => ‖f i‖) ∧ Summable (fun i => ‖g i‖) ∧
      Summable (fun i => ‖f i‖ ^ 2) ∧ 1 - δ < 2 * ∑' i, ‖f i‖ ^ 2 ∧
      Summable (fun i => |‖f i‖ - ‖g i‖|) ∧ 2 * (∑' i, |‖f i‖ - ‖g i‖|) ≤ δ := by
  have h := tendsto_exchange_gap (t := t) (z := z) hχ hu hv hd
  obtain ⟨N, hN⟩ := (h.eventually (gt_mem_nhds (half_pos hδ))).exists
  obtain ⟨he, hen⟩ := leftCoeff_energy (d := d) hχ hv hu' hv' ht N
  exact ⟨N, summable_leftCoeff hχ hv N, summable_rightCoeff hχ hu N, he,
    hE.trans_eq hen.symm, summable_exchange_gap hχ hu hv N, by linarith only [hN]⟩

end FlatSpectrum.Matching
