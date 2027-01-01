module

public import FlatSpectrum.Dual
public import FlatSpectrum.Trim
public import FlatSpectrum.Compress
public import FlatSpectrum.Transfer

/-! Short route to the energy bound. Use a slightly larger fractional circulant, compress
to n vertices, threshold, and delete edges. The trace dual inequality is
applied directly to the resulting simple graph, with no degree repair. -/

@[expose] public section
noncomputable section
open Matrix Filter Topology
open scoped Classical
namespace FlatSpectrum

variable {n q : ℕ} {ρ : ℝ}

theorem compressed_energy (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hn : n ≤ q) (B : Mat q) (hs : B.IsSymm)
    (hb : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1)
    (hm : total B = ρ * (q : ℝ)^2)
    {v L : ℝ} (hv : varianceSum B ≤ v * (q : ℝ)^2)
    (hop : spectralNorm (fluct ρ B) ≤ L) :
    ∃ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) ≤ ρ*(n : ℝ)^2/2 ∧
      ρ*(1-ρ)*(n : ℝ)^2 - 2*((q : ℝ)^2-(n : ℝ)^2) -
        5*v*(q : ℝ)^2 - 2*n - 2 ≤ L * energy G := by
  let U := restrictMat hn B
  have hu := restrictMat_unit hn B hb
  have hle : total U ≤ total B := restrictMat_sum_le hn B fun i j => (hb i j).1
  have hloss : total B - total U ≤ (q : ℝ)^2 - (n : ℝ)^2 := restrictMat_loss hn B hb
  have hv' : varianceSum U ≤ v * (q : ℝ)^2 := (restrictMat_variance hn B hb).trans hv
  have hg : 0 ≤ (q : ℝ)^2 - (n : ℝ)^2 := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) 2)
  have hd : |total U - ρ*(n : ℝ)^2| ≤ (q : ℝ)^2 - (n : ℝ)^2 := by
    apply abs_le.mpr
    constructor
    · linarith only [hm, hloss, mul_nonneg hρ.le hg]
    · linarith only [hm, hle, mul_nonneg (sub_nonneg.mpr hρ'.le) hg]
  obtain ⟨G,hcard,he⟩ := trim_to_budget U ρ (hs.submatrix _) hu hρ.le
  have hnrm : spectralNorm (fluct ρ U) ≤ L :=
    (restrictMat_norm hn (fluct ρ B)).trans hop
  refine ⟨G,hcard,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hnrm
    (show 0 ≤ energy G from Finset.sum_nonneg fun _ _ => abs_nonneg _))
  apply le_trans _ (energy_comparison G U ρ hu ⟨hρ.le,hρ'.le⟩)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 (sub_nonneg.mpr hρ'.le)
  change _ ≤ 4 * varianceSum U + 2 * (n : ℝ) + |total U - ρ * (n : ℝ)^2| + 2 at he
  linarith only [hl, hv', he, hd, mul_nonneg hρ.le hg]

/-- Choose a single vanishing tolerance without interchanging the limits.
Only one eventual statement for each *fixed* precision is needed. -/
theorem diagonal_tolerance (P : ℝ → ℕ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, P δ n) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P (d n) n := by
  let a (m : ℕ) : ℝ := 1 / (m+1 : ℝ)
  have ha (m : ℕ) : 0 < a m := by unfold a; positivity
  let t (n : ℕ) := Nat.findGreatest (fun m => P (a m) n) n
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m, h (a m) (ha m)] with n hn hp
    exact Nat.le_findGreatest (P := fun j => P (a j) n) hn hp
  refine ⟨a ∘ t, fun n => ha _, tendsto_one_div_add_atTop_nhds_zero_nat.comp ht, ?_⟩
  filter_upwards [h (a 0) (ha 0)] with n hp
  exact Nat.findGreatest_spec (P := fun j => P (a j) n) (Nat.zero_le n) hp

def amp (ρ δ : ℝ) := (1 + 3 * δ) / (1 + δ) * scale ρ

def margin (ρ v r m : ℝ) :=
  ρ * (1-ρ) - 2 * (r^2-1) - 5*v*r^2 - 2*m - 2*m^2

theorem finite_target {E a v b : ℝ} (hn : 0 < n) (hq : 0 < q) (ha : 0 < a)
    (h : ρ*(1-ρ)*(n : ℝ)^2 - 2*((q : ℝ)^2-(n : ℝ)^2) -
        5*v*(q : ℝ)^2 - 2*n - 2 ≤ a*√(q : ℝ)*E)
    (hcmp : a * √((q : ℝ)/n) * b ≤ margin ρ v ((q : ℝ)/n) (1/n)) :
    b * ((n : ℝ) * √(n : ℝ)) ≤ E := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hstep := mul_le_mul_of_nonneg_right hcmp (sq_nonneg (n : ℝ))
  apply le_of_mul_le_mul_left _ (mul_pos ha (Real.sqrt_pos_of_pos hq'))
  apply le_trans _ h
  rw [Real.sqrt_div hq'.le] at hstep
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos hp
  have ha1 : a * √(q : ℝ) * (b * ((n : ℝ) * √(n : ℝ))) =
      a * (√(q : ℝ) / √(n : ℝ)) * b * (n : ℝ)^2 := by
    field_simp
    rw [Real.sq_sqrt hp.le]
  rw [ha1]
  apply hstep.trans_eq
  unfold margin
  field_simp

theorem scalar_margin {d : ℕ → ℝ} {Q : ℕ → ℕ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hd : Tendsto d atTop (𝓝 0))
    (hq : Tendsto Q atTop atTop)
    (hr : Tendsto (fun n => (Q n : ℝ) / n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, amp ρ (d n) * √((Q n : ℝ)/n) * ((1-ε) * scale ρ) <
      margin ρ (Transfer.varianceBound ρ (d n) (Q n)) ((Q n : ℝ)/n) (1/n) := by
  have ha : Tendsto (fun n => amp ρ (d n)) atTop (𝓝 (scale ρ)) := by
    simpa [amp] using (((tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_mul 3)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hd) (by norm_num)).mul_const (scale ρ)
  have hq0 : Tendsto (fun n => (Q n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have hm := ho.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv : Tendsto (fun n => Transfer.varianceBound ρ (d n) (Q n)) atTop (𝓝 0) := by
    simpa [Transfer.varianceBound] using
      (ho.sub (((ho.sub hq0).mul (ho.sub hd)).div ((ho.add hd).pow 2)
        (by norm_num))).const_mul (Transfer.sigma ρ ^ 2)
  have hb : Tendsto (fun n => margin ρ (Transfer.varianceBound ρ (d n) (Q n))
      ((Q n : ℝ)/n) (1/n)) atTop (𝓝 (ρ*(1-ρ))) := by
    simpa [margin] using
      (((((tendsto_const_nhds (x := ρ*(1-ρ))).sub (((hr.pow 2).sub ho).const_mul 2)).sub
        ((hv.const_mul 5).mul (hr.pow 2))).sub (hm.const_mul 2)).sub ((hm.pow 2).const_mul 2))
  apply ((ha.mul hr.sqrt).mul_const ((1-ε) * scale ρ)).eventually_lt hb
  have hpos := mul_pos hρ (sub_pos.mpr hρ')
  rw [Real.sqrt_one, mul_one, mul_left_comm, ← sq, scale, Real.sq_sqrt hpos.le]
  exact mul_lt_of_lt_one_left hpos (by linarith)

end FlatSpectrum
