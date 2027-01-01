module

public import FlatSpectrum.PrimeFourier
public import FlatSpectrum.Gram

/-! The extremal quantity for symmetric punctured subsets of prime cyclic groups. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace FlatSpectrum

/-- Infimum of all common nonnegative bounds, used on admissible pairs.
For p an odd prime and k even below p this is the minimum of finitely many peaks. -/
def cyclicMin (p k : ℕ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∃ S : Finset (ZMod p), FourierSet p k L S}

def traceScale (p k : ℕ) : ℝ :=
  √((k : ℝ) * ((p : ℝ) - k) / ((p : ℝ) - 1))

variable {p k : ℕ}

theorem FourierSet.trace_le {L : ℝ} {S : Finset (ZMod p)} (hS : FourierSet p k L S)
    (hp : p.Prime) (hk : 0 < k) (hlt : k < p) : traceScale p k ≤ L := by
  let : Fact p.Prime := ⟨hp⟩
  let r : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hS.card])).symm
  let z (i : Fin k) : ℂ := ZMod.stdAddChar (r i).val
  have hb (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ p-1) : ‖∑ i, z i ^ j‖ ≤ L := by
    have ha : (j : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hj (by omega) ((ZMod.natCast_eq_zero_iff j p).mp h)
    have hs : ∑ i, z i ^ j = ∑ x ∈ S, rootPhase ((j : ZMod p) * x) := by
      rw [← sum_coe_sort S]
      apply Fintype.sum_equiv r
      intro i
      rw [rootPhase_eq, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [hs]
    exact hS.bound _ ha
  have hl := (norm_nonneg _).trans (hS.bound 1 one_ne_zero)
  have hh := power_lower (m := p-1) (by omega) hk (by omega) z
    (fun _ => (Gauss.standard_phase p).unit _) hl hb
  rw [Nat.cast_sub hp.pos,Nat.cast_one] at hh
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hne := (sub_pos.mpr hp').ne'
  unfold traceScale
  convert hh using 2
  field_simp
  ring

theorem cyclicMin_bounds {L : ℝ} {S : Finset (ZMod p)} (hS : FourierSet p k L S)
    (hp : p.Prime) (hk : 0 < k) (hlt : k < p) :
    traceScale p k ≤ cyclicMin p k ∧ cyclicMin p k ≤ L := by
  let limits := {c : ℝ | 0 ≤ c ∧ ∃ S : Finset (ZMod p), FourierSet p k c S}
  have hmem : L ∈ limits :=
    ⟨(Real.sqrt_nonneg _).trans (hS.trace_le hp hk hlt),S,hS⟩
  refine ⟨le_csInf (show limits.Nonempty from ⟨L,hmem⟩) ?_,
    csInf_le (show BddBelow limits from ⟨0,fun _ ha => ha.1⟩) hmem⟩
  rintro c ⟨_,T,hT⟩
  exact hT.trace_le hp hk hlt

/-- Since there are finitely many candidate sets, the infimum is attained
whenever the set of admissible witnesses is nonempty. -/
theorem FourierSet.attained {L : ℝ} {S : Finset (ZMod p)} (hS : FourierSet p k L S)
    (hp : p.Prime) : ∃ T : Finset (ZMod p), FourierSet p k (cyclicMin p k) T := by
  let : Fact p.Prime := ⟨hp⟩
  let A := univ.filter (fun T : Finset (ZMod p) => ∃ u : ℝ, FourierSet p k u T)
  let peak (T : Finset (ZMod p)) :=
    ⨆ a : ZMod p, if a = 0 then (0 : ℝ) else ‖∑ x ∈ T, rootPhase (a*x)‖
  obtain ⟨T,hT,hmin⟩ := exists_min_image A peak
    ⟨S,mem_filter.mpr ⟨mem_univ _,L,hS⟩⟩
  obtain ⟨M,hM⟩ := (mem_filter.mp hT).2
  have hle : peak T ≤ cyclicMin p k := by
    apply le_csInf
    · exact ⟨L,(norm_nonneg _).trans (hS.bound 1 one_ne_zero),S,hS⟩
    · rintro c ⟨hc,U,hU⟩
      refine (hmin U (mem_filter.mpr ⟨mem_univ _,c,hU⟩)).trans ?_
      refine ciSup_le fun a => ?_
      split
      · exact hc
      · exact hU.bound _ ‹_›
  refine ⟨T,hM.card,hM.zero,hM.symm,fun a ha => le_trans ?_ hle⟩
  apply le_ciSup_of_le (Finite.bddAbove_range _) a
  simp [ha]

variable {ρ : ℝ} {q d : ℕ → ℕ}

theorem traceScale_limit (hq : Tendsto q atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / q n) atTop (𝓝 ρ)) :
    Tendsto (fun n => traceScale (q n) (d n) / √(q n : ℝ)) atTop (𝓝 (scale ρ)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hq
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).sub ht.inv_tendsto_atTop
  rw [sub_zero] at hi
  have hx := ((hd.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hd)).div hi one_ne_zero).sqrt
  rw [div_one] at hx
  apply hx.congr'
  filter_upwards [hq.eventually (eventually_gt_atTop 1)] with n hn
  have hm : 1 < (q n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (q n : ℝ) := by linarith
  simp only [Pi.div_apply,Pi.inv_apply,Function.comp_apply,traceScale, ← Real.sqrt_div' _ hp.le]
  congr 1
  rw [show 1 - (q n : ℝ)⁻¹ = ((q n : ℝ) - 1) / q n by field_simp]
  have hne := (sub_pos.mpr hm).ne'
  field_simp

/-- The minimum nonconstant Fourier peak, relative to the Parseval bound. -/
theorem cyclic_min_asymptotic (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (q k : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    Tendsto (fun n => cyclicMin (q n) (k n) / traceScale (q n) (k n))
      atTop (𝓝 1) := by
  obtain ⟨L,hL,hS⟩ := primeFourier external hρ hρ' q k hq hadm hk
  have ht := traceScale_limit hq hk
  have hb : ∀ᶠ n in atTop, traceScale (q n) (k n) ≤ cyclicMin (q n) (k n) ∧
      cyclicMin (q n) (k n) ≤ L n := by
    filter_upwards [hadm,hS,hk.eventually (lt_mem_nhds hρ)] with n ha hs hp
    obtain ⟨S,hs⟩ := hs
    have hpos : 0 < (q n : ℝ) := Nat.cast_pos.mpr ha.1.pos
    exact cyclicMin_bounds hs ha.1 (Nat.cast_pos (α := ℝ) |>.mp
      (by simpa using (lt_div_iff₀ hpos).mp hp)) ha.2.1
  have hmid : Tendsto (fun n => cyclicMin (q n) (k n) / √(q n : ℝ)) atTop (𝓝 (scale ρ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hL
      (hb.mono fun _ h => div_le_div_of_nonneg_right h.1 (Real.sqrt_nonneg _))
      (hb.mono fun _ h => div_le_div_of_nonneg_right h.2 (Real.sqrt_nonneg _))
  have hs : 0 < scale ρ := Transfer.sigma_pos hρ hρ'
  have hfinal := hmid.div ht hs.ne'
  rw [div_self hs.ne'] at hfinal
  apply hfinal.congr'
  filter_upwards [hadm] with n ha
  exact div_div_div_cancel_right₀ (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ha.1.pos)).ne' _ _

/-- Minimizing sets exist eventually, with no free spectral majorant. -/
theorem prime_cyclic_sets (external : RojasLeon) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (q k : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (hadm : ∀ᶠ n in atTop, (q n).Prime ∧ k n < q n ∧ Even (k n))
    (hk : Tendsto (fun n => (k n : ℝ) / q n) atTop (𝓝 ρ)) :
    (∀ᶠ n in atTop, ∃ S : Finset (ZMod (q n)),
      FourierSet (q n) (k n) (cyclicMin (q n) (k n)) S) ∧
    Tendsto (fun n => cyclicMin (q n) (k n) / traceScale (q n) (k n))
      atTop (𝓝 1) := by
  refine ⟨?_,cyclic_min_asymptotic external hρ hρ' q k hq hadm hk⟩
  obtain ⟨L,_,hw⟩ := primeFourier external hρ hρ' q k hq hadm hk
  filter_upwards [hadm, hw] with n hn hs
  obtain ⟨S,hS⟩ := hs
  exact hS.attained hn.1

end FlatSpectrum
