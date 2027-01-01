module
public import FlatSpectrum.Harmonic
public import FlatSpectrum.Matching

/-! Simultaneous truncation of two absolutely summable Fourier series.
The finite set is chosen before the separating direction. Bounds for the
truncated series are uniform in the integer direction and circle point. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology ComplexConjugate
namespace FlatSpectrum.Matching
open Transfer (sigma sigma_pos)

variable {I M : Type*} [Fintype M]

def dot (ω v : M → ℤ) := ∑ i, ω i * v i

/-- The quantity evaluated on an integer one-parameter subgroup. -/
def series (w : I → M → ℤ) (a : I → ℂ) (v : M → ℤ) (z : ℂ) :=
  ∑' i, a i * z ^ dot (w i) v

theorem uniform_truncation {a : I → ℂ} (ha : Summable fun i => ‖a i‖)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ S : Finset I in atTop, ∀ j : I → ℤ, ∀ z : ℂ, ‖z‖ = 1 →
      ‖(∑ i ∈ S, a i * z ^ j i) - ∑' i, a i * z ^ j i‖ < r := by
  have hp := ha.hasSum
  change Tendsto (fun S : Finset I => ∑ i ∈ S, ‖a i‖) atTop (𝓝 (∑' i, ‖a i‖)) at hp
  filter_upwards [hp.eventually (lt_mem_nhds (sub_lt_self _ hr))] with S hS
  intro j z hz
  let b (i : I) := a i * z ^ j i
  have he (i : I) : ‖b i‖ = ‖a i‖ := by unfold b; rw [norm_mul,norm_zpow,hz,one_zpow,mul_one]
  have hb : Summable (fun i => ‖b i‖) := by simpa only [he] using ha
  change ‖(∑ i ∈ S, b i) - ∑' i, b i‖ < r
  rw [← hb.of_norm.sum_add_tsum_compl (s := S), sub_add_cancel_left, norm_neg]
  apply lt_of_le_of_lt (norm_tsum_le_tsum_norm (hb.subtype _))
  simp only [he]
  have hm := ha.sum_add_tsum_compl (s := S)
  linarith

/-- On a symmetric finite set the restricted polynomial is exactly real. -/
theorem real_section (w : I → M → ℤ) (a : I → ℂ) (opp : I → I)
    (ho : Function.Involutive opp) (hw : ∀ i, w (opp i) = -w i)
    (ha : ∀ i, a (opp i) = conj (a i)) (S : Finset I) (hs : ∀ i ∈ S, opp i ∈ S)
    (v : M → ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((∑ i ∈ S, a i * z ^ dot (w i) v).re : ℂ) = ∑ i ∈ S, a i * z ^ dot (w i) v := by
  rw [← Complex.conj_eq_iff_re,map_sum]
  apply sum_bij (fun i _ => opp i) hs (fun _ _ _ _ he => ho.injective he)
    (fun i hi => ⟨opp i,hs i hi, ho i⟩)
  intro i _
  rw [ha,hw,map_mul,map_zpow₀, ← Complex.inv_eq_conj hz]
  simp [dot]

/-- A finite symmetric family with the exact inequalities needed for §4. -/
def FinitePair (ρ δ : ℝ) : Prop :=
  ∃ (d D : ℕ) (j : Fin d → ℤ) (f g : Fin d → ℂ) (opp : Fin d → Fin d),
    Function.Injective j ∧ (∀ i, j i ≠ 0) ∧ (∀ i, |j i| ≤ D) ∧
    (∀ i, j (opp i) = -j i ∧ f (opp i) = conj (f i) ∧ g (opp i) = conj (g i)) ∧
    1 - δ ≤ ∑ i, ‖f i‖^2 ∧ (∑ i, |‖f i‖ - ‖g i‖|) ≤ δ ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      (∃ r : ℝ, (r : ℂ) = ∑ i, f i * z ^ (j i) ∧
        -(1+δ)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+δ)*((1-ρ)/sigma ρ)) ∧
      ‖∑ i, g i * z ^ (j i)‖ ≤ 1+δ

theorem reindex_pair {ρ δ : ℝ} (S : Finset I) (j : I → ℤ) (f g : I → ℂ) (opp : I → I)
    (hj : Set.InjOn j S) (h0 : ∀ i ∈ S, j i ≠ 0)
    (ho : ∀ i ∈ S, opp i ∈ S ∧ j (opp i) = -j i ∧
      f (opp i) = conj (f i) ∧ g (opp i) = conj (g i))
    (hf : 1-δ ≤ ∑ i ∈ S, ‖f i‖^2)
    (hc : (∑ i ∈ S, |‖f i‖ - ‖g i‖|) ≤ δ)
    (hr : ∀ z : ℂ, ‖z‖ = 1 →
      (∃ r : ℝ, (r : ℂ) = ∑ i ∈ S, f i * z ^ j i ∧
        -(1+δ)*(ρ/sigma ρ) ≤ r ∧ r ≤ (1+δ)*((1-ρ)/sigma ρ)) ∧
      ‖∑ i ∈ S, g i * z ^ j i‖ ≤ 1+δ) : FinitePair ρ δ := by
  let e := (Fintype.equivFin ↥S).symm
  let oi (i : Fin (Fintype.card ↥S)) : ↥S := ⟨opp (e i), (ho _ (e i).property).1⟩
  let D := ∑ i ∈ S, (j i).natAbs
  have heq {R : Type} [AddCommMonoid R] (u : I → R) : ∑ i, u (e i) = ∑ i ∈ S, u i := by
    rw [Equiv.sum_comp e (fun x => u (x : I))]
    exact (sum_subtype S (fun i => Iff.rfl) u).symm
  refine ⟨_,D,fun i => j (e i),fun i => f (e i),fun i => g (e i),
    fun i => e.symm (oi i), ?_,fun i => h0 _ (e i).property,?_,?_,?_,?_,?_⟩
  · exact fun i l h => e.injective (Subtype.ext (hj (e i).property (e l).property h))
  · intro i
    rw [← Int.natCast_natAbs]
    exact_mod_cast single_le_sum (f := fun t => (j t).natAbs) (fun _ _ => Nat.zero_le _)
      (e i).property
  · intro i
    simp only [e.apply_symm_apply]
    exact (ho _ (e i).property).2
  · exact hf.trans_eq (heq (fun i => ‖f i‖^2)).symm
  · exact (heq (fun i => |‖f i‖ - ‖g i‖|)).trans_le hc
  · intro z hz
    simp only [heq (fun i => f i * z ^ j i), heq (fun i => g i * z ^ j i)]
    exact hr z hz

/-- The Fourier series need only be controlled on one-parameter subgroups.
All hypotheses concern the untruncated family. The definition allows
nonrectangular countable frequency supports. -/
structure SeriesPair (ρ δ : ℝ) (w : I → M → ℤ) (f g : I → ℂ) (opp : I → I) : Prop where
  injective : Function.Injective w
  nonzero : ∀ i, w i ≠ 0
  involutive : Function.Involutive opp
  opposite : ∀ i, w (opp i) = -w i
  conjF : ∀ i, f (opp i) = conj (f i)
  conjG : ∀ i, g (opp i) = conj (g i)
  sumF : Summable (fun i => ‖f i‖)
  sumG : Summable (fun i => ‖g i‖)
  energy : 1 - δ < ∑' i, ‖f i‖^2
  gap : (∑' i, |‖f i‖ - ‖g i‖|) ≤ δ
  bound : ∀ (v : M → ℤ) (z : ℂ), ‖z‖ = 1 →
    -(1+δ)*(ρ/sigma ρ) ≤ (series w f v z).re ∧
    (series w f v z).re ≤ (1+δ)*((1-ρ)/sigma ρ) ∧
    ‖series w g v z‖ ≤ 1+δ

/-- A simultaneous truncation and one-dimensional restriction. Both the
error and the band choices are uniform before choosing the projection. -/
theorem SeriesPair.truncate {ρ δ ε : ℝ} {w : I → M → ℤ} {f g : I → ℂ} {opp : I → I}
    (h : SeriesPair ρ δ w f g opp)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hδε : δ < ε) (hε : ε < 1) : FinitePair ρ ε := by
  have hs := sigma_pos hρ hρ'
  have hp := sub_pos.mpr hδε
  have h1 := mul_pos hp (div_pos hρ hs)
  have h2 := mul_pos hp (div_pos (sub_pos.mpr hρ') hs)
  have hsq : Summable (fun i => ‖f i‖^2) := by
    by_contra H
    have hh := h.energy
    rw [tsum_eq_zero_of_not_summable H] at hh
    linarith
  have hgap : Summable (fun i => |‖f i‖ - ‖g i‖|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (h.sumF.add h.sumG)
    intro i
    simpa using abs_sub (‖f i‖) (‖g i‖)
  have hlarge : ∀ᶠ S : Finset I in atTop, 1-δ < ∑ i ∈ S, ‖f i‖ ^ 2 :=
    hsq.hasSum.eventually (lt_mem_nhds h.energy)
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (hlarge.and ((uniform_truncation h.sumF (lt_min h1 h2)).and
      (uniform_truncation h.sumG hp)))
  let T := S ∪ S.image opp
  obtain ⟨hE,hF,hG⟩ := hS T subset_union_left
  have ht (i) (hi : i ∈ T) : opp i ∈ T := by
    rcases mem_union.mp hi with h'|h'
    · exact mem_union_right _ (mem_image_of_mem _ h')
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    rw [h.involutive j]
    exact mem_union_left _ hj
  obtain ⟨v,hv⟩ := exists_separating_direction (insert 0 (T.image w))
  let j (i : I) := dot (w i) v
  have mem (i) (hi : i ∈ T) : w i ∈ insert 0 (T.image w) :=
    mem_insert_of_mem (mem_image_of_mem _ hi)
  apply reindex_pair T j f g opp
  · exact fun a ha b hb he => h.injective (hv (mem a ha) (mem b hb) he)
  · intro i hi he
    apply h.nonzero i
    apply hv (mem i hi) (mem_insert_self _ _)
    simpa [j,dot] using he
  · intro i hi
    exact ⟨ht i hi, by simp [j,dot,h.opposite], h.conjF i,h.conjG i⟩
  · linarith
  · exact (hgap.sum_le_tsum T (fun _ _ => abs_nonneg _)).trans (h.gap.trans hδε.le)
  · intro z hz
    obtain ⟨hl,hu,hb⟩ := h.bound v z hz
    have hft := hF j z hz
    have hgt := hG j z hz
    change ‖(∑ i ∈ T, f i * z ^ j i) - series w f v z‖ < _ at hft
    change ‖(∑ i ∈ T, g i * z ^ j i) - series w g v z‖ < _ at hgt
    have hreal := real_section w f opp h.involutive h.opposite h.conjF T ht v hz
    have hr := (Complex.abs_re_le_norm _).trans_lt hft
    rw [Complex.sub_re] at hr
    obtain ⟨hl', hu'⟩ := abs_lt.mp hr
    refine ⟨⟨(∑ i ∈ T, f i * z ^ j i).re,hreal,?_,?_⟩,?_⟩
    · linarith only [hl,hl', min_le_left ((ε - δ) * (ρ / sigma ρ)) ((ε - δ) * ((1 - ρ) / sigma ρ))]
    · linarith only [hu,hu', min_le_right ((ε - δ) * (ρ / sigma ρ)) ((ε - δ) * ((1 - ρ) / sigma ρ))]
    · exact (norm_le_norm_sub_add _ (series w g v z)).trans (by linarith)

theorem matching_of_series {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hs : ∀ δ : ℝ, 0 < δ → δ < 1/4 →
      ∃ (I : Type) (m : ℕ) (w : I → Fin m → ℤ) (f g : I → ℂ) (opp : I → I),
        SeriesPair ρ δ w f g opp) : MatchingInput ρ := by
  intro ε hε he
  obtain ⟨I,m,w,f,g,opp,h⟩ := hs (ε/2) (by linarith) (by linarith)
  exact h.truncate hρ hρ' (by linarith) (by linarith)

end FlatSpectrum.Matching
