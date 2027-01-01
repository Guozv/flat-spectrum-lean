module

public import FlatSpectrum.Equidistribution
public import Mathlib.MeasureTheory.Group.Integral

/-! Lemma 3 with the paper's positive Gauss sums and the whole high-order
sample. The variable-characteristic theorem is an explicit parameter. -/
@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical
namespace FlatSpectrum.Gauss

variable {d : ℕ}

local instance (d : ℕ) : MeasurableSpace (Fin d → Circle) := borel _
local instance (d : ℕ) : BorelSpace (Fin d → Circle) := ⟨rfl⟩

theorem haarMean_neg (f : (Fin d → ℂ) → ℝ) :
    haarMean (fun x => f (-x)) = haarMean f := by
  let u : Fin d → Circle := fun _ => -1
  have hu (x : Fin d → Circle) : embed (u * x) = -embed x := by
    ext i : 1
    simp [embed,u]
  have h := integral_mul_left_eq_self
    (μ := (Measure.haarMeasure ⊤ : Measure (Fin d → Circle)))
    (fun x => f (embed x)) u
  simp only [hu] at h
  exact h

/-- Removing r points from a finite sample changes an average of
M-bounded values by at most 2 M r divided by the original size. -/
theorem average_remove {ι : Type} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} {M : ℝ} (h : t ⊆ s) (ht : 0 < t.card) (hb : ∀ i ∈ s, |f i| ≤ M) :
    |(∑ i ∈ t, f i) / (t.card : ℝ) - (∑ i ∈ s, f i) / (s.card : ℝ)| ≤
      2 * M * ((s \ t).card : ℝ) / s.card := by
  have hp : 0 < (t.card : ℝ) := Nat.cast_pos.mpr ht
  have hs : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (ht.trans_le (card_le_card h))
  let a := (∑ i ∈ t, f i) / (t.card : ℝ)
  have ha : |a| ≤ M := by
    unfold a
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact (abs_sum_le_sum_abs _ _).trans (by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul t (fun i => |f i|) M (fun i hi => hb i (h hi)))
  have he : a - (∑ i ∈ s, f i) / (s.card : ℝ) =
      (∑ i ∈ s \ t, (a - f i)) / (s.card : ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset h,
      Nat.cast_sub (card_le_card h), ← sum_sdiff h (f := f), sub_div' hs.ne']
    have hmul : a * (t.card : ℝ) = ∑ i ∈ t, f i := div_mul_cancel₀ _ hp.ne'
    congr 1
    linarith
  rw [he,abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_comm (2 * M), ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  have hi' := hb i (mem_sdiff.mp hi).1
  exact (abs_sub _ _).trans (by linarith)

/-- Positive sign in the manuscript, with coordinates numbered from 1 to d. -/
def phases {q : ℕ} [Fact q.Prime] (d : ℕ) (χ : Character q) (i : Fin d) : ℂ :=
  Transfer.gamma ZMod.stdAddChar (χ ^ (2 * (i.val + 1)) : Character q)

def sample (q d : ℕ) [Fact q.Prime] : Finset (Character q) := by
  let _ := Fintype.ofFinite (Character q)
  exact univ.filter fun χ => 4 * d < orderOf χ

/-- Lemma 3. For fixed d and any continuous real test on the ambient
complex space, the average over exactly the characters of order above 4d
converges to Haar probability on the product of d circles. -/
theorem high_order_equidistribution (external : RojasLeon) (hd : 0 < d)
    (f : (Fin d → ℂ) → ℝ) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], 0 < (sample q d).card ∧
      |(∑ χ ∈ sample q d, f (phases d χ)) / ((sample q d).card : ℝ) -
        haarMean f| < ε := by
  let e (i : Fin d) := 2 * (i.val + 1)
  let B := 4 * d
  have hp (i : Fin d) : 0 < e i := by unfold e; omega
  have hb (i : Fin d) : e i ≤ B := by unfold e B; omega
  have hi : Function.Injective e := by
    intro i j h
    apply Fin.ext
    unfold e at h
    omega
  let g (x : Fin d → ℂ) := f (-x)
  have hg : Continuous g := hf.comp continuous_neg
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hg.comp continuous_embed).continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * |M| * B.factorial / (ε/2))
  filter_upwards [external d hd e hp g hg (ε/2) (half_pos he),
    eventually_gt_atTop (N + 2 * B.factorial + B + 1)] with q hq hlarge
  intro hprime
  let _ := Fintype.ofFinite (Character q)
  have hcop (i : Fin d) : q.Coprime (e i) := by
    apply hprime.out.coprime_iff_not_dvd.mpr
    intro ht
    have := Nat.le_of_dvd (hp i) ht
    have := hb i
    omega
  let s := admissible q e
  let t := sample q d
  have hsub : t ⊆ s := by
    intro χ hχ
    have ho : B < orderOf χ := (mem_filter.mp hχ).2
    refine mem_filter.mpr ⟨mem_univ _,fun i hi' => ho.not_ge ?_⟩
    exact (Nat.le_of_dvd (hp i) (orderOf_dvd_iff_pow_eq_one.mpr hi')).trans (hb i)
  have hr : (s \ t).card ≤ B.factorial := by
    apply le_trans _ (card_small q B)
    apply card_le_card
    intro χ hχ
    refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun ht => ?_⟩
    exact (mem_sdiff.mp hχ).2 (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have hs : q - 1 ≤ s.card + B.factorial := card_admissible q hp hb
  have ht : 0 < t.card := by rw [card_sdiff_of_subset hsub] at hr; omega
  have hs' : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound (χ : Character q) (hχ : χ ∈ s) : |g (point e χ)| ≤ |M| := by
    let z : Fin d → Circle := fun i =>
      ⟨point e χ i,mem_sphere_zero_iff_norm.mpr (norm_point hχ i)⟩
    rw [← Real.norm_eq_abs]
    exact (hM z (Set.mem_univ _)).trans (le_abs_self _)
  have htol : 2 * |M| * ((s \ t).card : ℝ) / s.card < ε/2 := by
    apply (div_lt_iff₀ hs').mpr
    rw [mul_comm (ε/2)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by positivity)).trans_lt
      ((div_lt_iff₀ (half_pos he)).mp (hN.trans_le (Nat.cast_le.mpr (by omega))))
  have h1 := (average_remove hsub ht hbound).trans_lt htol
  have h2 := hq hcop (independent_of_injective hi hp hcop)
  rw [show haarMean g = haarMean f from haarMean_neg f] at h2
  have hneg (χ : Character q) : f (phases d χ) = g (point e χ) := by
    unfold g
    congr 1
    funext i
    simp [point, e, phases]
  refine ⟨ht,?_⟩
  simp_rw [hneg]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

end FlatSpectrum.Gauss
