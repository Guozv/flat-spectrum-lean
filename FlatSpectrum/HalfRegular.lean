module

public import FlatSpectrum.Half
public import FlatSpectrum.Compress
public import FlatSpectrum.Primes
public import FlatSpectrum.Finish

/-! Regular graphs at all sufficiently large orders near density one half.
The quadratic character of i+j works at every odd prime. The exact Gram
identity controls degree errors after compression even for gaps larger than √n. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum
namespace HalfRegular

variable {n q k : ℕ}

structure Kernel (Y : Mat q) : Prop where
  symm : Y.IsSymm
  entries : ∀ i j, Y i j = 0 ∨ Y i j = 1/2 ∨ Y i j = -1/2
  gram : Yᵀ * Y = ((q : ℝ)/4) • (1 : Mat q) - Matrix.of (fun _ _ => (1/4 : ℝ))

theorem kernel (hp : q.Prime) (hq : 2 < q) : ∃ Y : Mat q, Kernel Y := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨χ,h0,hb,_,hg⟩ := quadratic_sequence q hq
  let e := (Fintype.equivFinOfCardEq (ZMod.card q)).symm
  let Y : Mat q := Matrix.of fun i j => χ (e i + e j) / 2
  refine ⟨Y, ?_, ?_, ?_⟩
  · ext i j
    simp only [Y, transpose_apply, of_apply, add_comm]
  · intro i j
    simp only [Y,of_apply]
    by_cases h : e i + e j = 0
    · simp [h,h0]
    rcases hb _ h with h|h <;> simp [h]
  · ext i j
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply]
    calc
      _ = (∑ t, χ (e i + e t) * χ (e j + e t)) / 4 := by
        rw [sum_div]
        apply sum_congr rfl
        intro t _
        change χ (e t + e i) / 2 * (χ (e t + e j) / 2) = _
        rw [add_comm (e t) (e i), add_comm (e t) (e j)]
        ring
      _ = _ := by
        rw [Equiv.sum_comp e (fun t => χ (e i + t) * χ (e j + t)), hg]
        simp only [e.injective.eq_iff]
        split <;> ring

variable {Y : Mat q}

private theorem prefix_le (hn : n ≤ q) (f : Fin q → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (Fin.castLE hn i) ≤ ∑ i, f i := by
  rw [← sum_image (Fin.castLE_injective hn).injOn]
  exact sum_le_univ_sum_of_nonneg hf

theorem Kernel.product (h : Kernel Y) (i j : Fin q) :
    ∑ t, Y t i * Y t j = (if i = j then (q : ℝ)/4 else 0) - 1/4 := by
  have he := congrArg (fun M : Mat q => M i j) h.gram
  simpa [Matrix.mul_apply,Matrix.one_apply] using he

/-- Testing the Gram identity against the retained indicator gives exactly
n(q−n)/4 before restricting the output to the first n coordinates. -/
theorem Kernel.row_sum (h : Kernel Y) (hn : n ≤ q) :
    Repair.euclidean (restrictMat hn Y *ᵥ 1) ≤ √((n : ℝ) * ((q : ℝ) - n) / 4) := by
  let f := Fin.castLE hn
  apply Real.sqrt_le_sqrt
  simp only [mulVec,dotProduct,Pi.one_apply,mul_one,restrictMat_apply]
  apply (prefix_le hn (fun i => (∑ j, Y i (f j))^2) (fun i => sq_nonneg _)).trans
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  have hr (j : Fin n) : (∑ t, ∑ l, Y t (f j) * Y t (f l)) = (q : ℝ)/4 - n/4 := by
    rw [sum_comm]
    simp only [h.product, f, (Fin.castLE_injective hn).eq_iff, sum_sub_distrib,
      sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The missing character value can affect only one entry per row. -/
theorem Kernel.zeros (h : Kernel Y) (hn : n ≤ q) (i : Fin n) :
    ∑ j, (1 - 4 * (restrictMat hn Y i j)^2) ≤ 1 := by
  let t := Fin.castLE hn i
  have hpos (j : Fin q) : 0 ≤ 1 - 4 * Y t j ^ 2 := by
    rcases h.entries t j with e|e|e <;> rw [e] <;> norm_num
  apply (prefix_le hn _ hpos).trans
  have he := h.product t t
  rw [ite_eq_left rfl] at he
  simp only [h.symm.apply t] at he
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  simp only [sq]
  linarith


/-- Discard the diagonal and all zero character entries. The centered
discrepancy has absolute row sums bounded by 2 + |k−n/2|. -/
theorem Kernel.graph (h : Kernel Y) (hn : n ≤ q) (hn' : 0 < n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), ∃ Z : Mat n,
      center k (G.adjMatrix ℝ) = restrictMat hn Y + Z ∧ Zᵀ = Z ∧
      ∀ i, ∑ j, |Z i j| ≤ 2 + |(k : ℝ) - n/2| := by
  let U := restrictMat hn Y
  have hs (i j : Fin n) : U j i = U i j := h.symm.apply _ _
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => i ≠ j ∧ U i j = 1/2
    symm := ⟨fun i j a => ⟨a.1.symm,(hs i j).trans a.2⟩⟩
    loopless := ⟨fun _ a => a.1 rfl⟩ }
  let Z := center k (G.adjMatrix ℝ) - U
  refine ⟨G,Z, by unfold Z U; rw [add_comm,sub_add_cancel]; congr 2, ?_, ?_⟩
  · unfold Z center
    rw [transpose_sub,transpose_sub,G.transpose_adjMatrix]
    have hu : Uᵀ = U := by ext i j; exact hs i j
    rw [hu]
    rfl
  intro i
  have he (j) : |G.adjMatrix ℝ i j - 1/2 - U i j| ≤
      (if i = j then 1 else 0) + (1 - 4 * U i j ^ 2) := by
    rw [SimpleGraph.adjMatrix_apply]
    change |(if i ≠ j ∧ U i j = 1/2 then (1 : ℝ) else 0) - 1/2 - U i j| ≤ _
    have hb : U i j = 0 ∨ U i j = 1/2 ∨ U i j = -1/2 := h.entries _ _
    by_cases hij : i = j <;> rcases hb with e|e|e <;> rw [e] <;> norm_num [hij]
  have hz (j) : |Z i j| ≤ ((if i = j then 1 else 0) + (1 - 4 * U i j ^ 2)) +
      |1/2 - (k : ℝ) / n| := by
    change |G.adjMatrix ℝ i j - (k : ℝ) / n - U i j| ≤ _
    rw [show G.adjMatrix ℝ i j - (k : ℝ) / n - U i j =
      (G.adjMatrix ℝ i j - 1/2 - U i j) + (1/2 - (k : ℝ) / n) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (he _) _)
  apply (sum_le_sum (s := univ) (fun j _ => hz j)).trans
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  have hr : (n : ℝ) * |1/2 - (k : ℝ) / n| = |(k : ℝ) - n/2| := by
    conv_lhs => lhs; rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [← abs_mul, abs_sub_comm (k : ℝ)]
    congr 1
    field_simp
  rw [hr]
  have hb : ∑ j, (1 - 4 * U i j ^ 2) ≤ 1 := h.zeros hn i
  linarith


/-- The action of the centered matrix on the all-ones vector is exactly
the signed degree error. -/
theorem degree_length (G : SimpleGraph (Fin n)) (hn : 0 < n) (k : ℕ) :
    Repair.euclidean (Repair.errors G k) =
    Repair.euclidean (center k (G.adjMatrix ℝ) *ᵥ 1) := by
  have hrow (i : Fin n) : (center k (G.adjMatrix ℝ) *ᵥ 1) i = (G.degree i : ℝ) - k := by
    rw [center, Matrix.sub_mulVec, Pi.sub_apply]
    have he := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i)
    change (G.adjMatrix ℝ *ᵥ 1) i = (G.degree i : ℝ) * 1 at he
    rw [he,mul_one]
    congr 1
    change (∑ _ : Fin n, (k : ℝ) / n * 1) = (k : ℝ)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  simp only [Repair.euclidean, hrow, Repair.errors, sq_abs]

/-- Simultaneous finite bounds, with no rounding theorem as input. -/
theorem preliminary (hp : q.Prime) (hq : 2 < q) (hn : n ≤ q) (hn' : 0 < n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      lambdaStar G k ≤ 1/2 * √(q : ℝ) + (2 + |(k : ℝ) - n/2|) ∧
      Repair.euclidean (Repair.errors G k) ≤ √((n : ℝ) * ((q : ℝ) - n) / 4) +
        (2 + |(k : ℝ) - n/2|) * √(n : ℝ) := by
  obtain ⟨Y,h⟩ := kernel hp hq
  obtain ⟨G,Z,hg,hz,hr⟩ := h.graph hn hn' k
  have hR : 0 ≤ 2 + |(k : ℝ) - n/2| := by positivity
  have ha := Repair.symmetric_norm Z hR hz hr
  have hb : spectralNorm Z ≤ 2 + |(k : ℝ) - n/2| := (Repair.opNorm_bounds _ hR ha).2
  refine ⟨G,?_,?_⟩
  · rw [lambdaStar,hg]
    exact (spectral_triangle _ _).trans
      (add_le_add ((restrictMat_norm hn Y).trans (half_norm _ h.gram)) hb)
  · rw [degree_length G hn',hg,Matrix.add_mulVec]
    have he : Repair.euclidean (1 : Fin n → ℝ) = √(n : ℝ) := by simp [Repair.euclidean]
    have hh := ha 1
    rw [he] at hh
    exact (Repair.euclidean_add _ _).trans (add_le_add (h.row_sum hn) hh)


theorem scale_eq : scale (1/2) = 1/2 := by
  unfold scale
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

theorem density (k : ℕ → ℕ)
    (hd : (fun n => |(k n : ℝ) - n/2|) =o[atTop] (fun n => √(n : ℝ))) :
    Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1/2)) := by
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have he := ((isLittleO_abs_left.mp hd).tendsto_div_nhds_zero.mul hi).add_const (1/2)
  rw [zero_mul, zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

theorem error_small (q : ℕ → ℕ) (hq : ∀ n, n ≤ q n)
    (hlim : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 1))
    (D : ℕ → ℝ) (hD : Tendsto (fun n => D n / √(n : ℝ)) atTop (𝓝 0))
    (k : ℕ → ℕ) (G : GraphSeq)
    (hG : ∀ᶠ n in atTop, Repair.euclidean (degreeError G k n) ≤
      √((n : ℝ) * ((q n : ℝ) - n) / 4) + D n * √(n : ℝ)) :
    (fun n => ∑ i, degreeError G k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2) := by
  have hs : Tendsto (fun n => √(((q n : ℝ) / n - 1) / 4) + D n / √(n : ℝ))
      atTop (𝓝 0) := by
    simpa only [sub_self,zero_div,Real.sqrt_zero,add_zero] using
      (((hlim.sub_const 1).div_const 4).sqrt.add hD)
  have he : Tendsto (fun n => Repair.euclidean (degreeError G k n) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · exact Eventually.of_forall fun _ => div_nonneg (Repair.euclidean_nonneg _)
        (Nat.cast_nonneg _)
    filter_upwards [hG, eventually_gt_atTop (0 : ℕ)] with n hg hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hr : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos hn'
    have hqn : (n : ℝ) ≤ q n := Nat.cast_le.mpr (hq n)
    apply (div_le_div_of_nonneg_right hg hn'.le).trans_eq
    rw [add_div]
    congr 1
    · have hdiv : ((q n : ℝ) / n - 1) / 4 =
          ((n : ℝ) * ((q n : ℝ) - n) / 4) / (n : ℝ)^2 := by
        field_simp
      rw [hdiv,Real.sqrt_div (by have := sub_nonneg.mpr hqn; positivity) ((n : ℝ)^2),Real.sqrt_sq hn'.le]
    · rw [div_eq_div_iff hn'.ne' hr.ne',mul_assoc,Real.mul_self_sqrt hn'.le]
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => False.elim ((pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne') h)
  simpa only [div_pow,Repair.euclidean_sq,zero_pow (by decide : (2:ℕ) ≠ 0)] using he.pow 2

end HalfRegular


/-- Unconditional regular graphs for every admissible degree sequence
within o(√n) of n/2. All sufficiently large orders are covered. -/
theorem half_regular (k : ℕ → ℕ) (hp : ∀ᶠ n in atTop, k n < n ∧ Even (n * k n))
    (hd : (fun n => |(k n : ℝ) - n/2|) =o[atTop] (fun n => √(n : ℝ))) :
    RegularConclusion (1/2) k := by
  obtain ⟨q,hq,prime,hlim⟩ := nearby_primes
  let D (n : ℕ) := 2 + |(k n : ℝ) - n/2|
  let L (n : ℕ) := 1/2 * √(q n : ℝ) + D n
  have hD : Tendsto (fun n => D n / √(n : ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (2 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
    simpa only [D,add_div,zero_add] using hi.add hd.tendsto_div_nhds_zero
  have hL : Tendsto (fun n => L n / √(n : ℝ)) atTop (𝓝 (scale (1/2))) := by
    simpa only [L,add_div,mul_div_assoc,HalfRegular.scale_eq,Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_one,mul_one,add_zero] using (hlim.sqrt.const_mul (1/2)).add hD
  have p (n : ℕ) : ∃ H : SimpleGraph (Fin n), 2 < n →
      lambdaStar H (k n) ≤ L n ∧ Repair.euclidean (Repair.errors H (k n)) ≤
      √((n : ℝ) * ((q n : ℝ) - n) / 4) + D n * √(n : ℝ) := by
    by_cases hn : 2 < n
    · obtain ⟨H,hH⟩ := HalfRegular.preliminary (prime n) (hn.trans_le (hq n)) (hq n)
        (by omega) (k n)
      exact ⟨H,fun _ => hH⟩
    · exact ⟨⊥,fun h => False.elim (hn h)⟩
  choose G hG using p
  refine finish_regular (by norm_num) (by norm_num) k hp (HalfRegular.density k hd)
    G L hL ?_ ?_
  · apply HalfRegular.error_small q hq hlim D hD
    exact (eventually_gt_atTop 2).mono fun n hn => (hG n hn).2
  · exact (eventually_gt_atTop 2).mono fun n hn => (hG n hn).1

/-- A concrete even degree sequence, 2⌊n/4⌋, with no parity or gap assumptions. -/
theorem half_regular_budget : RegularConclusion (1/2) (budgetDegree (1/2)) := by
  apply half_regular
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
      ⟨budgetDegree_lt (by norm_num) (by norm_num) hn,budgetDegree_even _ n⟩
  · apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact fun hz => False.elim ((Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne' hz)
    have hi : Tendsto (fun n : ℕ => (2 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · exact Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [budgetDegree_lower (1/2) n],
        by linarith [budgetDegree_le (show (0 : ℝ) < 1/2 by norm_num) n]⟩) (Real.sqrt_nonneg _)

end FlatSpectrum
