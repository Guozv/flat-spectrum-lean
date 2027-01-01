module

public import FlatSpectrum.Regular

/-! Existence of alternating paths in all intermediate graphs of degree repair.
We apply the spectral estimate to the *current* graph. The change log already
controls its distance from the initial graph, uniformly over the previous choices. -/
@[expose] public section
noncomputable section
open Matrix Finset WithLp Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum.Repair

variable {n m k : ℕ}

private def indVec (U : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ U then 1 else 0

private theorem length_indVec (U : Finset (Fin n)) :
    euclidean (indVec U) = √(U.card : ℝ) := by
  simp [euclidean, indVec, ite_pow, sum_ite_mem]

/-- An m-by-m constant block forces spectral norm at least m times the
absolute value of the block. The sets need not be fixed ahead of time. -/
theorem constant_block (A : Mat n) (U V : Finset (Fin n)) (hm : 0 < m)
    (hU : U.card = m) (hV : V.card = m) {c : ℝ}
    (hc : ∀ u ∈ U, ∀ v ∈ V, A u v = c) :
    |c| * m ≤ spectralNorm A := by
  have hv := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm
    (toLp 2 (indVec V))
  change ‖toLp 2 (A *ᵥ indVec V)‖ ≤ spectralNorm A * ‖toLp 2 (indVec V)‖ at hv
  rw [← euclidean_eq, ← euclidean_eq] at hv
  have hb := (dot_le (indVec U) (A *ᵥ indVec V)).trans
    (mul_le_mul_of_nonneg_left hv (euclidean_nonneg _))
  have hd : indVec U ⬝ᵥ (A *ᵥ indVec V) = (m : ℝ) * (m * c) := by
    simp only [dotProduct, mulVec, indVec, ite_mul, mul_ite, one_mul, zero_mul,
      mul_one, mul_zero, sum_ite_mem, univ_inter]
    rw [show (∑ i ∈ U, ∑ j ∈ V, A i j) = ∑ _ ∈ U, ∑ _ ∈ V, c from
      sum_congr rfl (fun i hi => sum_congr rfl (hc i hi))]
    simp [hU, hV]
  change |indVec U ⬝ᵥ (A *ᵥ indVec V)| ≤
    euclidean (indVec U) * (spectralNorm A * euclidean (indVec V)) at hb
  rw [hd, length_indVec, length_indVec, hU, hV, abs_mul, abs_mul, Nat.abs_cast,
    mul_left_comm (√(m : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg _)] at hb
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  exact le_trans (le_of_eq (by ring)) hb

/-- Both kinds of pairs occur between any two sufficiently large sets.
The nonedge conclusion is used below only with disjoint sets. -/
theorem cross_pair (G : SimpleGraph (Fin n)) (hm : 0 < m)
    (hs : lambdaStar G k < min ((k : ℝ) / n) (1 - (k : ℝ) / n) * m)
    (U V : Finset (Fin n)) (hU : m ≤ U.card) (hV : m ≤ V.card) (p : Bool) :
    ∃ x ∈ U, ∃ y ∈ V, (G.Adj x y ↔ p = true) := by
  obtain ⟨S, hS, hs'⟩ := exists_subset_card_eq hU
  obtain ⟨T, hT, ht'⟩ := exists_subset_card_eq hV
  by_contra hn
  have he (x) (hx : x ∈ S) (y) (hy : y ∈ T) : ¬(G.Adj x y ↔ p = true) :=
    fun h => hn ⟨x, hS hx, y, hT hy, h⟩
  let c : ℝ := (if p then 0 else 1) - (k : ℝ) / n
  have hc (x) (hx : x ∈ S) (y) (hy : y ∈ T) :
      center k (G.adjMatrix ℝ) x y = c := by
    specialize he x hx y hy
    simp only [center, c]
    cases p <;> simp_all
  have hmin : min ((k : ℝ) / n) (1 - (k : ℝ) / n) ≤ |c| := by
    cases p
    · exact (min_le_right _ _).trans (le_abs_self _)
    · simp only [c, ↓reduceIte, zero_sub, abs_neg]
      exact (min_le_left _ _).trans (le_abs_self _)
  exact hs.not_ge ((mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg _)).trans
    (constant_block _ S T hm hs' ht' hc))


/-- Uniform hypotheses for a single pair. The forbidden set includes both endpoints. -/
structure Room (G : SimpleGraph (Fin n)) (k m : ℕ) (F : Finset (Fin n)) : Prop where
  positive : 0 < m
  mixing : lambdaStar G k < min ((k : ℝ) / n) (1 - (k : ℝ) / n) * m
  degree : ∀ i, F.card + 2*m ≤ G.degree i ∧ G.degree i + (F.card + 2*m) ≤ n

variable {G : SimpleGraph (Fin n)} {F : Finset (Fin n)}

private theorem Room.endLists (r : Room G k m F) (a b : Fin n) (p q : Bool) :
    ∃ U V : Finset (Fin n), U.card = m ∧ V.card = m ∧ Disjoint U V ∧
      (∀ x ∈ U, x ∉ F ∧ (G.Adj a x ↔ p = true)) ∧
      (∀ y ∈ V, y ∉ F ∧ (G.Adj b y ↔ q = true)) := by
  let L (i : Fin n) (s : Bool) := univ.filter (fun j => G.Adj i j ↔ s = true)
  have hL (i : Fin n) (s : Bool) : F.card + 2*m ≤ (L i s).card := by
    have h := card_filter_add_card_filter_not (s := univ) (G.Adj i)
    rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, card_univ,
      Fintype.card_fin] at h
    cases s
    · simp only [L, Bool.false_eq_true, iff_false]
      have hi := (r.degree i).2
      omega
    · simpa [L, ← G.neighborFinset_eq_filter] using (r.degree i).1
  have ha : m ≤ (L a p \ F).card := by
    have := card_le_card_sdiff_add_card (s := L a p) (t := F)
    have := hL a p
    omega
  obtain ⟨U, hU, huc⟩ := exists_subset_card_eq ha
  have hb : m ≤ (L b q \ (F ∪ U)).card := by
    have := card_le_card_sdiff_add_card (s := L b q) (t := F ∪ U)
    have := card_union_le F U
    have := hL b q
    omega
  obtain ⟨V, hV, hvc⟩ := exists_subset_card_eq hb
  refine ⟨U, V, huc, hvc, disjoint_left.mpr ?_, ?_, ?_⟩
  · exact fun _ hx hy => (mem_sdiff.mp (hV hy)).2 (mem_union_right _ hx)
  · intro x hx
    obtain ⟨hx', hxf⟩ := mem_sdiff.mp (hU hx)
    exact ⟨hxf, (mem_filter.mp hx').2⟩
  · intro y hy
    obtain ⟨hy', hyf⟩ := mem_sdiff.mp (hV hy)
    exact ⟨fun h => hyf (mem_union_left _ h), (mem_filter.mp hy').2⟩

/-- Equal signs. The two endpoint lists may coincide, so this includes triangles. -/
theorem Room.path3 (r : Room G k m F) (a b : Fin n) (p : Bool) :
    ∃ x y, x ∉ F ∧ y ∉ F ∧ x ≠ y ∧ (G.Adj a x ↔ p = true) ∧
      (G.Adj x y ↔ p = false) ∧ (G.Adj b y ↔ p = true) := by
  obtain ⟨U,V,hU,hV,d,hu,hv⟩ := r.endLists a b p p
  obtain ⟨x,hx,y,hy,hxy⟩ := cross_pair G r.positive r.mixing U V hU.ge hV.ge (!p)
  exact ⟨x,y,(hu x hx).1,(hv y hy).1,disjoint_left.mp d hx ∘ (fun h => h.symm ▸ hy),
    (hu x hx).2, by simpa using hxy, (hv y hy).2⟩

/-- Opposite signs. A middle vertex with no suitable partner on the left belongs
to a set of size less than m. Apply mixing again on its complement. -/
theorem Room.path4 (r : Room G k m F) (a b : Fin n) (p : Bool) :
    ∃ x y z, x ∉ F ∧ y ∉ F ∧ x ≠ y ∧ z ∉ F ∧ z ≠ x ∧ z ≠ y ∧
      (G.Adj a x ↔ p = true) ∧ (G.Adj x z ↔ p = false) ∧
      (G.Adj z y ↔ p = true) ∧ (G.Adj b y ↔ p = false) := by
  obtain ⟨U,V,hU,hV,d,hu,hv⟩ := r.endLists a b p (!p)
  let W := univ \ (F ∪ (U ∪ V))
  have hw : 2*m ≤ W.card := by
    have h := card_le_card_sdiff_add_card (s := univ) (t := F ∪ (U ∪ V))
    rw [card_univ, Fintype.card_fin] at h
    have := card_union_le F (U ∪ V)
    have := card_union_le U V
    have := r.degree a
    unfold W
    omega
  let P (z : Fin n) := ∃ x ∈ U, (G.Adj x z ↔ (!p) = true)
  have hgood : m ≤ (W.filter P).card := by
    by_contra hn
    have ht : m ≤ (W.filter fun z => ¬ P z).card := by
      have := card_filter_add_card_filter_not (s := W) P
      omega
    obtain ⟨x,hx,z,hz,hxz⟩ := cross_pair G r.positive r.mixing U _ hU.ge ht (!p)
    exact (mem_filter.mp hz).2 ⟨x,hx,hxz⟩
  obtain ⟨z,hz,y,hy,hzy⟩ := cross_pair G r.positive r.mixing _ V hgood hV.ge p
  obtain ⟨hz', x,hx,hxz⟩ := mem_filter.mp hz
  have hn := (mem_sdiff.mp hz').2
  refine ⟨x,y,z,(hu x hx).1,(hv y hy).1,?_,fun h => hn (mem_union_left _ h),?_,?_,
    (hu x hx).2,by simpa using hxz,hzy,by simpa using (hv y hy).2⟩
  · exact fun h => disjoint_left.mp d hx (h.symm ▸ hy)
  · exact fun h => hn (mem_union_right _ (mem_union_left _ (h.symm ▸ hx)))
  · exact fun h => hn (mem_union_right _ (mem_union_right _ (h.symm ▸ hy)))


/-! ## The exclusion set, including degenerate budgets -/

variable {h : Fin n → ℝ} {A A₀ : Mat n}

/-- Endpoints can be reused at any time. These two counts concern only internal roles. -/
def ChangeLog.charge (l : ChangeLog A A₀ h (budget h)) (j : Fin n) : ℝ :=
  ∑ t ∈ range l.steps, ∑ i, h i * |l.X t i j|

def ChangeLog.spent (l : ChangeLog A A₀ h (budget h)) (i : Fin n) : ℝ :=
  ∑ t ∈ range l.steps, ∑ j, |l.Z t i j|

def ChangeLog.blocked (l : ChangeLog A A₀ h (budget h)) (a b : Fin n) : Finset (Fin n) :=
  insert a (insert b ((univ.filter fun j => euclidean h < l.charge j) ∪
    (univ.filter fun i => 2 * (budget h - 1) < l.spent i)))

theorem ChangeLog.allowed (l : ChangeLog A A₀ h (budget h)) {a b i : Fin n}
    (hi : i ∉ l.blocked a b) :
    i ≠ a ∧ i ≠ b ∧ l.charge i ≤ euclidean h ∧ l.spent i ≤ 2 * (budget h - 1) := by
  simpa [blocked, not_or] using hi

theorem ChangeLog.sum_charge (l : ChangeLog A A₀ h (budget h)) (hh : ∀ i, 0 ≤ h i) :
    ∑ j, l.charge j ≤ euclidean h ^ 2 := by
  unfold charge
  rw [sum_comm, euclidean_sq]
  simp_rw [sum_comm (s := univ) (t := univ) (f := fun j i => h i * |l.X _ i j|)]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp_rw [← mul_sum]
  rw [sq]
  exact mul_le_mul_of_nonneg_left (l.requests i) (hh i)

/-- Counting strict overloads works even if the threshold is zero. -/
private theorem overload (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (htot : ∑ i, f i ≤ C * T) :
    ((univ.filter fun i => T < f i).card : ℝ) ≤ C := by
  let s := univ.filter fun i => T < f i
  by_cases hs : s.Nonempty
  · have hlt : ∑ _ ∈ s, T < ∑ i ∈ s, f i :=
      sum_lt_sum_of_nonempty hs (fun i hi => (mem_filter.mp hi).2)
    rw [sum_const, nsmul_eq_mul] at hlt
    by_contra! hn
    exact (hlt.trans_le ((sum_le_univ_sum_of_nonneg hf).trans htot)).not_ge
      (mul_le_mul_of_nonneg_right hn.le hT)
  · change (s.card : ℝ) ≤ _
    simpa [not_nonempty_iff_eq_empty.mp hs] using hC

def excludedBound (h : Fin n → ℝ) : ℝ :=
  euclidean h + 2 * √(n : ℝ) * √(euclidean h) + 2

theorem ChangeLog.card_blocked (l : ChangeLog A A₀ h (budget h)) (hn : 0 < n)
    (hh : ∀ i, 0 ≤ h i) (htot : ∑ i, l.spent i ≤ 4 * pairs h) (a b : Fin n) :
    ((l.blocked a b).card : ℝ) ≤ excludedBound h := by
  have he := euclidean_nonneg h
  have ha := overload l.charge (fun j => sum_nonneg fun t _ =>
    sum_nonneg fun i _ => mul_nonneg (hh i) (abs_nonneg _)) he he
    ((l.sum_charge hh).trans_eq (sq _))
  have hB := sub_nonneg.mpr (budget_one h)
  have hp : 0 ≤ pairs h := div_nonneg (sum_nonneg fun i _ => hh i) (by norm_num)
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hm : pairs h / √(n : ℝ) ≤ euclidean h := by
    rw [div_le_iff₀ hn', mul_comm]
    linarith [pairs_bound h, mul_nonneg hn'.le he]
  have hm' : √(pairs h / √(n : ℝ)) ≤ budget h - 1 := by
    unfold budget
    linarith [Nat.le_ceil (√(pairs h / √(n : ℝ)))]
  have hprod : 4 * pairs h ≤ (2 * √(n : ℝ) * √(euclidean h)) * (2 * (budget h - 1)) := by
    have ht := mul_le_mul (Real.sqrt_le_sqrt hm) hm' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (div_nonneg hp hn'.le)] at ht
    have hb := (div_le_iff₀ hn').mp ht
    linarith
  have hb := overload l.spent (fun i => sum_nonneg fun t _ => sum_nonneg fun j _ => abs_nonneg _)
    (by positivity : 0 ≤ 2 * (budget h - 1))
    (by positivity : 0 ≤ 2 * √(n : ℝ) * √(euclidean h)) (htot.trans hprod)
  unfold blocked excludedBound
  have hCard (s t : Finset (Fin n)) :
      ((insert a (insert b (s ∪ t))).card : ℝ) ≤ (s.card : ℝ) + t.card + 2 := by
    exact_mod_cast (show (insert a (insert b (s ∪ t))).card ≤ s.card + t.card + 2 by
      have := card_union_le s t
      have := card_insert_le a (insert b (s ∪ t))
      have := card_insert_le b (s ∪ t)
      omega)
  exact (hCard _ _).trans (add_le_add_left (add_le_add ha hb) _)


/-! ## A uniform finite criterion for all prefixes -/

def errors (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : ℝ :=
  |(G.degree i : ℝ) - k|

structure Adequate (G₀ : SimpleGraph (Fin n)) (k m : ℕ) : Prop where
  order : 0 < n
  size : 0 < m
  spectral : lambdaStar G₀ k + ((2 * √2 + 2) * √(euclidean (errors G₀ k)) + 4) <
    min ((k : ℝ) / n) (1 - (k : ℝ) / n) * m
  slack : excludedBound (errors G₀ k) + euclidean (errors G₀ k) + 2 * m ≤
    min (k : ℝ) ((n : ℝ) - k)

variable {G₀ : SimpleGraph (Fin n)}

/-- All admissible histories allow the next pair, independently of earlier choices. -/
theorem Adequate.room (r : Adequate G₀ k m)
    (l : ChangeLog (G.adjMatrix ℝ) (G₀.adjMatrix ℝ) (errors G₀ k) (budget (errors G₀ k)))
    (htot : ∑ i, l.spent i ≤ 4 * pairs (errors G₀ k))
    (hd : ∀ i, errors G k i ≤ errors G₀ k i) (a b : Fin n) :
    Room G k m (l.blocked a b) := by
  refine ⟨r.size, ?_, ?_⟩
  · apply lt_of_le_of_lt _ r.spectral
    exact (centered_cost _ _).trans (add_le_add_right (l.cost r.order) _)
  · intro i
    have hi := abs_le.mp ((hd i).trans (entry_le_length (errors G₀ k) i))
    have hc := l.card_blocked r.order (fun _ => abs_nonneg _) htot a b
    obtain ⟨hl,hr⟩ := le_min_iff.mp r.slack
    constructor
    · exact_mod_cast (show ((l.blocked a b).card : ℝ) + 2*m ≤ G.degree i by linarith)
    · exact_mod_cast (show (G.degree i : ℝ) + ((l.blocked a b).card + 2*(m : ℝ)) ≤ n by
        linarith)


/-- The size parameter can be chosen before any path decisions. -/
theorem eventually_adequate {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (k : ℕ → ℕ) (G₀ : GraphSeq)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 ρ))
    (small : ((fun n => ∑ i, degreeError G₀ k n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2)))
    (spec : ∃ C : ℝ, ∀ᶠ n in atTop, lambdaStar (G₀ n) (k n) ≤ C * √(n : ℝ)) :
    ∀ᶠ n in atTop, ∃ m, Adequate (G₀ n) (k n) m := by
  obtain ⟨C, hC⟩ := spec
  let d := min ρ (1-ρ)
  let t := d / 4
  have hd : 0 < d := lt_min hρ (sub_pos.mpr hρ')
  have ht : 0 < t := by unfold t; positivity
  let e (n : ℕ) := euclidean (errors (G₀ n) (k n))
  have he : Tendsto (fun n => e n / (n : ℝ)) atTop (𝓝 0) := by
    have aux := small.tendsto_div_nhds_zero.sqrt
    simpa only [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_zero, e, euclidean, errors,
      degreeError] using aux
  have hr : Tendsto (fun n => √(e n) / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [e, Real.sqrt_div (euclidean_nonneg _),
      Real.sqrt_zero] using he.sqrt
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hj : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 4
  have hD : Tendsto (fun n => min ((k n : ℝ) / n) (1 - (k n : ℝ) / n)) atTop (𝓝 d) :=
    hk.min (tendsto_const_nhds.sub hk)
  have hs : Tendsto (fun n : ℕ => C * (1 / √(n : ℝ)) +
      ((2 * √2 + 2) * (√(e n) / √(n : ℝ)) * (1 / √(n : ℝ)) + 4 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hi.const_mul C).add (((hr.const_mul (2 * √2 + 2)).mul hi).add hj)
  have ha : Tendsto (fun n => 2 * (e n / (n : ℝ)) + 2 * (√(e n) / √(n : ℝ)) +
      4 / (n : ℝ) + 2 * t) atTop (𝓝 (2 * t)) := by
    simpa only [mul_zero, add_zero, zero_add] using
      (((he.const_mul 2).add (hr.const_mul 2)).add hj).add_const (2*t)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hC,
    Tendsto.eventually_lt hs (hD.mul_const t) (mul_pos hd ht),
    Tendsto.eventually_lt ha hD (show 2*t < d by unfold t; linarith)]
    with n hn hc hspec hslack
  let m := ⌈t * (n : ℝ)⌉₊
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hroot : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos hn'
  have hsq := Real.mul_self_sqrt hn'.le
  have hlow : t * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hhigh : (m : ℝ) < t * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_pos ht hn').le
  refine ⟨m, hn, Nat.cast_pos.mp ((mul_pos ht hn').trans_le hlow), ?_, ?_⟩
  · let D := min ((k n : ℝ) / n) (1 - (k n : ℝ) / n)
    have hpos : 0 < D := by
      change _ < D at hslack
      have hen : 0 ≤ e n := euclidean_nonneg _
      exact lt_trans (by positivity) hslack
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlow hpos.le)
    apply lt_of_le_of_lt (add_le_add_left hc _)
    have h1 : (1 / √(n : ℝ)) * n = √(n : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hroot.ne', hsq]
    have h2 : √(e n) / √(n : ℝ) * √(n : ℝ) = √(e n) := div_mul_cancel₀ _ hroot.ne'
    have h := mul_lt_mul_of_pos_right hspec hn'
    rw [add_mul, add_mul, mul_assoc C, h1, mul_assoc (_ * _) (1 / _), h1,
      mul_assoc (2 * √2 + 2), h2, div_mul_cancel₀ _ hn'.ne', mul_assoc D] at h
    exact h
  · rw [lt_min_iff] at hslack
    obtain ⟨h1,h2⟩ := hslack
    have h3 := mul_lt_mul_of_pos_right h1 hn'
    have h4 := mul_lt_mul_of_pos_right h2 hn'
    have hr' : √(e n) / √(n : ℝ) * n = √(n : ℝ) * √(e n) := by
      rw [div_mul_eq_mul_div, div_eq_iff hroot.ne', mul_assoc, mul_left_comm, hsq]
    simp only [add_mul, sub_mul, one_mul, mul_assoc (2 : ℝ), hr',
      div_mul_cancel₀ _ hn'.ne'] at h3 h4
    change e n + 2 * √(n : ℝ) * √(e n) + 2 + e n + 2 * m ≤ _
    exact le_min (by linarith) (by linarith)

end FlatSpectrum.Repair
