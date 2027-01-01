module

public import FlatSpectrum.Half
public import FlatSpectrum.Recenter

/-!
# Regular prime orders at density one half

The Paley graph uses differences of vertices. The hypothesis q ≡ 1 mod 4
makes the quadratic character even and gives an undirected graph. Centering
removes the constant direction, leaving the character matrix divided by two
minus half of the orthogonal projection onto the zero-sum subspace.
-/

@[expose] public section
noncomputable section
namespace FlatSpectrum

open Matrix Finset Recenter
open scoped Classical

variable {q : ℕ}

private theorem even_character [Fact q.Prime] (hq : q % 4 = 1) :
    ∃ χ : ZMod q → ℝ, χ 0 = 0 ∧ (∀ x, x ≠ 0 → χ x = 1 ∨ χ x = -1) ∧
      (∀ x, χ (-x) = χ x) ∧ (∑ x, χ x) = 0 ∧ ∀ i j : ZMod q,
        (∑ t, χ (i + t) * χ (j + t)) = if i = j then (q : ℝ) - 1 else -1 := by
  have hF : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hm : quadraticChar (ZMod q) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card, hq]
    decide
  refine ⟨fun x => (quadraticChar (ZMod q) x : ℝ), by simp, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases quadraticChar_dichotomy hx with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · intro x
    change (quadraticChar (ZMod q) (-x) : ℝ) = _
    rw [← neg_one_mul x, map_mul, hm, one_mul]
  · rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  · intro i j
    simp only [← Int.cast_mul, ← Int.cast_sum]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, quadratic_diagonal, ZMod.card]
      push_cast
      rfl
    · rw [ite_eq_right h, quadratic_cross hF i j h, Int.cast_neg, Int.cast_one]

/-- The closed-form adjacency formula evaluates to zero on the diagonal. -/
private theorem paley_adjacency (X : Mat q) (hs : X.IsSymm) (hd : ∀ i, X i i = 0)
    (hb : ∀ i j, i ≠ j → X i j = 1 ∨ X i j = -1) :
    ∃ G : SimpleGraph (Fin q), ∀ i j,
      G.adjMatrix ℝ i j = (1 + X i j - (if i = j then 1 else 0)) / 2 := by
  let G : SimpleGraph (Fin q) := {
    Adj := fun i j => X i j = 1
    symm := ⟨fun i j h => (hs.apply i j).trans h⟩
    loopless := ⟨fun i h => zero_ne_one ((hd i).symm.trans h)⟩ }
  refine ⟨G, ?_⟩
  intro i j
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : i = j
  · subst j
    simp [hd]
  · rcases hb i j h with h1 | h1
    · rw [ite_eq_left (show G.Adj i j from h1), ite_eq_right h, h1]
      norm_num
    · have hn : ¬ G.Adj i j := by
        change X i j ≠ 1
        rw [h1]
        norm_num
      rw [ite_eq_right hn, ite_eq_right h, h1]
      norm_num

private theorem paley_regular (G : SimpleGraph (Fin q)) (X : Mat q)
    (ha : ∀ i j, G.adjMatrix ℝ i j = (1 + X i j - (if i = j then 1 else 0)) / 2)
    (hm : ∀ i, ∑ j, X i j = 0) (hk : (((q-1)/2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2) :
    G.IsRegularOfDegree ((q-1)/2) := by
  intro i
  have hr := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (a := (1 : ℝ)) (v := i)
  change (∑ j, G.adjMatrix ℝ i j * 1) = (G.degree i : ℝ) * 1 at hr
  apply Nat.cast_inj (R := ℝ) |>.mp
  rw [hk, ← mul_one (G.degree i : ℝ), ← hr]
  simp only [mul_one, ha, ← sum_div, sum_sub_distrib, sum_add_distrib, hm, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero, sum_ite_eq, mem_univ, ite_true]

private theorem paley_gram (X : Mat q) (hs : X.IsSymm)
    (hg : ∀ i j, (∑ t, X i t * X j t) = if i = j then (q : ℝ) - 1 else -1) :
    spectralNorm ((1/2 : ℝ) • X) ≤ 1/2 * √(q : ℝ) := by
  apply half_norm
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.of_apply]
  calc
    _ = (∑ t, X i t * X j t) / 4 := by
      rw [sum_div]
      apply sum_congr rfl
      intro t _
      rw [transpose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul, hs.apply i t, hs.apply j t]
      ring
    _ = _ := by rw [hg]; split <;> ring

private theorem paley_norm (G : SimpleGraph (Fin q)) (X : Mat q)
    (ha : ∀ i j, G.adjMatrix ℝ i j = (1 + X i j - (if i = j then 1 else 0)) / 2)
    (hn : 0 < q) (hk : (((q-1)/2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2)
    (hx : spectralNorm ((1/2 : ℝ) • X) ≤ 1/2 * √(q : ℝ)) :
    lambdaStar G ((q-1)/2) ≤ (√(q : ℝ) + 1) / 2 := by
  have hq : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hcenter : center ((q-1)/2) (G.adjMatrix ℝ) =
      (1/2 : ℝ) • X - (1/2 : ℝ) • P q := by
    ext i j
    simp only [center, P, J, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, hk, ha]
    field_simp
    ring
  have hp : spectralNorm (P q) ≤ 1 := by
    refine (Repair.opNorm_bounds _ zero_le_one ?_).2
    intro v
    rw [one_mul]
    exact P_contraction hn _
  have hhalf : spectralNorm ((1/2 : ℝ) • P q) ≤ 1/2 := by
    unfold spectralNorm
    rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) hp
  rw [lambdaStar, hcenter]
  calc
    _ ≤ spectralNorm ((1/2 : ℝ) • X) + spectralNorm ((1/2 : ℝ) • P q) := by
      unfold spectralNorm
      rw [map_sub, map_sub]
      exact norm_sub_le _ _
    _ ≤ _ := by linarith

/-- A regular graph at every prime order congruent to one modulo four.
The bound is for the centered adjacency operator on the whole Euclidean space. -/
theorem paley_regular_bound (hq : q.Prime) (hmod : q % 4 = 1) :
    ∃ G : SimpleGraph (Fin q), G.IsRegularOfDegree ((q-1)/2) ∧
      lambdaStar G ((q-1)/2) ≤ (√(q : ℝ) + 1) / 2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨χ, hzero, hsign, heven, hsum, hcorr⟩ := even_character hmod
  let e := (Fintype.equivFinOfCardEq (ZMod.card q)).symm
  let X : Mat q := Matrix.of fun i j => χ (e i - e j)
  have hs : X.IsSymm := by
    ext i j
    change χ (e j - e i) = χ (e i - e j)
    rw [← neg_sub (e i) (e j), heven]
  have hd (i) : X i i = 0 := by
    change χ (e i - e i) = 0
    rw [sub_self, hzero]
  have hb (i j) (hij : i ≠ j) : X i j = 1 ∨ X i j = -1 :=
    hsign _ (sub_ne_zero.mpr (fun h => hij (e.injective h)))
  have hm (i) : ∑ j, X i j = 0 :=
    (Equiv.sum_comp (e.trans (Equiv.subLeft (e i))) χ).trans hsum
  have hg (i j) : (∑ t, X i t * X j t) = if i = j then (q : ℝ) - 1 else -1 := by
    let f := e.trans (Equiv.neg _)
    simp only [X, Matrix.of_apply, sub_eq_add_neg (e _) (e _)]
    change (∑ t, χ (e i + f t) * χ (e j + f t)) = _
    rw [Equiv.sum_comp f (fun t => χ (e i + t) * χ (e j + t)), hcorr]
    simp
  obtain ⟨G, ha⟩ := paley_adjacency X hs hd hb
  have hk : (((q-1)/2 : ℕ) : ℝ) = ((q : ℝ) - 1) / 2 := by
    have hw : 2 * ((q-1)/2) + 1 = q := by omega
    have hw' : 2 * (((q-1)/2 : ℕ) : ℝ) + 1 = q := by exact_mod_cast hw
    linarith
  exact ⟨G, paley_regular G X ha hm hk, paley_norm G X ha hq.pos hk (paley_gram X hs hg)⟩

end FlatSpectrum
