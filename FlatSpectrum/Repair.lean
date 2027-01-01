module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Degree repair: the cost of signed changes

This formalizes the final estimate of the degree-repair lemma in `spectral.tex`.
All matrices act on real column vectors. The operator norm is that of the
continuous linear map between Mathlib Euclidean spaces. In particular this is not
the product norm on functions. The alternating path construction is a separate
combinatorial requirement, not assumed to follow from the estimates here.
-/

@[expose] public section

namespace FlatSpectrum.Repair
open Matrix
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean length of a real vector on a finite set. -/
def euclidean (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Operator norm induced by the Euclidean lengths on both sides. -/
def opNorm (A : Matrix ι κ ℝ) : ℝ := by
  classical
  exact ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem euclidean_eq (x : EuclideanSpace ℝ κ) : euclidean x.ofLp = ‖x‖ := by
  simp [euclidean, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem euclidean_nonneg (v : ι → ℝ) : 0 ≤ euclidean v := Real.sqrt_nonneg _

theorem euclidean_sq (v : ι → ℝ) : euclidean v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i))

theorem dot_le (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ euclidean u * euclidean v := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (euclidean_nonneg _) (euclidean_nonneg _))).mp
  rw [sq_abs, mul_pow, euclidean_sq, euclidean_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- First inequality of the displayed estimate in the degree-repair lemma.
Signs and repeated toggles are permitted, with their net value in each entry. -/
theorem weighted_rows (X : Matrix ι κ ℝ) (h : ι → ℝ)
    (rows : ∀ i, ∑ j, |X i j| ≤ h i) (v : κ → ℝ) :
    ∑ i, (X *ᵥ v) i ^ 2 ≤ ∑ i, ∑ j, h i * |X i j| * v j ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  change (∑ j, X i j * v j) ^ 2 ≤ _
  calc
    _ ≤ (∑ j, |X i j|) * ∑ j, |X i j| * v j ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun j _ => abs_nonneg _
      · exact fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      · intro j _
        rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
    _ ≤ h i * ∑ j, |X i j| * v j ^ 2 :=
      mul_le_mul_of_nonneg_right (rows i) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

/-- The weighted load on any internal vertex controls the squared norm. -/
theorem weighted_load (X : Matrix ι κ ℝ) (h : ι → ℝ) {L : ℝ}
    (rows : ∀ i, ∑ j, |X i j| ≤ h i)
    (loads : ∀ j, ∑ i, h i * |X i j| ≤ L) (v : κ → ℝ) :
    ∑ i, (X *ᵥ v) i ^ 2 ≤ L * ∑ j, v j ^ 2 := by
  apply (weighted_rows X h rows v).trans
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (loads j) (sq_nonneg _)

theorem load_norm (X : Matrix ι κ ℝ) (h : ι → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (rows : ∀ i, ∑ j, |X i j| ≤ h i)
    (loads : ∀ j, ∑ i, h i * |X i j| ≤ L) (v : κ → ℝ) :
    euclidean (X *ᵥ v) ≤ √L * euclidean v := by
  unfold euclidean
  rw [← Real.sqrt_mul hL]
  exact Real.sqrt_le_sqrt (weighted_load X h rows loads v)

/-- Internal changes are symmetric, so a row budget alone suffices. -/
theorem symmetric_norm (Z : Matrix ι ι ℝ) {R : ℝ} (hR : 0 ≤ R)
    (symm : Zᵀ = Z) (rows : ∀ i, ∑ j, |Z i j| ≤ R) (v : ι → ℝ) :
    euclidean (Z *ᵥ v) ≤ R * euclidean v := by
  have col (j : ι) : ∑ i, R * |Z i j| ≤ R ^ 2 := by
    rw [← Finset.mul_sum, sq]
    change R * (∑ i, |Zᵀ j i|) ≤ R * R
    rw [symm]
    exact mul_le_mul_of_nonneg_left (rows j) hR
  simpa only [Real.sqrt_sq hR] using
    load_norm Z (fun _ => R) (sq_nonneg R) rows col v


/-- Recover a vector norm from bounds on its pairings, including the zero case. -/
theorem euclidean_le_of_dot {v : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ u, |u ⬝ᵥ v| ≤ euclidean u * C) :
    euclidean v ≤ C := by
  rcases (euclidean_nonneg v).eq_or_lt with hv | hv
  · exact hv ▸ hC
  apply le_of_mul_le_mul_left _ hv
  calc
    euclidean v * euclidean v = v ⬝ᵥ v := by
      rw [← sq, euclidean_sq]
      simp only [dotProduct, sq]
    _ ≤ |v ⬝ᵥ v| := le_abs_self _
    _ ≤ _ := bound v

theorem euclidean_add (u v : ι → ℝ) :
    euclidean (u + v) ≤ euclidean u + euclidean v := by
  apply euclidean_le_of_dot (add_nonneg (euclidean_nonneg _) (euclidean_nonneg _))
  intro w
  rw [dotProduct_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (dot_le _ _) (dot_le _ _))

theorem transpose_bound (X : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ v, euclidean (X *ᵥ v) ≤ C * euclidean v) (u : ι → ℝ) :
    euclidean (Xᵀ *ᵥ u) ≤ C * euclidean u := by
  apply euclidean_le_of_dot (mul_nonneg hC (euclidean_nonneg _))
  intro v
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  calc
    _ ≤ euclidean u * euclidean (X *ᵥ v) := dot_le _ _
    _ ≤ euclidean u * (C * euclidean v) :=
      mul_le_mul_of_nonneg_left (bound v) (euclidean_nonneg _)
    _ = _ := by ring

theorem opNorm_bounds (A : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ v, euclidean (A *ᵥ v) ≤ C * euclidean v) :
    0 ≤ opNorm A ∧ opNorm A ≤ C := by
  classical
  unfold opNorm
  refine ⟨norm_nonneg _, ContinuousLinearMap.opNorm_le_bound _ hC ?_⟩
  intro x
  rw [← euclidean_eq, ← euclidean_eq]
  exact bound x.ofLp

/-- Action of the signed perturbation on every vector, before taking a supremum.
The row budget for the symmetric internal matrix is twice the appearance budget. -/
theorem repair_action (A A₀ X Z : Matrix ι ι ℝ) (h : ι → ℝ) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (decomp : A - A₀ = X + Xᵀ + Z)
    (rows : ∀ i, ∑ j, |X i j| ≤ h i)
    (loads : ∀ j, ∑ i, h i * |X i j| ≤ L)
    (symm : Zᵀ = Z) (internal : ∀ i, ∑ j, |Z i j| ≤ 2 * B)
    (v : ι → ℝ) :
    euclidean ((A - A₀) *ᵥ v) ≤ (2 * √L + 2 * B) * euclidean v := by
  have hx := load_norm X h hL rows loads
  have ht := transpose_bound X (Real.sqrt_nonneg _) hx
  have hz := symmetric_norm Z (mul_nonneg (by norm_num) hB) symm internal
  rw [decomp, Matrix.add_mulVec, Matrix.add_mulVec]
  exact (euclidean_add _ _).trans
    ((add_le_add ((euclidean_add _ _).trans (add_le_add (hx v) (ht v))) (hz v)).trans_eq
      (by ring))

/-- Finite, quantitative version of the concluding operator norm estimate. -/
theorem repair_norm (A A₀ X Z : Matrix ι ι ℝ) (h : ι → ℝ) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (decomp : A - A₀ = X + Xᵀ + Z)
    (rows : ∀ i, ∑ j, |X i j| ≤ h i)
    (loads : ∀ j, ∑ i, h i * |X i j| ≤ L)
    (symm : Zᵀ = Z) (internal : ∀ i, ∑ j, |Z i j| ≤ 2 * B) :
    0 ≤ opNorm (A - A₀) ∧ opNorm (A - A₀) ≤ 2 * √L + 2 * B :=
  opNorm_bounds _ (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num) hB))
    (repair_action A A₀ X Z h hL hB decomp rows loads symm internal)


/-! ## Accounting for individual toggles -/

/-- Once the accumulated load reaches the threshold, no further positive
increment is allowed. An increment can overshoot the threshold at most once. -/
theorem guarded_sum (a : ℕ → ℝ) {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (m : ℕ)
    (small : ∀ t < m, a t ≤ C)
    (guarded : ∀ t < m, 0 < a t → ∑ r ∈ Finset.range t, a r ≤ T) :
    ∑ r ∈ Finset.range m, a r ≤ T + C := by
  induction m with
  | zero => simpa using add_nonneg hT hC
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt (a m) 0 with h | h
    · exact (add_le_of_nonpos_right h).trans
        (ih (fun t ht => small t (Nat.lt_succ_of_lt ht))
          (fun t ht => guarded t (Nat.lt_succ_of_lt ht)))
    · exact add_le_add (guarded m (Nat.lt_succ_self m) h) (small m (Nat.lt_succ_self m))

/-- An upper bound on all the charges contributed by a single request. -/
theorem entry_le_length (h : ι → ℝ) (i : ι) : h i ≤ euclidean h :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (fun j _ => sq_nonneg (h j)) (Finset.mem_univ i))

/-- Total weighted load over the whole graph never exceeds H. -/
theorem total_load (X : Matrix ι κ ℝ) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (rows : ∀ i, ∑ j, |X i j| ≤ h i) :
    ∑ j, ∑ i, h i * |X i j| ≤ ∑ i, h i ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, sq]
  exact mul_le_mul_of_nonneg_left (rows i) (hh i)

omit [Fintype κ] in
/-- In one step, distinct first and last internal vertices imply that
each internal vertex receives at most one endpoint charge. -/
theorem one_charge (X : Matrix ι κ ℝ) (h : ι → ℝ) (j : κ)
    (one : ∑ i, |X i j| ≤ 1) : ∑ i, h i * |X i j| ≤ euclidean h := by
  calc
    _ ≤ ∑ i, euclidean h * |X i j| := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (entry_le_length h i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left one (euclidean_nonneg h)).trans_eq (mul_one _)

omit [Fintype ι] in
/-- Passing from individual signed toggles to their sum can only reduce row usage. -/
theorem net_rows (X : ℕ → Matrix ι κ ℝ) (m : ℕ) (i : ι) :
    ∑ j, |(∑ t ∈ Finset.range m, X t) i j| ≤
      ∑ t ∈ Finset.range m, ∑ j, |X t i j| := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm (s := Finset.range m)]
  exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _

omit [Fintype κ] in
theorem net_load (X : ℕ → Matrix ι κ ℝ) (m : ℕ) (h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) (j : κ) :
    ∑ i, h i * |(∑ t ∈ Finset.range m, X t) i j| ≤
      ∑ t ∈ Finset.range m, ∑ i, h i * |X t i j| := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm (s := Finset.range m)]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hh i)

/-- A signed sequence of path changes. The column guard is imposed *before*
a positive charge. A vertex used internally contributes at most two internal
edge incidences, and can have had at most B-1 prior appearances. -/
structure ChangeLog (A A₀ : Matrix ι ι ℝ) (h : ι → ℝ) (B : ℝ) where
  steps : ℕ
  X : ℕ → Matrix ι ι ℝ
  Z : ℕ → Matrix ι ι ℝ
  changes : A - A₀ = ∑ t ∈ Finset.range steps, (X t + (X t)ᵀ + Z t)
  requests : ∀ i, ∑ t ∈ Finset.range steps, ∑ j, |X t i j| ≤ h i
  distinct : ∀ t < steps, ∀ j, ∑ i, |X t i j| ≤ 1
  loadGuard : ∀ t < steps, ∀ j, 0 < ∑ i, h i * |X t i j| →
    ∑ r ∈ Finset.range t, ∑ i, h i * |X r i j| ≤ euclidean h
  symmetric : ∀ t < steps, (Z t)ᵀ = Z t
  internalStep : ∀ t < steps, ∀ i, ∑ j, |Z t i j| ≤ 2
  internalGuard : ∀ t < steps, ∀ i, 0 < ∑ j, |Z t i j| →
    ∑ r ∈ Finset.range t, ∑ j, |Z r i j| ≤ 2 * (B - 1)

theorem ChangeLog.norm_bound {A A₀ : Matrix ι ι ℝ} {h : ι → ℝ} {B : ℝ}
    (log : ChangeLog A A₀ h B) (hB : 1 ≤ B) :
    opNorm (A - A₀) ≤ 2 * √(2 * euclidean h) + 2 * B := by
  have hh : ∀ i, 0 ≤ h i := fun i =>
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
      (log.requests i)
  let X := ∑ t ∈ Finset.range log.steps, log.X t
  let Z := ∑ t ∈ Finset.range log.steps, log.Z t
  have decomp : A - A₀ = X + Xᵀ + Z := by
    rw [log.changes, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Matrix.transpose_sum]
  have rows (i : ι) : ∑ j, |X i j| ≤ h i :=
    (net_rows log.X log.steps i).trans (log.requests i)
  have loads (j : ι) : ∑ i, h i * |X i j| ≤ 2 * euclidean h := by
    apply (net_load log.X log.steps h hh j).trans
    rw [two_mul]
    exact guarded_sum _ (euclidean_nonneg h) (euclidean_nonneg h) log.steps
      (fun t ht => one_charge (log.X t) h j (log.distinct t ht j))
      (fun t ht => log.loadGuard t ht j)
  have symm : Zᵀ = Z := by
    unfold Z
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun t ht => log.symmetric t (Finset.mem_range.mp ht)
  have internal (i : ι) : ∑ j, |Z i j| ≤ 2 * B := by
    apply (net_rows log.Z log.steps i).trans
    rw [show 2 * B = 2 * (B - 1) + 2 by ring]
    exact guarded_sum _ (by linarith) (by norm_num) log.steps
      (fun t ht => log.internalStep t ht i) (fun t ht => log.internalGuard t ht i)
  exact (repair_norm A A₀ X Z h (mul_nonneg (by norm_num) (euclidean_nonneg _))
    (by linarith) decomp rows loads symm internal).2


/-! ## The appearance threshold and the asymptotic operator bound -/

variable {n : ℕ}

/-- Half the number of endpoint requests, i.e. the number of paths if all
requests are served in pairs. -/
def pairs (h : Fin n → ℝ) : ℝ := (∑ i, h i) / 2

/-- The precise integer threshold from the paper, regarded as a real number. -/
def budget (h : Fin n → ℝ) : ℝ :=
  1 + (⌈√(pairs h / √(n : ℝ))⌉₊ : ℝ)

theorem budget_one (h : Fin n → ℝ) : 1 ≤ budget h :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem pairs_bound (h : Fin n → ℝ) :
    pairs h ≤ √(n : ℝ) * euclidean h / 2 := by
  have hc := (le_abs_self _).trans (dot_le (fun _ : Fin n => (1 : ℝ)) h)
  have he : euclidean (fun _ : Fin n => (1 : ℝ)) = √(n : ℝ) := by
    simp [euclidean]
  rw [he] at hc
  simp only [dotProduct, one_mul] at hc
  exact div_le_div_of_nonneg_right hc (by norm_num)

/-- B ≤ 2 + H^(1/4), including the ceiling error. -/
theorem budget_upper (hn : 0 < n) (h : Fin n → ℝ) :
    budget h ≤ 2 + √(euclidean h) := by
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  have hm : pairs h / √(n : ℝ) ≤ euclidean h := by
    apply (div_le_iff₀ hn').mpr
    have h0 := mul_nonneg hn'.le (euclidean_nonneg h)
    rw [mul_comm]
    linarith [pairs_bound h]
  unfold budget
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (pairs h / √(n : ℝ)))
  linarith [Real.sqrt_le_sqrt hm]

/-- Finite bound in terms of the initial squared degree error H alone. -/
theorem ChangeLog.cost {A A₀ : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (log : ChangeLog A A₀ h (budget h)) (hn : 0 < n) :
    opNorm (A - A₀) ≤ (2 * √2 + 2) * √(euclidean h) + 4 := by
  have h1 := log.norm_bound (budget_one h)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
  linarith [budget_upper hn h]

open Filter Topology Asymptotics

/-- The norm cost is o(√n) given only H = o(n²) and valid change logs for all
sufficiently large orders. No separate asymptotic hypothesis on B or max hᵢ. -/
theorem repair_littleO (A A₀ : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (h : (n : ℕ) → Fin n → ℝ)
    (small : (fun n => ∑ i, h n i ^ 2) =o[atTop] (fun n => (n : ℝ) ^ 2))
    (logs : ∀ᶠ n in atTop, Nonempty (ChangeLog (A n) (A₀ n) (h n) (budget (h n)))) :
    (fun n => opNorm (A n - A₀ n)) =o[atTop] (fun n => √(n : ℝ)) := by
  have err : Tendsto (fun n => euclidean (h n) / (n : ℝ)) atTop (𝓝 0) := by
    have aux := small.tendsto_div_nhds_zero.sqrt
    simpa only [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_zero, euclidean] using aux
  have root : Tendsto (fun n => √(euclidean (h n)) / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_div (euclidean_nonneg _), Real.sqrt_zero] using err.sqrt
  have rem : Tendsto (fun n : ℕ => (4 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have upper : Tendsto (fun n => ((2 * √2 + 2) * √(euclidean (h n)) + 4) / √(n : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (root.const_mul (2 * √2 + 2)).add rem
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun hz => False.elim ((Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)).ne' hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ =>
      div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards [logs, eventually_gt_atTop (0 : ℕ)] with n log hn
    obtain ⟨l⟩ := log
    exact div_le_div_of_nonneg_right (l.cost hn) (Real.sqrt_nonneg _)


end
end FlatSpectrum.Repair
