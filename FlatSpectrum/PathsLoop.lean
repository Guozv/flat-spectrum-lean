module

public import FlatSpectrum.Paths
public import FlatSpectrum.Switch

/-! Serving the requests. The remaining integral error decreases by two at
every step, and each prefix yields a ChangeLog for the current graph. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology Asymptotics
open scoped Classical
namespace FlatSpectrum.Repair

variable {n k m : ℕ} {G G₀ : SimpleGraph (Fin n)}

/-- Number of outstanding requests at a vertex. -/
def pending (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : ℕ :=
  (G.degree i - k) + (k - G.degree i)

theorem cast_pending (i : Fin n) : (pending G k i : ℝ) = errors G k i := by
  unfold pending errors
  rcases le_total (G.degree i) k with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Handshaking gives the parity of the outstanding requests, even after switches. -/
theorem even_pending (G : SimpleGraph (Fin n)) (hpar : Even (n*k)) :
    Even (∑ i, pending G k i) := by
  have he : Even (∑ i, (G.degree i + k)) := by
    rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact (even_two_mul _).add hpar
  rw [Nat.even_iff, sum_nat_mod] at he ⊢
  have hi (i : Fin n) : pending G k i % 2 = (G.degree i + k) % 2 := by
    unfold pending
    omega
  simpa only [hi] using he

/-- The sign is read from the current degree. True means that an edge must be deleted. -/
def removeAt (G : SimpleGraph (Fin n)) (k : ℕ) (i : Fin n) : Bool :=
  decide (k < G.degree i)

def covers (G : SimpleGraph (Fin n)) (k : ℕ) (a b : Fin n) : Prop :=
  ∀ i, (if i = a then 1 else 0) + (if i = b then 1 else 0) ≤ pending G k i

theorem next_pair (hpar : Even (n*k)) (hp : (∑ i, pending G k i) ≠ 0) :
    ∃ a b, covers G k a b := by
  have h2 : 2 ≤ ∑ i, pending G k i := by
    have := Nat.even_iff.mp (even_pending G hpar)
    omega
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hp
  by_cases hm : 2 ≤ pending G k a
  · refine ⟨a,a,fun i => ?_⟩
    by_cases hi : i = a <;> simp [hi,hm]
  have hb : ∃ b, b ≠ a ∧ pending G k b ≠ 0 := by
    by_contra! hn
    rw [sum_eq_single a (fun b _ h => hn b h) (by simp)] at h2
    exact hm h2
  obtain ⟨b,hba,hb⟩ := hb
  refine ⟨a,b,fun i => ?_⟩
  split_ifs <;> subst_vars <;> omega

variable {a b : Fin n} {S : Finset (Fin n)}

theorem Switch.reduction
    (s : Switch G a b (removeAt G k a) (removeAt G k b) S) (hc : covers G k a b) (i : Fin n) :
    (∑ j, |s.X i j|) + errors s.G' k i = errors G k i := by
  let u (x : Fin n) : ℝ := if i = x then 1 else 0
  have hbound : u a + u b ≤ errors G k i := by
    rw [← cast_pending]
    unfold u
    specialize hc i
    split_ifs at hc ⊢ <;> exact_mod_cast hc
  have he (x : Fin n) :
      (if i = x then (if removeAt G k x then (-1 : ℝ) else 1) else 0) =
      (if k < G.degree i then -u x else u x) := by
    by_cases hx : i = x
    · subst x
      simp [u,removeAt]
    · simp [u,hx]
  have hd := s.degrees i
  rw [he, he] at hd
  rw [s.rows]
  change u a + u b + errors s.G' k i = errors G k i
  unfold errors at *
  by_cases h : k < G.degree i
  · have h' : (k : ℝ) < G.degree i := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left h] at hd
    rw [abs_of_pos (sub_pos.mpr h')] at hbound ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ (s.G'.degree i : ℝ) - k)]
    linarith
  · have h' : (G.degree i : ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
    rw [ite_eq_right h, ite_eq_right h] at hd
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hbound ⊢
    rw [abs_of_nonpos (by linarith : (s.G'.degree i : ℝ) - k ≤ 0)]
    linarith

theorem Switch.reduction_sum
    (s : Switch G a b (removeAt G k a) (removeAt G k b) S) (hc : covers G k a b) :
    2 + ∑ i, errors s.G' k i = ∑ i, errors G k i := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => s.reduction hc i)
  simp [sum_add_distrib, s.rows] at h
  simpa only [one_add_one_eq_two] using h


/-- For a given pair of requests, produce a switch with the required guards. -/
theorem Room.switch (r : Room G k m (insert a (insert b S))) (p q : Bool)
    (he : a = b → p = q) :
    ∃ T : Finset (Fin n), Disjoint T (insert a (insert b S)) ∧
      Nonempty (Switch G a b p q T) := by
  by_cases hp : p = q
  · subst q
    obtain ⟨x,y,hx,hy,hxy,h₁,h₂,h₃⟩ := r.path3 a b p
    refine ⟨{x,y}, disjoint_insert_left.mpr ⟨hx,disjoint_singleton_left.mpr hy⟩, ?_⟩
    simp only [mem_insert, not_or] at hx hy
    exact switch3 G a b x y p hx.1 hx.2.1 hy.1 hy.2.1 hxy h₁ h₂ h₃
  · have hab : a ≠ b := fun h => hp (he h)
    have hq : q = !p := by cases p <;> cases q <;> simp_all
    subst q
    obtain ⟨x,y,z,hx,hy,hxy,hz,hzx,hzy,h₁,h₂,h₃,h₄⟩ := r.path4 a b p
    refine ⟨{x,y,z}, disjoint_insert_left.mpr ⟨hx,disjoint_insert_left.mpr ⟨hy,disjoint_singleton_left.mpr hz⟩⟩, ?_⟩
    simp only [mem_insert, not_or] at hx hy hz
    exact switch4 G a b x y z p hab hx.1 hx.2.1 hy.1 hy.2.1 hxy hz.1 hz.2.1 hzx hzy
      h₁ h₂ h₃ h₄

abbrev History (G₀ G : SimpleGraph (Fin n)) (k : ℕ) :=
  ChangeLog (G.adjMatrix ℝ) (G₀.adjMatrix ℝ) (errors G₀ k) (budget (errors G₀ k))

/-- The first invariant accounts for requests one vertex at a time.
The second allocates four units of internal edge incidence per served pair. -/
structure Valid (l : History G₀ G k) : Prop where
  balance : ∀ i, (∑ t ∈ range l.steps, ∑ j, |l.X t i j|) + errors G k i = errors G₀ k i
  internal : (∑ i, l.spent i) + 2 * (∑ i, errors G k i) ≤ 2 * (∑ i, errors G₀ k i)

theorem Valid.room {l : History G₀ G k} (v : Valid l) (r : Adequate G₀ k m) (a b : Fin n) :
    Room G k m (l.blocked a b) := by
  apply r.room
  · have h : 0 ≤ ∑ i, errors G k i := sum_nonneg fun _ _ => abs_nonneg _
    unfold pairs
    linarith [v.internal]
  · intro i
    rw [← v.balance i]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem initial (G₀ : SimpleGraph (Fin n)) (k : ℕ) :
    ∃ l : History G₀ G₀ k, Valid l := by
  let l : History G₀ G₀ k := {
    steps := 0
    X := fun _ => 0
    Z := fun _ => 0
    changes := by simp
    requests := by simp [errors]
    distinct := by simp
    loadGuard := by simp
    symmetric := by simp
    internalStep := by simp
    internalGuard := by simp }
  exact ⟨l, by constructor <;> simp [l,ChangeLog.spent]⟩


/-- Appending a switch preserves both local guards, including repeated
edge toggles, and the two global invariants. -/
theorem Valid.append {l : History G₀ G k} (v : Valid l)
    (s : Switch G a b (removeAt G k a) (removeAt G k b) S)
    (hd : Disjoint S (l.blocked a b)) (hc : covers G k a b) :
    ∃ l' : History G₀ s.G' k, Valid l' := by
  let X (t : ℕ) := if t < l.steps then l.X t else s.X
  let Z (t : ℕ) := if t < l.steps then l.Z t else s.Z
  have hX (t : ℕ) (ht : t < l.steps) : X t = l.X t := by simp [X,ht]
  have hZ (t : ℕ) (ht : t < l.steps) : Z t = l.Z t := by simp [Z,ht]
  have hX' : X l.steps = s.X := by simp [X]
  have hZ' : Z l.steps = s.Z := by simp [Z]
  have hb (i : Fin n) :
      (∑ t ∈ range (l.steps + 1), ∑ j, |X t i j|) + errors s.G' k i = errors G₀ k i := by
    rw [sum_range_succ, hX', add_assoc, s.reduction hc i, ← v.balance i]
    congr 1
    exact sum_congr rfl fun t ht => by rw [hX t (mem_range.mp ht)]
  have hchange : s.G'.adjMatrix ℝ - G₀.adjMatrix ℝ =
      ∑ t ∈ range (l.steps+1), (X t + (X t)ᵀ + Z t) := by
    rw [sum_range_succ,hX',hZ', ← s.changes]
    have hp : ∑ t ∈ range l.steps, (X t + (X t)ᵀ + Z t) = G.adjMatrix ℝ - G₀.adjMatrix ℝ := by
      rw [l.changes]
      exact sum_congr rfl fun t ht => by
        rw [hX t (mem_range.mp ht),hZ t (mem_range.mp ht)]
    rw [hp]
    abel
  have hLoad (t) (ht : t < l.steps+1) (j)
      (hp : 0 < ∑ i, errors G₀ k i * |X t i j|) :
      ∑ r ∈ range t, ∑ i, errors G₀ k i * |X r i j| ≤ euclidean (errors G₀ k) := by
    have he : ∑ r ∈ range t, ∑ i, errors G₀ k i * |X r i j| =
        ∑ r ∈ range t, ∑ i, errors G₀ k i * |l.X r i j| := by
      apply sum_congr rfl
      intro r hr
      rw [hX r ((mem_range.mp hr).trans_le (Nat.le_of_lt_succ ht))]
    rw [he]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
    · rw [hX t h] at hp
      exact l.loadGuard t h j hp
    · subst t
      rw [hX'] at hp
      have hj : j ∈ S := by
        by_contra hn
        simp [s.outsideX j hn] at hp
      exact (l.allowed (disjoint_left.mp hd hj)).2.2.1
  have hInternal (t) (ht : t < l.steps+1) (i)
      (hp : 0 < ∑ j, |Z t i j|) :
      ∑ r ∈ range t, ∑ j, |Z r i j| ≤ 2 * (budget (errors G₀ k) - 1) := by
    have he : ∑ r ∈ range t, ∑ j, |Z r i j| =
        ∑ r ∈ range t, ∑ j, |l.Z r i j| := by
      apply sum_congr rfl
      intro r hr
      rw [hZ r ((mem_range.mp hr).trans_le (Nat.le_of_lt_succ ht))]
    rw [he]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
    · rw [hZ t h] at hp
      exact l.internalGuard t h i hp
    · subst t
      rw [hZ'] at hp
      have hi : i ∈ S := by
        by_contra hn
        simp [s.outsideZ i hn] at hp
      exact (l.allowed (disjoint_left.mp hd hi)).2.2.2
  let l' : History G₀ s.G' k :=
    { steps := l.steps + 1
      X := X
      Z := Z
      changes := hchange
      requests := fun i => (le_add_of_nonneg_right (show 0 ≤ errors s.G' k i from
        abs_nonneg _)).trans_eq (hb i)
      distinct := by
        intro t ht j
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
        · rw [hX t h]
          exact l.distinct t h j
        · rw [h,hX']
          exact s.distinct j
      loadGuard := hLoad
      symmetric := by
        intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
        · rw [hZ t h]
          exact l.symmetric t h
        · rw [h,hZ']
          exact s.symmetric
      internalStep := by
        intro t ht i
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
        · rw [hZ t h]
          exact l.internalStep t h i
        · rw [h,hZ']
          exact s.internalStep i
      internalGuard := hInternal }
  refine ⟨l',hb,?_⟩
  have hspent (i : Fin n) : l'.spent i = l.spent i + ∑ j, |s.Z i j| := by
    change (∑ t ∈ range (l.steps+1), ∑ j, |Z t i j|) = _
    rw [sum_range_succ, hZ']
    congr 1
    exact sum_congr rfl fun t ht => by rw [hZ t (mem_range.mp ht)]
  simp_rw [hspent]
  rw [sum_add_distrib]
  linarith only [v.internal, s.totalZ, s.reduction_sum hc]


/-- Repeatedly serve one pair. The induction bound is an integer, while
the accounting inequalities remain over the reals. -/
private theorem finish (r : Adequate G₀ k m) (hpar : Even (n*k)) (fuel : ℕ)
    (h : (∑ i, pending G k i) ≤ fuel) (l : History G₀ G k) (v : Valid l) :
    ∃ H : SimpleGraph (Fin n), H.IsRegularOfDegree k ∧ Nonempty (History G₀ H k) := by
  induction fuel using Nat.strong_induction_on generalizing G with
  | ind fuel ih =>
    by_cases hp : (∑ i, pending G k i) = 0
    · refine ⟨G, ?_, ⟨l⟩⟩
      intro i
      have hi := (single_le_sum (f := pending G k) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans_eq hp
      unfold pending at hi
      omega
    obtain ⟨a,b,hc⟩ := next_pair hpar hp
    have hr := v.room r a b
    unfold ChangeLog.blocked at hr
    obtain ⟨S,hd,⟨s⟩⟩ := hr.switch (removeAt G k a) (removeAt G k b)
      (fun h => congrArg (removeAt G k) h)
    obtain ⟨l',v'⟩ := v.append s hd hc
    have h' : (∑ i, pending s.G' k i) < ∑ i, pending G k i := by
      apply (Nat.cast_lt (α := ℝ)).mp
      simp only [Nat.cast_sum, cast_pending]
      linarith only [s.reduction_sum hc]
    exact ih _ (h'.trans_le h) le_rfl l' v'

/-- Finite repair theorem. All hypotheses are numerical tests on the initial
graph. In particular no hypothesis on the existence of paths is needed. -/
theorem Adequate.repair (r : Adequate G₀ k m) (hpar : Even (n*k)) :
    ∃ H : SimpleGraph (Fin n), H.IsRegularOfDegree k ∧ Nonempty (History G₀ H k) := by
  obtain ⟨l,v⟩ := initial G₀ k
  exact finish r hpar _ le_rfl l v

end FlatSpectrum.Repair

namespace FlatSpectrum

/-- The path and log input to regular graph existence follows from the
density assumptions alone. -/
theorem pathInput {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) : PathInput ρ := by
  intro k G₀ hpar hk small spec
  have he : ∀ᶠ n in atTop, ∃ H : SimpleGraph (Fin n),
      H.IsRegularOfDegree (k n) ∧ Nonempty (Repair.History (G₀ n) H (k n)) := by
    filter_upwards [hpar, Repair.eventually_adequate hρ hρ' k G₀ hk small spec] with n hp ha
    obtain ⟨m,r⟩ := ha
    exact r.repair hp.2
  let P (n : ℕ) (H : SimpleGraph (Fin n)) :=
    H.IsRegularOfDegree (k n) ∧ Nonempty (Repair.History (G₀ n) H (k n))
  let G : GraphSeq := fun n => if h : ∃ H, P n H then h.choose else G₀ n
  refine ⟨G,?_⟩
  filter_upwards [he] with n hn
  change P n (G n)
  change ∃ H, P n H at hn
  rw [show G n = hn.choose by simp [G,hn]]
  exact hn.choose_spec

end FlatSpectrum

