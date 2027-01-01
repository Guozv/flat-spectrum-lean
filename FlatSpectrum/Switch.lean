module
public import FlatSpectrum.SwitchBase

/-! Signed alternating paths of length three and four in simple graphs.
The orientation used for the endpoint charges is kept separate from the
symmetric change of the adjacency matrix. -/
@[expose] public section
noncomputable section
namespace FlatSpectrum.Repair
open Matrix Finset
open scoped Classical

variable {n : ℕ}
private def spin (p : Bool) : ℝ := if p then -1 else 1
private def arc (a x : Fin n) (p : Bool) : Mat n :=
  Matrix.of fun i j => if i = a ∧ j = x then spin p else 0
private def edge (a x : Fin n) (p : Bool) : Mat n := arc a x p + (arc a x p)ᵀ

private theorem arc_row (a x i : Fin n) (p : Bool) :
    ∑ j, arc a x p i j = if i = a then spin p else 0 := by
  by_cases h : i = a <;> simp [arc, h]
private theorem edge_row (a x i : Fin n) (p : Bool) :
    ∑ j, edge a x p i j =
      (if i = a then spin p else 0) + (if i = x then spin p else 0) := by
  simp only [edge, Matrix.add_apply, sum_add_distrib, arc_row, transpose_apply]
  by_cases h : i = x <;> simp [arc,h]

private theorem edge_symm (a x : Fin n) (p : Bool) :
    (edge a x p)ᵀ = edge a x p := by simp [edge, add_comm]

private theorem edge_cost (a x i : Fin n) (p : Bool) :
    ∑ j, |edge a x p i j| ≤ (if i = a then 1 else 0) + (if i = x then 1 else 0) := by
  simp only [edge, Matrix.add_apply, transpose_apply]
  apply (sum_le_sum (s := univ) (fun j _ => abs_add_le (arc a x p i j) (arc a x p j i))).trans
  rw [sum_add_distrib]
  have hs (j l : Fin n) : |arc a x p j l| = if j = a ∧ l = x then 1 else 0 := by
    simp only [arc,of_apply]
    split <;> cases p <;> simp [spin]
  simp only [hs]
  apply add_le_add
  · by_cases h : i = a <;> simp [h]
  · by_cases g : i = x <;> simp [g]

private theorem endpoints_abs (a b x y : Fin n) (p q : Bool) (hne : x ≠ y) (i j : Fin n) :
    |(arc a x p + arc b y q) i j| =
    (if i = a ∧ j = x then (1:ℝ) else 0) + (if i = b ∧ j = y then 1 else 0) := by
  have hs (r : Bool) : |spin r| = 1 := by cases r <;> simp [spin]
  simp only [Matrix.add_apply,arc, Matrix.of_apply]
  split_ifs <;> first | solve | simp [hs] | grind

private theorem endpoints_rows (a b x y : Fin n) (p q : Bool) (hne : x ≠ y) (i : Fin n) :
    ∑ j, |(arc a x p + arc b y q) i j| =
    (if i = a then (1:ℝ) else 0) + (if i = b then 1 else 0) := by
  simp only [endpoints_abs _ _ _ _ p q hne, sum_add_distrib, ite_and]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha,hb]

private theorem endpoints_cols (a b x y : Fin n) (p q : Bool) (hne : x ≠ y) (j : Fin n) :
    ∑ i, |(arc a x p + arc b y q) i j| ≤ 1 := by
  simp only [endpoints_abs _ _ _ _ p q hne, sum_add_distrib]
  by_cases hg : j = x
  · simp [hg,hne]
  · by_cases h : j = y <;> simp [h,hg,hne.symm]

private def Legal (G : SimpleGraph (Fin n)) (D : Mat n) : Prop :=
  ∀ i j, D i j = 0 ∨ (i ≠ j ∧ D i j = 1 - 2 * G.adjMatrix ℝ i j)

private theorem legal_edge (G : SimpleGraph (Fin n)) (a x : Fin n) (p : Bool)
    (ha : x ≠ a) (hp : G.Adj a x ↔ p = true) : Legal G (edge a x p) := by
  intro i j
  by_cases h : i = a ∧ j = x
  · obtain ⟨rfl,rfl⟩ := h
    right
    refine ⟨ha.symm,?_⟩
    cases p <;> norm_num [edge,arc,spin,ha,ha.symm,SimpleGraph.adjMatrix_apply,hp,Function.swap]
  by_cases g : j = a ∧ i = x
  · obtain ⟨rfl,rfl⟩ := g
    right
    refine ⟨ha,?_⟩
    have hp' : G.Adj i j ↔ p = true := (G.adj_comm _ _).trans hp
    cases p <;> norm_num [edge,arc,spin,ha,ha.symm,SimpleGraph.adjMatrix_apply,hp',Function.swap]
  left
  simp only [edge,arc,Matrix.add_apply,Matrix.transpose_apply,of_apply,ite_eq_right h,
    ite_eq_right g,add_zero]

private theorem legal_add {G : SimpleGraph (Fin n)} {D E : Mat n}
    (hd : Legal G D) (he : Legal G E) (h : ∀ i j, D i j ≠ 0 → E i j = 0) :
    Legal G (D + E) := by
  intro i j
  rw [Matrix.add_apply]
  by_cases hi : D i j = 0
  · rw [hi,zero_add]; exact he i j
  · rw [h _ _ hi,add_zero]; exact hd i j

private theorem support_edge {a x i j : Fin n} {p : Bool} (h : edge a x p i j ≠ 0) :
    (i=a ∧ j=x) ∨ (j=a ∧ i=x) := by
  simp only [edge,arc,Matrix.add_apply,transpose_apply,of_apply] at h
  by_contra! H
  rw [ite_eq_right (fun c => H.1 c.1 c.2),ite_eq_right (fun c => H.2 c.1 c.2)] at h
  simp at h

private theorem disj_edges {a x b y : Fin n} {p q : Bool}
    (h : ¬ (a=b ∧ x=y)) (h' : ¬ (a=y ∧ x=b)) (i j : Fin n)
    (hne : edge a x p i j ≠ 0) : edge b y q i j = 0 := by
  by_contra g
  have h1 := support_edge hne
  have h2 := support_edge g
  grind

private theorem realize (G : SimpleGraph (Fin n)) (D : Mat n)
    (hs : Dᵀ = D) (hl : Legal G D) :
    ∃ G' : SimpleGraph (Fin n), G'.adjMatrix ℝ - G.adjMatrix ℝ = D ∧
      ∀ i, (G'.degree i : ℝ) - G.degree i = ∑ j, D i j := by
  let A := G.adjMatrix ℝ + D
  have symm : Aᵀ = A := by simp [A,hs]
  have diag (i) : A i i = 0 := by
    have hi := (hl i i).resolve_right fun h => h.1 rfl
    simp [A,hi]
  have unit (i j) : A i j = 0 ∨ A i j = 1 := by
    rcases hl i j with h|h
    · simp only [A, Matrix.add_apply,h,add_zero,SimpleGraph.adjMatrix_apply]; split <;> simp
    · simp only [A, Matrix.add_apply,h.2,SimpleGraph.adjMatrix_apply]; split <;> norm_num
  let G' : SimpleGraph (Fin n) := {
    Adj := fun i j => A i j = 1
    symm := ⟨fun i j h => (congrArg (fun M : Mat n => M i j) symm).trans h⟩
    loopless := ⟨fun i h => zero_ne_one ((diag i).symm.trans h)⟩ }
  have he : G'.adjMatrix ℝ = A := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply]
    change (if A i j = 1 then (1:ℝ) else 0) = A i j
    rcases unit i j with h|h <;> simp [h]
  have hd : G'.adjMatrix ℝ - G.adjMatrix ℝ = D := by rw [he]; unfold A; abel
  refine ⟨G', hd, fun i => ?_⟩
  have row (H : SimpleGraph (Fin n)) : ∑ j, H.adjMatrix ℝ i j = H.degree i := by
    have hi := SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (a := (1:ℝ)) (v := i)
    change (∑ j, H.adjMatrix ℝ i j * 1) = (H.degree i : ℝ) * 1 at hi
    simpa using hi
  rw [← hd]
  simp only [Matrix.sub_apply, sum_sub_distrib,row]


private theorem mkSwitch (G : SimpleGraph (Fin n)) (a b x y : Fin n) (p q : Bool)
    (S : Finset (Fin n)) (Z : Mat n) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (hl : Legal G (edge a x p + edge b y q + Z))
    (hs : Zᵀ = Z)
    (hrows : ∀ i, ∑ j, Z i j = -((if i=x then spin p else 0) + (if i=y then spin q else 0)))
    (hcost : ∀ i, ∑ j, |Z i j| ≤ 2)
    (hoff : ∀ i, i ∉ S → ∀ j, Z i j = 0)
    (ht : ∑ i, ∑ j, |Z i j| ≤ 4) :
    Nonempty (Switch G a b p q S) := by
  have hsym : (edge a x p + edge b y q + Z)ᵀ = edge a x p + edge b y q + Z := by
    rw [transpose_add, transpose_add, edge_symm, edge_symm, hs]
  obtain ⟨G', hG', hd⟩ := realize G _ hsym hl
  refine ⟨⟨G',arc a x p + arc b y q,Z,?_,?_,endpoints_rows _ _ _ _ _ _ hxy,
    endpoints_cols _ _ _ _ _ _ hxy,?_,hs,hcost,hoff,ht⟩⟩
  · rw [hG', transpose_add]
    unfold edge
    abel
  · intro i
    rw [hd]
    simp only [Matrix.add_apply,sum_add_distrib,edge_row,hrows]
    unfold spin
    ring
  · intro j hj i
    have hjx : j ≠ x := fun h => hj (h.symm ▸ hx)
    have hjy : j ≠ y := fun h => hj (h.symm ▸ hy)
    simp [arc,hjx,hjy]

private theorem endpoints_legal (G : SimpleGraph (Fin n)) (a b x y : Fin n) (p q : Bool)
    (hxa : x ≠ a) (hxb : x ≠ b) (hyb : y ≠ b) (hxy : x ≠ y)
    (hp : G.Adj a x ↔ p = true) (hq : G.Adj b y ↔ q = true) :
    Legal G (edge a x p + edge b y q) :=
  legal_add (legal_edge G _ _ _ hxa hp) (legal_edge G _ _ _ hyb hq)
    (disj_edges (by grind) (by grind))

private theorem opposite (p : Bool) (i x : Fin n) :
    (if i = x then spin (!p) else 0) = -(if i = x then spin p else 0) := by
  split <;> cases p <;> simp [spin]

/-- Equal signs. The case a = b is an alternating triangle. -/
theorem switch3 (G : SimpleGraph (Fin n)) (a b x y : Fin n) (p : Bool)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x ≠ y)
    (hp : G.Adj a x ↔ p = true) (hm : G.Adj x y ↔ p = false)
    (hq : G.Adj b y ↔ p = true) :
    Nonempty (Switch G a b p p {x,y}) := by
  apply mkSwitch G a b x y p p {x,y} (edge x y (!p)) hxy (by simp) (by simp)
  · apply legal_add (endpoints_legal G a b x y p p hxa hxb hyb hxy hp hq)
      (legal_edge G x y (!p) hxy.symm (by simpa using hm))
    intro i j hh
    by_contra hz
    have h := support_edge hz
    have h1 : edge a x p i j = 0 := by
      by_contra h'
      have ht := support_edge h'
      grind
    have h2 : edge b y p i j = 0 := by
      by_contra h'
      have ht := support_edge h'
      grind
    simp [h1,h2] at hh
  · exact edge_symm ..
  · intro i
    rw [edge_row,opposite,opposite]
    ring
  · intro i
    apply (edge_cost x y i _).trans
    split_ifs <;> norm_num
  · intro i hi j
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [edge,arc,Function.swap,hi.1,hi.2]
  · apply (sum_le_sum (s := univ) (fun i _ => edge_cost x y i (!p))).trans
    simp only [sum_add_distrib, sum_ite_eq',mem_univ,ite_true]
    norm_num

/-- Opposite signs. The three distinct internal vertices keep their degrees. -/
theorem switch4 (G : SimpleGraph (Fin n)) (a b x y z : Fin n) (p : Bool)
    (_hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hxy : x ≠ y) (hza : z ≠ a) (hzb : z ≠ b) (hzx : z ≠ x) (hzy : z ≠ y)
    (hp : G.Adj a x ↔ p = true) (hm : G.Adj x z ↔ p = false)
    (hl : G.Adj z y ↔ p = true) (hq : G.Adj b y ↔ p = false) :
    Nonempty (Switch G a b p (!p) {x,y,z}) := by
  have hc (i) : ∑ j, |(edge x z (!p) + edge z y p) i j| ≤
      ((if i=x then (1:ℝ) else 0) + (if i=z then 1 else 0)) +
        ((if i=z then 1 else 0) + (if i=y then 1 else 0)) := by
    simp only [Matrix.add_apply]
    apply (sum_le_sum (s := univ) (fun j _ =>
      abs_add_le (edge x z (!p) i j) (edge z y p i j))).trans
    rw [sum_add_distrib]
    exact add_le_add (edge_cost ..) (edge_cost ..)
  apply mkSwitch G a b x y p (!p) {x,y,z} (edge x z (!p) + edge z y p)
    hxy (by simp) (by simp)
  · apply legal_add (endpoints_legal G a b x y p (!p) hxa hxb hyb hxy hp (by simpa using hq))
      (legal_add (legal_edge G x z (!p) hzx (by simpa using hm))
        (legal_edge G z y p hzy.symm hl) (disj_edges (by grind) (by grind)))
    intro i j hne
    have aux (u v : Fin n) (r : Bool) (hu : u ≠ a ∧ u ≠ b) (hv : v ≠ a ∧ v ≠ b) :
        edge u v r i j = 0 := by
      by_contra hw
      have h := support_edge hw
      have h1 : edge a x p i j = 0 := by
        by_contra h'
        have ht := support_edge h'
        grind
      have h2 : edge b y (!p) i j = 0 := by
        by_contra h'
        have ht := support_edge h'
        grind
      simp [h1,h2] at hne
    rw [Matrix.add_apply,aux x z _ ⟨hxa,hxb⟩ ⟨hza,hzb⟩,
      aux z y _ ⟨hza,hzb⟩ ⟨hya,hyb⟩,add_zero]
  · rw [transpose_add,edge_symm,edge_symm]
  · intro i
    simp only [Matrix.add_apply,sum_add_distrib,edge_row,opposite]
    ring
  · intro i
    apply (hc i).trans
    split_ifs <;> grind
  · intro i hi j
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [edge,arc,Function.swap,hi.1,hi.2.1,hi.2.2]
  · apply (sum_le_sum (s := univ) (fun i _ => hc i)).trans
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    norm_num

end FlatSpectrum.Repair
