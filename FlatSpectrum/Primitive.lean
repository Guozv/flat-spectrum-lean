module

public import FlatSpectrum.Matching
public import FlatSpectrum.Harmonic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A primitive spectrum by an elementary bounded recursion

Starting at zero, replace V by V + (1 - V²) cos(x) / 2 with a fresh
variable x. Every new mode has a unit coordinate. The pair of new modes
coming from the constant coefficient of 1 - V² already contributes
(1 - E)² / 8 to the increase in coefficient energy E.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace FlatSpectrum.Matching
namespace Primitive

abbrev Freq (m : ℕ) := Fin m → ℤ
variable {m : ℕ}

def mon (b : Freq m) (z : Fin m → ℂ) := ∏ i, z i ^ b i

theorem mon_add (b d : Freq m) {z : Fin m → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    mon (b+d) z = mon b z * mon d z := by
  unfold mon
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => zpow_add₀
    (norm_ne_zero_iff.mp ((hz i).trans_ne one_ne_zero)) _ _

def push (k : ℤ) (b : Freq m) : Freq (m+1) := Fin.cons k b

def tail (b : Freq (m+1)) : Freq m := fun i => b i.succ

@[simp] theorem push_zero (k : ℤ) (b : Freq m) : push k b 0 = k := by simp [push]

@[simp] theorem push_succ (k : ℤ) (b : Freq m) (i : Fin m) :
    push k b i.succ = b i := by simp [push]

@[simp] theorem tail_push (k : ℤ) (b : Freq m) : tail (push k b) = b := by
  funext i; simp [tail]

theorem push_inj (k : ℤ) : Function.Injective (push (m := m) k) :=
  Function.LeftInverse.injective (g := tail) (tail_push k)

theorem neg_push (k : ℤ) (b : Freq m) : -push k b = push (-k) (-b) := by
  funext i
  cases i using Fin.cases <;> simp

theorem mon_push (k : ℤ) (b : Freq m) (z : Fin (m+1) → ℂ) :
    mon (push k b) z = z 0 ^ k * mon b (fun i => z i.succ) := by
  rw [mon, Fin.prod_univ_succ]
  simp [mon]

theorem push_disjoint {k l : ℤ} (h : k ≠ l) (S T : Finset (Freq m)) :
    Disjoint (S.image (push k)) (T.image (push l)) := by
  rw [disjoint_left]
  intro b hb ht
  obtain ⟨a, _, rfl⟩ := mem_image.mp hb
  obtain ⟨c, _, he⟩ := mem_image.mp ht
  exact h (by simpa using congrFun he.symm 0)

structure Stage (m : ℕ) where
  S : Finset (Freq m)
  c : Freq m → ℂ
  unit : ∀ b ∈ S, ∃ i, (b i).natAbs = 1
  symm : ∀ b ∈ S, -b ∈ S ∧ c (-b) = conj (c b)
  bound : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = 1) →
    ∃ r : ℝ, (r : ℂ) = ∑ b ∈ S, c b * mon b z ∧ |r| ≤ 1

namespace Stage
variable (P : Stage m)

def energy := ∑ b ∈ P.S, ‖P.c b‖ ^ 2

def T := insert 0 ((P.S ×ˢ P.S).image fun p => p.1 + p.2)

def conv (b : Freq m) :=
  ∑ p ∈ P.S ×ˢ P.S with p.1 + p.2 = b, P.c p.1 * P.c p.2

def d (b : Freq m) : ℂ := ((if b = 0 then 1 else 0) - P.conv b) / 4

theorem mem_T (a b : Freq m) (ha : a ∈ P.S) (hb : b ∈ P.S) : a + b ∈ P.T :=
  mem_insert_of_mem (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)

theorem neg_T {b : Freq m} (hb : b ∈ P.T) : -b ∈ P.T := by
  rcases mem_insert.mp hb with rfl | h
  · simp [T]
  obtain ⟨⟨i,j⟩, hpair, rfl⟩ := mem_image.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp hpair
  rw [neg_add]
  exact P.mem_T _ _ (P.symm _ hi).1 (P.symm _ hj).1

theorem conv_neg (b : Freq m) : P.conv (-b) = conj (P.conv b) := by
  unfold conv
  rw [map_sum]
  have aux (a : Freq m) (p : Freq m × Freq m)
      (hp : p ∈ (P.S ×ˢ P.S).filter fun p => p.1 + p.2 = a) :
      -p ∈ (P.S ×ˢ P.S).filter fun p => p.1 + p.2 = -a := by
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(P.symm _ hi).1, (P.symm _ hj).1⟩,
      by rw [← he, neg_add]; rfl⟩
  symm
  refine sum_bij' (fun p _ => -p) (fun p _ => -p) (aux b) ?_
    (fun p _ => neg_neg p) (fun p _ => neg_neg p) ?_
  · intro p hp; simpa using aux (-b) p hp
  intro p hp
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [map_mul, ← (P.symm _ hi).2, ← (P.symm _ hj).2]
  rfl

theorem d_neg (b : Freq m) : P.d (-b) = conj (P.d b) := by
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ _
  simp [d, P.conv_neg, apply_ite (conj : ℂ → ℂ), h4]

theorem conv_zero : P.conv 0 = (P.energy : ℂ) := by
  rw [conv, sum_filter, sum_product, energy, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (-i) (P.symm i hi).1]
  · simp [P.symm i hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  intro j _ hj
  simp [add_eq_zero_iff_neg_eq, Ne.symm hj]

theorem d_zero : P.d 0 = (((1 - P.energy) / 4 : ℝ) : ℂ) := by
  simp [d, conv_zero]

theorem eval_conv {z : Fin m → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∑ b ∈ P.T, P.conv b * mon b z = (∑ a ∈ P.S, P.c a * mon a z)^2 := by
  have hm : ∀ p ∈ P.S ×ˢ P.S, p.1 + p.2 ∈ P.T := fun _ h =>
    P.mem_T _ _ (mem_product.mp h).1 (mem_product.mp h).2
  simp only [conv, sum_mul]
  calc
    _ = ∑ b ∈ P.T, ∑ p ∈ P.S ×ˢ P.S with p.1 + p.2 = b,
        P.c p.1 * P.c p.2 * mon (p.1 + p.2) z := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (g := fun p : Freq m × Freq m => p.1 + p.2) hm
        (fun p => P.c p.1 * P.c p.2 * mon (p.1 + p.2) z), sum_product, sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mon_add _ _ hz]
      ring

theorem eval_d {z : Fin m → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∑ b ∈ P.T, P.d b * mon b z = (1 - (∑ a ∈ P.S, P.c a * mon a z)^2) / 4 := by
  simp only [d, div_mul_eq_mul_div, sub_mul, ← sum_div, sum_sub_distrib, eval_conv P hz]
  simp [ite_mul, show 0 ∈ P.T by simp [T], mon]

def newS :=
  (P.S.image (push 0)) ∪ (P.T.image (push 1) ∪ P.T.image (push (-1)))

def newC (b : Freq (m+1)) := if b 0 = 0 then P.c (tail b) else P.d (tail b)

theorem sum_newS {A : Type*} [AddCommMonoid A] (f : Freq (m+1) → A) :
    ∑ b ∈ P.newS, f b = ∑ b ∈ P.S, f (push 0 b) +
      ((∑ b ∈ P.T, f (push 1 b)) + ∑ b ∈ P.T, f (push (-1) b)) := by
  rw [newS, sum_union (disjoint_union_right.mpr
    ⟨push_disjoint (by decide) _ _, push_disjoint (by decide) _ _⟩),
    sum_union (push_disjoint (by decide) _ _),
    sum_image (push_inj _).injOn, sum_image (push_inj _).injOn,
    sum_image (push_inj _).injOn]

theorem new_unit (b : Freq (m+1)) (hb : b ∈ P.newS) : ∃ i, (b i).natAbs = 1 := by
  simp only [newS, mem_union, mem_image] at hb
  rcases hb with ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩
  · obtain ⟨i, hi⟩ := P.unit a ha
    exact ⟨i.succ, by simpa using hi⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

theorem new_symm (b : Freq (m+1)) (hb : b ∈ P.newS) :
    -b ∈ P.newS ∧ P.newC (-b) = conj (P.newC b) := by
  simp only [newS, mem_union, mem_image] at hb
  rcases hb with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [neg_push, neg_zero]
    exact ⟨mem_union_left _ (mem_image_of_mem _ (P.symm a ha).1), by simp [newC, P.symm a ha]⟩
  · rw [neg_push]
    exact ⟨mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (P.neg_T ha))),
      by simp [newC, P.d_neg]⟩
  · rw [neg_push, neg_neg]
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (P.neg_T ha))),
      by simp [newC, P.d_neg]⟩

theorem new_bound (z : Fin (m+1) → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ r : ℝ, (r : ℂ) = ∑ b ∈ P.newS, P.newC b * mon b z ∧ |r| ≤ 1 := by
  let y (i : Fin m) := z i.succ
  have hy (i) : ‖y i‖ = 1 := hz _
  obtain ⟨r, hr, hb⟩ := P.bound y hy
  refine ⟨r + (1 - r^2) * (z 0).re / 2, ?_, ?_⟩
  · rw [sum_newS]
    have he (w : ℂ) : ∑ b ∈ P.T, P.d b * (w * mon b y) = w * ((1 - (r : ℂ)^2) / 4) := by
      rw [hr, ← P.eval_d hy, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [newC, push_zero, tail_push, mon_push, zpow_zero, one_mul, zpow_one,
      zpow_neg, ite_true, ite_false, one_ne_zero, neg_eq_zero]
    rw [he, he, ← hr, ← add_mul, Complex.inv_eq_conj (hz 0), Complex.add_conj]
    push_cast
    ring
  have hr2 : 0 ≤ 1 - r^2 := by nlinarith [abs_le.mp hb |>.1, abs_le.mp hb |>.2]
  obtain ⟨hl, hu⟩ := abs_le.mp ((Complex.abs_re_le_norm (z 0)).trans_eq (hz 0))
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl hr2, sq_nonneg (r+1)]
  · nlinarith [mul_le_mul_of_nonneg_left hu hr2, sq_nonneg (r-1)]

def next : Stage (m+1) := ⟨P.newS, P.newC, P.new_unit, P.new_symm, P.new_bound⟩

theorem energy_next : P.energy + (1 - P.energy)^2 / 8 ≤ P.next.energy := by
  change _ ≤ ∑ b ∈ P.newS, ‖P.newC b‖ ^ 2
  rw [P.sum_newS]
  simp only [newC, push_zero, tail_push, ite_true, ite_false, one_ne_zero, neg_eq_zero]
  have h := single_le_sum (f := fun b => ‖P.d b‖ ^ 2) (fun _ _ => sq_nonneg _)
    (show 0 ∈ P.T by simp [T])
  rw [P.d_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  unfold energy at *
  linarith

end Stage

def initial : Stage 0 where
  S := ∅
  c := 0
  unit := by simp
  symm := by simp
  bound := by intro z _; exact ⟨0, by simp⟩

/-- Below any fixed threshold less than one, the increase in energy
is bounded below by a fixed positive number. -/
theorem exists_large {a : ℝ} (ha : a < 1) :
    ∃ m, ∃ P : Stage m, a < P.energy := by
  by_contra! h
  let u := (1-a)^2/8
  have hu : 0 < u := by unfold u; exact div_pos (sq_pos_of_pos (sub_pos.mpr ha)) (by norm_num)
  have grow (m : ℕ) : ∃ P : Stage m, m * u ≤ P.energy := by
    induction m with
    | zero => exact ⟨initial, by simp [initial, Stage.energy]⟩
    | succ m ih =>
      obtain ⟨P,hP⟩ := ih
      refine ⟨P.next, le_trans ?_ P.energy_next⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      apply add_le_add hP
      unfold u
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_left (h m P) _) 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (a/u)
  obtain ⟨P,hP⟩ := grow m
  exact ((div_lt_iff₀ hu).mp hm).not_ge (hP.trans (h m P))

/-- Append the integer projection as a new first coordinate. The original
unit coordinate is retained, hence primitivity is unchanged. -/
def project (v b : Freq m) : Freq (m+1) := push (∑ i, b i * v i) b

theorem project_inj (v : Freq m) : Function.Injective (project v) :=
  Function.LeftInverse.injective (g := tail) (fun _ => tail_push _ _)

theorem project_neg (v b : Freq m) : -project v b = project v (-b) := by
  simp [project, neg_push]

theorem mon_project (v b : Freq m) {z : Fin (m+1) → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    mon (project v b) z = mon b (fun i => z 0 ^ v i * z i.succ) := by
  have hn : z 0 ≠ 0 := norm_ne_zero_iff.mp ((hz 0).trans_ne one_ne_zero)
  have he (S : Finset (Fin m)) :
      z 0 ^ (∑ i ∈ S, b i * v i) = ∏ i ∈ S, (z 0 ^ v i) ^ b i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi, prod_insert hi, zpow_add₀ hn, ih, mul_comm (b i), zpow_mul]
  rw [project, mon_push, he, mon, mon, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => (mul_zpow _ _ _).symm

end Primitive

open Primitive

/-- A real mean-zero primitive-frequency polynomial of unit energy and
arbitrarily small excess over one in the uniform norm. The distinguished
coordinate separates all modes from zero. -/
theorem primitive_poly {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (S : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℂ) (i₀ : Fin m),
      (∀ b ∈ S, b i₀ ≠ 0 ∧ content b = 1 ∧ -b ∈ S ∧ c (-b) = conj (c b) ∧ c b ≠ 0) ∧
      (∑ b ∈ S, ‖c b‖ ^ 2) = 1 ∧
      ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = 1) → ‖∑ b ∈ S, c b * ∏ i, z i ^ (b i)‖ ≤ 1+ε := by
  have hp : 0 < 1 + ε := by linarith
  have hd := div_pos one_pos hp
  have ha : (1 / (1 + ε)) ^ 2 < (1 : ℝ) := by
    have : (1 : ℝ) / (1 + ε) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    nlinarith
  obtain ⟨m,P,hE⟩ := exists_large ha
  have hpos : 0 < P.energy := lt_trans (sq_pos_of_pos hd) hE
  let t := Real.sqrt P.energy
  have ht : 0 < t := Real.sqrt_pos.mpr hpos
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsq : t ^ 2 = P.energy := Real.sq_sqrt hpos.le
  have hscale : 1 ≤ (1 + ε) * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (Real.le_sqrt_of_sq_le hE.le)
  obtain ⟨v, hv⟩ := exists_nonzero_direction P.S
  let S := P.S.filter (fun b => P.c b ≠ 0)
  have heq {A : Type} [AddCommMonoid A] (f : Freq m → ℂ → A) (hf : ∀ b, f b 0 = 0) :
      ∑ b ∈ S, f b (P.c b) = ∑ b ∈ P.S, f b (P.c b) := by
    refine sum_subset (filter_subset _ _) fun b hb h => ?_
    have : P.c b = 0 := by
      by_contra hc
      exact h (mem_filter.mpr ⟨hb, hc⟩)
    rw [this, hf]
  refine ⟨m+1, S.image (project v), fun b => P.c (tail b) / (t : ℂ), 0, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨haS, hne⟩ := mem_filter.mp ha
    obtain ⟨i, hi⟩ := P.unit a haS
    obtain ⟨hneg, hc⟩ := P.symm a haS
    have hn : a ≠ 0 := by intro h; simp [h] at hi
    have hs : -a ∈ S := mem_filter.mpr ⟨hneg, by rw [hc]; simpa using hne⟩
    refine ⟨by simpa [project] using hv a haS hn,
      primitive_of_unit i.succ (by simpa [project] using hi), ?_, ?_, ?_⟩
    · rw [project_neg]
      exact mem_image_of_mem _ hs
    · simp only [project, neg_push, tail_push, hc, map_div₀, Complex.conj_ofReal]
    · simpa only [project, tail_push] using div_ne_zero hne ht'
  · rw [sum_image (project_inj v).injOn]
    simp only [project, tail_push, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le,
      div_pow, hsq, ← sum_div]
    rw [heq (fun _ c => ‖c‖ ^ 2) (by simp)]
    exact div_self hpos.ne'
  intro z hz
  let y (i : Fin m) := z 0 ^ v i * z i.succ
  have hy (i : Fin m) : ‖y i‖ = 1 := by simp [y, norm_zpow, hz]
  obtain ⟨r,hr,hr'⟩ := P.bound y hy
  change ‖∑ b ∈ S.image (project v), P.c (tail b) / (t : ℂ) * mon b z‖ ≤ _
  rw [sum_image (project_inj v).injOn]
  have htail (b : Freq m) : tail (project v b) = b := tail_push _ _
  simp only [htail, mon_project _ _ hz, div_mul_eq_mul_div, ← sum_div]
  rw [heq (fun b c => c * mon b y) (by simp), ← hr, norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ht.le]
  exact (div_le_iff₀ ht).mpr (hr'.trans hscale)

end FlatSpectrum.Matching
