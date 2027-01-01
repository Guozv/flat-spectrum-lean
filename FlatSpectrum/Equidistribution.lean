module

public import FlatSpectrum.Harmonic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From Gauss sum equidistribution to simultaneous phases

The sole external input here is the one-variable, untwisted case of the
variable-characteristic theorem of Rojas-León. The independence test is
coefficientwise on characters over finite extensions. We prove it by
constructing exact-order witnesses over explicit finite fields. We also
bound the exceptional small-order characters and pass from weak convergence
to the concrete field and simultaneous inequalities required by §4.
-/

@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical
namespace FlatSpectrum
open Transfer

namespace Gauss

/-- Test independence of the formal sums of the characters killed by
each exponent. A character over any finite extension gives one coefficient.
The condition is unchanged on passing to a larger field by norm pullback,
since the coefficient depends only on the order. -/
def IndependentAt {d : ℕ} (q : ℕ) (e : Fin d → ℕ) : Prop :=
  ∀ c : Fin d → ℤ, (∀ (F : Type) [Field F] [Fintype F] [CharP F q]
    (θ : MulChar F ℂ), (∑ i, if θ ^ e i = 1 then c i else 0) = 0) →
    ∀ i, c i = 0

/-- Euler's theorem places the requisite character on the field of
cardinality `q ^ φ(m)`. -/
theorem character_exact_order {q m : ℕ} [Fact q.Prime] (hm : 0 < m)
    (hc : q.Coprime m) :
    ∃ θ : MulChar (GaloisField q m.totient) ℂ, orderOf θ = m := by
  let := Fintype.ofFinite (GaloisField q m.totient)
  apply MulChar.exists_mulChar_orderOf _ _ (Complex.isPrimitiveRoot_exp m hm.ne')
  rw [← Nat.card_eq_fintype_card, GaloisField.card q _ (Nat.totient_pos.mpr hm).ne']
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Fact.out : q.Prime).pos)).mp
    (Nat.ModEq.pow_totient hc).symm

/-- A maximum exponent in the support of a relation has a witness absent
from every smaller exponent. No ordering of the indices is needed. -/
theorem independent_of_injective {q d : ℕ} [Fact q.Prime] {e : Fin d → ℕ}
    (hinj : Function.Injective e) (hp : ∀ i, 0 < e i)
    (hc : ∀ i, q.Coprime (e i)) : IndependentAt q e := by
  intro c h i
  by_contra hi
  let s := univ.filter fun k => c k ≠ 0
  obtain ⟨k, hk, hmax⟩ := exists_max_image s e ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨θ, hθ⟩ := character_exact_order (hp k) (hc k)
  let := Fintype.ofFinite (GaloisField q (e k).totient)
  have hsum := h _ θ
  rw [Fintype.sum_eq_single k, ite_eq_left (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hθ))] at hsum
  · exact (mem_filter.mp hk).2 hsum
  intro j hj
  split
  · next ht =>
    by_contra hne
    have hd := orderOf_dvd_iff_pow_eq_one.mpr ht
    rw [hθ] at hd
    exact hj (hinj (le_antisymm (hmax _ (mem_filter.mpr ⟨mem_univ _, hne⟩))
      (Nat.le_of_dvd (hp j) hd)))
  · rfl

variable {q d : ℕ} [Fact q.Prime]

abbrev Character (q : ℕ) := MulChar (ZMod q) ℂ

local instance (q : ℕ) [Fact q.Prime] : Fintype (Character q) :=
  Fintype.ofFinite _

theorem card_character (q : ℕ) [Fact q.Prime] :
    Fintype.card (Character q) = q - 1 := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (MulChar.equiv_rootsOfUnity (ZMod q) ℂ).toEquiv,
    Complex.card_rootsOfUnity, ZMod.card_units]

/-- A bound independent of the prime. It suffices to put every excluded
character in the kernel of the same power map. -/
theorem card_small (q B : ℕ) [Fact q.Prime] :
    #{χ : Character q | orderOf χ ≤ B} ≤ B.factorial := by
  have : IsCyclic (Character q) :=
    (MulChar.equiv_rootsOfUnity (ZMod q) ℂ).isCyclic.mpr inferInstance
  apply le_trans _ (IsCyclic.card_pow_eq_one_le (α := Character q) (Nat.factorial_pos B))
  apply card_le_card
  intro χ hχ
  exact mem_filter.mpr ⟨mem_univ _, orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_factorial (orderOf_pos χ) (mem_filter.mp hχ).2)⟩

theorem character_unit (χ : Character q) (t : ZMod q) (ht : t ≠ 0) : ‖χ t‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (Units.mk0 t ht))

theorem high_order {χ : Character q} {D : ℕ} (ho : 4 * D < orderOf χ)
    (m : ℤ) (hm : m ≠ 0) (hD : |m| ≤ 4 * D) :
    ∃ a, a ≠ 0 ∧ χ a ^ m ≠ 1 := by
  by_contra! hn
  have he : χ ^ m = 1 := by
    apply MulChar.ext
    intro a
    rw [MulChar.zpow_apply_coe, MulChar.one_apply_coe, Units.val_zpow_eq_zpow_val]
    exact (map_zpow₀ χ.toMonoidWithZeroHom _ _).trans (hn a a.ne_zero)
  have hd := Int.natAbs_dvd_natAbs.mpr (orderOf_dvd_iff_zpow_eq_one.mpr he)
  rw [Int.natAbs_natCast] at hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd
  rw [← Int.natCast_natAbs] at hD
  omega

theorem standard_phase (q : ℕ) [Fact q.Prime] :
    AdditivePhase (ZMod.stdAddChar (N := q)) where
  add := AddChar.map_add_eq_mul _
  active := ⟨1, fun h => one_ne_zero (ZMod.injective_stdAddChar
    (h.trans (AddChar.map_zero_eq_one _).symm))⟩
  unit t := Circle.norm_coe (ZMod.toCircle t)

/-- The vector in the sign convention of Rojas-León. -/
def point (e : Fin d → ℕ) (χ : Character q) (i : Fin d) : ℂ :=
  -gamma ZMod.stdAddChar (χ ^ e i : Character q)

/-- Exclude only the powers that make a coordinate trivial. -/
def admissible (q : ℕ) [Fact q.Prime] (e : Fin d → ℕ) : Finset (Character q) :=
  univ.filter fun χ => ∀ i, χ ^ e i ≠ 1

/-- The admissibility condition suffices for each normalized Gauss sum
to be on the circle. The proof uses primitivity of the standard additive
character and the product formula for Gauss sums. -/
theorem norm_point {e : Fin d → ℕ} {χ : Character q}
    (hχ : χ ∈ admissible q e) (i : Fin d) : ‖point e χ i‖ = 1 := by
  have ht := gaussSum_mul_gaussSum_eq_card ((mem_filter.mp hχ).2 i)
    (ZMod.isPrimitive_stdAddChar q)
  rw [← star_gaussSum_eq, ZMod.card] at ht
  have hnorm := congrArg norm ht
  rw [norm_mul, norm_star, ← sq, Complex.norm_natCast] at hnorm
  have hsq : Real.sqrt q = ‖gaussSum (χ ^ e i) ZMod.stdAddChar‖ :=
    (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg _)).mpr hnorm.symm
  rw [point, norm_neg, gamma, orderR, ZMod.card, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change ‖gaussSum (χ ^ e i) ZMod.stdAddChar‖ / Real.sqrt q = 1
  rw [← hsq]
  exact div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : q.Prime).pos)).ne'

def embed (z : Fin d → Circle) (i : Fin d) : ℂ := z i

theorem continuous_embed : Continuous (@embed d) :=
  continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i)

local instance (d : ℕ) : MeasurableSpace (Fin d → Circle) := borel _
local instance (d : ℕ) : BorelSpace (Fin d → Circle) := ⟨rfl⟩

/-- Haar probability on the full product torus. -/
def haarMean (f : (Fin d → ℂ) → ℝ) : ℝ :=
  ∫ z : Fin d → Circle, f (embed z) ∂(Measure.haarMeasure ⊤)

theorem haarMean_const (d : ℕ) (c : ℝ) :
    haarMean (fun _ : Fin d → ℂ => c) = c := by
  have hu : (Measure.haarMeasure ⊤ : Measure (Fin d → Circle)) Set.univ = 1 :=
    Measure.haarMeasure_self
  rw [haarMean, integral_const, Measure.real, hu, ENNReal.toReal_one, one_smul]

theorem haarMean_pos {f : (Fin d → ℂ) → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {z : Fin d → Circle} (hz : 0 < f (embed z)) :
    0 < haarMean f :=
  (hc.comp continuous_embed).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun w => hn (embed w)) hz.ne'

end Gauss
open Gauss

/-- One variable, positive exponents, trivial twists and evaluation at 1
in the variable-characteristic equidistribution theorem of Rojas-León.
The tests are continuous on the ambient complex space, restricted to the
torus by `haarMean`. This is a hypothesis, not an axiom or a Lean proof of
the external theorem. -/
def RojasLeon : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ e : Fin d → ℕ, (∀ i, 0 < e i) →
    ∀ f : (Fin d → ℂ) → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], (∀ i, q.Coprime (e i)) →
        IndependentAt q e →
        |(∑ χ ∈ admissible q e, f (point e χ)) / ((admissible q e).card : ℝ) -
          haarMean f| < ε

namespace Gauss

variable {q d B : ℕ} [Fact q.Prime]

/-- At most `B!` characters can be missing from the admissible set
when all exponents lie in the interval from 1 to B. -/
theorem card_admissible (q : ℕ) [Fact q.Prime] {e : Fin d → ℕ}
    (hp : ∀ i, 0 < e i) (hb : ∀ i, e i ≤ B) :
    q - 1 ≤ (admissible q e).card + B.factorial := by
  let small := univ.filter fun χ : Character q => orderOf χ ≤ B
  have hs : univ ⊆ admissible q e ∪ small := by
    intro χ _
    by_cases h : orderOf χ ≤ B
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun i hi => h ?_⟩)
    exact (Nat.le_of_dvd (hp i) (orderOf_dvd_iff_pow_eq_one.mpr hi)).trans (hb i)
  rw [← card_character q, ← card_univ]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_small q B) _))

/-- A positive average forces a positive term even after removing all
small-order characters, once the sample size is large enough. -/
theorem positive_high_order {s : Finset (Character q)} {f : Character q → ℝ}
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hb : ∀ χ, f χ ≤ R)
    (havg : c < (∑ χ ∈ s, f χ) / (s.card : ℝ))
    (hsize : (B.factorial : ℝ) * R / c < (s.card : ℝ)) :
    ∃ χ ∈ s, B < orderOf χ ∧ 0 < f χ := by
  have hcard : 0 < (s.card : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hR) hc.le) hsize
  have hm := (lt_div_iff₀ hcard).mp havg
  have hl := (div_lt_iff₀ hc).mp hsize
  by_contra! hn
  have hu : (∑ χ ∈ s, f χ) ≤ (B.factorial : ℝ) * R := by
    calc
      _ ≤ ∑ χ ∈ s, if orderOf χ ≤ B then R else 0 := by
        apply sum_le_sum
        intro χ hχ
        split
        · exact hb χ
        · exact hn χ hχ (by omega)
      _ = ((s.filter fun χ => orderOf χ ≤ B).card : ℝ) * R := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hR
        exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ s))).trans
          (card_small q B)
  linarith

/-- A tent function supported in a prescribed ball has positive Haar
average. For large primes the total contribution from order ≤ B is less
than half this average. -/
theorem simultaneous (h : RojasLeon) (hd : 0 < d) {e : Fin d → ℕ}
    (hinj : Function.Injective e) (hp : ∀ i, 0 < e i) (hb : ∀ i, e i ≤ B)
    (z : Fin d → Circle) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], ∃ χ : Character q,
      B < orderOf χ ∧ ∀ i, ‖point e χ i - embed z i‖ < τ := by
  let f (x : Fin d → ℂ) := max 0 (τ - ‖x - embed z‖)
  have hf : Continuous f := continuous_const.max
    (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have hfpos : 0 < haarMean f := haarMean_pos hf (fun _ => le_max_left _ _)
    (z := z) (by simp [f, hτ])
  let c := haarMean f / 2
  have hc : 0 < c := half_pos hfpos
  obtain ⟨N, hN⟩ := exists_nat_gt ((B.factorial : ℝ) * τ / c)
  filter_upwards [h d hd e hp f hf c hc, eventually_gt_atTop (N + B.factorial + B)]
    with q hq hlarge
  intro hprime
  have hcop (i : Fin d) : q.Coprime (e i) := by
    apply hprime.out.coprime_iff_not_dvd.mpr
    intro ht
    have := Nat.le_of_dvd (hp i) ht
    have := hb i
    omega
  have hmean := (abs_lt.mp (hq hcop (independent_of_injective hinj hp hcop))).1
  have hcard := card_admissible q hp hb
  obtain ⟨χ, _, hχ, hpos⟩ := positive_high_order (s := admissible q e)
    (f := fun χ => f (point e χ)) (B := B) hτ.le hc
    (fun χ => max_le hτ.le (sub_le_self _ (norm_nonneg _)))
    (by dsimp [c] at hmean ⊢; linarith)
    (hN.trans_le (Nat.cast_le.mpr (by omega)))
  refine ⟨χ, hχ, fun i => ?_⟩
  have ht : 0 < τ - ‖point e χ - embed z‖ :=
    (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
  exact (norm_le_pi_norm (point e χ - embed z) i).trans_lt (sub_pos.mp ht)

end Gauss

/-- §4. Extend the prescribed positive-frequency targets to a whole
even-frequency box, negating them to undo the sign convention of the
equidistribution theorem. We use one extra coordinate so even the empty
box is covered by a positive-dimensional statement. -/
theorem gaussInput_of_rojasLeon (h : RojasLeon) : GaussInput := by
  intro d D j η hj hD hη τ hτ
  let e (k : Fin (D+1)) := 2 * (k.val + 1)
  have hinj : Function.Injective e := by
    intro k l hkl
    apply Fin.ext
    unfold e at hkl
    omega
  have hp (k : Fin (D+1)) : 0 < e k := by unfold e; omega
  have hb (k : Fin (D+1)) : e k ≤ 4 * (D+1) := by unfold e; omega
  let u (i : Fin d) : Circle := ⟨η i, mem_sphere_zero_iff_norm.mpr (hη i)⟩
  let z (k : Fin (D+1)) := -Function.extend j u (fun _ => 1) ((k.val : ℤ) + 1)
  filter_upwards [simultaneous h (Nat.succ_pos D) hinj hp hb z hτ] with q hq
  intro hprime
  have : Fact q.Prime := ⟨hprime⟩
  obtain ⟨χ, ho, hphase⟩ := hq
  refine ⟨ZMod q, inferInstance, inferInstance, ZMod.card q, χ, ZMod.stdAddChar,
    standard_phase q, χ.map_zero, map_mul χ, character_unit χ,
    high_order (D := D) (χ := χ) (by omega), ?_⟩
  intro i hi
  have hbnd := (le_abs_self (j i)).trans (hD i)
  let k : Fin (D+1) := ⟨(j i).toNat - 1, by omega⟩
  have hk : (k.val : ℤ) + 1 = j i := by dsimp [k]; omega
  have hηk : embed z k = -η i := by
    have hz : z k = -u i := by unfold z; rw [hk, hj.extend_apply]
    exact (congrArg (fun w : Circle => (w : ℂ)) hz).trans (Circle.coe_neg (u i))
  have hw : ⇑(χ ^ e k : Character q) = evenPower χ j i := by
    funext t
    have he : (e k : ℤ) = 2 * j i := by unfold e; omega
    rw [MulChar.pow_apply' χ (hp k).ne', evenPower, ← he, zpow_natCast]
  have ht := hphase k
  rw [point, hw, hηk, neg_sub_neg, norm_sub_rev] at ht
  exact ht.le

end FlatSpectrum
