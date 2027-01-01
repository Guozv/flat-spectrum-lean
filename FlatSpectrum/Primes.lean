module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

/-!
# Prime orders for restriction and padding

The weak prime number theorem gives a prime in each fixed relative interval
at sufficiently large scales. Choosing extremal primes gives a single
sequence working for every interval width. Restriction needs primes above
the desired order, whereas the isolated-vertex padding in §5 uses primes below.
-/

@[expose] public section

namespace FlatSpectrum

open Filter Topology

/-- Restriction: the least prime at least n differs from n by o(n). -/
theorem nearby_primes :
    ∃ q : ℕ → ℕ, (∀ n, n ≤ q n) ∧ (∀ n, Nat.Prime (q n)) ∧
      Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 1) := by
  let q (n : ℕ) := Nat.find (Nat.exists_infinite_primes n)
  have spec (n : ℕ) : n ≤ q n ∧ Nat.Prime (q n) :=
    Nat.find_spec (Nat.exists_infinite_primes n)
  refine ⟨q, fun n => (spec n).1, fun n => (spec n).2, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro c hc
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply (lt_div_iff₀ hn').mpr
    exact (mul_lt_mul_of_pos_right hc hn').trans_le
      ((one_mul _).trans_le (Nat.cast_le.mpr (spec n).1))
  · intro c hc
    obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε < c :=
      ⟨(c - 1) / 2, by linarith, by linarith⟩
    have gaps := tendsto_natCast_atTop_atTop.eventually (Nat.eventually_exists_prime_mem_Ioc hε)
    filter_upwards [gaps, eventually_gt_atTop (0 : ℕ)] with n hp hn
    obtain ⟨p, prime, lower, upper⟩ := hp
    have hq : q n ≤ p :=
      Nat.find_min' (Nat.exists_infinite_primes n) ⟨(Nat.cast_lt.mp lower).le, prime⟩
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (div_lt_iff₀ hn').mpr
      (((Nat.cast_le.mpr hq).trans upper).trans_lt (mul_lt_mul_of_pos_right he hn'))

private theorem last_prime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ (2 ≤ n → p ≤ n) ∧
      ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p := by
  let s := (Finset.range (max n 2 + 1)).filter Nat.Prime
  have mem (r : ℕ) : r ∈ s ↔ r ≤ max n 2 ∧ r.Prime := by
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have nonempty : s.Nonempty := ⟨2, (mem 2).mpr ⟨le_max_right _ _, Nat.prime_two⟩⟩
  obtain ⟨bound, prime⟩ := (mem _).mp (s.max'_mem nonempty)
  refine ⟨s.max' nonempty, prime, fun hn => bound.trans (max_eq_left hn).le, ?_⟩
  intro r hr hrn
  exact s.le_max' r ((mem r).mpr ⟨hrn.trans (le_max_left _ _), hr⟩)

/-- Padding: use the largest prime at most n for n ≥ 2, and 2 at orders 0, 1. -/
theorem nearby_primes_below :
    ∃ q : ℕ → ℕ, (∀ n, 2 ≤ n → q n ≤ n) ∧ (∀ n, Nat.Prime (q n)) ∧
      Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 1) := by
  choose q prime bound maximal using last_prime
  refine ⟨q, bound, prime, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro c hc
    have gaps := tendsto_natCast_atTop_atTop.eventually
      (Nat.eventually_exists_prime_mem_Ioc_sub (sub_pos.mpr hc))
    filter_upwards [gaps, eventually_gt_atTop (0 : ℕ)] with n hp hn
    obtain ⟨p, hprime, lower, upper⟩ := hp
    rw [sub_sub_cancel] at lower
    have hq := maximal n p hprime (Nat.cast_le.mp upper)
    exact (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (lower.trans_le (Nat.cast_le.mpr hq))
  · intro c hc
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    apply (div_lt_iff₀ hn').mpr
    exact ((Nat.cast_le.mpr (bound n hn)).trans_eq (one_mul _).symm).trans_lt
      (mul_lt_mul_of_pos_right hc hn')

end FlatSpectrum
