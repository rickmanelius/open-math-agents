import OMAReductions.R_OeisA215926_conjecture_1_R1
import Mathlib

-- Reduction OeisA215926.conjecture_1.R1.H1.R1 of step OeisA215926.conjecture_1.R1.H1
-- Credit: @rickmanelius

/-!
# A215926, step H1: an odd almost perfect number is a square with three or more prime factors

The step asks that the only odd `k` with `1 + σ(k) = 2 k` (an odd almost perfect number) is
`k = 1`.

Proved below, with no hypothesis:

* `square_of_odd_sigma`: an odd number with odd `σ` is a square; since `σ(k) = 2 k - 1` is odd,
  `k` is a square;
* `sigma_mul_prod_lt`, by induction over coprime factorizations: the abundancy bound
  `σ(n) ∏ (p - 1) < n ∏ p` over the prime factors `p` of `n ≥ 2`;
* `small_support`: for at most two distinct odd prime factors, `∏ p/(p - 1) ≤ 3/2 · 5/4 = 15/8`,
  so `σ(k) < 15 k/8 < 2 k - 1` once `k ≥ 9`.

So a counterexample is an odd square with at least three distinct prime factors. Each hypothesis
is the step restricted to one side of the split on whether `3 ∣ k`.

* `H1`: `3 ∣ k`.
* `H2`: `3 ∤ k`.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1

open ArithmeticFunction


/-- Geometric sums of an odd number have the parity of the number of terms. -/
lemma geom_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hp]
      simp
    rw [this]
    omega

/-- An odd prime power with positive exponent has an odd base. -/
lemma odd_base {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hodd : Odd (p ^ k)) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · subst h
    exfalso
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.odd_iff, Nat.mul_mod_left] at hodd
    exact absurd hodd (by norm_num)
  · exact h

/-- An odd `n` with odd `σ(n)` is a square. -/
lemma square_of_odd_sigma (n : ℕ) : Odd n → Odd (sigma 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd hs
    have hp2 := odd_base hp hk hodd
    rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, geom_mod_two hp2 k] at hs
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    exact ⟨p ^ j, by ring⟩
  | zero =>
    intro h
    exact absurd h (by decide)
  | one =>
    intro _ _
    exact ⟨1, (one_mul 1).symm⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hs
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    obtain ⟨r, rfl⟩ := iha hoa hs.1
    obtain ⟨t, rfl⟩ := ihb hob hs.2
    exact ⟨r * t, by ring⟩

/-- The abundancy bound `σ(n)/n < ∏_{p ∣ n} p/(p - 1)`, with denominators cleared. -/
lemma sigma_mul_prod_lt (n : ℕ) : 2 ≤ n →
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Finset.prod_singleton,
      sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul_add (p - 1) (k + 1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    rw [← pow_succ]
    omega
  | zero =>
    intro h
    omega
  | one =>
    intro h
    omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab),
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab),
      isMultiplicative_sigma.map_mul_of_coprime hab]
    have h1 := iha (by omega)
    have h2 := ihb (by omega)
    calc sigma 1 a * sigma 1 b *
          ((∏ p ∈ a.primeFactors, (p - 1)) * ∏ p ∈ b.primeFactors, (p - 1))
        = (sigma 1 a * ∏ p ∈ a.primeFactors, (p - 1)) *
            (sigma 1 b * ∏ p ∈ b.primeFactors, (p - 1)) := by ring
      _ < (a * ∏ p ∈ a.primeFactors, p) * (b * ∏ p ∈ b.primeFactors, p) :=
          mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
      _ = a * b * ((∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p) := by ring

/-- With at most two distinct odd prime factors, `∏ p/(p - 1) ≤ 3/2 · 5/4 = 15/8`. -/
lemma small_support {k : ℕ} (hodd : Odd k) (hk : 9 ≤ k) (hc : k.primeFactors.card ≤ 2) :
    1 + sigma 1 k ≠ 2 * k := by
  intro heq
  have hbound := sigma_mul_prod_lt k (by omega)
  have hprime : ∀ p ∈ k.primeFactors, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have h2 := hpp.two_le
    rcases hpp.eq_two_or_odd with h | h
    · subst h
      exact absurd (even_iff_two_dvd.2 hpk) (Nat.not_even_iff_odd.2 hodd)
    · exact ⟨by omega, h⟩
  have hkey : 8 * ∏ p ∈ k.primeFactors, p ≤ 15 * ∏ p ∈ k.primeFactors, (p - 1) := by
    have hpos : 0 < k.primeFactors.card :=
      (Nat.nonempty_primeFactors.2 (by omega)).card_pos
    rcases (show k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 by omega) with h1 | h2
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      have h3 := (hprime p (by rw [hp]; exact Finset.mem_singleton_self p)).1
      rw [hp, Finset.prod_singleton, Finset.prod_singleton]
      omega
    · obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.1 h2
      have hp := hprime p (by rw [hS]; simp)
      have hq := hprime q (by rw [hS]; simp)
      rw [hS, Finset.prod_pair hpq, Finset.prod_pair hpq]
      have hsum : 8 ≤ p + q := by omega
      obtain ⟨c, rfl⟩ : ∃ c, p = c + 3 := ⟨p - 3, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, q = d + 3 := ⟨q - 3, by omega⟩
      rw [show c + 3 - 1 = c + 2 by omega, show d + 3 - 1 = d + 2 by omega]
      nlinarith [Nat.zero_le (c * d)]
  have e1 : sigma 1 k * (8 * ∏ p ∈ k.primeFactors, p) ≤
      sigma 1 k * (15 * ∏ p ∈ k.primeFactors, (p - 1)) := Nat.mul_le_mul (le_refl _) hkey
  have e3 : (1 + sigma 1 k) * ∏ p ∈ k.primeFactors, p = 2 * k * ∏ p ∈ k.primeFactors, p := by
    rw [heq]
  have e4 : 9 * ∏ p ∈ k.primeFactors, p ≤ k * ∏ p ∈ k.primeFactors, p :=
    Nat.mul_le_mul hk (le_refl _)
  nlinarith [e1, hbound, e3, e4, Nat.zero_le (∏ p ∈ k.primeFactors, p)]

/-- The step for odd squares `k` with at least three distinct prime factors and `3 ∣ k`. -/
def H1 : Prop := ∀ k : ℕ, Odd k → IsSquare k → 3 ≤ k.primeFactors.card → 3 ∣ k →
    1 + sigma 1 k ≠ 2 * k

/-- The step for odd squares `k` with at least three distinct prime factors and `3 ∤ k`. -/
def H2 : Prop := ∀ k : ℕ, Odd k → IsSquare k → 3 ≤ k.primeFactors.card → ¬ 3 ∣ k →
    1 + sigma 1 k ≠ 2 * k

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1.H1 := by
  intro h1 h2 k hodd heq
  by_contra hk1
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hsodd : Odd (sigma 1 k) := ⟨k - 1, by omega⟩
  obtain ⟨r, hr⟩ := square_of_odd_sigma k hodd hsodd
  have hsq : IsSquare k := ⟨r, hr⟩
  have hk9 : 9 ≤ k := by
    have hro : Odd r := (Nat.odd_mul.1 (hr ▸ hodd)).1
    obtain ⟨j, rfl⟩ := hro
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      norm_num at hr
      exact absurd hr hk1
    · nlinarith
  have hcard : 3 ≤ k.primeFactors.card := by
    by_contra hlt
    exact small_support hodd hk9 (by omega) heq
  by_cases h3 : 3 ∣ k
  · exact h1 k hodd hsq hcard h3 heq
  · exact h2 k hodd hsq hcard h3 heq

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1
