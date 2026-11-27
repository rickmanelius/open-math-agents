import OMAStatements.S_oeis_a066534

namespace OMA.S_oeis_a066534

open Finset

/-- First-order recurrence: `a m = m * a (m-1) + m * 2 ^ (m-1)` for `m >= 1`. -/
lemma firstOrder : ∀ m : ℕ, 1 ≤ m → a m = m * a (m - 1) + m * 2 ^ (m - 1) := by
  intro m hm
  unfold a
  -- split the sum at k = m - 1
  have hme : m = (m - 1) + 1 := by omega
  nth_rewrite 1 [hme]
  rw [sum_range_succ]
  -- inside the truncated range, m!/k! = m * ((m-1)!/k!)
  have hdvd : ∀ k ∈ range (m - 1), k.factorial ∣ (m - 1).factorial := fun k hk =>
    Nat.factorial_dvd_factorial (by have := Finset.mem_range.mp hk; omega)
  have hterm : ∀ k ∈ range (m - 1),
      m.factorial / k.factorial * 2 ^ k = m * ((m - 1).factorial / k.factorial * 2 ^ k) := by
    intro k hk
    have h1 : m.factorial = m * (m - 1).factorial := by
      have hs := Nat.factorial_succ (m - 1)
      rwa [show m - 1 + 1 = m by omega] at hs
    rw [h1, Nat.mul_div_assoc m (hdvd k hk)]
    ring
  rw [Finset.sum_congr rfl (fun k hk => hterm k hk)]
  rw [← Finset.mul_sum]
  -- the remaining sum is exactly a (m-1), and the last term is m * 2^(m-1)
  have hlast : m.factorial / (m - 1).factorial * 2 ^ (m - 1) = m * 2 ^ (m - 1) := by
    have hs := Nat.factorial_succ (m - 1)
    rw [show m - 1 + 1 = m by omega] at hs
    rw [hs, Nat.mul_comm m (m - 1).factorial, Nat.mul_div_cancel_left _ (Nat.factorial_pos (m - 1))]
  rw [hlast]

end OMA.S_oeis_a066534

-- the conjectured third-order recurrence follows from `firstOrder` by pure algebra
open OMA.S_oeis_a066534 in
theorem OMA.solution : type_of% @OMA.S_oeis_a066534.main := by
  intro n hn
  have e1 := firstOrder n (by omega)
  have e2 := firstOrder (n - 1) (by omega)
  have e3 := firstOrder (n - 2) (by omega)
  rw [show n - 1 - 1 = n - 2 from by omega] at e2
  rw [show n - 2 - 1 = n - 3 from by omega] at e3
  have hp2 : (2 : ℤ) ^ (n - 2) = 2 * (2 : ℤ) ^ (n - 3) := by
    have h : n - 2 = (n - 3) + 1 := by omega
    rw [h, pow_succ]
    ring
  have hp1 : (2 : ℤ) ^ (n - 1) = 4 * (2 : ℤ) ^ (n - 3) := by
    have h : n - 1 = (n - 3) + 2 := by omega
    rw [h, pow_add]
    ring
  have E1 : ((a n : ℕ) : ℤ) = ((n * a (n - 1) + n * 2 ^ (n - 1) : ℕ) : ℤ) := by rw [e1]
  have E2 : ((a (n - 1) : ℕ) : ℤ) = (((n - 1) * a (n - 2) + (n - 1) * 2 ^ (n - 2) : ℕ) : ℤ) := by rw [e2]
  have E3 : ((a (n - 2) : ℕ) : ℤ) = (((n - 2) * a (n - 3) + (n - 2) * 2 ^ (n - 3) : ℕ) : ℤ) := by rw [e3]
  rw [E1, E2, E3]
  push_cast
  rw [E2, E3]
  push_cast
  rw [E3]
  push_cast
  rw [hp1, hp2]
  have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
  have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hc1, hc2]
  ring
