import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R1

-- Reduction OeisA259667.conjecture_2.R1.H2.R1.H2.R1 of step OeisA259667.conjecture_2.R1.H2.R1.H2
-- Credit: @rickmanelius

/-!
# Ternary digits of `4 ^ j` at deep valuations: the third digit above the valuation

The step is the tail `j > 3 ^ 45` of the Erdős ternary digit conjecture for the exponents
`j = 3 ^ v * w` with `v ≥ 1`, `3 ∤ w` and `w ≡ 4` or `7 (mod 9)`: `4 ^ j` has a digit `2` in
base 3.

Proved below with no hypothesis:
* `four_pow_three_pow_two`: for `v ≥ 2`, `4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u` with
  `u ≡ 16 (mod 27)`. Since `(1 + 3 ^ (v + 1) u) ^ w ≡ 1 + 3 ^ (v + 1) u w (mod 3 ^ (2 v + 2))` and
  `2 v + 2 ≥ v + 4`, the digits of `4 ^ j` at the positions `v + 1, v + 2, v + 3` are those of
  `16 w mod 27`. So `w ≡ 13` or `25 (mod 27)` gives the digit `2` at position `v + 3`
  (`regime_three`).
* for `v = 1` the five lowest digits of `4 ^ j` depend on `j mod 81`, and `j ≡ 21` or
  `66 (mod 81)`, that is `w ≡ 7` or `22 (mod 27)`, gives `4 ^ j ≡ 199` or `172 (mod 243)`, with the
  digit `2` at position `4` (`regime_one_valuation`).
These settle a third of the exponents of the step. What is left:
* `H1`: `v = 1` and `w ≡ 4, 13, 16` or `25 (mod 27)`;
* `H2`: `v ≥ 2` and `w ≡ 4, 7, 16` or `22 (mod 27)`.
-/

open OMA.R_OeisA259667_conjecture_2_R1_H2_R1 (two_mem_digits one_add_pow)

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R1

/-- Valuation one, `w ≡ 4, 13, 16, 25 (mod 27)` (here `w = j / 3`). -/
def H1 : Prop := ∀ j : ℕ, 3 ^ 45 < j → 3 ∣ j → ¬ 9 ∣ j →
    (j / 3 % 27 = 4 ∨ j / 3 % 27 = 13 ∨ j / 3 % 27 = 16 ∨ j / 3 % 27 = 25) →
    2 ∈ Nat.digits 3 (4 ^ j)

/-- Valuation at least two, `w ≡ 4, 7, 16, 22 (mod 27)`. -/
def H2 : Prop := ∀ j : ℕ, 3 ^ 45 < j → 9 ∣ j →
    (j / 3 ^ padicValNat 3 j % 27 = 4 ∨ j / 3 ^ padicValNat 3 j % 27 = 7 ∨
      j / 3 ^ padicValNat 3 j % 27 = 16 ∨ j / 3 ^ padicValNat 3 j % 27 = 22) →
    2 ∈ Nat.digits 3 (4 ^ j)

/-- For `v = k + 2`: `4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) u` with `u ≡ 16 (mod 27)`. -/
lemma four_pow_three_pow_two : ∀ k : ℕ, ∃ u, 4 ^ 3 ^ (k + 2) = 1 + 3 ^ (k + 3) * u ∧ u % 27 = 16
  | 0 => ⟨9709, by norm_num, by norm_num⟩
  | k + 1 => by
    obtain ⟨u, hu, hu27⟩ := four_pow_three_pow_two k
    refine ⟨u + 3 ^ (k + 3) * u ^ 2 + 3 ^ (2 * k + 5) * u ^ 3, ?_, ?_⟩
    · have e : 4 ^ 3 ^ (k + 1 + 2) = (4 ^ 3 ^ (k + 2)) ^ 3 := by rw [← pow_mul, ← pow_succ]
      rw [e, hu]
      ring
    · have h1 : 3 ^ (k + 3) * u ^ 2 = 27 * (3 ^ k * u ^ 2) := by ring
      have h2 : 3 ^ (2 * k + 5) * u ^ 3 = 27 * (3 ^ (2 * k + 2) * u ^ 3) := by ring
      rw [h1, h2]
      omega

/-- If `v ≥ 2` and `w ≡ 13, 25 (mod 27)`, the digit at position `v + 3` is `2`. -/
lemma regime_three (v w : ℕ) (hv : 2 ≤ v) (hw : w % 27 = 13 ∨ w % 27 = 25) :
    2 ∈ Nat.digits 3 (4 ^ (3 ^ v * w)) := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
  obtain ⟨u, hu, hu27⟩ := four_pow_three_pow_two k
  obtain ⟨c, hc⟩ := one_add_pow (3 ^ (k + 3) * u) w
  have hN : 4 ^ (3 ^ (k + 2) * w) =
      1 + 3 ^ (k + 3) * (u * w + 27 * (3 ^ k * (u ^ 2 * c))) := by
    rw [pow_mul, hu, hc]
    ring
  have hlt : 1 < 3 ^ (k + 3) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by norm_num)
  apply two_mem_digits (k + 5)
  have e : 3 ^ (k + 5) = 3 ^ (k + 3) * 9 := by rw [pow_add 3 (k + 3) 2]; norm_num
  have hX : (u * w + 27 * (3 ^ k * (u ^ 2 * c))) % 27 = u * w % 27 := by
    rw [Nat.add_mul_mod_self_left]
  have huw : u * w % 27 = 19 ∨ u * w % 27 = 22 := by
    rw [Nat.mul_mod, hu27]
    rcases hw with h | h <;> rw [h] <;> norm_num
  rw [hN, e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hlt, zero_add, ← Nat.mod_mul_right_div_self,
    show (9 : ℕ) * 3 = 27 by norm_num, hX]
  rcases huw with h | h <;> rw [h]

/-- If `j ≡ 21, 66 (mod 81)`, then `4 ^ j ≡ 199, 172 (mod 243)`: digit `2` at position `4`. -/
lemma regime_one_valuation (j : ℕ) (hj : j % 81 = 21 ∨ j % 81 = 66) :
    2 ∈ Nat.digits 3 (4 ^ j) := by
  apply two_mem_digits 4
  have h243 : 4 ^ j % 243 = 199 ∨ 4 ^ j % 243 = 172 := by
    rw [← Nat.div_add_mod j 81, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    rcases hj with h | h <;> rw [h] <;> norm_num
  rw [← Nat.mod_mul_right_div_self, show (3 : ℕ) ^ 4 * 3 = 243 by norm_num]
  rcases h243 with h | h <;> rw [h] <;> norm_num

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 j hj h3 hw47
  have hj0 : j ≠ 0 := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat 3 j := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : 3 ^ v ∣ j := hv ▸ pow_padicValNat_dvd
  have hw3 : ¬ 3 ∣ w := by
    rintro ⟨t, rfl⟩
    have hnd := pow_succ_padicValNat_not_dvd (p := 3) hj0
    rw [← hv] at hnd
    exact hnd ⟨t, by rw [hw, pow_succ]; ring⟩
  have hdiv : j / 3 ^ padicValNat 3 j = w := by
    rw [← hv, hw, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv] at hw47
  have hvpos : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · exfalso
      apply hw3
      rw [hw, h0, pow_zero, one_mul] at h3
      exact h3
    · exact h0
  have h27 : w % 27 = 4 ∨ w % 27 = 7 ∨ w % 27 = 13 ∨ w % 27 = 16 ∨ w % 27 = 22 ∨
      w % 27 = 25 := by omega
  rcases Nat.lt_or_ge v 2 with hv1 | hv2
  · -- valuation exactly one
    have hv1' : v = 1 := by omega
    have hj3 : j = 3 * w := by rw [hw, hv1', pow_one]
    have h9 : ¬ 9 ∣ j := by
      rw [hj3]
      omega
    have hq : j / 3 = w := by omega
    rcases h27 with h | h | h | h | h | h
    · exact h1 j hj h3 h9 (Or.inl (by rw [hq]; exact h))
    · exact regime_one_valuation j (Or.inl (by omega))
    · exact h1 j hj h3 h9 (Or.inr (Or.inl (by rw [hq]; exact h)))
    · exact h1 j hj h3 h9 (Or.inr (Or.inr (Or.inl (by rw [hq]; exact h))))
    · exact regime_one_valuation j (Or.inr (by omega))
    · exact h1 j hj h3 h9 (Or.inr (Or.inr (Or.inr (by rw [hq]; exact h))))
  · have h9 : 9 ∣ j := by
      have h32 : 3 ^ 2 ∣ 3 ^ v := pow_dvd_pow 3 hv2
      rw [hw]
      exact Dvd.dvd.mul_right (by simpa using h32) w
    rcases h27 with h | h | h | h | h | h
    · exact h2 j hj h9 (Or.inl (by rw [hdiv]; exact h))
    · exact h2 j hj h9 (Or.inr (Or.inl (by rw [hdiv]; exact h)))
    · rw [hw]
      exact regime_three v w hv2 (Or.inl h)
    · exact h2 j hj h9 (Or.inr (Or.inr (Or.inl (by rw [hdiv]; exact h))))
    · exact h2 j hj h9 (Or.inr (Or.inr (Or.inr (by rw [hdiv]; exact h))))
    · rw [hw]
      exact regime_three v w hv2 (Or.inr h)

end OMA.R_OeisA259667_conjecture_2_R1_H2_R1_H2_R1
