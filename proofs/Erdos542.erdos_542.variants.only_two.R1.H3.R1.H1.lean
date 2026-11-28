import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1
import Mathlib

-- Step Erdos542.erdos_542.variants.only_two.R1.H3.R1.H1: hypothesis H1 of reduction Erdos542.erdos_542.variants.only_two.R1.H3.R1
-- Credit: @rickmanelius

/-! The next level: an lcm-free `A` whose members all exceed `n / 4`. Split `A` into the levels
`(n/4, n/3]`, `(n/3, n/2]` and `(n/2, n]`. A member `a` of the lowest level excludes `2 a` and
`3 a`, a member `b` of the middle level excludes `2 b`, and all these multiples lie in `(n/2, n]`,
pairwise distinct (`3 a = 2 b` would give `lcm (a, b) ∣ 3 a ≤ n`). Hence
`∑ 1/a ≤ H(n/2, n] + H(n/3, n/2] / 2 + H(n/4, n/3] / 6`. With `h, t, f = ⌊n/2⌋, ⌊n/3⌋, ⌊n/4⌋`
the right side is at most `log (n ^ 6 / (h ^ 3 t ^ 2 f)) / 6`, and `n ^ 6 ≤ 403 h ^ 3 t ^ 2 f < e ^ 6 h ^ 3 t ^ 2 f`
except for `n = 13, 14, 15, 17, 19, 23`, where the harmonic sums are evaluated exactly (the largest
value, at `n = 23`, is about `0.98`). The limit of the bound is about `0.944`. -/

open Finset

namespace OMA.PE542H1

/-- A member `a` and a multiple `k a ≤ n` with `k ≥ 2` cannot both lie in an lcm-free set. -/
theorem mult_excluded {n : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) {a k : ℕ}
    (ha : a ∈ A) (hk : 2 ≤ k) (hka : k * a ∈ A) (hle : k * a ≤ n) : False := by
  have ha1 : 1 ≤ a := (mem_Icc.mp (hA.1 ha)).1
  have hne : a ≠ k * a := by nlinarith
  have hl : n < Nat.lcm a (k * a) := hA.2 (mem_coe.mpr ha) (mem_coe.mpr hka) hne
  rw [Nat.lcm_eq_right (Dvd.intro_left k rfl)] at hl
  omega

theorem sum_Ioc_eq_range (a : ℕ) (f : ℕ → ℝ) : ∀ b, a ≤ b →
    ∑ m ∈ Ioc a b, f m = ∑ i ∈ range (b - a), f (a + 1 + i) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih, show k + 1 - a = (k - a) + 1 by omega,
      Finset.sum_range_succ, show a + 1 + (k - a) = k + 1 by omega]

/-- The three-level bound for lcm-free sets above `n / 4`. -/
theorem sum_inv_le_three_levels (n : ℕ) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (hmid : ∀ a ∈ A, n < 4 * a) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ m ∈ Ioc (n / 2) n, (1 : ℝ) / m +
      (1 / 2) * ∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℝ) / m +
      (1 / 6) * ∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℝ) / m := by
  classical
  have hmemA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hA.1 ha)
  set L3 := A.filter (fun a => 3 * a ≤ n) with hL3
  set B := A.filter (fun a => ¬ 3 * a ≤ n) with hB
  set L2 := B.filter (fun a => 2 * a ≤ n) with hL2
  set L1 := B.filter (fun a => ¬ 2 * a ≤ n) with hL1
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = ∑ a ∈ L3, (1 : ℝ) / a + ∑ a ∈ B, (1 : ℝ) / a :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hsplitB : ∑ a ∈ B, (1 : ℝ) / a = ∑ a ∈ L2, (1 : ℝ) / a + ∑ a ∈ L1, (1 : ℝ) / a :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have mL3 : ∀ a ∈ L3, a ∈ A ∧ 3 * a ≤ n := fun a ha => by
    rw [hL3, mem_filter] at ha; exact ha
  have mL2 : ∀ a ∈ L2, a ∈ A ∧ ¬ 3 * a ≤ n ∧ 2 * a ≤ n := fun a ha => by
    rw [hL2, mem_filter, hB, mem_filter] at ha; exact ⟨ha.1.1, ha.1.2, ha.2⟩
  have mL1 : ∀ a ∈ L1, a ∈ A ∧ ¬ 2 * a ≤ n := fun a ha => by
    rw [hL1, mem_filter, hB, mem_filter] at ha; exact ⟨ha.1.1, ha.2⟩
  set E2 := L3.image (fun a => 2 * a) with hE2
  set E3 := L3.image (fun a => 3 * a) with hE3
  set F := L2.image (fun a => 2 * a) with hF
  have sub1 : L1 ⊆ Ioc (n / 2) n := fun a ha => by
    have := mL1 a ha; have := hmemA a this.1; rw [mem_Ioc]; constructor <;> omega
  have subE2 : E2 ⊆ Ioc (n / 2) n := fun m hm => by
    rw [hE2, mem_image] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have h1 := mL3 a ha; have := hmid a h1.1; rw [mem_Ioc]; constructor <;> omega
  have subE3 : E3 ⊆ Ioc (n / 2) n := fun m hm => by
    rw [hE3, mem_image] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have h1 := mL3 a ha; have := hmid a h1.1; rw [mem_Ioc]; constructor <;> omega
  have subF : F ⊆ Ioc (n / 2) n := fun m hm => by
    rw [hF, mem_image] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    have h1 := mL2 a ha; rw [mem_Ioc]; constructor <;> omega
  have d1 : Disjoint L1 E2 := by
    rw [disjoint_left]; intro x hx hxE
    rw [hE2, mem_image] at hxE
    obtain ⟨a, ha, rfl⟩ := hxE
    have h1 := mL3 a ha
    exact mult_excluded hA h1.1 (le_refl 2) (mL1 _ hx).1 (by omega)
  have d2 : Disjoint L1 E3 := by
    rw [disjoint_left]; intro x hx hxE
    rw [hE3, mem_image] at hxE
    obtain ⟨a, ha, rfl⟩ := hxE
    have h1 := mL3 a ha
    exact mult_excluded hA h1.1 (by norm_num) (mL1 _ hx).1 h1.2
  have d3 : Disjoint L1 F := by
    rw [disjoint_left]; intro x hx hxF
    rw [hF, mem_image] at hxF
    obtain ⟨a, ha, rfl⟩ := hxF
    have h1 := mL2 a ha
    exact mult_excluded hA h1.1 (le_refl 2) (mL1 _ hx).1 h1.2.2
  have d4 : Disjoint E2 E3 := by
    rw [disjoint_left]; intro x hx hx'
    rw [hE2, mem_image] at hx
    rw [hE3, mem_image] at hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hx'
    have h1 := mL3 a ha; have h2 := mL3 b hb
    have := hmid a h1.1; have := hmid b h2.1
    omega
  have d5 : Disjoint E2 F := by
    rw [disjoint_left]; intro x hx hx'
    rw [hE2, mem_image] at hx
    rw [hF, mem_image] at hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hx'
    have h1 := mL3 a ha; have h2 := mL2 b hb
    omega
  have d6 : Disjoint E3 F := by
    rw [disjoint_left]; intro x hx hx'
    rw [hE3, mem_image] at hx
    rw [hF, mem_image] at hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hx'
    have h1 := mL3 a ha; have h2 := mL2 b hb
    have ha1 := (hmemA a h1.1).1
    have hne : a ≠ b := by omega
    have hl : n < Nat.lcm a b := hA.2 (mem_coe.mpr h1.1) (mem_coe.mpr h2.1) hne
    have hdvd : Nat.lcm a b ∣ 3 * a := Nat.lcm_dvd (Dvd.intro_left 3 rfl) ⟨2, by omega⟩
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hE2s : ∑ m ∈ E2, (1 : ℝ) / m = ∑ a ∈ L3, (1 / 2) * ((1 : ℝ) / a) := by
    rw [hE2, sum_image (fun x _ y _ h => by omega)]
    refine sum_congr rfl (fun a _ => ?_)
    push_cast; ring
  have hE3s : ∑ m ∈ E3, (1 : ℝ) / m = ∑ a ∈ L3, (1 / 3) * ((1 : ℝ) / a) := by
    rw [hE3, sum_image (fun x _ y _ h => by omega)]
    refine sum_congr rfl (fun a _ => ?_)
    push_cast; ring
  have hFs : ∑ m ∈ F, (1 : ℝ) / m = ∑ a ∈ L2, (1 / 2) * ((1 : ℝ) / a) := by
    rw [hF, sum_image (fun x _ y _ h => by omega)]
    refine sum_congr rfl (fun a _ => ?_)
    push_cast; ring
  have hunion : ∑ m ∈ L1, (1 : ℝ) / m + ∑ m ∈ E2, (1 : ℝ) / m + ∑ m ∈ E3, (1 : ℝ) / m +
      ∑ m ∈ F, (1 : ℝ) / m ≤ ∑ m ∈ Ioc (n / 2) n, (1 : ℝ) / m := by
    rw [← sum_union d1, ← sum_union (disjoint_union_left.mpr ⟨d2, d4⟩),
      ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d3, d5⟩, d6⟩)]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (union_subset (union_subset sub1 subE2) subE3) subF)
      (fun _ _ _ => by positivity)
  have hL3le : ∑ a ∈ L3, (1 : ℝ) / a ≤ ∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℝ) / m := by
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ => by positivity)
    have h1 := mL3 a ha; have := hmid a h1.1
    rw [mem_Ioc]; constructor <;> omega
  have hL2le : ∑ a ∈ L2, (1 : ℝ) / a ≤ ∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℝ) / m := by
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ => by positivity)
    have h1 := mL2 a ha
    rw [mem_Ioc]; constructor <;> omega
  rw [hE2s, hE3s, hFs, ← mul_sum, ← mul_sum, ← mul_sum] at hunion
  rw [hsplitA, hsplitB]
  nlinarith

theorem sum_Ioc_eq_range' (a b : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc a b, f m = ∑ i ∈ range (b - a), f (a + 1 + i) := by
  rcases Nat.lt_or_ge b a with hlt | hge
  · rw [Finset.Ioc_eq_empty (by omega), show b - a = 0 by omega]
    simp
  · exact sum_Ioc_eq_range a f b hge

/-- The polynomial inequality behind the three-level bound. -/
theorem poly_bound (n : ℕ) (hn : 12 ≤ n)
    (hex : ¬ (n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 23)) :
    (n : ℝ) ^ 6 ≤ 403 * ((n / 2 : ℕ) : ℝ) ^ 3 * ((n / 3 : ℕ) : ℝ) ^ 2 * ((n / 4 : ℕ) : ℝ) := by
  rcases Nat.lt_or_ge n 80 with hlt | hge
  · have h' : n ^ 6 ≤ 403 * (n / 2) ^ 3 * (n / 3) ^ 2 * (n / 4) := by
      interval_cases n
      all_goals first
        | (exfalso; revert hex; norm_num; done)
        | norm_num
    exact_mod_cast h'
  · have q1 : 79 * n ≤ 160 * (n / 2) := by omega
    have q2 : 13 * (n / 2) ≤ 20 * (n / 3) := by omega
    have q3 : 231 * (n / 3) ≤ 320 * (n / 4) := by omega
    set h : ℝ := ((n / 2 : ℕ) : ℝ) with hh
    set t : ℝ := ((n / 3 : ℕ) : ℝ) with ht
    set f : ℝ := ((n / 4 : ℕ) : ℝ) with hf
    have h0 : 0 ≤ h := Nat.cast_nonneg _
    have t0 : 0 ≤ t := Nat.cast_nonneg _
    have f0 : 0 ≤ f := Nat.cast_nonneg _
    have r1 : (n : ℝ) ≤ 160 / 79 * h := by
      have : ((79 * n : ℕ) : ℝ) ≤ ((160 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast q1
      push_cast at this
      rw [hh]
      linarith
    have r2 : h ≤ 20 / 13 * t := by
      have : ((13 * (n / 2) : ℕ) : ℝ) ≤ ((20 * (n / 3) : ℕ) : ℝ) := by exact_mod_cast q2
      push_cast at this
      rw [hh, ht]
      linarith
    have r3 : t ≤ 320 / 231 * f := by
      have : ((231 * (n / 3) : ℕ) : ℝ) ≤ ((320 * (n / 4) : ℕ) : ℝ) := by exact_mod_cast q3
      push_cast at this
      rw [ht, hf]
      linarith
    have p1 : (n : ℝ) ^ 6 ≤ (160 / 79 * h) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) r1 6
    have p2 : h ^ 3 ≤ (20 / 13 * t) ^ 3 := pow_le_pow_left₀ h0 r2 3
    calc (n : ℝ) ^ 6 ≤ (160 / 79 * h) ^ 6 := p1
      _ = (160 / 79) ^ 6 * h ^ 3 * h ^ 3 := by ring
      _ ≤ (160 / 79) ^ 6 * h ^ 3 * (20 / 13 * t) ^ 3 := by gcongr
      _ = (160 / 79) ^ 6 * (20 / 13) ^ 3 * h ^ 3 * t ^ 2 * t := by ring
      _ ≤ (160 / 79) ^ 6 * (20 / 13) ^ 3 * h ^ 3 * t ^ 2 * (320 / 231 * f) := by gcongr
      _ = ((160 / 79) ^ 6 * (20 / 13) ^ 3 * (320 / 231)) * h ^ 3 * t ^ 2 * f := by ring
      _ ≤ 403 * h ^ 3 * t ^ 2 * f := by gcongr; norm_num

theorem three_levels_lt_one (n : ℕ) (hn : 12 ≤ n) :
    ∑ m ∈ Ioc (n / 2) n, (1 : ℝ) / m + (1 / 2) * ∑ m ∈ Ioc (n / 3) (n / 2), (1 : ℝ) / m +
      (1 / 6) * ∑ m ∈ Ioc (n / 4) (n / 3), (1 : ℝ) / m < 1 := by
  by_cases hex : n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 23
  · rcases hex with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [sum_Ioc_eq_range', Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceDiv,
        Nat.reduceSub, Nat.reduceAdd] <;> norm_num
  · have hp := poly_bound n hn hex
    have hh1 : 1 ≤ n / 2 := by omega
    have ht1 : 1 ≤ n / 3 := by omega
    have hf1 : 1 ≤ n / 4 := by omega
    have s1 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 2) hh1 n
      (by omega)
    have s2 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 3) ht1
      (n / 2) (by omega)
    have s3 := OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.harmonic_Ioc_le (n / 4) hf1
      (n / 3) (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hh0 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 2 by omega)
    have ht0 : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 3 by omega)
    have hf0 : (0 : ℝ) < ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 4 by omega)
    have hlog : 6 * Real.log n ≤ Real.log 403 + 3 * Real.log ((n / 2 : ℕ) : ℝ) +
        2 * Real.log ((n / 3 : ℕ) : ℝ) + Real.log ((n / 4 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hp
      rw [Real.log_pow, Real.log_mul (by positivity) hf0.ne', Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_pow] at this
      push_cast at this
      linarith
    have h403 : Real.log 403 < 6 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h9 := Real.exp_one_gt_d9
      have e6 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [e6]
      calc (403 : ℝ) < 2.7182818283 ^ 6 := by norm_num
        _ < Real.exp 1 ^ 6 := by gcongr
    nlinarith

/-- Turning `∑ 1/a < 1` into the loss form, through the counting identity of the parent file. -/
theorem loss_of_sum_lt_one (n : ℕ) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (hsum : ∑ a ∈ A, (1 : ℝ) / a < 1) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤ ((Erdos542.uncovered n A).card : ℚ) := by
  have hcount := OMA.R_Erdos542_erdos_542_variants_only_two_R1.count_identity hA
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => by
    have := mem_Icc.mp (hA.1 ha)
    omega
  have hreal : ∑ a ∈ A, ((n % a : ℕ) : ℝ) / a ≤ ((Erdos542.uncovered n A).card : ℝ) := by
    have hterm : ∀ a ∈ A, ((n % a : ℕ) : ℝ) / a = n * ((1 : ℝ) / a) - ((n / a : ℕ) : ℝ) := by
      intro a ha
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (hpos a ha).ne'
      have hdm : (n : ℝ) = (a : ℝ) * ((n / a : ℕ) : ℝ) + ((n % a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod n a).symm
      field_simp
      linarith
    rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
    have hc : (∑ a ∈ A, ((n / a : ℕ) : ℝ)) + ((Erdos542.uncovered n A).card : ℝ) = n := by
      exact_mod_cast hcount
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hcast : ((∑ a ∈ A, ((n % a : ℕ) : ℚ) / a : ℚ) : ℝ) = ∑ a ∈ A, ((n % a : ℕ) : ℝ) / a := by
    push_cast
    rfl
  have h' : ((∑ a ∈ A, ((n % a : ℕ) : ℚ) / a : ℚ) : ℝ) ≤
      (((Erdos542.uncovered n A).card : ℚ) : ℝ) := by
    rw [hcast]
    push_cast
    exact hreal
  exact_mod_cast h'

theorem sol : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H1
  intro n A hn hA _ hmid _
  exact loss_of_sum_lt_one n A hA
    ((sum_inv_le_three_levels n A hA hmid).trans_lt (three_levels_lt_one n hn))

end OMA.PE542H1

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H3_R1.H1 := OMA.PE542H1.sol
