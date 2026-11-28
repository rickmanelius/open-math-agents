import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1
import Mathlib

-- Step Grimm.grimm_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture.R1.H2.R1
-- Credit: @rickmanelius

/-! Runs of at most 13 composites. If a set `T` of smooth members had fewer prime factors
than members, the reduction gives a member dividing `lcm(1, ..., k - 1)`, which divides
`27720`. For each of the 96 divisors `d` of `27720`, the primes around `d` bound the run:
either fewer than four composites surround `d`, or the run lies in a window of at most 25
numbers whose 13-smooth elements get distinct prime factors from an explicit table. The
other elements of the window have a prime factor at least 13, so they are not smooth. -/

namespace OMA.PGrimmH1

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

lemma lcm_dvd_27720 {k : ℕ} (hk : k ≤ 13) : (Finset.Ico 1 k).lcm id ∣ 27720 := by
  interval_cases k <;> decide

set_option maxRecDepth 100000 in
lemma divisors_27720 : Nat.divisors 27720 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 42, 44, 45, 55, 56, 60, 63, 66, 70, 72, 77, 84, 88, 90, 99, 105, 110, 120, 126, 132, 140, 154, 165, 168, 180, 198, 210, 220, 231, 252, 264, 280, 308, 315, 330, 360, 385, 396, 420, 440, 462, 495, 504, 616, 630, 660, 693, 770, 792, 840, 924, 990, 1155, 1260, 1320, 1386, 1540, 1848, 1980, 2310, 2520, 2772, 3080, 3465, 3960, 4620, 5544, 6930, 9240, 13860, 27720} := by
  decide

/-- An injective choice of a prime factor for each member of `T` gives Hall for `T`. -/
lemma hall_of_choice {n k : ℕ} (T : Finset (Fin k)) (g : ℕ → ℕ)
    (hg : ∀ i ∈ T, g (n + (i : ℕ)) ∈ (n + (i : ℕ)).primeFactors)
    (hinj : ∀ i ∈ T, ∀ j ∈ T, g (n + (i : ℕ)) = g (n + (j : ℕ)) → i = j) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  classical
  calc T.card = (T.image fun i : Fin k => g (n + (i : ℕ))).card :=
        (Finset.card_image_of_injOn (fun i hi j hj h => hinj i hi j hj h)).symm
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact Finset.mem_biUnion.mpr ⟨i, hi, hg i hi⟩

lemma win_24_28 {x : ℕ} (h1 : 24 ≤ x) (h2 : x ≤ 28)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 24 ∨ x = 25 ∨ x = 27 ∨ x = 28 := by
  interval_cases x
  · simp
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · simp
  · simp

lemma hall_24_28 {n k : ℕ} (T : Finset (Fin k)) (hlo : 24 ≤ n) (hhi : n + k ≤ 29)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 24 ∨ n + (i : ℕ) = 25 ∨ n + (i : ℕ) = 27 ∨ n + (i : ℕ) = 28 := fun i hi =>
    win_24_28 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 24 then 2 else if x = 25 then 5 else if x = 27 then 3 else 7)
  · intro i hi
    rcases hmem i hi with h | h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_32_36 {x : ℕ} (h1 : 32 ≤ x) (h2 : x ≤ 36)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 32 ∨ x = 33 ∨ x = 35 ∨ x = 36 := by
  interval_cases x
  · simp
  · simp
  · have := hs 17 (by norm_num) (by norm_num); omega
  · simp
  · simp

lemma hall_32_36 {n k : ℕ} (T : Finset (Fin k)) (hlo : 32 ≤ n) (hhi : n + k ≤ 37)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 32 ∨ n + (i : ℕ) = 33 ∨ n + (i : ℕ) = 35 ∨ n + (i : ℕ) = 36 := fun i hi =>
    win_32_36 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 32 then 2 else if x = 33 then 11 else if x = 35 then 5 else 3)
  · intro i hi
    rcases hmem i hi with h | h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_54_58 {x : ℕ} (h1 : 54 ≤ x) (h2 : x ≤ 58)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 54 ∨ x = 55 ∨ x = 56 := by
  interval_cases x
  · simp
  · simp
  · simp
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega

lemma hall_54_58 {n k : ℕ} (T : Finset (Fin k)) (hlo : 54 ≤ n) (hhi : n + k ≤ 59)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 54 ∨ n + (i : ℕ) = 55 ∨ n + (i : ℕ) = 56 := fun i hi =>
    win_54_58 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 54 then 2 else if x = 55 then 5 else 7)
  · intro i hi
    rcases hmem i hi with h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_62_66 {x : ℕ} (h1 : 62 ≤ x) (h2 : x ≤ 66)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 63 ∨ x = 64 ∨ x = 66 := by
  interval_cases x
  · have := hs 31 (by norm_num) (by norm_num); omega
  · simp
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · simp

lemma hall_62_66 {n k : ℕ} (T : Finset (Fin k)) (hlo : 62 ≤ n) (hhi : n + k ≤ 67)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 63 ∨ n + (i : ℕ) = 64 ∨ n + (i : ℕ) = 66 := fun i hi =>
    win_62_66 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 63 then 3 else if x = 64 then 2 else 11)
  · intro i hi
    rcases hmem i hi with h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_74_78 {x : ℕ} (h1 : 74 ≤ x) (h2 : x ≤ 78)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 75 ∨ x = 77 := by
  interval_cases x
  · have := hs 37 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega

lemma hall_74_78 {n k : ℕ} (T : Finset (Fin k)) (hlo : 74 ≤ n) (hhi : n + k ≤ 79)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 75 ∨ n + (i : ℕ) = 77 := fun i hi =>
    win_74_78 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 75 then 3 else 7)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_84_88 {x : ℕ} (h1 : 84 ≤ x) (h2 : x ≤ 88)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 84 ∨ x = 88 := by
  interval_cases x
  · simp
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · simp

lemma hall_84_88 {n k : ℕ} (T : Finset (Fin k)) (hlo : 84 ≤ n) (hhi : n + k ≤ 89)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 84 ∨ n + (i : ℕ) = 88 := fun i hi =>
    win_84_88 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 84 then 2 else 11)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_90_96 {x : ℕ} (h1 : 90 ≤ x) (h2 : x ≤ 96)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 90 ∨ x = 96 := by
  interval_cases x
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 47 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp

lemma hall_90_96 {n k : ℕ} (T : Finset (Fin k)) (hlo : 90 ≤ n) (hhi : n + k ≤ 97)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 90 ∨ n + (i : ℕ) = 96 := fun i hi =>
    win_90_96 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 90 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_114_126 {x : ℕ} (h1 : 114 ≤ x) (h2 : x ≤ 126)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 120 ∨ x = 121 ∨ x = 125 ∨ x = 126 := by
  interval_cases x
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · simp
  · simp
  · have := hs 61 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega
  · simp
  · simp

lemma hall_114_126 {n k : ℕ} (T : Finset (Fin k)) (hlo : 114 ≤ n) (hhi : n + k ≤ 127)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 120 ∨ n + (i : ℕ) = 121 ∨ n + (i : ℕ) = 125 ∨ n + (i : ℕ) = 126 := fun i hi =>
    win_114_126 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 120 then 2 else if x = 121 then 11 else if x = 125 then 5 else 3)
  · intro i hi
    rcases hmem i hi with h | h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_132_136 {x : ℕ} (h1 : 132 ≤ x) (h2 : x ≤ 136)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 132 ∨ x = 135 := by
  interval_cases x
  · simp
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 67 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 17 (by norm_num) (by norm_num); omega

lemma hall_132_136 {n k : ℕ} (T : Finset (Fin k)) (hlo : 132 ≤ n) (hhi : n + k ≤ 137)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 132 ∨ n + (i : ℕ) = 135 := fun i hi =>
    win_132_136 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 132 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_140_148 {x : ℕ} (h1 : 140 ≤ x) (h2 : x ≤ 148)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 140 ∨ x = 144 ∨ x = 147 := by
  interval_cases x
  · simp
  · have := hs 47 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 37 (by norm_num) (by norm_num); omega

lemma hall_140_148 {n k : ℕ} (T : Finset (Fin k)) (hlo : 140 ≤ n) (hhi : n + k ≤ 149)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 140 ∨ n + (i : ℕ) = 144 ∨ n + (i : ℕ) = 147 := fun i hi =>
    win_140_148 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 140 then 2 else if x = 144 then 3 else 7)
  · intro i hi
    rcases hmem i hi with h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_152_156 {x : ℕ} (h1 : 152 ≤ x) (h2 : x ≤ 156)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 154 := by
  interval_cases x
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega

lemma hall_152_156 {n k : ℕ} (T : Finset (Fin k)) (hlo : 152 ≤ n) (hhi : n + k ≤ 157)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 154 := fun i hi =>
    win_152_156 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_168_172 {x : ℕ} (h1 : 168 ≤ x) (h2 : x ≤ 172)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 168 := by
  interval_cases x
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega

lemma hall_168_172 {n k : ℕ} (T : Finset (Fin k)) (hlo : 168 ≤ n) (hhi : n + k ≤ 173)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 168 := fun i hi =>
    win_168_172 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_200_210 {x : ℕ} (h1 : 200 ≤ x) (h2 : x ≤ 210)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 200 ∨ x = 210 := by
  interval_cases x
  · simp
  · have := hs 67 (by norm_num) (by norm_num); omega
  · have := hs 101 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 103 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp

lemma hall_200_210 {n k : ℕ} (T : Finset (Fin k)) (hlo : 200 ≤ n) (hhi : n + k ≤ 211)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 200 ∨ n + (i : ℕ) = 210 := fun i hi =>
    win_200_210 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 200 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_212_222 {x : ℕ} (h1 : 212 ≤ x) (h2 : x ≤ 222)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 216 ∨ x = 220 := by
  interval_cases x
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 107 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 109 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega

lemma hall_212_222 {n k : ℕ} (T : Finset (Fin k)) (hlo : 212 ≤ n) (hhi : n + k ≤ 223)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 216 ∨ n + (i : ℕ) = 220 := fun i hi =>
    win_212_222 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 216 then 2 else 5)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_252_256 {x : ℕ} (h1 : 252 ≤ x) (h2 : x ≤ 256)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 252 ∨ x = 256 := by
  interval_cases x
  · simp
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 127 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · simp

lemma hall_252_256 {n k : ℕ} (T : Finset (Fin k)) (hlo : 252 ≤ n) (hhi : n + k ≤ 257)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 252 ∨ n + (i : ℕ) = 256 := fun i hi =>
    win_252_256 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 252 then 3 else 2)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_264_268 {x : ℕ} (h1 : 264 ≤ x) (h2 : x ≤ 268)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 264 := by
  interval_cases x
  · simp
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 89 (by norm_num) (by norm_num); omega
  · have := hs 67 (by norm_num) (by norm_num); omega

lemma hall_264_268 {n k : ℕ} (T : Finset (Fin k)) (hlo : 264 ≤ n) (hhi : n + k ≤ 269)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 264 := fun i hi =>
    win_264_268 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_318_330 {x : ℕ} (h1 : 318 ≤ x) (h2 : x ≤ 330)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 320 ∨ x = 324 ∨ x = 330 := by
  interval_cases x
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 107 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 163 (by norm_num) (by norm_num); omega
  · have := hs 109 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 47 (by norm_num) (by norm_num); omega
  · simp

lemma hall_318_330 {n k : ℕ} (T : Finset (Fin k)) (hlo : 318 ≤ n) (hhi : n + k ≤ 331)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 320 ∨ n + (i : ℕ) = 324 ∨ n + (i : ℕ) = 330 := fun i hi =>
    win_318_330 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 320 then 2 else if x = 324 then 3 else 5)
  · intro i hi
    rcases hmem i hi with h | h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 | h1 <;>
      rcases hmem j hj with h2 | h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_360_366 {x : ℕ} (h1 : 360 ≤ x) (h2 : x ≤ 366)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 360 ∨ x = 363 := by
  interval_cases x
  · simp
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 181 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 61 (by norm_num) (by norm_num); omega

lemma hall_360_366 {n k : ℕ} (T : Finset (Fin k)) (hlo : 360 ≤ n) (hhi : n + k ≤ 367)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 360 ∨ n + (i : ℕ) = 363 := fun i hi =>
    win_360_366 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 360 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_384_388 {x : ℕ} (h1 : 384 ≤ x) (h2 : x ≤ 388)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 384 ∨ x = 385 := by
  interval_cases x
  · simp
  · simp
  · have := hs 193 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 97 (by norm_num) (by norm_num); omega

lemma hall_384_388 {n k : ℕ} (T : Finset (Fin k)) (hlo : 384 ≤ n) (hhi : n + k ≤ 389)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 384 ∨ n + (i : ℕ) = 385 := fun i hi =>
    win_384_388 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 384 then 2 else 5)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_390_396 {x : ℕ} (h1 : 390 ≤ x) (h2 : x ≤ 396)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 392 ∨ x = 396 := by
  interval_cases x
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 131 (by norm_num) (by norm_num); omega
  · have := hs 197 (by norm_num) (by norm_num); omega
  · have := hs 79 (by norm_num) (by norm_num); omega
  · simp

lemma hall_390_396 {n k : ℕ} (T : Finset (Fin k)) (hlo : 390 ≤ n) (hhi : n + k ≤ 397)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 392 ∨ n + (i : ℕ) = 396 := fun i hi =>
    win_390_396 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 392 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_492_498 {x : ℕ} (h1 : 492 ≤ x) (h2 : x ≤ 498)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 495 := by
  interval_cases x
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 83 (by norm_num) (by norm_num); omega

lemma hall_492_498 {n k : ℕ} (T : Finset (Fin k)) (hlo : 492 ≤ n) (hhi : n + k ≤ 499)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 495 := fun i hi =>
    win_492_498 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 3)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_504_508 {x : ℕ} (h1 : 504 ≤ x) (h2 : x ≤ 508)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 504 := by
  interval_cases x
  · simp
  · have := hs 101 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 127 (by norm_num) (by norm_num); omega

lemma hall_504_508 {n k : ℕ} (T : Finset (Fin k)) (hlo : 504 ≤ n) (hhi : n + k ≤ 509)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 504 := fun i hi =>
    win_504_508 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_620_630 {x : ℕ} (h1 : 620 ≤ x) (h2 : x ≤ 630)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 625 ∨ x = 630 := by
  interval_cases x
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 311 (by norm_num) (by norm_num); omega
  · have := hs 89 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 313 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 157 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · simp

lemma hall_620_630 {n k : ℕ} (T : Finset (Fin k)) (hlo : 620 ≤ n) (hhi : n + k ≤ 631)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 625 ∨ n + (i : ℕ) = 630 := fun i hi =>
    win_620_630 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 625 then 5 else 2)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_692_700 {x : ℕ} (h1 : 692 ≤ x) (h2 : x ≤ 700)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 693 ∨ x = 700 := by
  interval_cases x
  · have := hs 173 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 347 (by norm_num) (by norm_num); omega
  · have := hs 139 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 349 (by norm_num) (by norm_num); omega
  · have := hs 233 (by norm_num) (by norm_num); omega
  · simp

lemma hall_692_700 {n k : ℕ} (T : Finset (Fin k)) (hlo : 692 ≤ n) (hhi : n + k ≤ 701)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 693 ∨ n + (i : ℕ) = 700 := fun i hi =>
    win_692_700 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 693 then 3 else 2)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_788_796 {x : ℕ} (h1 : 788 ≤ x) (h2 : x ≤ 796)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 792 := by
  interval_cases x
  · have := hs 197 (by norm_num) (by norm_num); omega
  · have := hs 263 (by norm_num) (by norm_num); omega
  · have := hs 79 (by norm_num) (by norm_num); omega
  · have := hs 113 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 61 (by norm_num) (by norm_num); omega
  · have := hs 397 (by norm_num) (by norm_num); omega
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 199 (by norm_num) (by norm_num); omega

lemma hall_788_796 {n k : ℕ} (T : Finset (Fin k)) (hlo : 788 ≤ n) (hhi : n + k ≤ 797)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 792 := fun i hi =>
    win_788_796 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_840_852 {x : ℕ} (h1 : 840 ≤ x) (h2 : x ≤ 852)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 840 ∨ x = 847 := by
  interval_cases x
  · simp
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 421 (by norm_num) (by norm_num); omega
  · have := hs 281 (by norm_num) (by norm_num); omega
  · have := hs 211 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 47 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 283 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega

lemma hall_840_852 {n k : ℕ} (T : Finset (Fin k)) (hlo : 840 ≤ n) (hhi : n + k ≤ 853)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 840 ∨ n + (i : ℕ) = 847 := fun i hi =>
    win_840_852 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 840 then 2 else 7)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_920_928 {x : ℕ} (h1 : 920 ≤ x) (h2 : x ≤ 928)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 924 := by
  interval_cases x
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 307 (by norm_num) (by norm_num); omega
  · have := hs 461 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 463 (by norm_num) (by norm_num); omega
  · have := hs 103 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega

lemma hall_920_928 {n k : ℕ} (T : Finset (Fin k)) (hlo : 920 ≤ n) (hhi : n + k ≤ 929)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 924 := fun i hi =>
    win_920_928 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_984_990 {x : ℕ} (h1 : 984 ≤ x) (h2 : x ≤ 990)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 990 := by
  interval_cases x
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 197 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 47 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · simp

lemma hall_984_990 {n k : ℕ} (T : Finset (Fin k)) (hlo : 984 ≤ n) (hhi : n + k ≤ 991)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 990 := fun i hi =>
    win_984_990 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_1154_1162 {x : ℕ} (h1 : 1154 ≤ x) (h2 : x ≤ 1162)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1155 := by
  interval_cases x
  · have := hs 577 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 89 (by norm_num) (by norm_num); omega
  · have := hs 193 (by norm_num) (by norm_num); omega
  · have := hs 61 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 83 (by norm_num) (by norm_num); omega

lemma hall_1154_1162 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1154 ≤ n) (hhi : n + k ≤ 1163)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1155 := fun i hi =>
    win_1154_1162 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 3)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_1260_1272 {x : ℕ} (h1 : 1260 ≤ x) (h2 : x ≤ 1272)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1260 := by
  interval_cases x
  · simp
  · have := hs 97 (by norm_num) (by norm_num); omega
  · have := hs 631 (by norm_num) (by norm_num); omega
  · have := hs 421 (by norm_num) (by norm_num); omega
  · have := hs 79 (by norm_num) (by norm_num); omega
  · have := hs 23 (by norm_num) (by norm_num); omega
  · have := hs 211 (by norm_num) (by norm_num); omega
  · have := hs 181 (by norm_num) (by norm_num); omega
  · have := hs 317 (by norm_num) (by norm_num); omega
  · have := hs 47 (by norm_num) (by norm_num); omega
  · have := hs 127 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 53 (by norm_num) (by norm_num); omega

lemma hall_1260_1272 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1260 ≤ n) (hhi : n + k ≤ 1273)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1260 := fun i hi =>
    win_1260_1272 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_1382_1398 {x : ℕ} (h1 : 1382 ≤ x) (h2 : x ≤ 1398)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1386 := by
  interval_cases x
  · have := hs 691 (by norm_num) (by norm_num); omega
  · have := hs 461 (by norm_num) (by norm_num); omega
  · have := hs 173 (by norm_num) (by norm_num); omega
  · have := hs 277 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 347 (by norm_num) (by norm_num); omega
  · have := hs 463 (by norm_num) (by norm_num); omega
  · have := hs 139 (by norm_num) (by norm_num); omega
  · have := hs 107 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 199 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 349 (by norm_num) (by norm_num); omega
  · have := hs 127 (by norm_num) (by norm_num); omega
  · have := hs 233 (by norm_num) (by norm_num); omega

lemma hall_1382_1398 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1382 ≤ n) (hhi : n + k ≤ 1399)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1386 := fun i hi =>
    win_1382_1398 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_1532_1542 {x : ℕ} (h1 : 1532 ≤ x) (h2 : x ≤ 1542)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1536 ∨ x = 1540 := by
  interval_cases x
  · have := hs 383 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 307 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 769 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 67 (by norm_num) (by norm_num); omega
  · have := hs 257 (by norm_num) (by norm_num); omega

lemma hall_1532_1542 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1532 ≤ n) (hhi : n + k ≤ 1543)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1536 ∨ n + (i : ℕ) = 1540 := fun i hi =>
    win_1532_1542 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 1536 then 2 else 5)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_1848_1860 {x : ℕ} (h1 : 1848 ≤ x) (h2 : x ≤ 1860)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1848 := by
  interval_cases x
  · simp
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 617 (by norm_num) (by norm_num); omega
  · have := hs 463 (by norm_num) (by norm_num); omega
  · have := hs 109 (by norm_num) (by norm_num); omega
  · have := hs 103 (by norm_num) (by norm_num); omega
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 29 (by norm_num) (by norm_num); omega
  · have := hs 619 (by norm_num) (by norm_num); omega
  · have := hs 929 (by norm_num) (by norm_num); omega
  · have := hs 13 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega

lemma hall_1848_1860 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1848 ≤ n) (hhi : n + k ≤ 1861)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1848 := fun i hi =>
    win_1848_1860 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_1980_1986 {x : ℕ} (h1 : 1980 ≤ x) (h2 : x ≤ 1986)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 1980 := by
  interval_cases x
  · simp
  · have := hs 283 (by norm_num) (by norm_num); omega
  · have := hs 991 (by norm_num) (by norm_num); omega
  · have := hs 661 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 397 (by norm_num) (by norm_num); omega
  · have := hs 331 (by norm_num) (by norm_num); omega

lemma hall_1980_1986 {n k : ℕ} (T : Finset (Fin k)) (hlo : 1980 ≤ n) (hhi : n + k ≤ 1987)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 1980 := fun i hi =>
    win_1980_1986 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_2508_2520 {x : ℕ} (h1 : 2508 ≤ x) (h2 : x ≤ 2520)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 2520 := by
  interval_cases x
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 193 (by norm_num) (by norm_num); omega
  · have := hs 251 (by norm_num) (by norm_num); omega
  · have := hs 31 (by norm_num) (by norm_num); omega
  · have := hs 157 (by norm_num) (by norm_num); omega
  · have := hs 359 (by norm_num) (by norm_num); omega
  · have := hs 419 (by norm_num) (by norm_num); omega
  · have := hs 503 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 839 (by norm_num) (by norm_num); omega
  · have := hs 1259 (by norm_num) (by norm_num); omega
  · have := hs 229 (by norm_num) (by norm_num); omega
  · simp

lemma hall_2508_2520 {n k : ℕ} (T : Finset (Fin k)) (hlo : 2508 ≤ n) (hhi : n + k ≤ 2521)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 2520 := fun i hi =>
    win_2508_2520 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_2768_2776 {x : ℕ} (h1 : 2768 ≤ x) (h2 : x ≤ 2776)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 2772 := by
  interval_cases x
  · have := hs 173 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 277 (by norm_num) (by norm_num); omega
  · have := hs 163 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 347 (by norm_num) (by norm_num); omega

lemma hall_2768_2776 {n k : ℕ} (T : Finset (Fin k)) (hlo : 2768 ≤ n) (hhi : n + k ≤ 2777)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 2772 := fun i hi =>
    win_2768_2776 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_3948_3966 {x : ℕ} (h1 : 3948 ≤ x) (h2 : x ≤ 3966)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 3960 := by
  interval_cases x
  · have := hs 47 (by norm_num) (by norm_num); omega
  · have := hs 359 (by norm_num) (by norm_num); omega
  · have := hs 79 (by norm_num) (by norm_num); omega
  · have := hs 439 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 67 (by norm_num) (by norm_num); omega
  · have := hs 659 (by norm_num) (by norm_num); omega
  · have := hs 113 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 1319 (by norm_num) (by norm_num); omega
  · have := hs 1979 (by norm_num) (by norm_num); omega
  · have := hs 107 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 233 (by norm_num) (by norm_num); omega
  · have := hs 283 (by norm_num) (by norm_num); omega
  · have := hs 1321 (by norm_num) (by norm_num); omega
  · have := hs 991 (by norm_num) (by norm_num); omega
  · have := hs 61 (by norm_num) (by norm_num); omega
  · have := hs 661 (by norm_num) (by norm_num); omega

lemma hall_3948_3966 {n k : ℕ} (T : Finset (Fin k)) (hlo : 3948 ≤ n) (hhi : n + k ≤ 3967)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 3960 := fun i hi =>
    win_3948_3966 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_4608_4620 {x : ℕ} (h1 : 4608 ≤ x) (h2 : x ≤ 4620)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 4608 ∨ x = 4620 := by
  interval_cases x
  · simp
  · have := hs 419 (by norm_num) (by norm_num); omega
  · have := hs 461 (by norm_num) (by norm_num); omega
  · have := hs 53 (by norm_num) (by norm_num); omega
  · have := hs 1153 (by norm_num) (by norm_num); omega
  · have := hs 659 (by norm_num) (by norm_num); omega
  · have := hs 769 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 577 (by norm_num) (by norm_num); omega
  · have := hs 19 (by norm_num) (by norm_num); omega
  · have := hs 2309 (by norm_num) (by norm_num); omega
  · have := hs 149 (by norm_num) (by norm_num); omega
  · simp

lemma hall_4608_4620 {n k : ℕ} (T : Finset (Fin k)) (hlo : 4608 ≤ n) (hhi : n + k ≤ 4621)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 4608 ∨ n + (i : ℕ) = 4620 := fun i hi =>
    win_4608_4620 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => if x = 4608 then 2 else 3)
  · intro i hi
    rcases hmem i hi with h | h <;> rw [h] <;> norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    rcases hmem i hi with h1 | h1 <;>
      rcases hmem j hj with h2 | h2 <;> simp only [h1, h2] at hij <;> norm_num at hij <;> omega

lemma win_5532_5556 {x : ℕ} (h1 : 5532 ≤ x) (h2 : x ≤ 5556)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 5544 := by
  interval_cases x
  · have := hs 461 (by norm_num) (by norm_num); omega
  · have := hs 503 (by norm_num) (by norm_num); omega
  · have := hs 2767 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 173 (by norm_num) (by norm_num); omega
  · have := hs 113 (by norm_num) (by norm_num); omega
  · have := hs 71 (by norm_num) (by norm_num); omega
  · have := hs 191 (by norm_num) (by norm_num); omega
  · have := hs 277 (by norm_num) (by norm_num); omega
  · have := hs 1847 (by norm_num) (by norm_num); omega
  · have := hs 163 (by norm_num) (by norm_num); omega
  · have := hs 241 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 1109 (by norm_num) (by norm_num); omega
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 179 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 61 (by norm_num) (by norm_num); omega
  · have := hs 347 (by norm_num) (by norm_num); omega
  · have := hs 617 (by norm_num) (by norm_num); omega
  · have := hs 2777 (by norm_num) (by norm_num); omega
  · have := hs 101 (by norm_num) (by norm_num); omega
  · have := hs 463 (by norm_num) (by norm_num); omega

lemma hall_5532_5556 {n k : ℕ} (T : Finset (Fin k)) (hlo : 5532 ≤ n) (hhi : n + k ≤ 5557)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 5544 := fun i hi =>
    win_5532_5556 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_6918_6942 {x : ℕ} (h1 : 6918 ≤ x) (h2 : x ≤ 6942)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 6930 := by
  interval_cases x
  · have := hs 1153 (by norm_num) (by norm_num); omega
  · have := hs 37 (by norm_num) (by norm_num); omega
  · have := hs 173 (by norm_num) (by norm_num); omega
  · have := hs 769 (by norm_num) (by norm_num); omega
  · have := hs 3461 (by norm_num) (by norm_num); omega
  · have := hs 43 (by norm_num) (by norm_num); omega
  · have := hs 577 (by norm_num) (by norm_num); omega
  · have := hs 277 (by norm_num) (by norm_num); omega
  · have := hs 3463 (by norm_num) (by norm_num); omega
  · have := hs 2309 (by norm_num) (by norm_num); omega
  · have := hs 433 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 239 (by norm_num) (by norm_num); omega
  · have := hs 1733 (by norm_num) (by norm_num); omega
  · have := hs 2311 (by norm_num) (by norm_num); omega
  · have := hs 3467 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega
  · have := hs 991 (by norm_num) (by norm_num); omega
  · have := hs 3469 (by norm_num) (by norm_num); omega
  · have := hs 257 (by norm_num) (by norm_num); omega
  · have := hs 347 (by norm_num) (by norm_num); omega
  · have := hs 631 (by norm_num) (by norm_num); omega
  · have := hs 89 (by norm_num) (by norm_num); omega

lemma hall_6918_6942 {n k : ℕ} (T : Finset (Fin k)) (hlo : 6918 ≤ n) (hhi : n + k ≤ 6943)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 6930 := fun i hi =>
    win_6918_6942 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_13860_13872 {x : ℕ} (h1 : 13860 ≤ x) (h2 : x ≤ 13872)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 13860 := by
  interval_cases x
  · simp
  · have := hs 167 (by norm_num) (by norm_num); omega
  · have := hs 239 (by norm_num) (by norm_num); omega
  · have := hs 4621 (by norm_num) (by norm_num); omega
  · have := hs 1733 (by norm_num) (by norm_num); omega
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 2311 (by norm_num) (by norm_num); omega
  · have := hs 283 (by norm_num) (by norm_num); omega
  · have := hs 3467 (by norm_num) (by norm_num); omega
  · have := hs 67 (by norm_num) (by norm_num); omega
  · have := hs 73 (by norm_num) (by norm_num); omega
  · have := hs 97 (by norm_num) (by norm_num); omega
  · have := hs 17 (by norm_num) (by norm_num); omega

lemma hall_13860_13872 {n k : ℕ} (T : Finset (Fin k)) (hlo : 13860 ≤ n) (hhi : n + k ≤ 13873)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 13860 := fun i hi =>
    win_13860_13872 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

lemma win_27708_27732 {x : ℕ} (h1 : 27708 ≤ x) (h2 : x ≤ 27732)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p < 13) : x = 27720 := by
  interval_cases x
  · have := hs 2309 (by norm_num) (by norm_num); omega
  · have := hs 229 (by norm_num) (by norm_num); omega
  · have := hs 163 (by norm_num) (by norm_num); omega
  · have := hs 3079 (by norm_num) (by norm_num); omega
  · have := hs 433 (by norm_num) (by norm_num); omega
  · have := hs 107 (by norm_num) (by norm_num); omega
  · have := hs 149 (by norm_num) (by norm_num); omega
  · have := hs 241 (by norm_num) (by norm_num); omega
  · have := hs 41 (by norm_num) (by norm_num); omega
  · have := hs 9239 (by norm_num) (by norm_num); omega
  · have := hs 13859 (by norm_num) (by norm_num); omega
  · have := hs 523 (by norm_num) (by norm_num); omega
  · simp
  · have := hs 1459 (by norm_num) (by norm_num); omega
  · have := hs 167 (by norm_num) (by norm_num); omega
  · have := hs 9241 (by norm_num) (by norm_num); omega
  · have := hs 239 (by norm_num) (by norm_num); omega
  · have := hs 1109 (by norm_num) (by norm_num); omega
  · have := hs 4621 (by norm_num) (by norm_num); omega
  · have := hs 233 (by norm_num) (by norm_num); omega
  · have := hs 1733 (by norm_num) (by norm_num); omega
  · have := hs 79 (by norm_num) (by norm_num); omega
  · have := hs 59 (by norm_num) (by norm_num); omega
  · have := hs 2521 (by norm_num) (by norm_num); omega
  · have := hs 2311 (by norm_num) (by norm_num); omega

lemma hall_27708_27732 {n k : ℕ} (T : Finset (Fin k)) (hlo : 27708 ≤ n) (hhi : n + k ≤ 27733)
    (hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13) :
    T.card ≤ (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card := by
  have hmem : ∀ i ∈ T, n + (i : ℕ) = 27720 := fun i hi =>
    win_27708_27732 (by omega) (by have := i.isLt; omega) (hs i hi)
  apply hall_of_choice T (fun x => 2)
  · intro i hi
    have h := hmem i hi
    rw [h]
    norm_num [Nat.mem_primeFactors]
  · intro i hi j hj hij
    apply Fin.ext
    have h1 := hmem i hi
    have h2 := hmem j hj
    omega

theorem sol : H1 := by
  intro n k hn hk4 hk13 hL hcomp T hT hP
  by_contra hlt
  rw [not_le] at hlt
  have hn0 : ∀ i : Fin k, n + (i : ℕ) ≠ 0 := fun i => by have := (hcomp i).1; omega
  obtain ⟨m, hmT, hsmall⟩ := exists_member_small_powers hn0 T hlt
  have hd : n + (m : ℕ) ∣ 27720 :=
    (dvd_lcm_of_small_powers (hn0 m) hsmall).trans (lcm_dvd_27720 hk13)
  have hnp : ∀ x, n ≤ x → x < n + k → ¬ x.Prime := by
    intro x h1 h2 hp
    have := (hcomp ⟨x - n, by omega⟩).2
    rw [show n + (x - n) = x by omega] at this
    exact this hp
  have hs : ∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + (i : ℕ) → p < 13 :=
    fun i hi p hp hpd => lt_of_lt_of_le (hT i hi p hp hpd) hk13
  have hm := m.isLt
  have hcm := (hcomp m).1
  have hcp := (hcomp m).2
  have hmem : n + (m : ℕ) ∈ Nat.divisors 27720 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  rw [divisors_27720] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · omega
  · exact hcp (by rw [h]; norm_num)
  · exact hcp (by rw [h]; norm_num)
  · have e1 : ¬ (n ≤ 3) := fun h1 => hnp 3 h1 (by omega) (by norm_num)
    have e2 : ¬ (5 < n + k) := fun h2 => hnp 5 (by omega) h2 (by norm_num)
    omega
  · exact hcp (by rw [h]; norm_num)
  · have e1 : ¬ (n ≤ 5) := fun h1 => hnp 5 h1 (by omega) (by norm_num)
    have e2 : ¬ (7 < n + k) := fun h2 => hnp 7 (by omega) h2 (by norm_num)
    omega
  · exact hcp (by rw [h]; norm_num)
  · have e1 : ¬ (n ≤ 7) := fun h1 => hnp 7 h1 (by omega) (by norm_num)
    have e2 : ¬ (11 < n + k) := fun h2 => hnp 11 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 7) := fun h1 => hnp 7 h1 (by omega) (by norm_num)
    have e2 : ¬ (11 < n + k) := fun h2 => hnp 11 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 7) := fun h1 => hnp 7 h1 (by omega) (by norm_num)
    have e2 : ¬ (11 < n + k) := fun h2 => hnp 11 (by omega) h2 (by norm_num)
    omega
  · exact hcp (by rw [h]; norm_num)
  · have e1 : ¬ (n ≤ 11) := fun h1 => hnp 11 h1 (by omega) (by norm_num)
    have e2 : ¬ (13 < n + k) := fun h2 => hnp 13 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 13) := fun h1 => hnp 13 h1 (by omega) (by norm_num)
    have e2 : ¬ (17 < n + k) := fun h2 => hnp 17 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 13) := fun h1 => hnp 13 h1 (by omega) (by norm_num)
    have e2 : ¬ (17 < n + k) := fun h2 => hnp 17 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 17) := fun h1 => hnp 17 h1 (by omega) (by norm_num)
    have e2 : ¬ (19 < n + k) := fun h2 => hnp 19 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 19) := fun h1 => hnp 19 h1 (by omega) (by norm_num)
    have e2 : ¬ (23 < n + k) := fun h2 => hnp 23 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 19) := fun h1 => hnp 19 h1 (by omega) (by norm_num)
    have e2 : ¬ (23 < n + k) := fun h2 => hnp 23 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 19) := fun h1 => hnp 19 h1 (by omega) (by norm_num)
    have e2 : ¬ (23 < n + k) := fun h2 => hnp 23 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 23) := fun h1 => hnp 23 h1 (by omega) (by norm_num)
    have e2 : ¬ (29 < n + k) := fun h2 => hnp 29 (by omega) h2 (by norm_num)
    have := hall_24_28 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 23) := fun h1 => hnp 23 h1 (by omega) (by norm_num)
    have e2 : ¬ (29 < n + k) := fun h2 => hnp 29 (by omega) h2 (by norm_num)
    have := hall_24_28 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 29) := fun h1 => hnp 29 h1 (by omega) (by norm_num)
    have e2 : ¬ (31 < n + k) := fun h2 => hnp 31 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 31) := fun h1 => hnp 31 h1 (by omega) (by norm_num)
    have e2 : ¬ (37 < n + k) := fun h2 => hnp 37 (by omega) h2 (by norm_num)
    have := hall_32_36 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 31) := fun h1 => hnp 31 h1 (by omega) (by norm_num)
    have e2 : ¬ (37 < n + k) := fun h2 => hnp 37 (by omega) h2 (by norm_num)
    have := hall_32_36 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 31) := fun h1 => hnp 31 h1 (by omega) (by norm_num)
    have e2 : ¬ (37 < n + k) := fun h2 => hnp 37 (by omega) h2 (by norm_num)
    have := hall_32_36 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 37) := fun h1 => hnp 37 h1 (by omega) (by norm_num)
    have e2 : ¬ (41 < n + k) := fun h2 => hnp 41 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 41) := fun h1 => hnp 41 h1 (by omega) (by norm_num)
    have e2 : ¬ (43 < n + k) := fun h2 => hnp 43 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 43) := fun h1 => hnp 43 h1 (by omega) (by norm_num)
    have e2 : ¬ (47 < n + k) := fun h2 => hnp 47 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 43) := fun h1 => hnp 43 h1 (by omega) (by norm_num)
    have e2 : ¬ (47 < n + k) := fun h2 => hnp 47 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 53) := fun h1 => hnp 53 h1 (by omega) (by norm_num)
    have e2 : ¬ (59 < n + k) := fun h2 => hnp 59 (by omega) h2 (by norm_num)
    have := hall_54_58 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 53) := fun h1 => hnp 53 h1 (by omega) (by norm_num)
    have e2 : ¬ (59 < n + k) := fun h2 => hnp 59 (by omega) h2 (by norm_num)
    have := hall_54_58 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 59) := fun h1 => hnp 59 h1 (by omega) (by norm_num)
    have e2 : ¬ (61 < n + k) := fun h2 => hnp 61 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 61) := fun h1 => hnp 61 h1 (by omega) (by norm_num)
    have e2 : ¬ (67 < n + k) := fun h2 => hnp 67 (by omega) h2 (by norm_num)
    have := hall_62_66 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 61) := fun h1 => hnp 61 h1 (by omega) (by norm_num)
    have e2 : ¬ (67 < n + k) := fun h2 => hnp 67 (by omega) h2 (by norm_num)
    have := hall_62_66 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 67) := fun h1 => hnp 67 h1 (by omega) (by norm_num)
    have e2 : ¬ (71 < n + k) := fun h2 => hnp 71 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 71) := fun h1 => hnp 71 h1 (by omega) (by norm_num)
    have e2 : ¬ (73 < n + k) := fun h2 => hnp 73 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 73) := fun h1 => hnp 73 h1 (by omega) (by norm_num)
    have e2 : ¬ (79 < n + k) := fun h2 => hnp 79 (by omega) h2 (by norm_num)
    have := hall_74_78 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 83) := fun h1 => hnp 83 h1 (by omega) (by norm_num)
    have e2 : ¬ (89 < n + k) := fun h2 => hnp 89 (by omega) h2 (by norm_num)
    have := hall_84_88 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 83) := fun h1 => hnp 83 h1 (by omega) (by norm_num)
    have e2 : ¬ (89 < n + k) := fun h2 => hnp 89 (by omega) h2 (by norm_num)
    have := hall_84_88 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 89) := fun h1 => hnp 89 h1 (by omega) (by norm_num)
    have e2 : ¬ (97 < n + k) := fun h2 => hnp 97 (by omega) h2 (by norm_num)
    have := hall_90_96 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 97) := fun h1 => hnp 97 h1 (by omega) (by norm_num)
    have e2 : ¬ (101 < n + k) := fun h2 => hnp 101 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 103) := fun h1 => hnp 103 h1 (by omega) (by norm_num)
    have e2 : ¬ (107 < n + k) := fun h2 => hnp 107 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 109) := fun h1 => hnp 109 h1 (by omega) (by norm_num)
    have e2 : ¬ (113 < n + k) := fun h2 => hnp 113 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 113) := fun h1 => hnp 113 h1 (by omega) (by norm_num)
    have e2 : ¬ (127 < n + k) := fun h2 => hnp 127 (by omega) h2 (by norm_num)
    have := hall_114_126 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 113) := fun h1 => hnp 113 h1 (by omega) (by norm_num)
    have e2 : ¬ (127 < n + k) := fun h2 => hnp 127 (by omega) h2 (by norm_num)
    have := hall_114_126 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 131) := fun h1 => hnp 131 h1 (by omega) (by norm_num)
    have e2 : ¬ (137 < n + k) := fun h2 => hnp 137 (by omega) h2 (by norm_num)
    have := hall_132_136 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 139) := fun h1 => hnp 139 h1 (by omega) (by norm_num)
    have e2 : ¬ (149 < n + k) := fun h2 => hnp 149 (by omega) h2 (by norm_num)
    have := hall_140_148 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 151) := fun h1 => hnp 151 h1 (by omega) (by norm_num)
    have e2 : ¬ (157 < n + k) := fun h2 => hnp 157 (by omega) h2 (by norm_num)
    have := hall_152_156 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 163) := fun h1 => hnp 163 h1 (by omega) (by norm_num)
    have e2 : ¬ (167 < n + k) := fun h2 => hnp 167 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 167) := fun h1 => hnp 167 h1 (by omega) (by norm_num)
    have e2 : ¬ (173 < n + k) := fun h2 => hnp 173 (by omega) h2 (by norm_num)
    have := hall_168_172 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 179) := fun h1 => hnp 179 h1 (by omega) (by norm_num)
    have e2 : ¬ (181 < n + k) := fun h2 => hnp 181 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 197) := fun h1 => hnp 197 h1 (by omega) (by norm_num)
    have e2 : ¬ (199 < n + k) := fun h2 => hnp 199 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 199) := fun h1 => hnp 199 h1 (by omega) (by norm_num)
    have e2 : ¬ (211 < n + k) := fun h2 => hnp 211 (by omega) h2 (by norm_num)
    have := hall_200_210 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 211) := fun h1 => hnp 211 h1 (by omega) (by norm_num)
    have e2 : ¬ (223 < n + k) := fun h2 => hnp 223 (by omega) h2 (by norm_num)
    have := hall_212_222 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 229) := fun h1 => hnp 229 h1 (by omega) (by norm_num)
    have e2 : ¬ (233 < n + k) := fun h2 => hnp 233 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 251) := fun h1 => hnp 251 h1 (by omega) (by norm_num)
    have e2 : ¬ (257 < n + k) := fun h2 => hnp 257 (by omega) h2 (by norm_num)
    have := hall_252_256 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 263) := fun h1 => hnp 263 h1 (by omega) (by norm_num)
    have e2 : ¬ (269 < n + k) := fun h2 => hnp 269 (by omega) h2 (by norm_num)
    have := hall_264_268 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 277) := fun h1 => hnp 277 h1 (by omega) (by norm_num)
    have e2 : ¬ (281 < n + k) := fun h2 => hnp 281 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 307) := fun h1 => hnp 307 h1 (by omega) (by norm_num)
    have e2 : ¬ (311 < n + k) := fun h2 => hnp 311 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 313) := fun h1 => hnp 313 h1 (by omega) (by norm_num)
    have e2 : ¬ (317 < n + k) := fun h2 => hnp 317 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 317) := fun h1 => hnp 317 h1 (by omega) (by norm_num)
    have e2 : ¬ (331 < n + k) := fun h2 => hnp 331 (by omega) h2 (by norm_num)
    have := hall_318_330 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 359) := fun h1 => hnp 359 h1 (by omega) (by norm_num)
    have e2 : ¬ (367 < n + k) := fun h2 => hnp 367 (by omega) h2 (by norm_num)
    have := hall_360_366 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 383) := fun h1 => hnp 383 h1 (by omega) (by norm_num)
    have e2 : ¬ (389 < n + k) := fun h2 => hnp 389 (by omega) h2 (by norm_num)
    have := hall_384_388 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 389) := fun h1 => hnp 389 h1 (by omega) (by norm_num)
    have e2 : ¬ (397 < n + k) := fun h2 => hnp 397 (by omega) h2 (by norm_num)
    have := hall_390_396 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 419) := fun h1 => hnp 419 h1 (by omega) (by norm_num)
    have e2 : ¬ (421 < n + k) := fun h2 => hnp 421 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 439) := fun h1 => hnp 439 h1 (by omega) (by norm_num)
    have e2 : ¬ (443 < n + k) := fun h2 => hnp 443 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 461) := fun h1 => hnp 461 h1 (by omega) (by norm_num)
    have e2 : ¬ (463 < n + k) := fun h2 => hnp 463 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 491) := fun h1 => hnp 491 h1 (by omega) (by norm_num)
    have e2 : ¬ (499 < n + k) := fun h2 => hnp 499 (by omega) h2 (by norm_num)
    have := hall_492_498 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 503) := fun h1 => hnp 503 h1 (by omega) (by norm_num)
    have e2 : ¬ (509 < n + k) := fun h2 => hnp 509 (by omega) h2 (by norm_num)
    have := hall_504_508 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 613) := fun h1 => hnp 613 h1 (by omega) (by norm_num)
    have e2 : ¬ (617 < n + k) := fun h2 => hnp 617 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 619) := fun h1 => hnp 619 h1 (by omega) (by norm_num)
    have e2 : ¬ (631 < n + k) := fun h2 => hnp 631 (by omega) h2 (by norm_num)
    have := hall_620_630 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 659) := fun h1 => hnp 659 h1 (by omega) (by norm_num)
    have e2 : ¬ (661 < n + k) := fun h2 => hnp 661 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 691) := fun h1 => hnp 691 h1 (by omega) (by norm_num)
    have e2 : ¬ (701 < n + k) := fun h2 => hnp 701 (by omega) h2 (by norm_num)
    have := hall_692_700 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 769) := fun h1 => hnp 769 h1 (by omega) (by norm_num)
    have e2 : ¬ (773 < n + k) := fun h2 => hnp 773 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 787) := fun h1 => hnp 787 h1 (by omega) (by norm_num)
    have e2 : ¬ (797 < n + k) := fun h2 => hnp 797 (by omega) h2 (by norm_num)
    have := hall_788_796 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 839) := fun h1 => hnp 839 h1 (by omega) (by norm_num)
    have e2 : ¬ (853 < n + k) := fun h2 => hnp 853 (by omega) h2 (by norm_num)
    have := hall_840_852 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 919) := fun h1 => hnp 919 h1 (by omega) (by norm_num)
    have e2 : ¬ (929 < n + k) := fun h2 => hnp 929 (by omega) h2 (by norm_num)
    have := hall_920_928 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 983) := fun h1 => hnp 983 h1 (by omega) (by norm_num)
    have e2 : ¬ (991 < n + k) := fun h2 => hnp 991 (by omega) h2 (by norm_num)
    have := hall_984_990 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1153) := fun h1 => hnp 1153 h1 (by omega) (by norm_num)
    have e2 : ¬ (1163 < n + k) := fun h2 => hnp 1163 (by omega) h2 (by norm_num)
    have := hall_1154_1162 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1259) := fun h1 => hnp 1259 h1 (by omega) (by norm_num)
    have e2 : ¬ (1277 < n + k) := fun h2 => hnp 1277 (by omega) h2 (by norm_num)
    have := hall_1260_1272 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1319) := fun h1 => hnp 1319 h1 (by omega) (by norm_num)
    have e2 : ¬ (1321 < n + k) := fun h2 => hnp 1321 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 1381) := fun h1 => hnp 1381 h1 (by omega) (by norm_num)
    have e2 : ¬ (1399 < n + k) := fun h2 => hnp 1399 (by omega) h2 (by norm_num)
    have := hall_1382_1398 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1531) := fun h1 => hnp 1531 h1 (by omega) (by norm_num)
    have e2 : ¬ (1543 < n + k) := fun h2 => hnp 1543 (by omega) h2 (by norm_num)
    have := hall_1532_1542 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1847) := fun h1 => hnp 1847 h1 (by omega) (by norm_num)
    have e2 : ¬ (1861 < n + k) := fun h2 => hnp 1861 (by omega) h2 (by norm_num)
    have := hall_1848_1860 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 1979) := fun h1 => hnp 1979 h1 (by omega) (by norm_num)
    have e2 : ¬ (1987 < n + k) := fun h2 => hnp 1987 (by omega) h2 (by norm_num)
    have := hall_1980_1986 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 2309) := fun h1 => hnp 2309 h1 (by omega) (by norm_num)
    have e2 : ¬ (2311 < n + k) := fun h2 => hnp 2311 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 2503) := fun h1 => hnp 2503 h1 (by omega) (by norm_num)
    have e2 : ¬ (2521 < n + k) := fun h2 => hnp 2521 (by omega) h2 (by norm_num)
    have := hall_2508_2520 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 2767) := fun h1 => hnp 2767 h1 (by omega) (by norm_num)
    have e2 : ¬ (2777 < n + k) := fun h2 => hnp 2777 (by omega) h2 (by norm_num)
    have := hall_2768_2776 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 3079) := fun h1 => hnp 3079 h1 (by omega) (by norm_num)
    have e2 : ¬ (3083 < n + k) := fun h2 => hnp 3083 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 3463) := fun h1 => hnp 3463 h1 (by omega) (by norm_num)
    have e2 : ¬ (3467 < n + k) := fun h2 => hnp 3467 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 3947) := fun h1 => hnp 3947 h1 (by omega) (by norm_num)
    have e2 : ¬ (3967 < n + k) := fun h2 => hnp 3967 (by omega) h2 (by norm_num)
    have := hall_3948_3966 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 4603) := fun h1 => hnp 4603 h1 (by omega) (by norm_num)
    have e2 : ¬ (4621 < n + k) := fun h2 => hnp 4621 (by omega) h2 (by norm_num)
    have := hall_4608_4620 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 5531) := fun h1 => hnp 5531 h1 (by omega) (by norm_num)
    have e2 : ¬ (5557 < n + k) := fun h2 => hnp 5557 (by omega) h2 (by norm_num)
    have := hall_5532_5556 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 6917) := fun h1 => hnp 6917 h1 (by omega) (by norm_num)
    have e2 : ¬ (6947 < n + k) := fun h2 => hnp 6947 (by omega) h2 (by norm_num)
    have := hall_6918_6942 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 9239) := fun h1 => hnp 9239 h1 (by omega) (by norm_num)
    have e2 : ¬ (9241 < n + k) := fun h2 => hnp 9241 (by omega) h2 (by norm_num)
    omega
  · have e1 : ¬ (n ≤ 13859) := fun h1 => hnp 13859 h1 (by omega) (by norm_num)
    have e2 : ¬ (13873 < n + k) := fun h2 => hnp 13873 (by omega) h2 (by norm_num)
    have := hall_13860_13872 T (by omega) (by omega) hs
    omega
  · have e1 : ¬ (n ≤ 27701) := fun h1 => hnp 27701 h1 (by omega) (by norm_num)
    have e2 : ¬ (27733 < n + k) := fun h2 => hnp 27733 (by omega) h2 (by norm_num)
    have := hall_27708_27732 T (by omega) (by omega) hs
    omega

end OMA.PGrimmH1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1.H1 := OMA.PGrimmH1.sol
