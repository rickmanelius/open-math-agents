import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1
import Mathlib

-- Step Mathoverflow339137.mathoverflow_339137.R1.H1: hypothesis H1 of reduction Mathoverflow339137.mathoverflow_339137.R1
-- Credit: @rickmanelius

/-!
# The interval case of the unfair 0-1 polynomial problem

If `P * Q = 1 + x + ... + x^N` with `P`, `Q` monic and nonnegative, then `P` is a `0, 1`
polynomial. Secondary sources credit this case to Krasner and Ranulac (1937); the argument
below is written from scratch.

1. The constant terms are `1` and every coefficient lies in `[0, 1]` (lemmas of the reduction).
2. `P` is palindromic: `P` divides `x^(N+1) - 1`, so its complex roots are distinct roots of unity,
   and with every root `ρ` the conjugate `conj ρ = 1 / ρ` is a root as well. Hence `P` and its
   reversal `x^m P(1/x)` are monic of the same degree with the same distinct roots.
3. Let `t` be the first index where `P` or `Q` has a coefficient outside `{0, 1}`. The coefficient
   of `P * Q` at `t` is `P_t + Q_t` plus a natural number, so `P_t + Q_t = 1` and both lie
   strictly between `0` and `1`; also `0 < t < m = deg P`.
4. The coefficient of `P * Q` at `m` is `1` and contains the terms `P_m Q_0 = 1` and
   `P_(m-t) Q_t = P_t Q_t > 0` (palindromy), a contradiction.
-/

open Polynomial Finset

namespace OMA.PMO339137H1

open Mathoverflow339137

/-- A monic real polynomial with constant term `1` dividing `X ^ M - 1` is palindromic. -/
lemma reverse_eq_self {P : ℝ[X]} {M : ℕ} (hM : M ≠ 0) (hP : P.Monic) (hp0 : P.coeff 0 = 1)
    (hdvd : P ∣ X ^ M - 1) : P.reverse = P := by
  obtain ⟨hPr, -, hdr, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  apply map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
  have hPc : (P.map (algebraMap ℝ ℂ)).Monic := hP.map _
  have hRc : (P.reverse.map (algebraMap ℝ ℂ)).Monic := hPr.map _
  have hdvdc : P.map (algebraMap ℝ ℂ) ∣ X ^ M - 1 := by
    have := Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
    simpa using this
  have hsep : (P.map (algebraMap ℝ ℂ)).Separable := by
    have h := separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hM) one_ne_zero
    rw [C_1] at h
    exact h.of_dvd hdvdc
  have hnd := nodup_roots hsep
  have hsub : (P.map (algebraMap ℝ ℂ)).roots ⊆ (P.reverse.map (algebraMap ℝ ℂ)).roots := by
    intro ρ hρ
    rw [mem_roots hPc.ne_zero] at hρ
    rw [mem_roots hRc.ne_zero]
    have hM1 : ρ ^ M = 1 := by
      have := hρ.dvd hdvdc
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at this
      exact this
    have hnorm : ‖ρ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hM1 hM
    have h1 : P.eval₂ (algebraMap ℝ ℂ) ρ = 0 := by
      rw [← eval_map]
      exact hρ
    have hconj : P.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ ρ) = 0 := by
      have h2 := aeval_conj P ρ
      rw [aeval_def, aeval_def] at h2
      rw [h2, h1, map_zero]
    have hne : starRingEnd ℂ ρ ≠ 0 := by
      intro h0
      rw [map_eq_zero] at h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    letI : Invertible (starRingEnd ℂ ρ) := invertibleOfNonzero hne
    have hinv : ⅟ (starRingEnd ℂ ρ) = ρ := by
      rw [invOf_eq_inv]
      have hmul : ρ * starRingEnd ℂ ρ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        simp
      exact (eq_inv_of_mul_eq_one_left hmul).symm
    have h3 := (eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) (starRingEnd ℂ ρ) P).mpr hconj
    rw [hinv] at h3
    rw [IsRoot.def, eval_map]
    exact h3
  have hle : (P.map (algebraMap ℝ ℂ)).roots ≤ (P.reverse.map (algebraMap ℝ ℂ)).roots :=
    (Multiset.le_iff_subset hnd).mpr hsub
  have hcardP := (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots
  have hcardR := (IsAlgClosed.splits (P.reverse.map (algebraMap ℝ ℂ))).natDegree_eq_card_roots
  have hdeg : (P.reverse.map (algebraMap ℝ ℂ)).natDegree = (P.map (algebraMap ℝ ℂ)).natDegree := by
    rw [natDegree_map, natDegree_map, hdr]
  have heq : (P.map (algebraMap ℝ ℂ)).roots = (P.reverse.map (algebraMap ℝ ℂ)).roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [← hcardP, ← hcardR, hdeg])
  calc P.reverse.map (algebraMap ℝ ℂ)
      = ((P.reverse.map (algebraMap ℝ ℂ)).roots.map fun a => X - C a).prod :=
        (IsAlgClosed.splits _).eq_prod_roots_of_monic hRc
    _ = ((P.map (algebraMap ℝ ℂ)).roots.map fun a => X - C a).prod := by rw [heq]
    _ = P.map (algebraMap ℝ ℂ) := ((IsAlgClosed.splits _).eq_prod_roots_of_monic hPc).symm

/-- The coefficient of `P * Q` at `t ≥ 1`: the two end terms plus the inner terms. -/
lemma coeff_split (P Q : ℝ[X]) {t : ℕ} (ht : t ≠ 0) :
    (P * Q).coeff t = P.coeff 0 * Q.coeff t + P.coeff t * Q.coeff 0 +
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 := by
  have ha : ((0 : ℕ), t) ∈ antidiagonal t := mem_antidiagonal.mpr (zero_add t)
  have hb : (t, (0 : ℕ)) ∈ (antidiagonal t).erase (0, t) := by
    refine Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (add_zero t)⟩
    intro h
    have := congrArg Prod.fst h
    simp only at this
    exact ht this
  rw [coeff_mul, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
  ring

theorem sol : OMA.R_Mathoverflow339137_mathoverflow_339137_R1.H1 := by
  intro N P Q hP hQ hp hq _h5 _hlt hPQ
  have hRc : ∀ n, (P * Q).coeff n = if n ≤ N then 1 else 0 := by
    intro n
    rw [hPQ, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq]
    simp [mem_range]
  have hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1 := by
    intro n
    rw [hRc]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]
    exact hR
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  have h00 : P.coeff 0 * Q.coeff 0 = 1 := by
    have := hRc 0
    rw [mul_coeff_zero] at this
    simpa using this
  have hp0 : P.coeff 0 = 1 := le_antisymm (hP1 0) (by nlinarith [hp 0, hq 0, hQ1 0])
  have hq0 : Q.coeff 0 = 1 := le_antisymm (hQ1 0) (by nlinarith [hp 0, hq 0, hP1 0])
  -- palindromy
  have hdvd : P ∣ X ^ (N + 1) - 1 := ⟨Q * (X - 1), by rw [← mul_assoc, hPQ, geom_sum_mul]⟩
  have hpal : P.reverse = P := reverse_eq_self (Nat.succ_ne_zero N) hP hp0 hdvd
  obtain ⟨-, -, -, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  have hsym : ∀ i ≤ P.natDegree, P.coeff i = P.coeff (P.natDegree - i) := by
    intro i hi
    rw [← hcr i hi, hpal]
  -- the first index where a coefficient leaves {0, 1}
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff]
  by_contra hcon
  have hex : ∃ t, ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) := by
    by_contra hall
    push_neg at hall
    exact hcon fun n => (hall n).1
  classical
  set t := Nat.find hex with ht_def
  have ht : ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) :=
    Nat.find_spec hex
  have hbelow : ∀ i < t, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    intro i hi
    exact not_not.mp (Nat.find_min hex hi)
  have ht0 : t ≠ 0 := by
    intro h0
    apply ht
    rw [h0, hp0, hq0]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  -- the inner terms of the coefficient at `t` are products of `0, 1` values
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 = s := by
    apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := mem_antidiagonal.mp hx2.2
    have hne1 : x.1 ≠ 0 := by
      intro h0
      apply hx2.1
      exact Prod.ext h0 (by show x.2 = t; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0
      apply hx1.1
      exact Prod.ext (by show x.1 = t; omega) h0
    have hlt1 : x.1 < t := by omega
    have hlt2 : x.2 < t := by omega
    rcases (hbelow x.1 hlt1).1 with h1 | h1 <;> rcases (hbelow x.2 hlt2).2 with h2 | h2
    exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
      ⟨1, by simp [h1, h2]⟩]
  have hrt := hR t
  rw [coeff_split P Q ht0, hs, hp0, hq0] at hrt
  have hpt := hp t
  have hqt := hq t
  have hpt1 := hP1 t
  have hqt1 := hQ1 t
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsum_pos : 0 < P.coeff t + Q.coeff t := by
    by_contra hle
    push_neg at hle
    have hpz : P.coeff t = 0 := by linarith
    have hqz : Q.coeff t = 0 := by linarith
    exact ht ⟨Or.inl hpz, Or.inl hqz⟩
  have hsum1 : P.coeff t + Q.coeff t = 1 := by
    rcases hrt with h | h
    · linarith
    · rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Nat.cast_zero] at h
        linarith
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        linarith
  have hpt_pos : 0 < P.coeff t := by
    by_contra hle
    push_neg at hle
    have hpz : P.coeff t = 0 := le_antisymm hle hpt
    have hq1' : Q.coeff t = 1 := by linarith
    exact ht ⟨Or.inl hpz, Or.inr hq1'⟩
  have hqt_pos : 0 < Q.coeff t := by
    by_contra hle
    push_neg at hle
    have hqz : Q.coeff t = 0 := le_antisymm hle hqt
    have hp1' : P.coeff t = 1 := by linarith
    exact ht ⟨Or.inr hp1', Or.inl hqz⟩
  have htm : t < P.natDegree := by
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have h1 : P.coeff t = 1 := by
        rw [← heq]
        exact hP.coeff_natDegree
      have hq0' : Q.coeff t = 0 := by linarith
      exact ht ⟨Or.inr h1, Or.inl hq0'⟩
    · have h1 : P.coeff t = 0 := coeff_eq_zero_of_natDegree_lt hlt'
      linarith
  -- the coefficient at `m = deg P` contains `P_m Q_0 = 1` and `P_(m-t) Q_t = P_t Q_t > 0`
  have hPm : P.coeff P.natDegree = 1 := hP.coeff_natDegree
  have hsymt : P.coeff (P.natDegree - t) = P.coeff t := (hsym t htm.le).symm
  have hmem1 : (P.natDegree, (0 : ℕ)) ∈ antidiagonal P.natDegree :=
    mem_antidiagonal.mpr (add_zero _)
  have hmem2 : (P.natDegree - t, t) ∈ antidiagonal P.natDegree :=
    mem_antidiagonal.mpr (by omega)
  have hne : (P.natDegree, (0 : ℕ)) ≠ (P.natDegree - t, t) := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  have hsub : ({(P.natDegree, (0 : ℕ)), (P.natDegree - t, t)} : Finset (ℕ × ℕ)) ⊆
      antidiagonal P.natDegree := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) (fun x _ _ => mul_nonneg (hp _) (hq _))
  rw [Finset.sum_pair hne, ← coeff_mul] at hle
  simp only at hle
  rw [hPm, hq0, hsymt] at hle
  have hRm : (P * Q).coeff P.natDegree ≤ 1 := by
    rcases hR P.natDegree with h | h <;> linarith
  have hprod : 0 < P.coeff t * Q.coeff t := mul_pos hpt_pos hqt_pos
  linarith

end OMA.PMO339137H1

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1.H1 := OMA.PMO339137H1.sol
