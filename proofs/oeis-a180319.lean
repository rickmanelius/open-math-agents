import OMAStatements.S_oeis_a180319
import Mathlib

/-!
# A180319: knight moves on the n X 2n chessboard

The statement counts ordered pairs of squares (p, q) of the board with natural coordinates.
Casting the coordinates to ℤ is a bijection onto the same count over the integer board
[0, n) × [0, 2n), so we work there. Sort the knight moves (p, q) on an R X C board by their
displacement d = q - p, one of the eight vectors (±1, ±2), (±2, ±1). The moves with
displacement d = (d1, d2) correspond to their starting squares p, and p is a valid start exactly
when its row r satisfies 0 ≤ r, r + d1 < R and its column c satisfies 0 ≤ c, c + d2 < C. There
are R - |d1| such rows and C - |d2| such columns, so the total is
4 (R - 1)(C - 2) + 4 (R - 2)(C - 1) for R, C ≥ 2. With R = n and C = 2n this is
4 (4n^2 - 9n + 4) for n ≥ 2. The recurrence follows from the closed form, and the g.f. from the
closed form and the values a(0) = a(1) = 0 (kernel computation).
-/

namespace OMA.P180319

open OMA.S_oeis_a180319 PowerSeries

/-- A standard knight move between two squares of the integer grid. -/
abbrev IsKM (p q : ℤ × ℤ) : Prop :=
  ((p.1 - q.1).natAbs = 1 ∧ (p.2 - q.2).natAbs = 2) ∨
    ((p.1 - q.1).natAbs = 2 ∧ (p.2 - q.2).natAbs = 1)

/-- The n X 2n board with integer coordinates. -/
noncomputable abbrev boardZ (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (2 * (n : ℤ))

/-- The count of knight moves on the integer board. -/
noncomputable def aZ (n : ℕ) : ℕ :=
  ((boardZ n ×ˢ boardZ n).filter (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => IsKM pq.1 pq.2)).card

lemma a_eq_aZ (n : ℕ) : a n = aZ n := by
  unfold a aZ
  apply Finset.card_nbij'
    (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => (((pq.1.1 : ℤ), (pq.1.2 : ℤ)), ((pq.2.1 : ℤ), (pq.2.2 : ℤ))))
    (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => ((pq.1.1.toNat, pq.1.2.toNat), (pq.2.1.toNat, pq.2.2.toNat)))
  · intro pq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, board,
      Finset.mem_range, IsKM] at h ⊢
    omega
  · intro pq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, board,
      Finset.mem_range, IsKM] at h ⊢
    omega
  · intro pq h
    simp
  · intro pq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
    ext <;> simp <;> omega

/-- The x in [0, R) with x + e in [0, R). -/
noncomputable abbrev L (R : ℕ) (e : ℤ) : Finset ℤ :=
  (Finset.Ico 0 (R : ℤ)).filter (fun x => 0 ≤ x + e ∧ x + e < R)

lemma L_nonneg (R : ℕ) (e : ℤ) (h0 : 0 ≤ e) (h1 : e ≤ R) : ((L R e).card : ℤ) = R - e := by
  have h : L R e = Finset.Ico 0 ((R : ℤ) - e) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [h, Int.card_Ico]
  omega

lemma L_nonpos (R : ℕ) (e : ℤ) (h0 : e ≤ 0) (h1 : -(R : ℤ) ≤ e) :
    ((L R e).card : ℤ) = R + e := by
  have h : L R e = Finset.Ico (-e) (R : ℤ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [h, Int.card_Ico]
  omega

/-- The knight moves on the n X 2n board with displacement d. -/
noncomputable abbrev M (n : ℕ) (d : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((boardZ n ×ˢ boardZ n).filter (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => IsKM pq.1 pq.2)).filter
    (fun pq => (pq.2.1 - pq.1.1, pq.2.2 - pq.1.2) = d)

lemma M_card (n : ℕ) (d1 d2 : ℤ)
    (hd : (d1.natAbs = 1 ∧ d2.natAbs = 2) ∨ (d1.natAbs = 2 ∧ d2.natAbs = 1)) :
    (M n (d1, d2)).card = (L n d1).card * (L (2 * n) d2).card := by
  rw [← Finset.card_product]
  apply Finset.card_nbij' (fun pq => pq.1) (fun p => (p, (p.1 + d1, p.2 + d2)))
  · intro pq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Prod.ext_iff] at h ⊢
    push_cast at h ⊢
    omega
  · intro p h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Prod.ext_iff] at h ⊢
    push_cast at h ⊢
    omega
  · intro pq h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Prod.ext_iff] at h
    ext <;> simp <;> omega
  · intro p h
    simp

/-- The eight knight displacements. -/
def D : Finset (ℤ × ℤ) :=
  {(1, 2), (1, -2), (-1, 2), (-1, -2), (2, 1), (2, -1), (-2, 1), (-2, -1)}

lemma aZ_eq (n : ℕ) : aZ n = ∑ d ∈ D, (M n d).card := by
  unfold aZ
  apply Finset.card_eq_sum_card_fiberwise
  intro pq h
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h
  simp only [Finset.mem_coe, D, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

lemma aZ_closed (n : ℕ) (hn : 2 ≤ n) :
    (aZ n : ℤ) = 4 * (4 - 9 * (n : ℤ) + 4 * (n : ℤ) ^ 2) := by
  rw [aZ_eq]
  simp only [D]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [M_card n 1 2 (by decide), M_card n 1 (-2) (by decide), M_card n (-1) 2 (by decide),
    M_card n (-1) (-2) (by decide), M_card n 2 1 (by decide), M_card n 2 (-1) (by decide),
    M_card n (-2) 1 (by decide), M_card n (-2) (-1) (by decide)]
  have e1 : ((L n 1).card : ℤ) = n - 1 := L_nonneg n 1 (by norm_num) (by omega)
  have e2 : ((L n (-1)).card : ℤ) = n - 1 := by
    rw [L_nonpos n (-1) (by norm_num) (by omega)]
    ring
  have e3 : ((L n 2).card : ℤ) = n - 2 := L_nonneg n 2 (by norm_num) (by omega)
  have e4 : ((L n (-2)).card : ℤ) = n - 2 := by
    rw [L_nonpos n (-2) (by norm_num) (by omega)]
    ring
  have f1 : ((L (2 * n) 1).card : ℤ) = 2 * n - 1 := by
    rw [L_nonneg (2 * n) 1 (by norm_num) (by push_cast; omega)]
    push_cast
    ring
  have f2 : ((L (2 * n) (-1)).card : ℤ) = 2 * n - 1 := by
    rw [L_nonpos (2 * n) (-1) (by norm_num) (by push_cast; omega)]
    push_cast
    ring
  have f3 : ((L (2 * n) 2).card : ℤ) = 2 * n - 2 := by
    rw [L_nonneg (2 * n) 2 (by norm_num) (by push_cast; omega)]
    push_cast
    ring
  have f4 : ((L (2 * n) (-2)).card : ℤ) = 2 * n - 2 := by
    rw [L_nonpos (2 * n) (-2) (by norm_num) (by push_cast; omega)]
    push_cast
    ring
  push_cast
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  ring

lemma aZ_zero : aZ 0 = 0 := by
  decide

lemma aZ_one : aZ 1 = 0 := by
  decide

lemma aZ_recur (n : ℕ) (hn : 4 < n) :
    (aZ n : ℤ) = 3 * aZ (n - 1) - 3 * aZ (n - 2) + aZ (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, aZ_closed (k + 5) (by omega), aZ_closed (k + 4) (by omega),
    aZ_closed (k + 3) (by omega), aZ_closed (k + 2) (by omega)]
  push_cast
  ring

lemma aZ_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (aZ n : ℚ)) *
    (1 - PowerSeries.X) ^ 3 =
      4 * PowerSeries.X ^ 2 * (2 + 7 * PowerSeries.X - PowerSeries.X ^ 2) := by
  have hf : (fun n => if n = 0 then (0 : ℚ) else (aZ n : ℚ)) = fun n => (aZ n : ℚ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [aZ_zero]
    · simp [Nat.pos_iff_ne_zero.mp h]
  rw [hf]
  have e : PowerSeries.mk (fun n => (aZ n : ℚ)) * ((1 - X) ^ 3 : PowerSeries ℚ) =
      PowerSeries.mk (fun n => (aZ n : ℚ))
      - (PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 1
        + PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 1
        + PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 1)
      + (PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 2
        + PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 2
        + PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 2)
      - PowerSeries.mk (fun n => (aZ n : ℚ)) * X ^ 3 := by
    ring
  have hN : (4 * X ^ 2 * (2 + 7 * X - X ^ 2) : PowerSeries ℚ) =
      C 8 * X ^ 2 + C 28 * X ^ 3 - C 4 * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [e, hN]
  ext m
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C]
  have c2 : aZ 2 = 8 := by
    have h := aZ_closed 2 le_rfl
    norm_num at h
    exact_mod_cast h
  have c3 : aZ 3 = 52 := by
    have h := aZ_closed 3 (by norm_num)
    norm_num at h
    exact_mod_cast h
  have c4 : aZ 4 = 128 := by
    have h := aZ_closed 4 (by norm_num)
    norm_num at h
    exact_mod_cast h
  have z0 := aZ_zero
  have z1 := aZ_one
  rcases Nat.lt_or_ge m 5 with hm | hm
  · interval_cases m <;> simp [z0, z1, c2, c3, c4] <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 5 := ⟨m - 5, by omega⟩
    have r0 := aZ_recur (j + 5) (by omega)
    simp only [show j + 5 - 1 = j + 4 by omega, show j + 5 - 2 = j + 3 by omega,
      show j + 5 - 3 = j + 2 by omega] at r0
    have r : (aZ (j + 5) : ℚ) = 3 * (aZ (j + 4) : ℚ) - 3 * (aZ (j + 3) : ℚ) + (aZ (j + 2) : ℚ) := by
      exact_mod_cast r0
    simp only [show 1 ≤ j + 5 by omega, show 2 ≤ j + 5 by omega, show 3 ≤ j + 5 by omega,
      show 4 ≤ j + 5 by omega, if_true, show j + 5 - 1 = j + 4 by omega,
      show j + 5 - 2 = j + 3 by omega, show j + 5 - 3 = j + 2 by omega,
      show j + 5 - 4 = j + 1 by omega]
    simp
    linear_combination r

theorem sol : type_of% @OMA.S_oeis_a180319.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · rw [a_eq_aZ]
    exact aZ_closed n hn
  · simp only [a_eq_aZ]
    exact aZ_recur n hn
  · simp only [a_eq_aZ]
    exact aZ_gf

end OMA.P180319

theorem OMA.solution : type_of% @OMA.S_oeis_a180319.main := OMA.P180319.sol
