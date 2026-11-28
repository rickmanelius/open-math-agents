import OMAReductions.R_Buchi_buchi_problem_M5_R1

-- Step Buchi.buchi_problem_M5.R1.H1: hypothesis H1 of reduction Buchi.buchi_problem_M5.R1
-- Credit: @rickmanelius

/-! No nontrivial Büchi sequence of length five has base point `1 ≤ x ≤ 10^6`.

Take nonnegative roots `y_n` of `(x + n)^2 + a` and put `t_n = y_(n+1) - y_n` and
`u_n = y_(n+1) + y_n`. Then `t_n u_n = 2(x + n) + 1` and `u_(n+1) = u_n + t_n + t_(n+1)`, so
`t_(n+1) (u_n + t_n + t_(n+1)) = t_n u_n + 2`. Since `a < 0`, every `t_n ≥ 2` (`t_n = 1` forces
`y_n = x + n`, that is `a = 0`). Write `t_0 = t_1 + d`. The first relation reads
`d u_0 = 2 t_1^2 + t_1 d - 2`. From `u_0 ≥ t_0` it gives `d^2 + 2 ≤ 2 t_1^2`, so `2d ≤ 3 t_1`, and
`3 t_1^2 ≤ t_0 u_0 + 2 = 2x + 3`, so `t_1 ≤ 816`. Given `t_1` and `d`, the relation fixes `u_0`;
the next relation fixes `t_2` as the positive root of a quadratic (found with `Nat.sqrt`), and the
last one fixes `t_3`. A kernel search over the pairs `2 ≤ t_1 ≤ 816`, `1 ≤ d ≤ 3 t_1 / 2` finds no
pair that completes to `t_2, t_3 ≥ 2`. -/

namespace OMA.PBuchiH1

/-- The candidate `t'` with `t' (w + t + t') = t w + 2`, from the integer square root of the
discriminant. -/
def solveT (w t : ℕ) : ℕ := (Nat.sqrt ((w + t) ^ 2 + 4 * (t * w + 2)) - (w + t)) / 2

/-- The last link: `t3 = solveT u2 t2` is at least `2` and solves its relation. -/
def check3 (t2 u2 : ℕ) : Bool :=
  2 ≤ solveT u2 t2 && solveT u2 t2 * (solveT u2 t2 + t2 + u2) == u2 * t2 + 2

/-- The middle link `t2 = solveT u1 t1`, followed by the last link. -/
def check2 (t1 u1 : ℕ) : Bool :=
  2 ≤ solveT u1 t1 && solveT u1 t1 * (solveT u1 t1 + t1 + u1) == u1 * t1 + 2 &&
    check3 (solveT u1 t1) (u1 + t1 + solveT u1 t1)

/-- With `t0 = t1 + d`, the first relation `d u0 = 2 t1^2 + t1 d - 2` fixes `u0`, and the chain
must continue twice. -/
def chainD (t1 d : ℕ) : Bool :=
  (2 * t1 * t1 + t1 * d - 2) % d == 0 &&
    check2 t1 ((2 * t1 * t1 + t1 * d - 2) / d + (t1 + d) + t1)

/-- All `0 < d < m` fail for this `t1`. -/
def loopD (t1 : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (n == 0 || !chainD t1 n) && loopD t1 n

/-- All `2 ≤ t1 < m` pass `loopD t1 (3 t1 / 2 + 1)`. -/
def loopT : ℕ → Bool
  | 0 => true
  | n + 1 => (n < 2 || loopD n (3 * n / 2 + 1)) && loopT n

set_option maxHeartbeats 0 in
/-- The finite search. -/
theorem search : loopT 817 = true := by
  decide +kernel

lemma loopD_spec {t1 : ℕ} : ∀ m, loopD t1 m = true → ∀ d < m, 0 < d → chainD t1 d = false := by
  intro m
  induction m with
  | zero =>
    intro _ d hd
    omega
  | succ n ih =>
    intro h d hd hd0
    simp only [loopD, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
    · exact ih h.2 d hlt hd0
    · subst heq
      have h1 := h.1
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      rcases h1 with h1 | h1
      · omega
      · exact h1

lemma loopT_spec : ∀ m, loopT m = true → ∀ t1 < m, 2 ≤ t1 →
    loopD t1 (3 * t1 / 2 + 1) = true := by
  intro m
  induction m with
  | zero =>
    intro _ t1 ht1
    omega
  | succ n ih =>
    intro h t1 ht1 h2
    simp only [loopT, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht1 with hlt | heq
    · exact ih h.2 t1 hlt h2
    · subst heq
      have h1 := h.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · exact h1

lemma solveT_eq {w t t' : ℕ} (h : t' * (w + t + t') = t * w + 2) : solveT w t = t' := by
  unfold solveT
  have hD : (w + t) ^ 2 + 4 * (t * w + 2) = (2 * t' + (w + t)) ^ 2 := by nlinarith [h]
  rw [hD, Nat.sqrt_eq']
  omega

/-- A chain of length five makes `chainD` true. -/
lemma chainD_true {t1 d t2 t3 u0 : ℕ} (hd : 0 < d) (h2 : 2 ≤ t2) (h3 : 2 ≤ t3)
    (E0 : t1 * (u0 + (t1 + d) + t1) = (t1 + d) * u0 + 2)
    (E1 : t2 * (u0 + (t1 + d) + t1 + t1 + t2) = t1 * (u0 + (t1 + d) + t1) + 2)
    (E2 : t3 * (u0 + (t1 + d) + t1 + t1 + t2 + t2 + t3) =
      t2 * (u0 + (t1 + d) + t1 + t1 + t2) + 2) :
    chainD t1 d = true := by
  have hnum : 2 * t1 * t1 + t1 * d = d * u0 + 2 := by nlinarith [E0]
  have hnum' : 2 * t1 * t1 + t1 * d - 2 = d * u0 := Nat.sub_eq_of_eq_add hnum
  have hmod : (2 * t1 * t1 + t1 * d - 2) % d = 0 := by
    rw [hnum', Nat.mul_mod_right]
  have hdiv : (2 * t1 * t1 + t1 * d - 2) / d = u0 := by
    rw [hnum', Nat.mul_div_cancel_left u0 hd]
  have e2' : solveT (u0 + (t1 + d) + t1) t1 = t2 := solveT_eq E1
  have e3' : solveT (u0 + (t1 + d) + t1 + t1 + t2) t2 = t3 := solveT_eq E2
  have f2 : t2 * (t2 + t1 + (u0 + (t1 + d) + t1)) = (u0 + (t1 + d) + t1) * t1 + 2 := by
    nlinarith [E1]
  have f3 : t3 * (t3 + t2 + (u0 + (t1 + d) + t1 + t1 + t2)) =
      (u0 + (t1 + d) + t1 + t1 + t2) * t2 + 2 := by
    nlinarith [E2]
  unfold chainD check2 check3
  rw [hmod, hdiv, e2', e3']
  simp [h2, h3, f2, f3]

/-- A nonnegative root of each of the five values. -/
lemma root_of {x : ℕ} {a : ℤ} (hsq : ∀ n ∈ Finset.range 5, IsSquare (((x : ℤ) + n) ^ 2 + a))
    (n : ℕ) (hn : n < 5) : ∃ y : ℤ, 0 ≤ y ∧ ((x : ℤ) + n) ^ 2 + a = y * y := by
  obtain ⟨r, hr⟩ := hsq n (Finset.mem_range.mpr hn)
  exact ⟨|r|, abs_nonneg r, by rw [hr, abs_mul_abs_self]⟩

/-- Consecutive roots for `a < 0`: their difference is at least `2`, and difference times sum
is `2z + 1`. -/
lemma pair_facts {z a yA yB : ℤ} (hz : 0 ≤ z) (ha : a < 0) (hA0 : 0 ≤ yA) (hB0 : 0 ≤ yB)
    (eA : z ^ 2 + a = yA * yA) (eB : (z + 1) ^ 2 + a = yB * yB) :
    2 ≤ yB - yA ∧ (yB - yA) * (yB + yA) = 2 * z + 1 := by
  have hprod : (yB - yA) * (yB + yA) = 2 * z + 1 := by nlinarith
  have hpos : 0 < yB - yA := by
    by_contra hle
    have hle' : yB - yA ≤ 0 := not_lt.mp hle
    have : (yB - yA) * (yB + yA) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (by linarith)
    linarith
  have hne1 : yB - yA ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hprod
    have hAz : yA = z := by linarith
    rw [hAz] at eA
    nlinarith
  exact ⟨by omega, hprod⟩

set_option maxHeartbeats 1600000 in
theorem sol : OMA.R_Buchi_buchi_problem_M5_R1.H1 := by
  unfold OMA.R_Buchi_buchi_problem_M5_R1.H1
  intro x a hx1 hx2 ha _ _ hsq
  obtain ⟨y0, hy0, e0⟩ := root_of hsq 0 (by norm_num)
  obtain ⟨y1, hy1, e1⟩ := root_of hsq 1 (by norm_num)
  obtain ⟨y2, hy2, e2⟩ := root_of hsq 2 (by norm_num)
  obtain ⟨y3, hy3, e3⟩ := root_of hsq 3 (by norm_num)
  obtain ⟨y4, hy4, e4⟩ := root_of hsq 4 (by norm_num)
  have hX : (1 : ℤ) ≤ x := by exact_mod_cast hx1
  obtain ⟨ht0, hp0⟩ := pair_facts (z := (x : ℤ)) (by linarith) ha hy0 hy1
    (by rw [← e0]; push_cast; ring) (by rw [← e1]; push_cast; ring)
  obtain ⟨ht1, hp1⟩ := pair_facts (z := (x : ℤ) + 1) (by linarith) ha hy1 hy2
    (by rw [← e1]; push_cast; ring) (by rw [← e2]; push_cast; ring)
  obtain ⟨ht2, hp2⟩ := pair_facts (z := (x : ℤ) + 2) (by linarith) ha hy2 hy3
    (by rw [← e2]; push_cast; ring) (by rw [← e3]; push_cast; ring)
  obtain ⟨ht3, hp3⟩ := pair_facts (z := (x : ℤ) + 3) (by linarith) ha hy3 hy4
    (by rw [← e3]; push_cast; ring) (by rw [← e4]; push_cast; ring)
  obtain ⟨T0, hT0⟩ : ∃ T : ℕ, (T : ℤ) = y1 - y0 :=
    ⟨(y1 - y0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨T1, hT1⟩ : ∃ T : ℕ, (T : ℤ) = y2 - y1 :=
    ⟨(y2 - y1).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨T2, hT2⟩ : ∃ T : ℕ, (T : ℤ) = y3 - y2 :=
    ⟨(y3 - y2).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨T3, hT3⟩ : ∃ T : ℕ, (T : ℤ) = y4 - y3 :=
    ⟨(y4 - y3).toNat, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨U0, hU0⟩ : ∃ U : ℕ, (U : ℤ) = y1 + y0 :=
    ⟨(y1 + y0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have E0z : (T1 : ℤ) * ((U0 : ℤ) + (T0 : ℤ) + (T1 : ℤ)) = (T0 : ℤ) * (U0 : ℤ) + 2 := by
    rw [hT0, hT1, hU0]
    have h' : y1 + y0 + (y1 - y0) + (y2 - y1) = y2 + y1 := by ring
    rw [h', hp1, hp0]
    ring
  have E1z : (T2 : ℤ) * ((U0 : ℤ) + (T0 : ℤ) + (T1 : ℤ) + (T1 : ℤ) + (T2 : ℤ)) =
      (T1 : ℤ) * ((U0 : ℤ) + (T0 : ℤ) + (T1 : ℤ)) + 2 := by
    rw [hT0, hT1, hT2, hU0]
    have h1' : y1 + y0 + (y1 - y0) + (y2 - y1) + (y2 - y1) + (y3 - y2) = y3 + y2 := by ring
    have h2' : y1 + y0 + (y1 - y0) + (y2 - y1) = y2 + y1 := by ring
    rw [h1', h2', hp2, hp1]
    ring
  have E2z : (T3 : ℤ) * ((U0 : ℤ) + (T0 : ℤ) + (T1 : ℤ) + (T1 : ℤ) + (T2 : ℤ) + (T2 : ℤ) +
      (T3 : ℤ)) = (T2 : ℤ) * ((U0 : ℤ) + (T0 : ℤ) + (T1 : ℤ) + (T1 : ℤ) + (T2 : ℤ)) + 2 := by
    rw [hT0, hT1, hT2, hT3, hU0]
    have h1' : y1 + y0 + (y1 - y0) + (y2 - y1) + (y2 - y1) + (y3 - y2) + (y3 - y2) +
        (y4 - y3) = y4 + y3 := by ring
    have h2' : y1 + y0 + (y1 - y0) + (y2 - y1) + (y2 - y1) + (y3 - y2) = y3 + y2 := by ring
    rw [h1', h2', hp3, hp2]
    ring
  have E0 : T1 * (U0 + T0 + T1) = T0 * U0 + 2 := by exact_mod_cast E0z
  have E1 : T2 * (U0 + T0 + T1 + T1 + T2) = T1 * (U0 + T0 + T1) + 2 := by exact_mod_cast E1z
  have E2 : T3 * (U0 + T0 + T1 + T1 + T2 + T2 + T3) = T2 * (U0 + T0 + T1 + T1 + T2) + 2 := by
    exact_mod_cast E2z
  have hT0_2 : 2 ≤ T0 := by omega
  have hT1_2 : 2 ≤ T1 := by omega
  have hT2_2 : 2 ≤ T2 := by omega
  have hT3_2 : 2 ≤ T3 := by omega
  have hU0T0 : T0 ≤ U0 := by omega
  have hprod0 : T0 * U0 = 2 * x + 1 := by
    have h' : (T0 : ℤ) * (U0 : ℤ) = 2 * (x : ℤ) + 1 := by rw [hT0, hU0, hp0]
    exact_mod_cast h'
  have hx2' : x ≤ 1000000 := by simpa using hx2
  have h01 : T1 < T0 := by
    by_contra h
    have h' : T0 ≤ T1 := not_lt.mp h
    nlinarith [Nat.mul_le_mul_right U0 h', Nat.mul_le_mul hT1_2 hT1_2]
  obtain ⟨d, rfl⟩ : ∃ d, T0 = T1 + d := ⟨T0 - T1, by omega⟩
  have hd0 : 0 < d := by omega
  -- `t1 ≤ 816`: `3 t1^2 ≤ t0 u0 + 2 = 2x + 3`.
  have hA : 3 * (T1 * T1) ≤ (T1 + d) * U0 + 2 := by
    rw [← E0]
    have h3 : 3 * T1 ≤ U0 + (T1 + d) + T1 := by omega
    calc 3 * (T1 * T1) = T1 * (3 * T1) := by ring
      _ ≤ T1 * (U0 + (T1 + d) + T1) := Nat.mul_le_mul_left T1 h3
  have hT1b : T1 < 817 := by
    by_contra h
    have h' : 817 ≤ T1 := not_lt.mp h
    have hm : 817 * 817 ≤ T1 * T1 := Nat.mul_le_mul h' h'
    rw [hprod0] at hA
    have hx3 : 2 * x + 1 + 2 ≤ 2000003 := by omega
    linarith
  -- `2d ≤ 3 t1`: `d^2 + 2 ≤ 2 t1^2`.
  have hnum : 2 * (T1 * T1) + T1 * d = d * U0 + 2 := by nlinarith [E0]
  have hB : d * d + 2 ≤ 2 * (T1 * T1) := by
    have h1 : d * T1 + d * d ≤ d * U0 := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left d hU0T0
    have hc : T1 * d = d * T1 := Nat.mul_comm T1 d
    linarith
  have hC : 2 * d ≤ 3 * T1 := by
    by_contra h
    have h' : 3 * T1 + 1 ≤ 2 * d := by omega
    have hm : (3 * T1 + 1) * (3 * T1 + 1) ≤ (2 * d) * (2 * d) := Nat.mul_le_mul h' h'
    nlinarith
  have hdb : d < 3 * T1 / 2 + 1 := by omega
  have hfalse := loopD_spec (3 * T1 / 2 + 1) (loopT_spec 817 search T1 hT1b hT1_2) d hdb hd0
  rw [chainD_true hd0 hT2_2 hT3_2 E0 E1 E2] at hfalse
  exact absurd hfalse (by decide)

end OMA.PBuchiH1

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1.H1 := OMA.PBuchiH1.sol
