import OMAReductions.R_Erdos257_erdos_257_R1

-- Step Erdos257.erdos_257.R1.H2: hypothesis H2 of reduction Erdos257.erdos_257.R1
-- Credit: @rickmanelius

/-! The averaging half of Erdős 1968 (On the irrationality of certain series, Math. Student 36).
For fixed `M` and `n`, write `g = gcd n M`. On a block of `n / g` consecutive values of `t`, the
residues `M t mod n` are distinct multiples of `g` (`Nat.ModEq.cancel_left_div_gcd`), so the
remainders `(2^(M t mod n) - 1)/(2^n - 1)` sum to at most `1/(2^g - 1)`. Hence over `t < T` they
sum to at most `T/n + 1` (`sum_rem_le`). Above a cutoff `L ≥ N` the remainders are geometric
(`tail_le`). Choose `K` with the tail of the reciprocal sum below `ε/8`; given `M`, choose a
second cutoff `Y` for the boundary terms, `T` large and `L = M T + c + K`. Then the average over
`t < T` of the tail sum at `N = M (t + 1)` is below `ε`, so some `t` works. -/

namespace OMA.PE257H2

open Finset OMA.R_Erdos257_erdos_257_R1

/-- One block of `n / gcd n M` consecutive multiples of `M`. -/
lemma block_le (n M c : ℕ) (hn : 0 < n) :
    ∑ s ∈ range (n / n.gcd M), ((2 : ℝ) ^ ((M * (c + s)) % n) - 1) / ((2 : ℝ) ^ n - 1)
      ≤ 1 / ((2 : ℝ) ^ (n.gcd M) - 1) := by
  classical
  set g := n.gcd M with hg
  set n' := n / g with hn'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left M hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n M
  have hgM : g ∣ M := Nat.gcd_dvd_right n M
  have hnn' : g * n' = n := Nat.mul_div_cancel' hgn
  have h2n := two_le_two_pow hn
  have h2g := two_le_two_pow hgpos
  have hden : (0 : ℝ) < 2 ^ n - 1 := by linarith
  have hdeng : (0 : ℝ) < 2 ^ g - 1 := by linarith
  have hdiv : ∀ s, g ∣ (M * (c + s)) % n := fun s =>
    (Nat.dvd_mod_iff hgn).mpr (Dvd.dvd.mul_right hgM _)
  have hinj : Set.InjOn (fun s => (M * (c + s)) % n / g) (range n' : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [coe_range, Set.mem_Iio] at hs₁ hs₂
    have heq' : (M * (c + s₁)) % n / g = (M * (c + s₂)) % n / g := heq
    have hv : (M * (c + s₁)) % n = (M * (c + s₂)) % n := by
      calc (M * (c + s₁)) % n = (M * (c + s₁)) % n / g * g := (Nat.div_mul_cancel (hdiv s₁)).symm
        _ = (M * (c + s₂)) % n / g * g := by rw [heq']
        _ = (M * (c + s₂)) % n := Nat.div_mul_cancel (hdiv s₂)
    have hmod : M * (c + s₁) ≡ M * (c + s₂) [MOD n] := hv
    have h1 := Nat.ModEq.cancel_left_div_gcd hn hmod
    have h2 := Nat.ModEq.add_left_cancel' c h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hs₁ hs₂
  have himg : (range n').image (fun s => (M * (c + s)) % n / g) ⊆ range n' := by
    intro i hi
    simp only [mem_image, mem_range] at hi ⊢
    obtain ⟨s, _, rfl⟩ := hi
    exact Nat.div_lt_div_of_lt_of_dvd hgn (Nat.mod_lt _ hn)
  have hpow : ∑ s ∈ range n', (2 : ℝ) ^ ((M * (c + s)) % n) ≤ (2 ^ n - 1) / (2 ^ g - 1) := by
    have e1 : ∑ s ∈ range n', (2 : ℝ) ^ ((M * (c + s)) % n)
        = ∑ s ∈ range n', ((2 : ℝ) ^ g) ^ ((M * (c + s)) % n / g) := by
      apply sum_congr rfl
      intro s _
      rw [← pow_mul, Nat.mul_div_cancel' (hdiv s)]
    rw [e1, ← sum_image (f := fun i => ((2 : ℝ) ^ g) ^ i) hinj]
    calc ∑ i ∈ (range n').image (fun s => (M * (c + s)) % n / g), ((2 : ℝ) ^ g) ^ i
        ≤ ∑ i ∈ range n', ((2 : ℝ) ^ g) ^ i :=
          sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => by positivity)
      _ = (((2 : ℝ) ^ g) ^ n' - 1) / (2 ^ g - 1) := geom_sum_eq (by linarith) n'
      _ = (2 ^ n - 1) / (2 ^ g - 1) := by rw [← pow_mul, hnn']
  calc ∑ s ∈ range n', ((2 : ℝ) ^ ((M * (c + s)) % n) - 1) / ((2 : ℝ) ^ n - 1)
      ≤ ∑ s ∈ range n', (2 : ℝ) ^ ((M * (c + s)) % n) / ((2 : ℝ) ^ n - 1) := by
        apply sum_le_sum
        intro s _
        gcongr
        linarith
    _ = (∑ s ∈ range n', (2 : ℝ) ^ ((M * (c + s)) % n)) / ((2 : ℝ) ^ n - 1) := by
        rw [sum_div]
    _ ≤ ((2 ^ n - 1) / (2 ^ g - 1)) / ((2 : ℝ) ^ n - 1) := by gcongr
    _ = 1 / ((2 : ℝ) ^ g - 1) := by
        field_simp

/-- Summed over `t < T`, the remainders at `N = M (t + 1)` total at most `T / n + 1`. -/
lemma sum_rem_le (n M T : ℕ) (hn : 0 < n) :
    ∑ t ∈ range T, ((2 : ℝ) ^ ((M * (t + 1)) % n) - 1) / ((2 : ℝ) ^ n - 1) ≤ T / n + 1 := by
  set g := n.gcd M with hg
  set n' := n / g with hn'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left M hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n M
  have hn'pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn hgn) hgpos
  have hnn' : g * n' = n := Nat.mul_div_cancel' hgn
  have h2g := two_le_two_pow hgpos
  have hdeng : (0 : ℝ) < 2 ^ g - 1 := by linarith
  set f : ℕ → ℝ := fun t => ((2 : ℝ) ^ ((M * (t + 1)) % n) - 1) / ((2 : ℝ) ^ n - 1) with hf
  have hfnn : ∀ t, 0 ≤ f t := fun t => rem_nonneg _ _
  have hblock : ∀ B : ℕ, ∑ t ∈ range (n' * B), f t ≤ B * (1 / ((2 : ℝ) ^ g - 1)) := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Nat.mul_succ, sum_range_add]
      have hb := block_le n M (n' * B + 1) hn
      have e : ∑ x ∈ range n', f (n' * B + x)
          = ∑ s ∈ range (n / n.gcd M),
              ((2 : ℝ) ^ ((M * (n' * B + 1 + s)) % n) - 1) / ((2 : ℝ) ^ n - 1) := by
        apply sum_congr rfl
        intro s _
        simp only [hf]
        rw [show n' * B + s + 1 = n' * B + 1 + s by ring]
      rw [e]
      push_cast
      linarith
  have hT : T ≤ n' * (T / n' + 1) := by
    have := Nat.lt_div_mul_add (a := T) hn'pos
    rw [Nat.mul_add, mul_one, mul_comm]
    omega
  calc ∑ t ∈ range T, f t ≤ ∑ t ∈ range (n' * (T / n' + 1)), f t :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hT) (fun i _ _ => hfnn i)
    _ ≤ ((T / n' + 1 : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ g - 1)) := hblock _
    _ ≤ T / n + 1 := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hn_eq : (n : ℝ) = g * n' := by exact_mod_cast hnn'.symm
        have hx : ((T / n' : ℕ) : ℝ) * n' ≤ T := by exact_mod_cast Nat.div_mul_le_self T n'
        have hg1 : (g : ℝ) + 1 ≤ 2 ^ g := by exact_mod_cast Nat.lt_two_pow_self
        have hy : (0 : ℝ) ≤ T / n := by positivity
        have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
        have hxle : ((T / n' : ℕ) : ℝ) ≤ (T / n) * g := by
          rw [hn_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        push_cast
        rw [mul_one_div, div_le_iff₀ hdeng]
        nlinarith [mul_nonneg hy (by linarith : (0 : ℝ) ≤ 2 ^ g - 1 - g)]

/-- Above `L ≥ N` the remainders are geometric: they sum to at most `2^(N+1) (1/2)^L`. -/
lemma tail_le (A : Set ℕ) (N L : ℕ) (hNL : N ≤ L) :
    ∑' a : A, (if L < a.1 then ((2 : ℝ) ^ (N % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0)
      ≤ 2 ^ (N + 1) * (1 / 2) ^ L := by
  set g : ℕ → ℝ := fun a => if L < a then 2 ^ (N + 1) * (1 / 2 : ℝ) ^ a else 0 with hg
  have hgnn : ∀ a, 0 ≤ g a := by
    intro a
    simp only [hg]
    split_ifs <;> positivity
  have hgs : Summable g := by
    apply Summable.of_nonneg_of_le hgnn _ (summable_geometric_two.mul_left (2 ^ (N + 1)))
    intro a
    simp only [hg]
    split_ifs
    · exact le_rfl
    · positivity
  have hle : ∀ a : A, (if L < a.1 then ((2 : ℝ) ^ (N % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0)
      ≤ g a.1 := by
    intro a
    simp only [hg]
    split_ifs with h
    · have hNa : N < a.1 := lt_of_le_of_lt hNL h
      rw [Nat.mod_eq_of_lt hNa]
      have hapos : 0 < a.1 := by omega
      have h2a := two_le_two_pow hapos
      rw [div_le_iff₀ (by linarith)]
      have hp : (1 / 2 : ℝ) ^ a.1 * 2 ^ a.1 = 1 := by
        rw [← mul_pow]
        norm_num
      have hx : (1 / 2 : ℝ) ^ a.1 ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ a.1 ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hapos
          _ = 1 / 2 := by norm_num
      have hN : (2 : ℝ) ^ (N + 1) = 2 * 2 ^ N := by
        rw [pow_succ]
        ring
      have hNpos : (0 : ℝ) < 2 ^ N := by positivity
      rw [hN]
      nlinarith [mul_le_mul_of_nonneg_left hx hNpos.le]
    · exact le_rfl
  have hlhs : Summable (fun a : A =>
      (if L < a.1 then ((2 : ℝ) ^ (N % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0)) := by
    refine Summable.of_nonneg_of_le (fun a => ?_) hle (hgs.subtype A)
    split_ifs
    · exact rem_nonneg _ _
    · exact le_rfl
  calc ∑' a : A, (if L < a.1 then ((2 : ℝ) ^ (N % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0)
      ≤ ∑' a : A, g a.1 := hlhs.tsum_le_tsum hle (hgs.subtype A)
    _ ≤ ∑' a, g a := Summable.tsum_subtype_le g A hgnn hgs
    _ = 2 ^ (N + 1) * (1 / 2) ^ L := by
        rw [← hgs.sum_add_tsum_nat_add (L + 1)]
        have h0 : ∑ i ∈ range (L + 1), g i = 0 := by
          apply sum_eq_zero
          intro i hi
          simp only [hg]
          rw [if_neg]
          simp at hi
          omega
        rw [h0, zero_add]
        have e : (fun i => g (i + (L + 1))) =
            fun i => (2 ^ (N + 1) * (1 / 2 : ℝ) ^ (L + 1)) * (1 / 2) ^ i := by
          funext i
          simp only [hg]
          rw [if_pos (by omega), pow_add]
          ring
        rw [e, tsum_mul_left, tsum_geometric_two, pow_succ]
        ring

/-- Tails of a convergent sum of reciprocals over `A`, in finite form. -/
lemma tail_small (A : Set ℕ) (hs : Summable (fun a : A => 1 / (a : ℝ))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ t : Finset A, (∀ i ∈ t, K < i.1) → ∑ i ∈ t, 1 / (i.1 : ℝ) < δ := by
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  refine ⟨s.sup (fun i => i.1), fun t ht => ?_⟩
  have hdisj : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro i hit his
    have h1 := ht i hit
    have h2 : i.1 ≤ s.sup (fun i => i.1) := Finset.le_sup (f := fun i : A => i.1) his
    omega
  have := hs' t hdisj
  rw [Real.norm_eq_abs] at this
  exact lt_of_le_of_lt (le_abs_self _) this

theorem sol : OMA.R_Erdos257_erdos_257_R1.H2 := by
  classical
  intro A hs ε hε
  obtain ⟨K, hK⟩ := tail_small A hs (ε / 8) (by positivity)
  refine ⟨K, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 16)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Y₀, hY₀⟩ := tail_small A hs (ε / (8 * (M + c + K + 1))) (by positivity)
  set Y := max K Y₀ with hY
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (8 * Y / ε)
  set T := T₀ + 1 with hT
  set L := M * T + c + K with hL
  set W : Finset A := (Finset.Ioc K L).subtype (· ∈ A) with hW
  have hWmem : ∀ a : A, a ∈ W ↔ K < a.1 ∧ a.1 ≤ L := by
    intro a
    simp [hW, Finset.mem_subtype]
  have hsplit : ∀ t, t < T →
      ∑' a : A, (if K < a.1 then
        ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) ≤
      ∑ a ∈ W, ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) + ε / 8 := by
    intro t ht
    have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hNL : M * (t + 1) ≤ L := by omega
    have hd := summable_rem A (M * (t + 1))
    have h1 : Summable (fun a : A => if a ∈ W then
        ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) := by
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hd
      · split_ifs
        · exact rem_nonneg _ _
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact rem_nonneg _ _
    have h2 : Summable (fun a : A => if L < a.1 then
        ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) := by
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hd
      · split_ifs
        · exact rem_nonneg _ _
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact rem_nonneg _ _
    have heq : ∑' a : A, (if K < a.1 then
        ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) =
        ∑' a : A, (if a ∈ W then
          ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) +
        ∑' a : A, (if L < a.1 then
          ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) := by
      rw [← Summable.tsum_add h1 h2]
      apply tsum_congr
      intro a
      have hiff := hWmem a
      by_cases h3 : K < a.1 <;> by_cases h4 : a.1 ≤ L
      · have hw : a ∈ W := hiff.mpr ⟨h3, h4⟩
        have h5 : ¬ L < a.1 := not_lt.mpr h4
        simp only [h3, hw, h5, if_true, if_false, add_zero]
      · have hw : a ∉ W := fun h => h4 (hiff.mp h).2
        have h5 : L < a.1 := lt_of_not_ge h4
        simp only [h3, hw, h5, if_true, if_false, zero_add]
      · have hw : a ∉ W := fun h => h3 (hiff.mp h).1
        have h5 : ¬ L < a.1 := not_lt.mpr h4
        simp only [h3, hw, h5, if_false, add_zero]
      · exfalso
        omega
    have hfin : ∑' a : A, (if a ∈ W then
          ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) =
        ∑ a ∈ W, ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) := by
      rw [tsum_eq_sum (s := W) (fun a ha => if_neg ha)]
      exact sum_congr rfl (fun a ha => if_pos ha)
    have htail := tail_le A (M * (t + 1)) L hNL
    have htail' : (2 : ℝ) ^ (M * (t + 1) + 1) * (1 / 2) ^ L ≤ ε / 8 := by
      have hpow : (1 / 2 : ℝ) ^ L ≤ (1 / 2) ^ (M * (t + 1) + c) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hone : (2 : ℝ) ^ (M * (t + 1)) * (1 / 2) ^ (M * (t + 1)) = 1 := by
        rw [← mul_pow]
        norm_num
      calc (2 : ℝ) ^ (M * (t + 1) + 1) * (1 / 2) ^ L
          ≤ 2 ^ (M * (t + 1) + 1) * (1 / 2) ^ (M * (t + 1) + c) := by gcongr
        _ = (2 ^ (M * (t + 1)) * (1 / 2) ^ (M * (t + 1))) * 2 * (1 / 2) ^ c := by
            rw [pow_add, pow_add, pow_one]
            ring
        _ = 2 * (1 / 2) ^ c := by rw [hone, one_mul]
        _ ≤ ε / 8 := by linarith
    rw [heq, hfin]
    linarith
  -- the window bound
  have hWpos : ∀ a ∈ W, 0 < a.1 := fun a ha => by
    have := (hWmem a).mp ha
    omega
  have hrec : ∑ a ∈ W, 1 / (a.1 : ℝ) < ε / 8 := hK W (fun a ha => ((hWmem a).mp ha).1)
  have hcard : (W.card : ℝ) ≤ Y + T * (ε / 8) := by
    have hsplitW := Finset.card_filter_add_card_filter_not (s := W) (fun a : A => a.1 ≤ Y)
    have hW1 : (W.filter (fun a : A => a.1 ≤ Y)).card ≤ Y := by
      calc (W.filter (fun a : A => a.1 ≤ Y)).card ≤ (Finset.Ioc K Y).card := by
            apply Finset.card_le_card_of_injOn (fun a => a.1)
            · intro a ha
              have hmem := mem_filter.mp ha
              have := (hWmem a).mp hmem.1
              simp only [Finset.coe_Ioc, Set.mem_Ioc]
              exact ⟨this.1, hmem.2⟩
            · intro a _ b _ h
              exact Subtype.ext h
        _ = Y - K := Nat.card_Ioc K Y
        _ ≤ Y := Nat.sub_le Y K
    have hW2 : ((W.filter (fun a : A => ¬ a.1 ≤ Y)).card : ℝ) ≤
        L * ∑ a ∈ W.filter (fun a : A => ¬ a.1 ≤ Y), 1 / (a.1 : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro a ha
      have hmem := mem_filter.mp ha
      have h12 := (hWmem a).mp hmem.1
      have hapos : (0 : ℝ) < a.1 := by exact_mod_cast (by omega : 0 < a.1)
      rw [Nat.cast_one, mul_one_div, le_div_iff₀ hapos, one_mul]
      exact_mod_cast h12.2
    have hW2' : ∑ a ∈ W.filter (fun a : A => ¬ a.1 ≤ Y), 1 / (a.1 : ℝ) <
        ε / (8 * (M + c + K + 1)) := by
      apply hY₀
      intro i hi
      have := (mem_filter.mp hi).2
      have : Y₀ ≤ Y := le_max_right K Y₀
      omega
    have hLle : (L : ℝ) ≤ (M + c + K + 1) * T := by
      have hT1 : 1 ≤ T := by omega
      have : L ≤ (M + c + K + 1) * T := by
        simp only [hL]
        nlinarith
      exact_mod_cast this
    have hLpos : (0 : ℝ) ≤ L := by positivity
    have hW2'' : ((W.filter (fun a : A => ¬ a.1 ≤ Y)).card : ℝ) ≤ T * (ε / 8) := by
      calc ((W.filter (fun a : A => ¬ a.1 ≤ Y)).card : ℝ)
          ≤ L * ∑ a ∈ W.filter (fun a : A => ¬ a.1 ≤ Y), 1 / (a.1 : ℝ) := hW2
        _ ≤ L * (ε / (8 * (M + c + K + 1))) := by gcongr
        _ ≤ ((M + c + K + 1) * T) * (ε / (8 * (M + c + K + 1))) := by gcongr
        _ = T * (ε / 8) := by
            field_simp
    have hYlt : (Y : ℝ) < T * (ε / 8) := by
      have h8 : 8 * (Y : ℝ) / ε < T := by
        have : (T₀ : ℝ) < T := by simp [hT]
        linarith
      rw [div_lt_iff₀ hε] at h8
      linarith
    have hcast : (W.card : ℝ) = (W.filter (fun a : A => a.1 ≤ Y)).card +
        (W.filter (fun a : A => ¬ a.1 ≤ Y)).card := by
      rw [← hsplitW]
      push_cast
      ring
    have hW1' : ((W.filter (fun a : A => a.1 ≤ Y)).card : ℝ) ≤ Y := by exact_mod_cast hW1
    linarith
  have hsum : ∑ t ∈ range T, ∑' a : A, (if K < a.1 then
      ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) else 0) <
      ∑ t ∈ range T, ε := by
    calc _ ≤ ∑ t ∈ range T, (∑ a ∈ W,
            ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) + ε / 8) :=
          sum_le_sum (fun t ht => hsplit t (mem_range.mp ht))
      _ = ∑ a ∈ W, ∑ t ∈ range T,
            ((2 : ℝ) ^ ((M * (t + 1)) % a.1) - 1) / ((2 : ℝ) ^ a.1 - 1) + T * (ε / 8) := by
          rw [sum_add_distrib, sum_comm]
          simp
      _ ≤ ∑ a ∈ W, ((T : ℝ) / a.1 + 1) + T * (ε / 8) := by
          gcongr with a ha
          exact sum_rem_le a.1 M T (hWpos a ha)
      _ = T * ∑ a ∈ W, 1 / (a.1 : ℝ) + W.card + T * (ε / 8) := by
          rw [sum_add_distrib, mul_sum]
          simp [div_eq_mul_inv]
      _ < T * (ε / 8) + (Y + T * (ε / 8)) + T * (ε / 8) := by
          have hTpos : (0 : ℝ) < T := by positivity
          have := mul_lt_mul_of_pos_left hrec hTpos
          linarith
      _ ≤ ∑ t ∈ range T, ε := by
          have hYlt : (Y : ℝ) < T * (ε / 8) := by
            have h8 : 8 * (Y : ℝ) / ε < T := by
              have : (T₀ : ℝ) < T := by simp [hT]
              linarith
            rw [div_lt_iff₀ hε] at h8
            linarith
          simp
          nlinarith
  obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨M * (t + 1), Nat.mul_pos hM (Nat.succ_pos t), Dvd.intro (t + 1) rfl, ht⟩

end OMA.PE257H2

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R1.H2 := OMA.PE257H2.sol
