import OMAReductions.R_Erdos628_erdos_628_R1_H1_R1
import Mathlib

-- Step Erdos628.erdos_628.R1.H1.R1.H1: hypothesis H1 of reduction Erdos628.erdos_628.R1.H1.R1
-- Credit: @rickmanelius

/-!
# The case `k = 4`: an edge and an odd cycle, vertex-disjoint

The step: a `K_4`-free graph `G` with `χ(G) = 4` has a vertex set `s` such that `G[s]` contains
an edge and `G[sᶜ]` is not `2`-colourable (the `(2, 3)` case of the Erdős-Lovász Tihany
conjecture). Vertex-criticality is not used.

Proof (`main_general`). Since `G` is not `2`-colourable it has a closed walk of odd length
(`two_colorable_iff_forall_loop_even`); take one of least length `m`, written as a vertex
sequence `f 0, f 1, ..., f m = f 0` (`CW`). Cutting it and closing the pieces up gives closed walks
whose lengths add up to `m`, `m + 2` or `m + 4`, so one of them is odd, and minimality gives:

* no vertex repeats (`hinj`);
* there are no chords: adjacent positions are consecutive along the cycle (`hchord`);
* two neighbours of any vertex `w` sit exactly two apart along the cycle (`hvert`), so `w` has at
  most two neighbours on it (for `m = 3`, three neighbours would give a `K_4`).

Let `s` be the set of vertices off the cycle. If `s` contains an edge, then `s` works, since
`G[sᶜ]` carries the odd cycle. Otherwise `s` is independent: colour the cycle `0, 1, 0, 1, ...`
with `2` on its last vertex (`col3`), and give each vertex of `s` a colour missing among its at
most two neighbours on the cycle. This is a proper `3`-colouring of `G`, against `χ(G) = 4`.
-/

open SimpleGraph Finset

namespace OMA.PE628H1

variable {V : Type*} (G : SimpleGraph V)

/-- A closed walk of length `m`, given by its vertex sequence `f 0, f 1, …, f m = f 0`. -/
def CW (m : ℕ) (f : ℕ → V) : Prop := f 0 = f m ∧ ∀ k < m, G.Adj (f k) (f (k + 1))

/-- The sequence `f` read cyclically from position `i` on. -/
def rot (m : ℕ) (f : ℕ → V) (i : ℕ) : ℕ → V := fun k => f ((k + i) % m)

theorem rot_zero {m i : ℕ} (f : ℕ → V) (hi : i < m) : rot m f i 0 = f i := by
  simp only [rot, zero_add, Nat.mod_eq_of_lt hi]

theorem rot_sub {m i j : ℕ} (f : ℕ → V) (hij : i ≤ j) (hj : j < m) :
    rot m f i (j - i) = f j := by
  simp only [rot, Nat.sub_add_cancel hij, Nat.mod_eq_of_lt hj]

theorem mod_succ_eq {m r : ℕ} (hm : 1 < m) (hr : r < m) (k : ℕ) (hk : k % m = r) :
    (k + 1) % m = if r + 1 = m then 0 else r + 1 := by
  rw [Nat.add_mod, hk, Nat.mod_eq_of_lt hm]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cw_rotate {m : ℕ} {f : ℕ → V} (hf : CW G m f) (hm : 1 < m) (i : ℕ) :
    CW G m (rot m f i) := by
  obtain ⟨h0, hadj⟩ := hf
  refine ⟨?_, fun k _ => ?_⟩
  · show f ((0 + i) % m) = f ((m + i) % m)
    rw [zero_add, Nat.add_mod_left]
  · show G.Adj (f ((k + i) % m)) (f ((k + 1 + i) % m))
    have hr := Nat.mod_lt (k + i) (by omega : 0 < m)
    have e := mod_succ_eq hm hr (k + i) rfl
    rw [show k + 1 + i = k + i + 1 by ring, e]
    split_ifs with h
    · have := hadj ((k + i) % m) hr
      rw [h, ← h0] at this
      exact this
    · exact hadj _ hr

theorem cw_split {m d : ℕ} {g : ℕ → V} (hg : CW G m g) (hd : d ≤ m) (he : g 0 = g d) :
    CW G d g ∧ CW G (m - d) (fun k => g (d + k)) := by
  obtain ⟨h0, hadj⟩ := hg
  refine ⟨⟨he, fun k hk => hadj k (by omega)⟩, ?_, fun k hk => ?_⟩
  · show g (d + 0) = g (d + (m - d))
    rw [add_zero, Nat.add_sub_of_le hd, ← he, h0]
  · show G.Adj (g (d + k)) (g (d + (k + 1)))
    have := hadj (d + k) (by omega)
    rwa [Nat.add_assoc] at this

theorem cw_chord {m d : ℕ} {g : ℕ → V} (hg : CW G m g) (hd : d ≤ m)
    (hc : G.Adj (g 0) (g d)) :
    CW G (d + 1) (fun k => if k ≤ d then g k else g 0) ∧
      CW G (m - d + 1) (fun k => if k ≤ m - d then g (d + k) else g d) := by
  obtain ⟨h0, hadj⟩ := hg
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
  · simp
  · show G.Adj (if k ≤ d then g k else g 0) (if k + 1 ≤ d then g (k + 1) else g 0)
    by_cases h : k + 1 ≤ d
    · rw [if_pos (show k ≤ d by omega), if_pos h]
      exact hadj k (by omega)
    · rw [if_pos (show k ≤ d by omega), if_neg h, show k = d by omega]
      exact hc.symm
  · simp
  · show G.Adj (if k ≤ m - d then g (d + k) else g d)
      (if k + 1 ≤ m - d then g (d + (k + 1)) else g d)
    by_cases h : k + 1 ≤ m - d
    · rw [if_pos (show k ≤ m - d by omega), if_pos h]
      have := hadj (d + k) (by omega)
      rwa [Nat.add_assoc] at this
    · rw [if_pos (show k ≤ m - d by omega), if_neg h, show d + k = m by omega, ← h0]
      exact hc

theorem cw_vertex {m d : ℕ} {g : ℕ → V} {w : V} (hg : CW G m g) (hd : d ≤ m)
    (h1 : G.Adj w (g 0)) (h2 : G.Adj w (g d)) :
    CW G (d + 2) (fun k => if k ≤ d then g k else if k = d + 1 then w else g 0) ∧
      CW G (m - d + 2)
        (fun k => if k ≤ m - d then g (d + k) else if k = m - d + 1 then w else g d) := by
  obtain ⟨h0, hadj⟩ := hg
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
  · simp
  · show G.Adj (if k ≤ d then g k else if k = d + 1 then w else g 0)
      (if k + 1 ≤ d then g (k + 1) else if k + 1 = d + 1 then w else g 0)
    by_cases ha : k + 1 ≤ d
    · rw [if_pos (show k ≤ d by omega), if_pos ha]
      exact hadj k (by omega)
    · by_cases hb : k = d
      · rw [if_pos (show k ≤ d by omega), if_neg ha, if_pos (show k + 1 = d + 1 by omega), hb]
        exact h2.symm
      · rw [if_neg (show ¬ k ≤ d by omega), if_pos (show k = d + 1 by omega),
          if_neg (show ¬ k + 1 ≤ d by omega), if_neg (show ¬ k + 1 = d + 1 by omega)]
        exact h1
  · simp
  · show G.Adj (if k ≤ m - d then g (d + k) else if k = m - d + 1 then w else g d)
      (if k + 1 ≤ m - d then g (d + (k + 1)) else if k + 1 = m - d + 1 then w else g d)
    by_cases ha : k + 1 ≤ m - d
    · rw [if_pos (show k ≤ m - d by omega), if_pos ha]
      have := hadj (d + k) (by omega)
      rwa [Nat.add_assoc] at this
    · by_cases hb : k = m - d
      · rw [if_pos (show k ≤ m - d by omega), if_neg ha,
          if_pos (show k + 1 = m - d + 1 by omega), show d + k = m by omega, ← h0]
        exact h1.symm
      · rw [if_neg (show ¬ k ≤ m - d by omega), if_pos (show k = m - d + 1 by omega),
          if_neg (show ¬ k + 1 ≤ m - d by omega), if_neg (show ¬ k + 1 = m - d + 1 by omega)]
        exact h2

/-- Colours of the positions of an odd cycle of length `m`: alternately `0, 1`, and `2` last. -/
def col3 (m i : ℕ) : Fin 3 := ⟨if i = m - 1 then 2 else i % 2, by split_ifs <;> omega⟩

theorem col3_ne {m i j : ℕ} (hm : 3 ≤ m) (hj : j < m) (h : j = i + 1 ∨ (i = 0 ∧ j = m - 1)) :
    col3 m i ≠ col3 m j := by
  intro he
  simp only [col3, Fin.mk.injEq] at he
  split_ifs at he <;> omega

theorem main_general (hnot2 : ¬ G.Colorable 2) (hnot3 : ¬ G.Colorable 3) (hK : G.CliqueFree 4) :
    ∃ s : Set V, 2 ≤ (G.induce s).chromaticNumber ∧ ¬ (G.induce sᶜ).Colorable 2 := by
  classical
  have hex : ∃ m, Odd m ∧ ∃ f : ℕ → V, CW G m f := by
    rw [two_colorable_iff_forall_loop_even] at hnot2
    push Not at hnot2
    obtain ⟨u, w, hw⟩ := hnot2
    refine ⟨w.length, Nat.not_even_iff_odd.mp hw, fun k => w.getVert k, ?_, fun k hk => ?_⟩
    · simp only [Walk.getVert_zero, Walk.getVert_length]
    · exact w.adj_getVert_succ hk
  obtain ⟨m, ⟨hmodd, f, hf⟩, hmin'⟩ : ∃ m, (Odd m ∧ ∃ f : ℕ → V, CW G m f) ∧
      ∀ m', m' < m → ¬ (Odd m' ∧ ∃ f : ℕ → V, CW G m' f) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
  have hmin : ∀ m' g, m' < m → Odd m' → ¬ CW G m' g := fun m' g h ho hg =>
    hmin' m' h ⟨ho, g, hg⟩
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmodd
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have h1 : m = 1 := by omega
    have hadj0 : G.Adj (f 0) (f 1) := hf.2 0 (by omega)
    have h01 : f 0 = f 1 := by rw [hf.1, h1]
    rw [← h01] at hadj0
    exact G.irrefl hadj0
  -- no repeated vertex
  have hinj : ∀ i j, i < j → j < m → f i ≠ f j := by
    intro i j hij hj he
    have hg := cw_rotate G hf (by omega) i
    have hsp := cw_split G hg (show j - i ≤ m by omega)
      (by rw [rot_zero f (by omega), rot_sub f hij.le hj, he])
    rcases Nat.even_or_odd (j - i) with hev | hod
    · have := Nat.even_iff.mp hev
      exact hmin _ _ (show m - (j - i) < m by omega) (Nat.odd_iff.mpr (by omega)) hsp.2
    · exact hmin _ _ (show j - i < m by omega) hod hsp.1
  -- no chord
  have hchord : ∀ i j, i < j → j < m → G.Adj (f i) (f j) → j = i + 1 ∨ (i = 0 ∧ j = m - 1) := by
    intro i j hij hj ha
    by_contra hne
    have hg := cw_rotate G hf (by omega) i
    have hc : G.Adj (rot m f i 0) (rot m f i (j - i)) := by
      rw [rot_zero f (by omega), rot_sub f hij.le hj]
      exact ha
    have hsp := cw_chord G hg (show j - i ≤ m by omega) hc
    rcases Nat.even_or_odd (j - i) with hev | hod
    · have := Nat.even_iff.mp hev
      exact hmin _ _ (show j - i + 1 < m by omega) (Nat.odd_iff.mpr (by omega)) hsp.1
    · have := Nat.odd_iff.mp hod
      exact hmin _ _ (show m - (j - i) + 1 < m by omega) (Nat.odd_iff.mpr (by omega)) hsp.2
  -- two neighbours of an outside vertex are two apart on the cycle
  have hvert : ∀ w i j, i < j → j < m → G.Adj w (f i) → G.Adj w (f j) →
      j - i = 2 ∨ j - i = m - 2 := by
    intro w i j hij hj h1 h2
    by_contra hne
    have hg := cw_rotate G hf (by omega) i
    have h1' : G.Adj w (rot m f i 0) := by
      rw [rot_zero f (by omega)]
      exact h1
    have h2' : G.Adj w (rot m f i (j - i)) := by
      rw [rot_sub f hij.le hj]
      exact h2
    have hsp := cw_vertex G hg (show j - i ≤ m by omega) h1' h2'
    rcases Nat.even_or_odd (j - i) with hev | hod
    · have := Nat.even_iff.mp hev
      exact hmin _ _ (show m - (j - i) + 2 < m by omega) (Nat.odd_iff.mpr (by omega)) hsp.2
    · have := Nat.odd_iff.mp hod
      exact hmin _ _ (show j - i + 2 < m by omega) (Nat.odd_iff.mpr (by omega)) hsp.1
  by_cases hcase : ∃ x y, (¬ ∃ i, i < m ∧ f i = x) ∧ (¬ ∃ i, i < m ∧ f i = y) ∧ G.Adj x y
  · obtain ⟨x, y, hx, hy, hxy⟩ := hcase
    refine ⟨{v | ¬ ∃ i, i < m ∧ f i = v}, ?_, ?_⟩
    · exact two_le_chromaticNumber_of_adj (G := G.induce {v | ¬ ∃ i, i < m ∧ f i = v})
        (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
    · rintro ⟨c⟩
      have hmem : ∀ k, k ≤ m → f k ∈ ({v | ¬ ∃ i, i < m ∧ f i = v} : Set V)ᶜ := by
        intro k hk
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        rcases Nat.lt_or_ge k m with h | h
        · exact ⟨k, h, rfl⟩
        · exact ⟨0, by omega, by rw [show k = m by omega]; exact hf.1⟩
      have hpar : ∀ k (hk : k ≤ m), (c ⟨f k, hmem k hk⟩).val =
          ((c ⟨f 0, hmem 0 (Nat.zero_le _)⟩).val + k) % 2 := by
        intro k
        induction k with
        | zero =>
          intro _
          have := (c ⟨f 0, hmem 0 (Nat.zero_le _)⟩).isLt
          omega
        | succ k ih =>
          intro hk
          have hk' : k ≤ m := by omega
          have h1 := ih hk'
          have h2 : c ⟨f k, hmem k hk'⟩ ≠ c ⟨f (k + 1), hmem (k + 1) hk⟩ :=
            c.valid (hf.2 k (by omega))
          have h3 : (c ⟨f k, hmem k hk'⟩).val ≠ (c ⟨f (k + 1), hmem (k + 1) hk⟩).val :=
            fun h => h2 (Fin.ext h)
          have h4 := (c ⟨f k, hmem k hk'⟩).isLt
          have h5 := (c ⟨f (k + 1), hmem (k + 1) hk⟩).isLt
          omega
      have hend := hpar m le_rfl
      have heq : c ⟨f m, hmem m le_rfl⟩ = c ⟨f 0, hmem 0 (Nat.zero_le _)⟩ :=
        congrArg c (Subtype.ext hf.1.symm)
      rw [heq] at hend
      have := (c ⟨f 0, hmem 0 (Nat.zero_le _)⟩).isLt
      omega
  · have hout : ∀ x y, (¬ ∃ i, i < m ∧ f i = x) → (¬ ∃ i, i < m ∧ f i = y) → ¬ G.Adj x y :=
      fun x y hx hy hxy => hcase ⟨x, y, hx, hy, hxy⟩
    exfalso
    apply hnot3
    have hpos : ∀ v : V, (∃ i, i < m ∧ f i = v) → ∃ i, i < m ∧ f i = v := fun v h => h
    choose! pos hposlt hposeq using hpos
    have hposf : ∀ i, i < m → pos (f i) = i := by
      intro i hi
      have h1 := hposlt (f i) ⟨i, hi, rfl⟩
      have h2 := hposeq (f i) ⟨i, hi, rfl⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hinj _ _ h hi h2
      · exact hinj _ _ h h1 h2.symm
    have hfree : ∀ w, (¬ ∃ i, i < m ∧ f i = w) →
        ∃ c : Fin 3, ∀ i, i < m → G.Adj w (f i) → col3 m i ≠ c := by
      intro w hw
      have hwne : ∀ i, i < m → w ≠ f i := fun i hi h => hw ⟨i, hi, h.symm⟩
      have hPcard : ((Finset.range m).filter (fun i => G.Adj w (f i))).card ≤ 2 := by
        by_contra hc
        obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hc)
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb hc'
        have pab : a < b → b - a = 2 ∨ b - a = m - 2 := fun h => hvert w a b h hb.1 ha.2 hb.2
        have pba : b < a → a - b = 2 ∨ a - b = m - 2 := fun h => hvert w b a h ha.1 hb.2 ha.2
        have pac : a < c → c - a = 2 ∨ c - a = m - 2 := fun h => hvert w a c h hc'.1 ha.2 hc'.2
        have pca : c < a → a - c = 2 ∨ a - c = m - 2 := fun h => hvert w c a h ha.1 hc'.2 ha.2
        have pbc : b < c → c - b = 2 ∨ c - b = m - 2 := fun h => hvert w b c h hc'.1 hb.2 hc'.2
        have pcb : c < b → b - c = 2 ∨ b - c = m - 2 := fun h => hvert w c b h hb.1 hc'.2 hb.2
        rcases Nat.lt_or_ge 3 m with hm5 | hm33
        · have ha1 := ha.1
          have hb1 := hb.1
          have hc1 := hc'.1
          omega
        · have hm' : m = 3 := by omega
          have hadj : ∀ i, i < 3 → G.Adj w (f i) := by
            intro i hi
            have : i = a ∨ i = b ∨ i = c := by omega
            rcases this with rfl | rfl | rfl
            · exact ha.2
            · exact hb.2
            · exact hc'.2
          have e01 : G.Adj (f 0) (f 1) := hf.2 0 (by omega)
          have e12 : G.Adj (f 1) (f 2) := hf.2 1 (by omega)
          have e20 : G.Adj (f 2) (f 0) := by
            have := hf.2 2 (by omega)
            rw [show (2 : ℕ) + 1 = m by omega, ← hf.1] at this
            exact this
          have w0 := hadj 0 (by norm_num)
          have w1 := hadj 1 (by norm_num)
          have w2 := hadj 2 (by norm_num)
          apply hK {w, f 0, f 1, f 2}
          rw [isNClique_iff]
          refine ⟨?_, ?_⟩
          · simp [isClique_insert, e01, e12, e20.symm, w0, w1, w2]
          · have n1 : w ∉ ({f 0, f 1, f 2} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hwne 0 (by omega), hwne 1 (by omega), hwne 2 (by omega)⟩
            have n2 : f 0 ∉ ({f 1, f 2} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨G.ne_of_adj e01, (G.ne_of_adj e20).symm⟩
            rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
              Finset.card_pair (G.ne_of_adj e12)]
      have hlt : (((Finset.range m).filter (fun i => G.Adj w (f i))).image (col3 m)).card <
          (Finset.univ : Finset (Fin 3)).card := by
        calc (((Finset.range m).filter (fun i => G.Adj w (f i))).image (col3 m)).card
            ≤ ((Finset.range m).filter (fun i => G.Adj w (f i))).card := Finset.card_image_le
          _ ≤ 2 := hPcard
          _ < (Finset.univ : Finset (Fin 3)).card := by simp
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨c, fun i hi ha heq => hc ?_⟩
      rw [← heq]
      exact Finset.mem_image_of_mem _ (by simp [hi, ha])
    choose! gfree hgfree using hfree
    refine ⟨Coloring.mk
      (fun v => if (∃ i, i < m ∧ f i = v) then col3 m (pos v) else gfree v) ?_⟩
    intro u v huv
    by_cases hu : ∃ i, i < m ∧ f i = u
    · by_cases hv : ∃ i, i < m ∧ f i = v
      · rw [if_pos hu, if_pos hv]
        obtain ⟨i, hi, rfl⟩ := hu
        obtain ⟨j, hj, rfl⟩ := hv
        rw [hposf i hi, hposf j hj]
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact col3_ne hm3 hj (hchord i j h hj huv)
        · subst h
          exact absurd huv (G.irrefl)
        · exact (col3_ne hm3 hi (hchord j i h hi huv.symm)).symm
      · rw [if_pos hu, if_neg hv]
        obtain ⟨i, hi, rfl⟩ := hu
        rw [hposf i hi]
        exact hgfree v hv i hi huv.symm
    · by_cases hv : ∃ i, i < m ∧ f i = v
      · rw [if_neg hu, if_pos hv]
        obtain ⟨j, hj, rfl⟩ := hv
        rw [hposf j hj]
        exact (hgfree u hu j hj huv).symm
      · exact absurd huv (hout u v hu hv)



/-- The step `H1` of the reduction: the case `k = 4`. -/
theorem sol : OMA.R_Erdos628_erdos_628_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos628_erdos_628_R1_H1_R1.H1
  intro n k G hχ hK _ hk
  subst hk
  have hnot : ∀ j : ℕ, j < 4 → ¬ G.Colorable j := by
    intro j hj hc
    have h := chromaticNumber_le_iff_colorable.mpr hc
    rw [hχ] at h
    have := ENat.natCast_le_natCast.mp h
    omega
  obtain ⟨s, hs1, hs2⟩ := main_general G (hnot 2 (by norm_num)) (hnot 3 (by norm_num)) hK
  refine ⟨s, hs1, ?_⟩
  have hlt : (2 : ℕ∞) < (G.induce sᶜ).chromaticNumber := by
    rw [← not_le]
    intro h
    have h' : (G.induce sᶜ).chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := by exact_mod_cast h
    exact hs2 (chromaticNumber_le_iff_colorable.mp h')
  have h3 := Order.add_one_le_of_lt hlt
  have e : ((4 - 1 : ℕ) : ℕ∞) = 2 + 1 := by norm_num
  rw [ge_iff_le, e]
  exact h3

end OMA.PE628H1

theorem OMA.solution : OMA.R_Erdos628_erdos_628_R1_H1_R1.H1 := OMA.PE628H1.sol
