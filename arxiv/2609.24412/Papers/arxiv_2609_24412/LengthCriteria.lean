module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24412.RemainderSets

/-!
# Pierce and Engel Trajectories, Length Functions, and Remainder-Set Criteria

Formalizes the Pierce and Engel trajectories $a_j$, individual length functions $\mathcal{P}(n, a)$
and $\mathcal{E}(n, a)$, global length functions $\mathcal{P}(n)$ and $\mathcal{E}(n)$, trajectory
characterizations of the iterated remainder sets $S_j(n)$ and $T_j(n)$, and the length criteria
characterizing $\mathcal{P}(n) = t$ and $\mathcal{E}(n) = \ell$.

## Main declarations

- **Pierce trajectory and length functions**:
  - `Papers.arxiv_2609_24412.pierceIter`, `Papers.arxiv_2609_24412.pierceIter_zero`,
    `Papers.arxiv_2609_24412.pierceIter_succ`,
    `Papers.arxiv_2609_24412.pierceIter_eq_zero_of_le`,
    `Papers.arxiv_2609_24412.pierceIter_lt_of_pos`,
    `Papers.arxiv_2609_24412.exists_pierceIter_eq_zero`,
    `Papers.arxiv_2609_24412.pierceIter_succ_eq`,
    `Papers.arxiv_2609_24412.pierceLengthAt`, `Papers.arxiv_2609_24412.pierceLengthAt_def`,
    `Papers.arxiv_2609_24412.one_le_pierceLengthAt`,
    `Papers.arxiv_2609_24412.pierceIter_pierceLengthAt`,
    `Papers.arxiv_2609_24412.pierceIter_pos_of_lt_pierceLengthAt`,
    `Papers.arxiv_2609_24412.pierceIter_eq_zero_iff`,
    `Papers.arxiv_2609_24412.lt_pierceLengthAt_iff`,
    `Papers.arxiv_2609_24412.pierceLengthAt_eq_one_add`,
    `Papers.arxiv_2609_24412.pierceLengthAt_eq_one`, `Papers.arxiv_2609_24412.pierceLength`,
    `Papers.arxiv_2609_24412.pierceLength_def`,
    `Papers.arxiv_2609_24412.pierceLengthAt_le_pierceLength`,
    `Papers.arxiv_2609_24412.exists_pierceLengthAt_eq_pierceLength`,
    `Papers.arxiv_2609_24412.pierceLength_le_iff`,
    `Papers.arxiv_2609_24412.one_le_pierceLength`,
    `Papers.arxiv_2609_24412.two_le_pierceLength`.
- **Engel trajectory and length functions**:
  - `Papers.arxiv_2609_24412.engelIter`, `Papers.arxiv_2609_24412.engelIter_zero`,
    `Papers.arxiv_2609_24412.engelIter_succ`, `Papers.arxiv_2609_24412.engelIter_eq_zero_of_le`,
    `Papers.arxiv_2609_24412.engelIter_lt_of_pos`,
    `Papers.arxiv_2609_24412.exists_engelIter_eq_zero`,
    `Papers.arxiv_2609_24412.engelIter_succ_eq`,
    `Papers.arxiv_2609_24412.engelLengthAt`, `Papers.arxiv_2609_24412.engelLengthAt_def`,
    `Papers.arxiv_2609_24412.one_le_engelLengthAt`,
    `Papers.arxiv_2609_24412.engelIter_engelLengthAt`,
    `Papers.arxiv_2609_24412.engelIter_pos_of_lt_engelLengthAt`,
    `Papers.arxiv_2609_24412.engelIter_eq_zero_iff`,
    `Papers.arxiv_2609_24412.lt_engelLengthAt_iff`,
    `Papers.arxiv_2609_24412.engelLengthAt_eq_one_add`,
    `Papers.arxiv_2609_24412.engelLengthAt_eq_one`, `Papers.arxiv_2609_24412.engelLength`,
    `Papers.arxiv_2609_24412.engelLength_def`,
    `Papers.arxiv_2609_24412.engelLengthAt_le_engelLength`,
    `Papers.arxiv_2609_24412.exists_engelLengthAt_eq_engelLength`,
    `Papers.arxiv_2609_24412.engelLength_le_iff`,
    `Papers.arxiv_2609_24412.one_le_engelLength`.
- **Trajectory characterizations and length criteria**:
  - `Papers.arxiv_2609_24412.mem_pierceRemainderSet_iff_exists_pierceIter`,
    `Papers.arxiv_2609_24412.pierceLength_eq_iff`,
    `Papers.arxiv_2609_24412.pierceRemainderSet_nonempty_pos_imp_pierceLength_gt`,
    `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_exists_engelIter`,
    `Papers.arxiv_2609_24412.engelLength_eq_iff`,
    `Papers.arxiv_2609_24412.engelRemainderSet_nonempty_pos_imp_engelLength_gt`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 1 (`\mathcal{P}(n, a)`, `\mathcal{P}(n)`): `Papers.arxiv_2609_24412.pierceIter`,
  `Papers.arxiv_2609_24412.pierceLengthAt`, `Papers.arxiv_2609_24412.pierceLength`.
- Section 1 (`\mathcal{E}(n, a)`, `\mathcal{E}(n)`): `Papers.arxiv_2609_24412.engelIter`,
  `Papers.arxiv_2609_24412.engelLengthAt`, `Papers.arxiv_2609_24412.engelLength`.
- Section 1 and Section 6 (`lemma: pierce length criterion`):
  `Papers.arxiv_2609_24412.pierceLength_eq_iff`,
  `Papers.arxiv_2609_24412.pierceRemainderSet_nonempty_pos_imp_pierceLength_gt`.
- Section 1 and Section 6 (`lemma: engel length criterion`):
  `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_exists_engelIter`,
  `Papers.arxiv_2609_24412.engelLength_eq_iff`,
  `Papers.arxiv_2609_24412.engelRemainderSet_nonempty_pos_imp_engelLength_gt`.

## Formalization Notes

None. Note that `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_exists_engelIter` and
`Papers.arxiv_2609_24412.engelRemainderSet_nonempty_pos_imp_engelLength_gt` hold unconditionally
for all natural numbers `n` and `j`, so unnecessary lower-bound hypotheses are omitted from those
two characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2609_24412

private theorem nat_mod_eq_sub_of_lt {n a : ℕ} (ha : a < n) (hlt : n < 2 * a) :
    n % a = n - a := by
  rw [Nat.mod_eq_sub_mod ha.le, Nat.mod_eq_of_lt (by omega)]

/-!
### Pierce trajectory and length functions
-/

/-- The Pierce remainder trajectory starting at `a` modulo `n`, absorbed at `0`. -/
def pierceIter (n a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => if pierceIter n a j = 0 then 0 else n % pierceIter n a j

/-- Base value of the Pierce trajectory at step `0`. -/
@[simp, grind =]
theorem pierceIter_zero (n a : ℕ) : pierceIter n a 0 = a :=
  rfl

/-- Step recurrence for the Pierce trajectory at step `j + 1`. -/
@[simp, grind =]
theorem pierceIter_succ (n a j : ℕ) :
    pierceIter n a (j + 1) = if pierceIter n a j = 0 then 0 else n % pierceIter n a j :=
  rfl

/-- Once `pierceIter n a i = 0`, all subsequent iterates `j ≥ i` vanish. -/
theorem pierceIter_eq_zero_of_le {n a i j : ℕ} (hi : pierceIter n a i = 0) (hij : i ≤ j) :
    pierceIter n a j = 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => simp [pierceIter_succ, ih]

/-- A positive iterate `pierceIter n a j > 0` strictly decreases at step `j + 1`. -/
theorem pierceIter_lt_of_pos {n a j : ℕ} (hpos : 0 < pierceIter n a j) :
    pierceIter n a (j + 1) < pierceIter n a j := by
  rw [pierceIter_succ, ite_eq_right (fun h ↦ absurd h hpos.ne')]
  exact Nat.mod_lt n hpos

private theorem pierceIter_le_sub (n a j : ℕ) : pierceIter n a j ≤ a - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h0 : pierceIter n a j = 0
    · simp [pierceIter_succ, h0]
    · have hpos : 0 < pierceIter n a j := Nat.pos_of_ne_zero h0
      have hlt : pierceIter n a (j + 1) < pierceIter n a j := pierceIter_lt_of_pos hpos
      omega

/-- Every Pierce trajectory reaches `0` at some step `j ≥ 1`. -/
theorem exists_pierceIter_eq_zero (n a : ℕ) : ∃ j, 1 ≤ j ∧ pierceIter n a j = 0 := by
  refine ⟨max 1 a, le_max_left 1 a, ?_⟩
  have ha : pierceIter n a a = 0 := by
    have hle := pierceIter_le_sub n a a
    omega
  exact pierceIter_eq_zero_of_le ha (le_max_right 1 a)

/-- Shifting `pierceIter` by one step from `1 ≤ a` reduces to starting at `n % a`. -/
theorem pierceIter_succ_eq {n a j : ℕ} (ha : 1 ≤ a) :
    pierceIter n a (j + 1) = pierceIter n (n % a) j := by
  induction j with
  | zero => simp [show a ≠ 0 by omega]
  | succ j ih => rw [pierceIter_succ, ih, pierceIter_succ]

/-- The Pierce length $\mathcal{P}(n, a)$, defined as the least $j \ge 1$ with
`pierceIter n a j = 0`. -/
def pierceLengthAt (n a : ℕ) : ℕ :=
  Nat.find (exists_pierceIter_eq_zero n a)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceLengthAt`. -/
theorem pierceLengthAt_def (n a : ℕ) :
    pierceLengthAt n a = Nat.find (exists_pierceIter_eq_zero n a) :=
  rfl

/-- Every Pierce length $\mathcal{P}(n, a)$ is at least $1$. -/
theorem one_le_pierceLengthAt (n a : ℕ) : 1 ≤ pierceLengthAt n a :=
  (Nat.find_spec (exists_pierceIter_eq_zero n a)).1

/-- The Pierce trajectory vanishes at step $\mathcal{P}(n, a)$. -/
@[simp, grind =]
theorem pierceIter_pierceLengthAt (n a : ℕ) : pierceIter n a (pierceLengthAt n a) = 0 :=
  (Nat.find_spec (exists_pierceIter_eq_zero n a)).2

/-- For $1 \le a$, all Pierce iterates strictly before $\mathcal{P}(n, a)$ are positive. -/
theorem pierceIter_pos_of_lt_pierceLengthAt {n a j : ℕ} (ha : 1 ≤ a)
    (hj : j < pierceLengthAt n a) : 0 < pierceIter n a j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact ha
  · by_contra hle
    have h0 : pierceIter n a j = 0 := by omega
    exact Nat.find_min (exists_pierceIter_eq_zero n a) hj ⟨hj_pos, h0⟩

/-- For $1 \le a$, `pierceIter n a j = 0` holds if and only if $\mathcal{P}(n, a) \le j$. -/
theorem pierceIter_eq_zero_iff {n a j : ℕ} (ha : 1 ≤ a) :
    pierceIter n a j = 0 ↔ pierceLengthAt n a ≤ j := by
  constructor
  · intro hj
    by_contra hlt
    have hpos := pierceIter_pos_of_lt_pierceLengthAt ha (Nat.lt_of_not_ge hlt)
    omega
  · intro hj
    exact pierceIter_eq_zero_of_le (pierceIter_pierceLengthAt n a) hj

/-- For $1 \le a$, `j < pierceLengthAt n a` holds if and only if `0 < pierceIter n a j`. -/
theorem lt_pierceLengthAt_iff {n a j : ℕ} (ha : 1 ≤ a) :
    j < pierceLengthAt n a ↔ 0 < pierceIter n a j := by
  rw [← not_le, ← pierceIter_eq_zero_iff ha, Nat.pos_iff_ne_zero]

/-- For $1 \le a$ and $0 < n \bmod a$, $\mathcal{P}(n, a) = \mathcal{P}(n, n \bmod a) + 1$. -/
theorem pierceLengthAt_eq_one_add {n a : ℕ} (ha : 1 ≤ a) (hrem : 0 < n % a) :
    pierceLengthAt n a = pierceLengthAt n (n % a) + 1 := by
  apply le_antisymm
  · rw [← pierceIter_eq_zero_iff ha, pierceIter_succ_eq ha, pierceIter_pierceLengthAt]
  · have h1 : 1 ≤ pierceLengthAt n a := one_le_pierceLengthAt n a
    have h0 : pierceIter n (n % a) (pierceLengthAt n a - 1) = 0 := by
      rw [← pierceIter_succ_eq ha, Nat.sub_add_cancel h1, pierceIter_pierceLengthAt]
    have hle : pierceLengthAt n (n % a) ≤ pierceLengthAt n a - 1 :=
      (pierceIter_eq_zero_iff (Nat.succ_le_of_lt hrem)).mp h0
    omega

/-- For $1 \le a$ and $n \bmod a = 0$, $\mathcal{P}(n, a) = 1$. -/
theorem pierceLengthAt_eq_one {n a : ℕ} (ha : 1 ≤ a) (hrem : n % a = 0) :
    pierceLengthAt n a = 1 := by
  apply le_antisymm
  · rw [← pierceIter_eq_zero_iff ha, pierceIter_succ_eq ha, pierceIter_zero, hrem]
  · exact one_le_pierceLengthAt n a

/-- The global Pierce length function $\mathcal{P}(n) = \max_{1 \le a \le n} \mathcal{P}(n, a)$. -/
def pierceLength (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (pierceLengthAt n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceLength`. -/
theorem pierceLength_def (n : ℕ) : pierceLength n = (Finset.Icc 1 n).sup (pierceLengthAt n) :=
  rfl

/-- For $1 \le a \le n$, $\mathcal{P}(n, a) \le \mathcal{P}(n)$. -/
theorem pierceLengthAt_le_pierceLength {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    pierceLengthAt n a ≤ pierceLength n :=
  Finset.le_sup (f := pierceLengthAt n) (Finset.mem_Icc.mpr ⟨ha1, han⟩)

/-- For $n \ge 1$, some $a \in \{1, \dots, n\}$ attains $\mathcal{P}(n, a) = \mathcal{P}(n)$. -/
theorem exists_pierceLengthAt_eq_pierceLength {n : ℕ} (hn : 1 ≤ n) :
    ∃ a ∈ Finset.Icc 1 n, pierceLengthAt n a = pierceLength n := by
  simpa [eq_comm, pierceLength_def] using
    Finset.exists_mem_eq_sup (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (pierceLengthAt n)

/-- Characterization of upper bounds $\mathcal{P}(n) \le t$. -/
theorem pierceLength_le_iff {n t : ℕ} :
    pierceLength n ≤ t ↔ ∀ a ∈ Finset.Icc 1 n, pierceLengthAt n a ≤ t :=
  Finset.sup_le_iff

/-- For $n \ge 1$, $\mathcal{P}(n) \ge 1$. -/
theorem one_le_pierceLength {n : ℕ} (hn : 1 ≤ n) : 1 ≤ pierceLength n :=
  (one_le_pierceLengthAt n 1).trans (pierceLengthAt_le_pierceLength le_rfl hn)

/-- For $n \ge 3$, $\mathcal{P}(n) \ge 2$. -/
theorem two_le_pierceLength {n : ℕ} (hn : 3 ≤ n) : 2 ≤ pierceLength n := by
  have h1 : 1 ≤ n - 1 := by omega
  have hle : n - 1 ≤ n := Nat.sub_le n 1
  have hmod : n % (n - 1) = 1 := by
    have h := nat_mod_eq_sub_of_lt (n := n) (a := n - 1) (by omega) (by omega)
    omega
  have hmod_pos : 0 < n % (n - 1) := by rw [hmod]; exact zero_lt_one
  have hp1 : pierceLengthAt n 1 = 1 := pierceLengthAt_eq_one le_rfl (Nat.mod_one n)
  have hp : pierceLengthAt n (n - 1) = 2 := by
    rw [pierceLengthAt_eq_one_add h1 hmod_pos, hmod, hp1]
  rw [← hp]
  exact pierceLengthAt_le_pierceLength h1 hle

private theorem exists_mem_Icc_half_pierceLengthAt_eq_pierceLength {n : ℕ} (hn : 3 ≤ n) :
    ∃ a ∈ Finset.Icc (n / 2 + 1) n, pierceLengthAt n a = pierceLength n := by
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_pierceLengthAt_eq_pierceLength (by omega : 1 ≤ n)
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha_mem
  by_cases ha_big : n / 2 + 1 ≤ a
  · exact ⟨a, Finset.mem_Icc.mpr ⟨ha_big, han⟩, ha_eq⟩
  · exfalso
    have hlt_max : ∀ a' ∈ Finset.Icc 1 n, pierceLengthAt n a' ≤ pierceLengthAt n a := by
      intro a' ha'
      rw [ha_eq]
      exact Finset.le_sup (f := pierceLengthAt n) ha'
    rcases lt_or_eq_of_le (by omega : a ≤ n / 2) with ha_lt | rfl
    · have hmod : n % (n - a) = a := by
        have h := nat_mod_eq_sub_of_lt (n := n) (a := n - a) (by omega) (by omega)
        rwa [Nat.sub_sub_self han] at h
      have hrem_pos : 0 < n % (n - a) := by rw [hmod]; exact ha1
      have hsucc : pierceLengthAt n (n - a) = pierceLengthAt n a + 1 := by
        rw [pierceLengthAt_eq_one_add (by omega) hrem_pos, hmod]
      have hle := hlt_max (n - a) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n a⟩)
      omega
    · rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have hmod : n % (n / 2) = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨2, by omega⟩
        have hp1 : pierceLengthAt n (n / 2) = 1 := pierceLengthAt_eq_one ha1 hmod
        have h2 : 2 ≤ pierceLength n := two_le_pierceLength hn
        omega
      · have hmod : n % (n / 2 + 1) = n / 2 := by
          have hsub : n - (n / 2 + 1) = n / 2 := by omega
          simpa [hsub] using nat_mod_eq_sub_of_lt (n := n) (a := n / 2 + 1) (by omega) (by omega)
        have hrem_pos : 0 < n % (n / 2 + 1) := by rw [hmod]; exact ha1
        have hsucc : pierceLengthAt n (n / 2 + 1) = pierceLengthAt n (n / 2) + 1 := by
          rw [pierceLengthAt_eq_one_add (by omega) hrem_pos, hmod]
        have hle := hlt_max (n / 2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega

/-!
### Engel trajectory and length functions
-/

/-- The Engel remainder trajectory starting at `a` modulo `n`, absorbed at `0`. -/
def engelIter (n a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => if engelIter n a j = 0 then 0 else engelMod n (engelIter n a j)

/-- Base value of the Engel trajectory at step `0`. -/
@[simp, grind =]
theorem engelIter_zero (n a : ℕ) : engelIter n a 0 = a :=
  rfl

/-- Step recurrence for the Engel trajectory at step `j + 1`. -/
@[simp, grind =]
theorem engelIter_succ (n a j : ℕ) :
    engelIter n a (j + 1) = if engelIter n a j = 0 then 0 else engelMod n (engelIter n a j) :=
  rfl

/-- Once `engelIter n a i = 0`, all subsequent iterates `j ≥ i` vanish. -/
theorem engelIter_eq_zero_of_le {n a i j : ℕ} (hi : engelIter n a i = 0) (hij : i ≤ j) :
    engelIter n a j = 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => simp [engelIter_succ, ih]

/-- A positive iterate `engelIter n a j > 0` strictly decreases at step `j + 1`. -/
theorem engelIter_lt_of_pos {n a j : ℕ} (hpos : 0 < engelIter n a j) :
    engelIter n a (j + 1) < engelIter n a j := by
  rw [engelIter_succ, ite_eq_right (fun h ↦ absurd h hpos.ne')]
  exact engelMod_lt hpos

private theorem engelIter_le_sub (n a j : ℕ) : engelIter n a j ≤ a - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h0 : engelIter n a j = 0
    · simp [engelIter_succ, h0]
    · have hpos : 0 < engelIter n a j := Nat.pos_of_ne_zero h0
      have hlt : engelIter n a (j + 1) < engelIter n a j := engelIter_lt_of_pos hpos
      omega

/-- Every Engel trajectory reaches `0` at some step `j ≥ 1`. -/
theorem exists_engelIter_eq_zero (n a : ℕ) : ∃ j, 1 ≤ j ∧ engelIter n a j = 0 := by
  refine ⟨max 1 a, le_max_left 1 a, ?_⟩
  have ha : engelIter n a a = 0 := by
    have hle := engelIter_le_sub n a a
    omega
  exact engelIter_eq_zero_of_le ha (le_max_right 1 a)

/-- Shifting `engelIter` by one step from `1 ≤ a` reduces to starting at `engelMod n a`. -/
theorem engelIter_succ_eq {n a j : ℕ} (ha : 1 ≤ a) :
    engelIter n a (j + 1) = engelIter n (engelMod n a) j := by
  induction j with
  | zero => simp [show a ≠ 0 by omega]
  | succ j ih => rw [engelIter_succ, ih, engelIter_succ]

/-- The Engel length $\mathcal{E}(n, a)$, defined as the least $j \ge 1$ with
`engelIter n a j = 0`. -/
def engelLengthAt (n a : ℕ) : ℕ :=
  Nat.find (exists_engelIter_eq_zero n a)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelLengthAt`. -/
theorem engelLengthAt_def (n a : ℕ) :
    engelLengthAt n a = Nat.find (exists_engelIter_eq_zero n a) :=
  rfl

/-- Every Engel length $\mathcal{E}(n, a)$ is at least $1$. -/
theorem one_le_engelLengthAt (n a : ℕ) : 1 ≤ engelLengthAt n a :=
  (Nat.find_spec (exists_engelIter_eq_zero n a)).1

/-- The Engel trajectory vanishes at step $\mathcal{E}(n, a)$. -/
@[simp, grind =]
theorem engelIter_engelLengthAt (n a : ℕ) : engelIter n a (engelLengthAt n a) = 0 :=
  (Nat.find_spec (exists_engelIter_eq_zero n a)).2

/-- For $1 \le a$, all Engel iterates strictly before $\mathcal{E}(n, a)$ are positive. -/
theorem engelIter_pos_of_lt_engelLengthAt {n a j : ℕ} (ha : 1 ≤ a)
    (hj : j < engelLengthAt n a) : 0 < engelIter n a j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact ha
  · by_contra hle
    have h0 : engelIter n a j = 0 := by omega
    exact Nat.find_min (exists_engelIter_eq_zero n a) hj ⟨hj_pos, h0⟩

/-- For $1 \le a$, `engelIter n a j = 0` holds if and only if $\mathcal{E}(n, a) \le j$. -/
theorem engelIter_eq_zero_iff {n a j : ℕ} (ha : 1 ≤ a) :
    engelIter n a j = 0 ↔ engelLengthAt n a ≤ j := by
  constructor
  · intro hj
    by_contra hlt
    have hpos := engelIter_pos_of_lt_engelLengthAt ha (Nat.lt_of_not_ge hlt)
    omega
  · intro hj
    exact engelIter_eq_zero_of_le (engelIter_engelLengthAt n a) hj

/-- For $1 \le a$, `j < engelLengthAt n a` holds if and only if `0 < engelIter n a j`. -/
theorem lt_engelLengthAt_iff {n a j : ℕ} (ha : 1 ≤ a) :
    j < engelLengthAt n a ↔ 0 < engelIter n a j := by
  rw [← not_le, ← engelIter_eq_zero_iff ha, Nat.pos_iff_ne_zero]

/-- For $1 \le a$ and `0 < engelMod n a`,
`engelLengthAt n a = engelLengthAt n (engelMod n a) + 1`. -/
theorem engelLengthAt_eq_one_add {n a : ℕ} (ha : 1 ≤ a) (hrem : 0 < engelMod n a) :
    engelLengthAt n a = engelLengthAt n (engelMod n a) + 1 := by
  apply le_antisymm
  · rw [← engelIter_eq_zero_iff ha, engelIter_succ_eq ha, engelIter_engelLengthAt]
  · have h1 : 1 ≤ engelLengthAt n a := one_le_engelLengthAt n a
    have h0 : engelIter n (engelMod n a) (engelLengthAt n a - 1) = 0 := by
      rw [← engelIter_succ_eq ha, Nat.sub_add_cancel h1, engelIter_engelLengthAt]
    have hle : engelLengthAt n (engelMod n a) ≤ engelLengthAt n a - 1 :=
      (engelIter_eq_zero_iff (Nat.succ_le_of_lt hrem)).mp h0
    omega

/-- For $1 \le a$ and `engelMod n a = 0`, $\mathcal{E}(n, a) = 1$. -/
theorem engelLengthAt_eq_one {n a : ℕ} (ha : 1 ≤ a) (hrem : engelMod n a = 0) :
    engelLengthAt n a = 1 := by
  apply le_antisymm
  · rw [← engelIter_eq_zero_iff ha, engelIter_succ_eq ha, engelIter_zero, hrem]
  · exact one_le_engelLengthAt n a

/-- The global Engel length function $\mathcal{E}(n) = \max_{1 \le a \le n} \mathcal{E}(n, a)$. -/
def engelLength (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (engelLengthAt n)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelLength`. -/
theorem engelLength_def (n : ℕ) : engelLength n = (Finset.Icc 1 n).sup (engelLengthAt n) :=
  rfl

/-- For $1 \le a \le n$, $\mathcal{E}(n, a) \le \mathcal{E}(n)$. -/
theorem engelLengthAt_le_engelLength {n a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    engelLengthAt n a ≤ engelLength n :=
  Finset.le_sup (f := engelLengthAt n) (Finset.mem_Icc.mpr ⟨ha1, han⟩)

/-- For $n \ge 1$, some $a \in \{1, \dots, n\}$ attains $\mathcal{E}(n, a) = \mathcal{E}(n)$. -/
theorem exists_engelLengthAt_eq_engelLength {n : ℕ} (hn : 1 ≤ n) :
    ∃ a ∈ Finset.Icc 1 n, engelLengthAt n a = engelLength n := by
  simpa [eq_comm, engelLength_def] using
    Finset.exists_mem_eq_sup (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (engelLengthAt n)

/-- Characterization of upper bounds $\mathcal{E}(n) \le \ell$. -/
theorem engelLength_le_iff {n l : ℕ} :
    engelLength n ≤ l ↔ ∀ a ∈ Finset.Icc 1 n, engelLengthAt n a ≤ l :=
  Finset.sup_le_iff

/-- For $n \ge 1$, $\mathcal{E}(n) \ge 1$. -/
theorem one_le_engelLength {n : ℕ} (hn : 1 ≤ n) : 1 ≤ engelLength n :=
  (one_le_engelLengthAt n 1).trans (engelLengthAt_le_engelLength le_rfl hn)

private theorem exists_mem_Icc_pred_engelLengthAt_eq_engelLength {n : ℕ} (hn : 2 ≤ n) :
    ∃ a ∈ Finset.Icc 1 (n - 1), engelLengthAt n a = engelLength n := by
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_engelLengthAt_eq_engelLength (by omega : 1 ≤ n)
  obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha_mem
  rcases lt_or_eq_of_le han with hlt | heq
  · exact ⟨a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, ha_eq⟩
  · rw [heq] at ha_eq
    have hnn : engelLengthAt n n = 1 := engelLengthAt_eq_one (by omega) (engelMod_self n)
    have h11 : engelLengthAt n 1 = 1 := engelLengthAt_eq_one le_rfl (engelMod_one n)
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [h11, ← hnn, ha_eq]

/-!
### Trajectory characterizations and length criteria
-/

private theorem mem_pierceRemainderSet_one_iff {n r : ℕ} (hn : 3 ≤ n) :
    r ∈ pierceRemainderSet n 1 ↔
      ∃ a ∈ Finset.Icc (n / 2 + 1) n, 2 ≤ pierceLengthAt n a ∧ pierceIter n a 2 = r := by
  rw [mem_pierceRemainderSet_succ, pierceRemainderSet_zero]
  constructor
  · rintro ⟨k, hk, _, rfl⟩
    rw [Finset.mem_Icc] at hk
    by_cases hlast : k = n / 2 ∧ n % 2 = 0
    · obtain ⟨rfl, heven⟩ := hlast
      have hmod0 : n % (n / 2) = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨2, by omega⟩
      have hrem : n % (n - 1) = 1 := by
        have h := nat_mod_eq_sub_of_lt (n := n) (a := n - 1) (by omega) (by omega)
        omega
      have hrem_pos : 0 < n % (n - 1) := by rw [hrem]; exact zero_lt_one
      refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n 1⟩, ?_, ?_⟩
      · rw [pierceLengthAt_eq_one_add (by omega) hrem_pos, hrem,
          pierceLengthAt_eq_one le_rfl (Nat.mod_one n)]
      · rw [pierceIter_succ_eq (by omega), hrem, pierceIter_succ_eq le_rfl, pierceIter_zero,
          Nat.mod_one, hmod0]
    · have ha_ge : n / 2 + 1 ≤ n - k := by omega
      have ha_le : n - k ≤ n := Nat.sub_le n k
      have hrem : n % (n - k) = k := by
        simpa [Nat.sub_sub_self (by omega : k ≤ n)] using
          nat_mod_eq_sub_of_lt (n := n) (a := n - k) (by omega) (by omega)
      have hrem_pos : 0 < n % (n - k) := by rw [hrem]; exact hk.1
      refine ⟨n - k, Finset.mem_Icc.mpr ⟨ha_ge, ha_le⟩, ?_, ?_⟩
      · have hlen := pierceLengthAt_eq_one_add (n := n) (a := n - k) (by omega) hrem_pos
        have h1 := one_le_pierceLengthAt n (n % (n - k))
        omega
      · rw [pierceIter_succ_eq (by omega), hrem, pierceIter_succ_eq hk.1, pierceIter_zero]
  · rintro ⟨a, ha, hlen, rfl⟩
    rw [Finset.mem_Icc] at ha
    have ha_lt : a < n := by
      by_contra hge
      have heq : a = n := by omega
      rw [heq] at hlen
      have hp1 : pierceLengthAt n n = 1 := pierceLengthAt_eq_one (by omega) (Nat.mod_self n)
      omega
    have hrem : n % a = n - a := nat_mod_eq_sub_of_lt ha_lt (by omega)
    refine ⟨n - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    rw [pierceIter_succ_eq (by omega), hrem, pierceIter_succ_eq (by omega), pierceIter_zero]

/-- For $n \ge 3$ and $j \ge 1$, $r \in S_j(n)$ iff some $a \in [\lfloor n/2 \rfloor + 1, n]$
satisfies $\mathcal{P}(n, a) \ge j + 1$ and $a_{j+1} = r$. -/
theorem mem_pierceRemainderSet_iff_exists_pierceIter {n j r : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j) :
    r ∈ pierceRemainderSet n j ↔
      ∃ a ∈ Finset.Icc (n / 2 + 1) n, j + 1 ≤ pierceLengthAt n a ∧ pierceIter n a (j + 1) = r := by
  induction j, hj using Nat.le_induction generalizing r with
  | base => exact mem_pierceRemainderSet_one_iff hn
  | succ j hj ih =>
    rw [mem_pierceRemainderSet_succ]
    constructor
    · rintro ⟨k, hk, hk0, rfl⟩
      obtain ⟨a, ha, hlen, hiter⟩ := ih.mp hk
      have ha1 : 1 ≤ a := by
        rw [Finset.mem_Icc] at ha
        omega
      have hpos : 0 < pierceIter n a (j + 1) := by
        rw [hiter]
        exact Nat.pos_of_ne_zero hk0
      have hlt : j + 1 < pierceLengthAt n a := (lt_pierceLengthAt_iff ha1).mpr hpos
      refine ⟨a, ha, hlt, ?_⟩
      rw [pierceIter_succ, hiter, ite_eq_right (fun h ↦ absurd h hk0)]
    · rintro ⟨a, ha, hlen, hiter⟩
      have ha1 : 1 ≤ a := by
        rw [Finset.mem_Icc] at ha
        omega
      have hpos : 0 < pierceIter n a (j + 1) :=
        pierceIter_pos_of_lt_pierceLengthAt ha1 hlen
      refine ⟨pierceIter n a (j + 1), ih.mpr ⟨a, ha, Nat.le_of_succ_le hlen, rfl⟩, hpos.ne', ?_⟩
      rw [← hiter, pierceIter_succ (j := j + 1), ite_eq_right (fun h ↦ absurd h hpos.ne')]

/-- Pierce length criterion: for $n \ge 3$ and $t \ge 2$, $\mathcal{P}(n) = t$ if and only if
$S_{t-1}(n) = \{0\}$. -/
theorem pierceLength_eq_iff {n t : ℕ} (hn : 3 ≤ n) (ht : 2 ≤ t) :
    pierceLength n = t ↔ pierceRemainderSet n (t - 1) = {0} := by
  have ht1 : 1 ≤ t - 1 := by omega
  have ht_eq : t - 1 + 1 = t := by omega
  constructor
  · intro hP
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · obtain ⟨a, ha, ha_eq⟩ := exists_mem_Icc_half_pierceLengthAt_eq_pierceLength hn
      refine (mem_pierceRemainderSet_iff_exists_pierceIter hn ht1).mpr ⟨a, ha, ?_, ?_⟩
      · omega
      · rw [ht_eq, ← hP, ← ha_eq, pierceIter_pierceLengthAt]
    · intro r hr
      obtain ⟨a, ha, hlen, rfl⟩ := (mem_pierceRemainderSet_iff_exists_pierceIter hn ht1).mp hr
      rw [Finset.mem_Icc] at ha
      have hle : pierceLengthAt n a ≤ t := by
        rw [← hP]
        exact pierceLengthAt_le_pierceLength (by omega) ha.2
      have heq : t - 1 + 1 = pierceLengthAt n a := le_antisymm hlen (by omega)
      rw [heq, pierceIter_pierceLengthAt]
  · intro hS
    apply le_antisymm
    · by_contra hlt
      obtain ⟨a, ha, ha_eq⟩ := exists_mem_Icc_half_pierceLengthAt_eq_pierceLength hn
      have ha1 : 1 ≤ a := by
        rw [Finset.mem_Icc] at ha
        omega
      have ht_lt : t < pierceLengthAt n a := by omega
      have hpos : 0 < pierceIter n a (t - 1 + 1) := by
        rw [ht_eq]
        exact pierceIter_pos_of_lt_pierceLengthAt ha1 ht_lt
      have hmem : pierceIter n a (t - 1 + 1) ∈ pierceRemainderSet n (t - 1) :=
        (mem_pierceRemainderSet_iff_exists_pierceIter hn ht1).mpr ⟨a, ha, by omega, rfl⟩
      rw [hS, Finset.mem_singleton] at hmem
      omega
    · have h0 : 0 ∈ pierceRemainderSet n (t - 1) := by rw [hS, Finset.mem_singleton]
      obtain ⟨a, ha, hlen, _⟩ := (mem_pierceRemainderSet_iff_exists_pierceIter hn ht1).mp h0
      rw [Finset.mem_Icc] at ha
      have hle_a : t ≤ pierceLengthAt n a := by omega
      exact hle_a.trans (pierceLengthAt_le_pierceLength (by omega) ha.2)

/-- If $n \ge 3$, $j \ge 1$, and $S_j(n)$ has a positive element, then
$\mathcal{P}(n) \ge j + 2$. -/
theorem pierceRemainderSet_nonempty_pos_imp_pierceLength_gt {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j)
    (h : ∃ r ∈ pierceRemainderSet n j, 0 < r) : j + 2 ≤ pierceLength n := by
  obtain ⟨r, hr, hr_pos⟩ := h
  obtain ⟨a, ha, _, rfl⟩ := (mem_pierceRemainderSet_iff_exists_pierceIter hn hj).mp hr
  rw [Finset.mem_Icc] at ha
  have hlt : j + 1 < pierceLengthAt n a := (lt_pierceLengthAt_iff (by omega)).mpr hr_pos
  exact hlt.trans_le (pierceLengthAt_le_pierceLength (by omega) ha.2)

/-- For all $n, j, r$, $r \in T_j(n)$ if and only if some $a \in \{1, \dots, n - 1\}$ has
$\mathcal{E}(n, a) \ge j$ and Engel iterate $a_j = r$. -/
theorem mem_engelRemainderSet_iff_exists_engelIter {n j r : ℕ} :
    r ∈ engelRemainderSet n j ↔
      ∃ a ∈ Finset.Icc 1 (n - 1), j ≤ engelLengthAt n a ∧ engelIter n a j = r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [mem_engelRemainderSet_succ]
    constructor
    · rintro ⟨k, hk, hk0, rfl⟩
      obtain ⟨a, ha, hlen, hiter⟩ := ih.mp hk
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hpos : 0 < engelIter n a j := by
        rw [hiter]
        exact Nat.pos_of_ne_zero hk0
      have hlt : j < engelLengthAt n a := (lt_engelLengthAt_iff ha1).mpr hpos
      refine ⟨a, ha, hlt, ?_⟩
      rw [engelIter_succ, hiter, ite_eq_right (fun h ↦ absurd h hk0)]
    · rintro ⟨a, ha, hlen, hiter⟩
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hpos : 0 < engelIter n a j := engelIter_pos_of_lt_engelLengthAt ha1 hlen
      refine ⟨engelIter n a j, ih.mpr ⟨a, ha, Nat.le_of_succ_le hlen, rfl⟩, hpos.ne', ?_⟩
      rw [← hiter, engelIter_succ, ite_eq_right (fun h ↦ absurd h hpos.ne')]

/-- Engel length criterion: for $n \ge 2$ and $\ell \ge 1$, $\mathcal{E}(n) = \ell$ if and only if
$T_\ell(n) = \{0\}$. -/
theorem engelLength_eq_iff {n l : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) :
    engelLength n = l ↔ engelRemainderSet n l = {0} := by
  cases l with
  | zero => exact absurd hl (by omega)
  | succ k =>
    constructor
    · intro hE
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
      · obtain ⟨a, ha, ha_eq⟩ := exists_mem_Icc_pred_engelLengthAt_eq_engelLength hn
        refine mem_engelRemainderSet_iff_exists_engelIter.mpr ⟨a, ha, ?_, ?_⟩
        · omega
        · rw [← hE, ← ha_eq, engelIter_engelLengthAt]
      · intro r hr
        obtain ⟨a, ha, ha_le, rfl⟩ := mem_engelRemainderSet_iff_exists_engelIter.mp hr
        rw [Finset.mem_Icc] at ha
        have hle : engelLengthAt n a ≤ k + 1 := by
          rw [← hE]
          exact engelLengthAt_le_engelLength ha.1 (ha.2.trans (Nat.sub_le n 1))
        have heq : k + 1 = engelLengthAt n a := le_antisymm ha_le hle
        rw [heq, engelIter_engelLengthAt]
    · intro hT
      apply le_antisymm
      · by_contra hlt
        obtain ⟨a, ha, ha_eq⟩ := exists_mem_Icc_pred_engelLengthAt_eq_engelLength hn
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hk_lt : k + 1 < engelLengthAt n a := by omega
        have hpos : 0 < engelIter n a (k + 1) := engelIter_pos_of_lt_engelLengthAt ha1 hk_lt
        have hmem : engelIter n a (k + 1) ∈ engelRemainderSet n (k + 1) :=
          mem_engelRemainderSet_iff_exists_engelIter.mpr ⟨a, ha, hk_lt.le, rfl⟩
        rw [hT, Finset.mem_singleton] at hmem
        omega
      · have h0 : 0 ∈ engelRemainderSet n (k + 1) := by rw [hT, Finset.mem_singleton]
        obtain ⟨a, ha, hle, _⟩ := mem_engelRemainderSet_iff_exists_engelIter.mp h0
        rw [Finset.mem_Icc] at ha
        exact hle.trans (engelLengthAt_le_engelLength ha.1 (ha.2.trans (Nat.sub_le n 1)))

/-- If $T_j(n)$ contains a positive element, then $\mathcal{E}(n) \ge j + 1$. -/
theorem engelRemainderSet_nonempty_pos_imp_engelLength_gt {n j : ℕ}
    (h : ∃ r ∈ engelRemainderSet n j, 0 < r) : j + 1 ≤ engelLength n := by
  obtain ⟨r, hr, hr_pos⟩ := h
  obtain ⟨a, ha, _, rfl⟩ := mem_engelRemainderSet_iff_exists_engelIter.mp hr
  rw [Finset.mem_Icc] at ha
  have hlt : j < engelLengthAt n a := (lt_engelLengthAt_iff ha.1).mpr hr_pos
  exact hlt.trans_le (engelLengthAt_le_engelLength ha.1 (ha.2.trans (Nat.sub_le n 1)))

end Papers.arxiv_2609_24412
