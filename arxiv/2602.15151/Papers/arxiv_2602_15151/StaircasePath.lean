module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.NorthwestCorner

/-!
# Staircase Path Characterizations of the Northwest-Corner Rule

This module formalizes the inductive and closed-form staircase path characterizations for the
northwest-corner trajectory `nwPath s d` from Section 2 of Stefan Nickel, Justo Puerto,
Simon Ramoser, and Alberto Torrejon, *Revisiting transportation problems under Monge costs with
applications to the Discrete Ordered Median Problem* (`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.mem_nwPath_iff_obs`: inductive membership characterization of
  `nwPath s d` (Observation 2.1).
- `Papers.arxiv_2602_15151.obs_2_1_proof_remark_counterexample`,
  `Papers.arxiv_2602_15151.obs_2_1_proof_remark_repair`: counterexample and sharp repair for
  the Observation 2.1 bottom-row proof remark (`main.tex` line 191).
- `Papers.arxiv_2602_15151.nwCell_fst_monotone`,
  `Papers.arxiv_2602_15151.nwCell_snd_monotone`,
  `Papers.arxiv_2602_15151.exists_mem_nwPath_col`,
  `Papers.arxiv_2602_15151.exists_mem_nwPath_row`: monotonicity and full row/column coverage of
  `nwCell` along `nwPath`.
- `Papers.arxiv_2602_15151.not_prefixSum_le_of_below_nwPath`,
  `Papers.arxiv_2602_15151.not_prefixSum_lt_of_above_nwPath`: structural prefix-sum
  impossibility strictly below and strictly above the staircase path.
- `Papers.arxiv_2602_15151.nwPathCharSet`, `Papers.arxiv_2602_15151.nwPathCharSet_def`,
  `Papers.arxiv_2602_15151.mem_nwPathCharSet_iff`,
  `Papers.arxiv_2602_15151.nwPath_eq_nwPathCharSet`,
  `Papers.arxiv_2602_15151.mem_nwPath_iff_char`: closed-form prefix-sum characterization of
  `nwPath s d` (Proposition 2.2).

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 182–223`):
Observation 2.1 (`\label{NW_corner_characterization}`, `lines 183–193`) and Proposition 2.2
(`\label{NW_corner_characterization_2}`, `\eqref{NW_characterization_equation}`, `lines 197–223`).
All proofs rely solely on standard Lean axioms. Source erratum: the remark at `main.tex` line 191
claiming `∑_{k=1}^{i} s_k = ∑_{k=1}^{j-1} d_k` whenever `i = p` in a rightward move is false when
the strict inequality also holds (`obs_2_1_proof_remark_counterexample`); the sharp repair adds
`¬ ∑_{k=1}^{j-1} d_k < ∑_{k=1}^{i} s_k` (`obs_2_1_proof_remark_repair`).
-/

public section

namespace Papers.arxiv_2602_15151

/-! ### 1. Inductive staircase characterization and proof-remark erratum -/

/-- Inductive characterization of the cells `(i, j)` visited by `nwPath s d` via the initial cell
`(0, 0)`, downward transitions from `(i - 1, j)`, and rightward transitions from `(i, j - 1)`. -/
theorem mem_nwPath_iff_obs {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) (j : Fin q) :
    (i, j) ∈ nwPath s d ↔
      (i.val = 0 ∧ j.val = 0) ∨
        (∃ hi : 0 < i.val, (⟨i.val - 1, by omega⟩, j) ∈ nwPath s d ∧
          TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d ∧ i.val < p) ∨
        (∃ hj : 0 < j.val, (i, ⟨j.val - 1, by omega⟩) ∈ nwPath s d ∧
          (TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s ∨ i.val + 1 = p)) := by
  constructor
  · intro hmem
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hmem
    obtain ⟨t, ht⟩ := hmem
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · have hteq : t = ⟨0, by omega⟩ := Fin.ext ht0
      rw [hteq, nwCell_zero] at ht
      exact Or.inl ⟨congrArg (fun x ↦ x.1.val) ht.symm, congrArg (fun x ↦ x.2.val) ht.symm⟩
    · set t' : Fin (p + q - 2) := ⟨t.val - 1, by omega⟩
      have htsucc : t = ⟨t'.val + 1, by omega⟩ := Fin.ext (by dsimp [t']; omega)
      set prev := nwCell s d hp hq ⟨t'.val, by omega⟩
      have hprev : prev ∈ nwPath s d := nwCell_mem_nwPath s d hp hq _
      rcases hdir : nwMove s d t' with _ | _
      · have hstep := nwCell_succ_of_down hp hq hs hd hmass hdir
        have hstep' : (⟨prev.1.val + 1, nwCell_fst_lt_of_down hp hq hs hd hmass hdir⟩, prev.2) =
            (i, j) := by
          rw [← hstep, ← htsucc, ht]
        have hi1 : i.val = prev.1.val + 1 := congrArg (fun x ↦ x.1.val) hstep'.symm
        have hj1 : j = prev.2 := congrArg Prod.snd hstep'.symm
        have hdown := (nwMove_eq_down_iff hp hq hs hd hmass t').mp hdir
        refine Or.inr (Or.inl ⟨by omega, ?_, ?_, i.isLt⟩)
        · convert hprev using 1
          ext <;> [dsimp; exact congrArg Fin.val hj1]
          omega
        · rw [hi1, hj1]
          exact hdown.2
      · have hstep := nwCell_succ_of_right hp hq hs hd hmass hdir
        have hstep' : (prev.1, ⟨prev.2.val + 1, nwCell_snd_lt_of_right hp hq hs hd hmass hdir⟩) =
            (i, j) := by
          rw [← hstep, ← htsucc, ht]
        have hi1 : i = prev.1 := congrArg Prod.fst hstep'.symm
        have hj1 : j.val = prev.2.val + 1 := congrArg (fun x ↦ x.2.val) hstep'.symm
        have hright := (nwMove_eq_right_iff hp hq hs hd hmass t').mp hdir
        refine Or.inr (Or.inr ⟨by omega, ?_, ?_⟩)
        · convert hprev using 1
          ext <;> [exact congrArg Fin.val hi1; dsimp]
          omega
        · rw [hi1, hj1]
          exact hright
  · rintro (⟨hi0, hj0⟩ | ⟨hi, hprev, hle, _⟩ | ⟨hj, hprev, hright⟩)
    · have hij : (i, j) = (⟨0, hp⟩, ⟨0, hq⟩) := by ext <;> [exact hi0; exact hj0]
      rw [hij]; exact zero_mem_nwPath s d hp hq
    · rw [nwPath_eq_range s d hp hq, Set.mem_range] at hprev
      obtain ⟨t, ht⟩ := hprev
      have htsum := nwCell_add_eq hp hq hs hd hmass t
      rw [ht] at htsum
      set t' : Fin (p + q - 2) := ⟨t.val, by dsimp at htsum; omega⟩
      have ht' : nwCell s d hp hq ⟨t'.val, by omega⟩ = (⟨i.val - 1, by omega⟩, j) := ht
      have hdir : nwMove s d t' = .down := by
        rw [nwMove_eq_down_iff hp hq hs hd hmass t', ht']
        refine ⟨by dsimp; omega, ?_⟩
        dsimp only; rwa [show i.val - 1 + 1 = i.val by omega]
      have hstep := nwCell_succ_of_down hp hq hs hd hmass hdir
      have htarget : nwCell s d hp hq ⟨t'.val + 1, by omega⟩ = (i, j) := by
        rw [hstep]; ext <;> simp [ht']; omega
      rw [← htarget]; exact nwCell_mem_nwPath s d hp hq _
    · rw [nwPath_eq_range s d hp hq, Set.mem_range] at hprev
      obtain ⟨t, ht⟩ := hprev
      have htsum := nwCell_add_eq hp hq hs hd hmass t
      rw [ht] at htsum
      set t' : Fin (p + q - 2) := ⟨t.val, by dsimp at htsum; omega⟩
      have ht' : nwCell s d hp hq ⟨t'.val, by omega⟩ = (i, ⟨j.val - 1, by omega⟩) := ht
      have hdir : nwMove s d t' = .right := by
        rw [nwMove_eq_right_iff hp hq hs hd hmass t', ht']
        dsimp only; rwa [show j.val - 1 + 1 = j.val by omega]
      have hstep := nwCell_succ_of_right hp hq hs hd hmass hdir
      have htarget : nwCell s d hp hq ⟨t'.val + 1, by omega⟩ = (i, j) := by
        rw [hstep]; ext <;> simp [ht']; omega
      rw [← htarget]; exact nwCell_mem_nwPath s d hp hq _

/-- Strictly positive balanced `2 × 3` counterexample showing that when moving right along the
bottom row `i.val + 1 = p` from `(i, j - 1) ∈ nwPath s d` to `(i, j) ∈ nwPath s d`, the prefix
sums `TauCeti.prefixSum (i.val + 1) s` and `TauCeti.prefixSum j.val d` need not be equal whenever
the strict-inequality disjunct also holds. -/
theorem obs_2_1_proof_remark_counterexample :
    let s : Fin 2 → ℝ := ![1, 2]
    let d : Fin 3 → ℝ := ![1, 1, 1]
    (∀ i, 0 < s i) ∧ (∀ j, 0 < d j) ∧ (∑ i, s i = ∑ j, d j) ∧
      ((1 : Fin 2), (0 : Fin 3)) ∈ nwPath s d ∧
      ((1 : Fin 2), (1 : Fin 3)) ∈ nwPath s d ∧
      (1 : Fin 2).val + 1 = 2 ∧
      TauCeti.prefixSum 2 s ≠ TauCeti.prefixSum 1 d := by
  dsimp only
  have hs : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> simp
  have hd : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) j := by
    intro j; fin_cases j <;> simp
  have hs0 : ∀ i : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) i := fun i ↦ (hs i).le
  have hd0 : ∀ j : Fin 3, 0 ≤ (![1, 1, 1] : Fin 3 → ℝ) j := fun j ↦ (hd j).le
  have hmass :
      ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i = ∑ j : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) j := by
    simp [Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hps1s : TauCeti.prefixSum 1 (![1, 2] : Fin 2 → ℝ) = 1 := by
    rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero]; simp
  have hps2s : TauCeti.prefixSum 2 (![1, 2] : Fin 2 → ℝ) = 3 := by
    rw [TauCeti.prefixSum_of_le le_rfl, Fin.sum_univ_two]; norm_num
  have hps1d : TauCeti.prefixSum 1 (![1, 1, 1] : Fin 3 → ℝ) = 1 := by
    rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero]; simp
  have h10 :
      ((1 : Fin 2), (0 : Fin 3)) ∈ nwPath (![1, 2] : Fin 2 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [mem_nwPath_iff_obs (by decide) (by decide) hs0 hd0 hmass]
    refine Or.inr (Or.inl ⟨by decide, ?_, ?_, by decide⟩)
    · exact zero_mem_nwPath _ _ (by decide) (by decide)
    · change TauCeti.prefixSum 1 (![1, 2] : Fin 2 → ℝ) ≤
        TauCeti.prefixSum 1 (![1, 1, 1] : Fin 3 → ℝ)
      rw [hps1s, hps1d]
  have h11 :
      ((1 : Fin 2), (1 : Fin 3)) ∈ nwPath (![1, 2] : Fin 2 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
    rw [mem_nwPath_iff_obs (by decide) (by decide) hs0 hd0 hmass]
    exact Or.inr (Or.inr ⟨by decide, h10, Or.inr rfl⟩)
  refine ⟨hs, hd, hmass, h10, h11, rfl, ?_⟩
  rw [hps2s, hps1d]
  norm_num

/-- Sharp repair of the bottom-row remark: when `(i, j - 1) ∈ nwPath s d`, `i.val + 1 = p`, and
the strict inequality `TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s` does not hold,
the rightward step still enters `(i, j) ∈ nwPath s d` and the prefix sums are equal. -/
theorem obs_2_1_proof_remark_repair {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l) (hmass : ∑ k, s k = ∑ l, d l)
    {i : Fin p} {j : Fin q} (hj : 0 < j.val)
    (hmem : (i, ⟨j.val - 1, by omega⟩) ∈ nwPath s d) (hi : i.val + 1 = p)
    (hnotlt : ¬ TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s) :
    (i, j) ∈ nwPath s d ∧ TauCeti.prefixSum (i.val + 1) s = TauCeti.prefixSum j.val d := by
  refine ⟨?_, ?_⟩
  · rw [mem_nwPath_iff_obs i.pos j.pos hs hd hmass]
    exact Or.inr (Or.inr ⟨hj, hmem, Or.inr hi⟩)
  · have hle : TauCeti.prefixSum (i.val + 1) s ≤ TauCeti.prefixSum j.val d := not_lt.mp hnotlt
    have hge : TauCeti.prefixSum j.val d ≤ TauCeti.prefixSum (i.val + 1) s := by
      rw [hi, TauCeti.prefixSum_of_le le_rfl, hmass, ← TauCeti.prefixSum_of_le (le_rfl : q ≤ q)]
      exact TauCeti.monotone_prefixSum (x := d) hd (by omega)
    exact le_antisymm hle hge

/-! ### 2. Staircase monotonicity and full grid coverage -/

private lemma nwCell_step_bounds {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (t : Fin (p + q - 2)) :
    ((nwCell s d hp hq ⟨t.val, by omega⟩).1.val ≤
        (nwCell s d hp hq ⟨t.val + 1, by omega⟩).1.val ∧
      (nwCell s d hp hq ⟨t.val + 1, by omega⟩).1.val ≤
        (nwCell s d hp hq ⟨t.val, by omega⟩).1.val + 1) ∧
    ((nwCell s d hp hq ⟨t.val, by omega⟩).2.val ≤
        (nwCell s d hp hq ⟨t.val + 1, by omega⟩).2.val ∧
      (nwCell s d hp hq ⟨t.val + 1, by omega⟩).2.val ≤
        (nwCell s d hp hq ⟨t.val, by omega⟩).2.val + 1) := by
  rcases hdir : nwMove s d t with _ | _
  · rw [nwCell_succ_of_down hp hq hs hd hmass hdir]; dsimp; omega
  · rw [nwCell_succ_of_right hp hq hs hd hmass hdir]; dsimp; omega

private lemma monotone_fin_of_step {N : ℕ} {α : Type*} [Preorder α] {f : Fin N → α}
    (hstep : ∀ k (hk : k + 1 < N), f ⟨k, by omega⟩ ≤ f ⟨k + 1, hk⟩) : Monotone f := by
  intro a b hab
  rw [Fin.le_def] at hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have hrec : ∀ (d : ℕ) (hd_lt : a.val + d < N), f a ≤ f ⟨a.val + d, hd_lt⟩ := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hd_lt; exact (ih (by omega)).trans (hstep (a.val + d) hd_lt)
  have hb_eq : b = ⟨a.val + d, by omega⟩ := Fin.ext hd
  rw [hb_eq]; exact hrec d (by omega)

/-- Row coordinates along `nwCell s d hp hq` are monotone in the step index `t`. -/
theorem nwCell_fst_monotone {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    Monotone (fun t : Fin (p + q - 1) ↦ (nwCell s d hp hq t).1) :=
  monotone_fin_of_step fun k hk ↦
    Fin.le_def.mpr (nwCell_step_bounds hp hq hs hd hmass ⟨k, by omega⟩).1.1

/-- Column coordinates along `nwCell s d hp hq` are monotone in the step index `t`. -/
theorem nwCell_snd_monotone {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    Monotone (fun t : Fin (p + q - 1) ↦ (nwCell s d hp hq t).2) :=
  monotone_fin_of_step fun k hk ↦
    Fin.le_def.mpr (nwCell_step_bounds hp hq hs hd hmass ⟨k, by omega⟩).2.1

private lemma exists_step_up_of_lt {f : ℕ → ℕ} {M k : ℕ}
    (hstep : ∀ m < M, f (m + 1) ≤ f m + 1) (h0 : f 0 ≤ k) (hM : k < f M) :
    ∃ m < M, f m = k ∧ f (m + 1) = k + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases lt_or_ge k (f m) with hlt | hge
    · obtain ⟨m', hm', eq1, eq2⟩ := ih (fun n hn ↦ hstep n (by omega)) hlt
      exact ⟨m', by omega, eq1, eq2⟩
    · have hle := hstep m (Nat.lt_succ_self m)
      exact ⟨m, Nat.lt_succ_self m, by omega, by omega⟩

private lemma exists_nwCell_fst_step_up {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t₀ : Fin (p + q - 1)} {k : ℕ}
    (hk : k < (nwCell s d hp hq t₀).1.val) :
    ∃ (m : ℕ) (hm : m < t₀.val),
      (nwCell s d hp hq ⟨m, by omega⟩).1.val = k ∧
      (nwCell s d hp hq ⟨m + 1, by omega⟩).1.val = k + 1 := by
  let f : ℕ → ℕ := fun m ↦
    if hm : m < p + q - 1 then (nwCell s d hp hq ⟨m, hm⟩).1.val else 0
  have hf0 : f 0 ≤ k := by simp [f, show 0 < p + q - 1 by omega]
  have hfM : k < f t₀.val := by simp [f, t₀.isLt, hk]
  have hfstep : ∀ m < t₀.val, f (m + 1) ≤ f m + 1 := fun m hm ↦ by
    simp only [f, show m + 1 < p + q - 1 by omega, show m < p + q - 1 by omega, ↓reduceDIte]
    exact (nwCell_step_bounds hp hq hs hd hmass ⟨m, by omega⟩).1.2
  obtain ⟨m, hm, hfm, hfm1⟩ := exists_step_up_of_lt hfstep hf0 hfM
  have hm1 : m < p + q - 1 := by omega
  have hm2 : m + 1 < p + q - 1 := by omega
  simp only [f, hm1, hm2, ↓reduceDIte] at hfm hfm1
  exact ⟨m, hm, hfm, hfm1⟩

private lemma exists_nwCell_snd_step_up {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) {t₀ : Fin (p + q - 1)} {k : ℕ}
    (hk : k < (nwCell s d hp hq t₀).2.val) :
    ∃ (m : ℕ) (hm : m < t₀.val),
      (nwCell s d hp hq ⟨m, by omega⟩).2.val = k ∧
      (nwCell s d hp hq ⟨m + 1, by omega⟩).2.val = k + 1 := by
  let f : ℕ → ℕ := fun m ↦
    if hm : m < p + q - 1 then (nwCell s d hp hq ⟨m, hm⟩).2.val else 0
  have hf0 : f 0 ≤ k := by simp [f, show 0 < p + q - 1 by omega]
  have hfM : k < f t₀.val := by simp [f, t₀.isLt, hk]
  have hfstep : ∀ m < t₀.val, f (m + 1) ≤ f m + 1 := fun m hm ↦ by
    simp only [f, show m + 1 < p + q - 1 by omega, show m < p + q - 1 by omega, ↓reduceDIte]
    exact (nwCell_step_bounds hp hq hs hd hmass ⟨m, by omega⟩).2.2
  obtain ⟨m, hm, hfm, hfm1⟩ := exists_step_up_of_lt hfstep hf0 hfM
  have hm1 : m < p + q - 1 := by omega
  have hm2 : m + 1 < p + q - 1 := by omega
  simp only [f, hm1, hm2, ↓reduceDIte] at hfm hfm1
  exact ⟨m, hm, hfm, hfm1⟩

/-- Every column `j : Fin q` is visited by `nwPath s d` for balanced nonnegative data. -/
theorem exists_mem_nwPath_col {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (j : Fin q) :
    ∃ i : Fin p, (i, j) ∈ nwPath s d := by
  have hq : 0 < q := j.pos
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.isLt) with hjeq | hjlt
  · refine ⟨⟨p - 1, by omega⟩, ?_⟩
    rw [show j = ⟨q - 1, by omega⟩ from Fin.ext hjeq]
    exact last_mem_nwPath hp hq hs hd hmass
  · have hlt : j.val < (nwCell s d hp hq ⟨p + q - 2, by omega⟩).2.val := by
      simpa [nwCell_last hp hq hs hd hmass] using hjlt
    obtain ⟨m, hm, hfm, _⟩ := exists_nwCell_snd_step_up hp hq hs hd hmass hlt
    refine ⟨(nwCell s d hp hq ⟨m, by omega⟩).1, ?_⟩
    rw [← Fin.ext hfm]; exact nwCell_mem_nwPath s d hp hq ⟨m, by omega⟩

/-- Every row `i : Fin p` is visited by `nwPath s d` for balanced nonnegative data. -/
theorem exists_mem_nwPath_row {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (hmass : ∑ i, s i = ∑ j, d j)
    (i : Fin p) :
    ∃ j : Fin q, (i, j) ∈ nwPath s d := by
  have hp : 0 < p := i.pos
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with hieq | hilt
  · refine ⟨⟨q - 1, by omega⟩, ?_⟩
    rw [show i = ⟨p - 1, by omega⟩ from Fin.ext hieq]
    exact last_mem_nwPath hp hq hs hd hmass
  · have hlt : i.val < (nwCell s d hp hq ⟨p + q - 2, by omega⟩).1.val := by
      simpa [nwCell_last hp hq hs hd hmass] using hilt
    obtain ⟨m, hm, hfm, _⟩ := exists_nwCell_fst_step_up hp hq hs hd hmass hlt
    refine ⟨(nwCell s d hp hq ⟨m, by omega⟩).2, ?_⟩
    rw [← Fin.ext hfm]; exact nwCell_mem_nwPath s d hp hq ⟨m, by omega⟩

/-! ### 3. Closed-form staircase characterization (`nwPathCharSet`) -/

/-- Structural property below the staircase: if `(i, j)` lies strictly below `nwPath s d`
in column `j`, then `TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d` cannot hold. -/
theorem not_prefixSum_le_of_below_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) {i : Fin p} {j : Fin q}
    (hbelow : ∀ t : Fin (p + q - 1), (nwCell s d hp hq t).2 = j → (nwCell s d hp hq t).1 < i) :
    ¬ TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d := by
  set t₀ : Fin (p + q - 1) := ⟨i.val + j.val, by omega⟩
  have hsum₀ : (nwCell s d hp hq t₀).1.val + (nwCell s d hp hq t₀).2.val = i.val + j.val :=
    nwCell_add_eq hp hq hs hd hmass t₀
  have hjlt₀ : j.val < (nwCell s d hp hq t₀).2.val := by
    obtain ⟨i', hi'⟩ := exists_mem_nwPath_col hp hs hd hmass j
    rw [nwPath_eq_range s d hp hq, Set.mem_range] at hi'
    obtain ⟨t', ht'⟩ := hi'
    have hi'lt : i'.val < i.val := by
      have := hbelow t' (congrArg Prod.snd ht')
      rwa [congrArg Prod.fst ht', Fin.lt_def] at this
    have ht'sum : t'.val = i'.val + j.val := by
      have h := nwCell_add_eq hp hq hs hd hmass t'; rw [ht'] at h; exact h.symm
    have ht'lt : t' < t₀ := by rw [Fin.lt_def]; dsimp [t₀]; omega
    have hjle : j ≤ (nwCell s d hp hq t₀).2 := by
      have hmono := nwCell_snd_monotone hp hq hs hd hmass ht'lt.le
      dsimp only at hmono; rwa [congrArg Prod.snd ht'] at hmono
    rcases eq_or_lt_of_le (Fin.le_def.mp hjle) with hjeq | hjlt
    · have hrow : (nwCell s d hp hq t₀).1.val < i.val :=
        Fin.lt_def.mp (hbelow t₀ (Fin.ext hjeq.symm))
      omega
    · exact hjlt
  obtain ⟨m, hm, hfm, _⟩ := exists_nwCell_snd_step_up hp hq hs hd hmass hjlt₀
  set tm : Fin (p + q - 2) := ⟨m, by omega⟩
  have hdir : nwMove s d tm = .right := by
    rcases hmv : nwMove s d tm with _ | _
    · have hdown := congrArg (fun x ↦ x.2.val) (nwCell_succ_of_down hp hq hs hd hmass hmv)
      dsimp [tm] at hdown; omega
    · rfl
  have hsum_m := nwCell_add_eq hp hq hs hd hmass ⟨m, by omega⟩
  have him : (nwCell s d hp hq ⟨m, by omega⟩).1.val < i.val := by dsimp [t₀] at hm hsum_m; omega
  rcases (nwMove_eq_right_iff hp hq hs hd hmass tm).mp hdir with hlt | heq
  · dsimp [tm] at hlt; rw [hfm] at hlt
    have hmono : TauCeti.prefixSum ((nwCell s d hp hq ⟨m, by omega⟩).1.val + 1) s ≤
        TauCeti.prefixSum i.val s := TauCeti.monotone_prefixSum (x := s) hs (by omega)
    linarith
  · dsimp [tm] at heq; omega

/-- Structural property above the staircase: if `(i, j)` lies strictly above `nwPath s d` in row
`i`, then `i.val + 1 < p`, `0 < j.val`, and
`TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s` cannot hold. -/
theorem not_prefixSum_lt_of_above_nwPath {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ k, 0 ≤ s k) (hd : ∀ l, 0 ≤ d l)
    (hmass : ∑ k, s k = ∑ l, d l) {i : Fin p} {j : Fin q}
    (habove : ∀ t : Fin (p + q - 1), (nwCell s d hp hq t).1 = i → (nwCell s d hp hq t).2 < j) :
    i.val + 1 < p ∧ 0 < j.val ∧
      ¬ TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s := by
  have hip : i.val + 1 < p := by
    by_contra hip
    have hieq : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hlast := habove ⟨p + q - 2, by omega⟩ (by rw [nwCell_last hp hq hs hd hmass, hieq])
    rw [nwCell_last hp hq hs hd hmass, Fin.lt_def] at hlast
    dsimp at hlast; have hjlt := j.isLt; omega
  obtain ⟨j', hj'⟩ := exists_mem_nwPath_row hq hs hd hmass i
  rw [nwPath_eq_range s d hp hq, Set.mem_range] at hj'
  obtain ⟨t', ht'⟩ := hj'
  have hj'lt : j'.val < j.val := by
    have := habove t' (congrArg Prod.fst ht'); rwa [congrArg Prod.snd ht', Fin.lt_def] at this
  have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le j'.val) hj'lt
  set t₀ : Fin (p + q - 1) := ⟨i.val + j.val, by omega⟩
  have hsum₀ : (nwCell s d hp hq t₀).1.val + (nwCell s d hp hq t₀).2.val = i.val + j.val :=
    nwCell_add_eq hp hq hs hd hmass t₀
  have hilt₀ : i.val < (nwCell s d hp hq t₀).1.val := by
    have ht'sum : t'.val = i.val + j'.val := by
      have h := nwCell_add_eq hp hq hs hd hmass t'; rw [ht'] at h; exact h.symm
    have ht'lt : t' < t₀ := by rw [Fin.lt_def]; dsimp [t₀]; omega
    have hile : i ≤ (nwCell s d hp hq t₀).1 := by
      have hmono := nwCell_fst_monotone hp hq hs hd hmass ht'lt.le
      dsimp only at hmono; rwa [congrArg Prod.fst ht'] at hmono
    rcases eq_or_lt_of_le (Fin.le_def.mp hile) with hieq | hilt
    · have hcol : (nwCell s d hp hq t₀).2.val < j.val :=
        Fin.lt_def.mp (habove t₀ (Fin.ext hieq.symm))
      omega
    · exact hilt
  obtain ⟨m, hm, hfm, _⟩ := exists_nwCell_fst_step_up hp hq hs hd hmass hilt₀
  set tm : Fin (p + q - 2) := ⟨m, by omega⟩
  have hdir : nwMove s d tm = .down := by
    rcases hmv : nwMove s d tm with _ | _
    · rfl
    · have hright := congrArg (fun x ↦ x.1.val) (nwCell_succ_of_right hp hq hs hd hmass hmv)
      dsimp [tm] at hright; omega
  have hsum_m := nwCell_add_eq hp hq hs hd hmass ⟨m, by omega⟩
  have hjm : (nwCell s d hp hq ⟨m, by omega⟩).2.val < j.val := by dsimp [t₀] at hm hsum_m; omega
  have hdown := ((nwMove_eq_down_iff hp hq hs hd hmass tm).mp hdir).2
  dsimp [tm] at hdown; rw [hfm] at hdown
  have hmono : TauCeti.prefixSum ((nwCell s d hp hq ⟨m, by omega⟩).2.val + 1) d ≤
      TauCeti.prefixSum j.val d := TauCeti.monotone_prefixSum (x := d) hd (by omega)
  exact ⟨hip, hjpos, by linarith⟩

/-- Closed-form prefix-sum characterization set `ℬ` for the northwest-corner staircase path. -/
def nwPathCharSet {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) : Set (Fin p × Fin q) :=
  {ij |
    (TauCeti.prefixSum ij.1.val s ≤ TauCeti.prefixSum (ij.2.val + 1) d ∨ ij.1.val = 0) ∧
      (TauCeti.prefixSum ij.2.val d < TauCeti.prefixSum (ij.1.val + 1) s ∨
        ij.1.val + 1 = p ∨ ij.2.val = 0)}

/-- Unapplied definitional equation for `nwPathCharSet`. -/
lemma nwPathCharSet_def {p q : ℕ} (s : Fin p → ℝ) (d : Fin q → ℝ) :
    nwPathCharSet s d = {ij |
      (TauCeti.prefixSum ij.1.val s ≤ TauCeti.prefixSum (ij.2.val + 1) d ∨ ij.1.val = 0) ∧
        (TauCeti.prefixSum ij.2.val d < TauCeti.prefixSum (ij.1.val + 1) s ∨
          ij.1.val + 1 = p ∨ ij.2.val = 0)} := by
  ext ij; rfl

/-- Membership characterization for `nwPathCharSet`. -/
@[simp, grind =]
lemma mem_nwPathCharSet_iff {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ} {ij : Fin p × Fin q} :
    ij ∈ nwPathCharSet s d ↔
      (TauCeti.prefixSum ij.1.val s ≤ TauCeti.prefixSum (ij.2.val + 1) d ∨ ij.1.val = 0) ∧
        (TauCeti.prefixSum ij.2.val d < TauCeti.prefixSum (ij.1.val + 1) s ∨
          ij.1.val + 1 = p ∨ ij.2.val = 0) := Iff.rfl

/-- Exact equality `nwPath s d = nwPathCharSet s d` between the northwest-corner staircase path
and its closed-form prefix-sum characterization for balanced nonnegative data. -/
theorem nwPath_eq_nwPathCharSet {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) :
    nwPath s d = nwPathCharSet s d := by
  ext ⟨i, j⟩
  rw [mem_nwPathCharSet_iff]
  dsimp only
  constructor
  · intro hmem
    have hcell := (mem_nwPath_iff_nwCell_add hp hq hs hd hmass i j).mp hmem
    set t₀ : Fin (p + q - 1) := ⟨i.val + j.val, by omega⟩
    have h1 : TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d := by
      have := nwCell_prefixSum_row_le_col_succ hp hq hs hd hmass t₀
      rwa [hcell] at this
    refine ⟨Or.inl h1, ?_⟩
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · exact Or.inr (Or.inr hj0)
    · by_cases hip : i.val + 1 = p
      · exact Or.inr (Or.inl hip)
      · left
        have hip' : i.val + 1 < p := by omega
        set i' : Fin p := ⟨i.val + 1, hip'⟩
        set j' : Fin q := ⟨j.val - 1, by omega⟩
        have hbelow : ∀ t : Fin (p + q - 1),
            (nwCell s d hp hq t).2 = j' → (nwCell s d hp hq t).1 < i' := by
          intro t htj'
          have ht₀_row : (nwCell s d hp hq t₀).1.val = i.val := congrArg (fun x ↦ x.1.val) hcell
          have ht₀_col : (nwCell s d hp hq t₀).2.val = j.val := congrArg (fun x ↦ x.2.val) hcell
          have hlt_t₀ : t < t₀ := by
            by_contra hge
            push Not at hge
            have hjmono : (nwCell s d hp hq t₀).2 ≤ (nwCell s d hp hq t).2 :=
              nwCell_snd_monotone hp hq hs hd hmass hge
            rw [htj', Fin.le_def] at hjmono
            dsimp [j'] at hjmono
            omega
          have himono : (nwCell s d hp hq t).1.val ≤ (nwCell s d hp hq t₀).1.val :=
            Fin.le_def.mp (nwCell_fst_monotone hp hq hs hd hmass hlt_t₀.le)
          rw [Fin.lt_def]; dsimp [i']; omega
        have hnotle := not_prefixSum_le_of_below_nwPath hp hq hs hd hmass hbelow
        dsimp [i', j'] at hnotle
        rw [show j.val - 1 + 1 = j.val by omega] at hnotle
        exact not_le.mp hnotle
  · rintro ⟨h1, h2⟩
    by_contra hnotmem
    rw [mem_nwPath_iff_nwCell_add hp hq hs hd hmass i j] at hnotmem
    set t₀ : Fin (p + q - 1) := ⟨i.val + j.val, by omega⟩
    have hsum₀ : (nwCell s d hp hq t₀).1.val + (nwCell s d hp hq t₀).2.val = i.val + j.val :=
      nwCell_add_eq hp hq hs hd hmass t₀
    have hne : (nwCell s d hp hq t₀).1.val ≠ i.val := by
      intro heq
      apply hnotmem
      ext
      · exact heq
      · dsimp; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbelow : ∀ t : Fin (p + q - 1),
          (nwCell s d hp hq t).2 = j → (nwCell s d hp hq t).1 < i := by
        intro t htj
        have hlt_t₀ : t < t₀ := by
          by_contra hge
          push Not at hge
          have hjmono : (nwCell s d hp hq t₀).2.val ≤ (nwCell s d hp hq t).2.val :=
            Fin.le_def.mp (nwCell_snd_monotone hp hq hs hd hmass hge)
          rw [htj] at hjmono
          omega
        exact lt_of_le_of_lt (nwCell_fst_monotone hp hq hs hd hmass hlt_t₀.le) hlt
      have hnotle := not_prefixSum_le_of_below_nwPath hp hq hs hd hmass hbelow
      rcases h1 with hle | hi0
      · exact hnotle hle
      · omega
    · have habove : ∀ t : Fin (p + q - 1),
          (nwCell s d hp hq t).1 = i → (nwCell s d hp hq t).2 < j := by
        intro t hti
        have hlt_t₀ : t < t₀ := by
          by_contra hge
          push Not at hge
          have himono : (nwCell s d hp hq t₀).1 ≤ (nwCell s d hp hq t).1 :=
            nwCell_fst_monotone hp hq hs hd hmass hge
          rw [hti, Fin.le_def] at himono
          omega
        have hjlt₀ : (nwCell s d hp hq t₀).2 < j := by
          rw [Fin.lt_def]; omega
        exact lt_of_le_of_lt (nwCell_snd_monotone hp hq hs hd hmass hlt_t₀.le) hjlt₀
      obtain ⟨hip, hjpos, hnotlt⟩ := not_prefixSum_lt_of_above_nwPath hp hq hs hd hmass habove
      rcases h2 with hlt | hip_eq | hj0
      · exact hnotlt hlt
      · omega
      · omega

/-- Pointwise membership equivalence for `nwPath s d` via prefix sums. -/
theorem mem_nwPath_iff_char {p q : ℕ} {s : Fin p → ℝ} {d : Fin q → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (hmass : ∑ i, s i = ∑ j, d j) (i : Fin p) (j : Fin q) :
    (i, j) ∈ nwPath s d ↔
      (TauCeti.prefixSum i.val s ≤ TauCeti.prefixSum (j.val + 1) d ∨ i.val = 0) ∧
        (TauCeti.prefixSum j.val d < TauCeti.prefixSum (i.val + 1) s ∨
          i.val + 1 = p ∨ j.val = 0) := by
  rw [nwPath_eq_nwPathCharSet hp hq hs hd hmass, mem_nwPathCharSet_iff]

end Papers.arxiv_2602_15151
