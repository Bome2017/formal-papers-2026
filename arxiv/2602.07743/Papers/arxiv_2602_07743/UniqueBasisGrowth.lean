module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Jie Wang, "Note on unique
   representation bases", arXiv:2602.07743, https://arxiv.org/abs/2602.07743, DOI:
   https://doi.org/10.1016/j.disc.2026.115243. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07743.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2602_07743.InductiveSteps

/-!
# Inductive Construction and Main Growth Theorem for Unique Representation Bases

This module completes the proof of Theorem 1 from Section 2 of Yuchen Ding and Jie Wang,
*Note on unique representation bases*
(`Ding-Wang-unique-basis.tex`, `arXiv:2602.07743`, lines 264–393)
together with its main corollaries on $\mathscr{A}$, $c_{\mathscr{A}}$, and the problems of
Chen and Nathanson:

1. **Coherent inductive tower**: for every $\varepsilon \in (0, 1)$, starting from
   $A_1 = \{-1, 1\}$ and $x_1 = 1$, iterating `exists_even_basis_step` and
   `exists_odd_basis_step` constructs a nested chain of finite additive Sidon sets
   $A_1 \subseteq A_2 \subseteq \cdots$ avoiding $0$ (`approxBasisSeq`) and a strictly increasing
   sequence of positive integer radii $x_1 < x_2 < \cdots$ (`approxRadiusSeq`) satisfying
   properties I–IV.
2. **Union basis and frequent growth**: the infinite union
   $A = \bigcup_{h=1}^\infty A_h$ (`approxBasis`) is a unique representation basis for $\mathbb{Z}$
   belonging to $\mathscr{A}$ with $c_A \ge 1 - \varepsilon$, yielding
   `exists_isUniqueRepBasis_frequently_ge` for every $\varepsilon > 0$.
3. **Theorem 1 and corollaries**: letting $\varepsilon \to 0^+$ establishes $c_{\mathscr{A}} \ge 1$
   (`one_le_supGrowthConst`), nonemptiness of $\mathscr{A}$, $c_{\mathscr{A}} \in [1, \sqrt{2}]$,
   an affirmative answer to Chen's problem (`chenProblem2_holds`), and a negative answer to
   Nathanson's problem (`not_nathansonProblem1`).

All declarations live inside `namespace Papers.arxiv_2602_07743`.

## Main declarations

* `approxBasisSeq`, `approxBasisSeq_zero`, `approxBasisSeq_one`, `approxBasisSeq_mono`,
  `isAddSidon_approxBasisSeq`, `repCount_approxBasisSeq_two_mul`,
  `approxBasisSeq_symmIntervalCount_ge`, `zero_notMem_approxBasisSeq`: nested Sidon chain and
  inductive properties I–IV.
* `approxRadiusSeq`, `approxRadiusSeq_zero`, `approxRadiusSeq_one`, `approxRadiusSeq_strictMono`:
  strictly increasing sequence of growth radii $x_h$.
* `approxBasis`, `approxBasis_def`, `mem_approxBasis_iff`, `approxBasisSeq_subset_approxBasis`,
  `zero_notMem_approxBasis`, `isAddSidon_approxBasis`, `isUniqueRepBasis_approxBasis`,
  `approxBasis_frequently_ge`, `approxBasis_mem_denseUniqueRepBases`,
  `one_sub_le_growthConst_approxBasis`: limit basis $A = \bigcup_h A_h \in \mathscr{A}$ and growth
  constant lower bound.
* `exists_isUniqueRepBasis_frequently_ge`: arbitrarily close $1 - \varepsilon$ frequent growth
  bases.
* `one_le_supGrowthConst`: Theorem 1 ($c_{\mathscr{A}} \ge 1$).
* `denseUniqueRepBases_nonempty`, `supGrowthConst_mem_Icc`, `chenProblem2_holds`,
  `not_nathansonProblem1`: nonemptiness of $\mathscr{A}$, sharp interval for $c_{\mathscr{A}}$,
  and resolutions of Chen's Problem 2 and Nathanson's Problem 1.

## Source correspondence

* `Ding-Wang-unique-basis.tex`, Section 2 (lines 265–392):
  `approxBasisSeq`, `approxRadiusSeq`, `approxBasis`, properties I–IV,
  `exists_isUniqueRepBasis_frequently_ge`, and `one_le_supGrowthConst`.
* `Ding-Wang-unique-basis.tex`, Section 1 (`\label{problem1}`, lines 157–168):
  `denseUniqueRepBases_nonempty`, `supGrowthConst_mem_Icc`,
  `chenProblem2_holds`, `not_nathansonProblem1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07743

open Filter Finset
open scoped Topology

/-! ### 1. Coherent inductive tower construction -/

section Tower

private def TowerInv (ε : ℝ) (k : ℕ) (st : Finset ℤ × Finset ℤ × ℕ) : Prop :=
  st.1 ⊆ st.2.1 ∧
    Set.IsAddSidon (st.1 : Set ℤ) ∧
    Set.IsAddSidon (st.2.1 : Set ℤ) ∧
    (0 : ℤ) ∉ st.1 ∧
    (0 : ℤ) ∉ st.2.1 ∧
    st.1.Nonempty ∧
    (∀ n : ℤ, n.natAbs ≤ k → repCount (st.1 : Set ℤ) n = 1) ∧
    (∀ n : ℤ, n.natAbs ≤ k + 1 → repCount (st.2.1 : Set ℤ) n = 1) ∧
    0 < st.2.2 ∧
    (1 - ε) * Real.sqrt (st.2.2 : ℝ) ≤ (symmIntervalCount (st.1 : Set ℤ) (st.2.2 : ℝ) : ℝ)

private lemma towerInv_subset {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : st.1 ⊆ st.2.1 :=
  h.1

private lemma towerInv_sidon_odd {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : Set.IsAddSidon (st.1 : Set ℤ) :=
  h.2.1

private lemma towerInv_sidon_even {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : Set.IsAddSidon (st.2.1 : Set ℤ) :=
  h.2.2.1

private lemma towerInv_zero_odd {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : (0 : ℤ) ∉ st.1 :=
  h.2.2.2.1

private lemma towerInv_zero_even {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : (0 : ℤ) ∉ st.2.1 :=
  h.2.2.2.2.1

private lemma towerInv_nonempty_odd {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : st.1.Nonempty :=
  h.2.2.2.2.2.1

private lemma towerInv_rep_even {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) {n : ℤ} (hn : n.natAbs ≤ k + 1) :
    repCount (st.2.1 : Set ℤ) n = 1 :=
  h.2.2.2.2.2.2.2.1 n hn

private lemma towerInv_radius_pos {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) : 0 < st.2.2 :=
  h.2.2.2.2.2.2.2.2.1

private lemma towerInv_growth {ε : ℝ} {k : ℕ} {st : Finset ℤ × Finset ℤ × ℕ}
    (h : TowerInv ε k st) :
    (1 - ε) * Real.sqrt (st.2.2 : ℝ) ≤ (symmIntervalCount (st.1 : Set ℤ) (st.2.2 : ℝ) : ℝ) :=
  h.2.2.2.2.2.2.2.2.2

private noncomputable def baseTowerState (ε : ℝ) (hε0 : 0 < ε) :
    {st : Finset ℤ × Finset ℤ × ℕ // TowerInv ε 0 st} := by
  classical
  let A₁ : Finset ℤ := {-1, 1}
  have hA₁_sidon : Set.IsAddSidon (A₁ : Set ℤ) := by
    simpa [A₁] using isAddSidon_pair_neg_one_one
  have hA₁_zero : (0 : ℤ) ∉ A₁ := by decide
  have hA₁_ne : A₁.Nonempty := ⟨1, by decide⟩
  have hA₁_rep0 : ∀ n : ℤ, n.natAbs ≤ 0 → repCount (A₁ : Set ℤ) n = 1 := by
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    rw [repCount_coe_finset, ← Nat.cast_one, Nat.cast_inj]
    decide
  have hA₁_rep_lt : ∀ n : ℤ, n.natAbs < 1 → repCount (A₁ : Set ℤ) n = 1 :=
    fun n hn ↦ hA₁_rep0 n (Nat.lt_succ_iff.mp hn)
  have hex := exists_even_basis_step hA₁_sidon hA₁_zero hA₁_ne hA₁_rep_lt
  let A₂ : Finset ℤ := hex.choose
  have hspec := hex.choose_spec
  have hA₁_bnd : ∀ a ∈ A₁, -((1 : ℕ) : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) ≤ ((1 : ℕ) : ℝ) := by
    intro a ha
    simp only [A₁, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num
  have hcount : (symmIntervalCount (A₁ : Set ℤ) ((1 : ℕ) : ℝ) : ℝ) = (#A₁ : ℝ) := by
    rw [card_symmIntervalCount_of_coe_finset A₁ hA₁_bnd]
  have hcardA₁ : #A₁ = 2 := by decide
  have hgrowth : (1 - ε) * Real.sqrt ((1 : ℕ) : ℝ) ≤
      (symmIntervalCount (A₁ : Set ℤ) ((1 : ℕ) : ℝ) : ℝ) := by
    rw [hcount, hcardA₁]
    norm_num
    linarith
  exact ⟨(A₁, A₂, 1), hspec.1, hA₁_sidon, hspec.2.1, hA₁_zero, hspec.2.2.1, hA₁_ne,
    hA₁_rep0, hspec.2.2.2, zero_lt_one, hgrowth⟩

private noncomputable def nextTowerState (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ)
    (cur : {st : Finset ℤ × Finset ℤ × ℕ // TowerInv ε k st}) :
    {st : Finset ℤ × Finset ℤ × ℕ //
      TowerInv ε (k + 1) st ∧ cur.1.2.1 ⊆ st.1 ∧ cur.1.2.2 < st.2.2} := by
  classical
  have hinv := cur.2
  let Aeven : Finset ℤ := cur.1.2.1
  let x : ℕ := cur.1.2.2
  have hAeven_ne : Aeven.Nonempty := (towerInv_nonempty_odd hinv).mono (towerInv_subset hinv)
  have hexOdd :=
    exists_odd_basis_step (x := x) (towerInv_sidon_even hinv) (towerInv_zero_even hinv)
      hAeven_ne hε0 hε1
  let Aodd' : Finset ℤ := hexOdd.choose
  let x' : ℕ := hexOdd.choose_spec.choose
  have hOdd := hexOdd.choose_spec.choose_spec
  have hOdd_ne : Aodd'.Nonempty := hAeven_ne.mono hOdd.1
  have hOdd_rep : ∀ n : ℤ, n.natAbs ≤ k + 1 → repCount (Aodd' : Set ℤ) n = 1 :=
    fun n hn ↦ repCount_eq_one_of_subset_of_isAddSidon hOdd.1 hOdd.2.2.1
      (towerInv_rep_even hinv hn)
  have hOdd_rep_lt : ∀ n : ℤ, n.natAbs < k + 2 → repCount (Aodd' : Set ℤ) n = 1 :=
    fun n hn ↦ hOdd_rep n (Nat.lt_succ_iff.mp hn)
  have hexEven := exists_even_basis_step hOdd.2.2.1 hOdd.2.2.2.1 hOdd_ne hOdd_rep_lt
  let Aeven' : Finset ℤ := hexEven.choose
  have hEven := hexEven.choose_spec
  have hx'_pos : 0 < x' := lt_of_le_of_lt (Nat.zero_le x) hOdd.2.1
  exact ⟨(Aodd', Aeven', x'),
    ⟨hEven.1, hOdd.2.2.1, hEven.2.1, hOdd.2.2.2.1, hEven.2.2.1, hOdd_ne,
      hOdd_rep, hEven.2.2.2, hx'_pos, hOdd.2.2.2.2⟩,
    hOdd.1, hOdd.2.1⟩

private noncomputable def towerRec (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (k : ℕ) → {st : Finset ℤ × Finset ℤ × ℕ // TowerInv ε k st}
  | 0 => baseTowerState ε hε0
  | k + 1 =>
    let nxt := nextTowerState ε hε0 hε1 k (towerRec ε hε0 hε1 k)
    ⟨nxt.1, nxt.2.1⟩

private noncomputable def towerState (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    Finset ℤ × Finset ℤ × ℕ :=
  (towerRec ε hε0 hε1 k).1

private lemma towerState_step (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    (towerState ε hε0 hε1 k).2.1 ⊆ (towerState ε hε0 hε1 (k + 1)).1 ∧
      (towerState ε hε0 hε1 k).2.2 < (towerState ε hε0 hε1 (k + 1)).2.2 :=
  (nextTowerState ε hε0 hε1 k (towerRec ε hε0 hε1 k)).2.2

/-- The $h$-th finite set $A_h \subset \mathbb{Z}$ in the inductive construction for parameter
$\varepsilon \in (0, 1)$, indexed so that $A_1 = \{-1, 1\}$ and $A_{2k+1}, A_{2k+2}$ arise from
the odd and even extension steps at stage $k$. Outside $(0, 1)$ it defaults to `∅`. -/
noncomputable def approxBasisSeq (h : ℕ) (ε : ℝ) : Finset ℤ :=
  if hε : 0 < ε ∧ ε < 1 then
    match h with
    | 0 => {-1, 1}
    | n + 1 =>
      if n % 2 = 0 then (towerState ε hε.1 hε.2 (n / 2)).1
      else (towerState ε hε.1 hε.2 (n / 2)).2.1
  else ∅

/-- The $h$-th radius $x_h \in \mathbb{N}$ in the inductive construction for parameter
$\varepsilon \in (0, 1)$, with $x_0 = 0$ and $x_1 = 1$. Outside $(0, 1)$ it defaults to `h`. -/
noncomputable def approxRadiusSeq (h : ℕ) (ε : ℝ) : ℕ :=
  if hε : 0 < ε ∧ ε < 1 then
    match h with
    | 0 => 0
    | k + 1 => (towerState ε hε.1 hε.2 k).2.2
  else h

private lemma approxBasisSeq_two_mul_add_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    approxBasisSeq (2 * k + 1) ε = (towerState ε hε0 hε1 k).1 := by
  have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  dsimp only [approxBasisSeq]
  rw [dite_eq_left hε, ite_eq_left hmod, hdiv]

private lemma approxBasisSeq_two_mul_add_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    approxBasisSeq (2 * k + 2) ε = (towerState ε hε0 hε1 k).2.1 := by
  have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  dsimp only [approxBasisSeq]
  rw [dite_eq_left hε, ite_eq_right hmod, hdiv]

private lemma approxBasisSeq_subset_succ {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : ℕ) :
    approxBasisSeq h ε ⊆ approxBasisSeq (h + 1) ε := by
  rcases h with _ | n
  · rw [show (0 + 1 : ℕ) = 2 * 0 + 1 by rfl, approxBasisSeq_two_mul_add_one hε0 hε1 0]
    have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
    dsimp only [approxBasisSeq]
    rw [dite_eq_left hε]
    rfl
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      rw [approxBasisSeq_two_mul_add_one hε0 hε1 k, approxBasisSeq_two_mul_add_two hε0 hε1 k]
      exact towerInv_subset (towerRec ε hε0 hε1 k).2
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega]
      rw [approxBasisSeq_two_mul_add_two hε0 hε1 k, approxBasisSeq_two_mul_add_one hε0 hε1 (k + 1)]
      exact (towerState_step ε hε0 hε1 k).1

/-- Zeroth set equality: `approxBasisSeq 0 ε = {-1, 1}` for `0 < ε < 1`. -/
theorem approxBasisSeq_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    approxBasisSeq 0 ε = ({-1, 1} : Finset ℤ) := by
  dsimp only [approxBasisSeq]
  rw [dite_eq_left ⟨hε0, hε1⟩]

/-- Base set equality: `approxBasisSeq 1 ε = {-1, 1}` for `0 < ε < 1`. -/
theorem approxBasisSeq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    approxBasisSeq 1 ε = ({-1, 1} : Finset ℤ) := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, approxBasisSeq_two_mul_add_one hε0 hε1 0]
  rfl

/-- Zeroth radius equality: `approxRadiusSeq 0 ε = 0` for `0 < ε < 1`. -/
theorem approxRadiusSeq_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    approxRadiusSeq 0 ε = 0 := by
  dsimp only [approxRadiusSeq]
  rw [dite_eq_left ⟨hε0, hε1⟩]

/-- Base radius equality: `approxRadiusSeq 1 ε = 1` for `0 < ε < 1`. -/
theorem approxRadiusSeq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    approxRadiusSeq 1 ε = 1 := by
  dsimp only [approxRadiusSeq]
  rw [dite_eq_left ⟨hε0, hε1⟩]
  rfl

/-- Monotonicity of `approxBasisSeq`: `i ≤ j` implies `approxBasisSeq i ε ⊆ approxBasisSeq j ε`. -/
theorem approxBasisSeq_mono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Monotone (fun h ↦ approxBasisSeq h ε) := by
  intro i j hij
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (approxBasisSeq_subset_succ hε0 hε1 _)

/-- Strict monotonicity of the radius sequence `approxRadiusSeq · ε` for `0 < ε < 1`. -/
theorem approxRadiusSeq_strictMono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMono (fun h ↦ approxRadiusSeq h ε) := by
  have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
  refine strictMono_nat_of_lt_succ fun h ↦ ?_
  dsimp only [approxRadiusSeq]
  rw [dite_eq_left hε, dite_eq_left hε]
  rcases h with _ | k
  · exact towerInv_radius_pos (towerRec ε hε0 hε1 0).2
  · exact (towerState_step ε hε0 hε1 k).2

/-- Inductive property I: every finite set `approxBasisSeq h ε` is an additive Sidon set. -/
theorem isAddSidon_approxBasisSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : ℕ) :
    Set.IsAddSidon ((approxBasisSeq h ε : Finset ℤ) : Set ℤ) := by
  rcases h with _ | n
  · rw [approxBasisSeq_zero hε0 hε1, Finset.coe_insert, Finset.coe_singleton]
    exact isAddSidon_pair_neg_one_one
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, approxBasisSeq_two_mul_add_one hε0 hε1 k]
      exact towerInv_sidon_odd (towerRec ε hε0 hε1 k).2
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, approxBasisSeq_two_mul_add_two hε0 hε1 k]
      exact towerInv_sidon_even (towerRec ε hε0 hε1 k).2

/-- Inductive property II: for every `1 ≤ h` and `|n| ≤ h`, `approxBasisSeq (2 * h) ε` represents
`n` uniquely. -/
theorem repCount_approxBasisSeq_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {h : ℕ} (hh : 1 ≤ h)
    {n : ℤ} (hn : n.natAbs ≤ h) :
    repCount ((approxBasisSeq (2 * h) ε : Finset ℤ) : Set ℤ) n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, approxBasisSeq_two_mul_add_two hε0 hε1 k]
  exact towerInv_rep_even (towerRec ε hε0 hε1 k).2 hn

/-- Inductive property III: for every `1 ≤ h`, `approxBasisSeq (2 * h - 1) ε` satisfies the growth
lower bound at `approxRadiusSeq h ε`. -/
theorem approxBasisSeq_symmIntervalCount_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {h : ℕ} (hh : 1 ≤ h) :
    (1 - ε) * Real.sqrt (approxRadiusSeq h ε : ℝ) ≤
      (symmIntervalCount ((approxBasisSeq (2 * h - 1) ε : Finset ℤ) : Set ℤ)
        (approxRadiusSeq h ε : ℝ) : ℝ) := by
  have hε : 0 < ε ∧ ε < 1 := ⟨hε0, hε1⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, approxBasisSeq_two_mul_add_one hε0 hε1 k]
  dsimp only [approxRadiusSeq]
  rw [dite_eq_left hε]
  exact towerInv_growth (towerRec ε hε0 hε1 k).2

/-- Inductive property IV: `0 ∉ approxBasisSeq h ε` for all `h : ℕ`. -/
theorem zero_notMem_approxBasisSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : ℕ) :
    (0 : ℤ) ∉ approxBasisSeq h ε := by
  rcases h with _ | n
  · rw [approxBasisSeq_zero hε0 hε1]
    decide
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, approxBasisSeq_two_mul_add_one hε0 hε1 k]
      exact towerInv_zero_odd (towerRec ε hε0 hε1 k).2
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, approxBasisSeq_two_mul_add_two hε0 hε1 k]
      exact towerInv_zero_even (towerRec ε hε0 hε1 k).2

end Tower

/-! ### 2. Union basis `A`, Theorem 1 (`c_A ≥ 1`), and corollaries -/

section MainTheorem

/-- The limit integer set $A = \bigcup_{h=1}^\infty A_h$ associated with parameter $\varepsilon$. -/
@[expose] noncomputable def approxBasis (ε : ℝ) : Set ℤ :=
  ⋃ h : ℕ, ((approxBasisSeq h ε : Finset ℤ) : Set ℤ)

/-- Definitional unfolding of `approxBasis`. -/
theorem approxBasis_def (ε : ℝ) :
    approxBasis ε = ⋃ h : ℕ, ((approxBasisSeq h ε : Finset ℤ) : Set ℤ) :=
  rfl

/-- Membership characterization for `approxBasis`. -/
@[simp, grind =]
theorem mem_approxBasis_iff {ε : ℝ} {a : ℤ} :
    a ∈ approxBasis ε ↔ ∃ h : ℕ, a ∈ approxBasisSeq h ε := by
  rw [approxBasis_def, Set.mem_iUnion]
  simp only [Finset.mem_coe]

/-- Inclusion of each inductive finite approximation into `approxBasis ε`. -/
theorem approxBasisSeq_subset_approxBasis (ε : ℝ) (h : ℕ) :
    ((approxBasisSeq h ε : Finset ℤ) : Set ℤ) ⊆ approxBasis ε := by
  intro a ha
  rw [approxBasis_def]
  exact Set.mem_iUnion.mpr ⟨h, ha⟩

/-- The limit set `approxBasis ε` avoids `0` for `0 < ε < 1`. -/
theorem zero_notMem_approxBasis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (0 : ℤ) ∉ approxBasis ε := by
  rw [mem_approxBasis_iff]
  rintro ⟨h, h0⟩
  exact zero_notMem_approxBasisSeq hε0 hε1 h h0

/-- The limit set `approxBasis ε` is an additive Sidon set for `0 < ε < 1`. -/
theorem isAddSidon_approxBasis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (approxBasis ε).IsAddSidon := by
  rw [Set.isAddSidon_iff]
  intro y₁ hy₁ y₂ hy₂ z₁ hz₁ z₂ hz₂ hsum
  rw [mem_approxBasis_iff] at hy₁ hy₂ hz₁ hz₂
  rcases hy₁ with ⟨h₁, hy₁⟩
  rcases hy₂ with ⟨h₂, hy₂⟩
  rcases hz₁ with ⟨h₃, hz₁⟩
  rcases hz₂ with ⟨h₄, hz₂⟩
  let H : ℕ := max (max h₁ h₂) (max h₃ h₄)
  have hmono := approxBasisSeq_mono hε0 hε1
  have hy₁H : y₁ ∈ approxBasisSeq H ε := hmono ((le_max_left _ _).trans (le_max_left _ _)) hy₁
  have hy₂H : y₂ ∈ approxBasisSeq H ε := hmono ((le_max_right _ _).trans (le_max_left _ _)) hy₂
  have hz₁H : z₁ ∈ approxBasisSeq H ε := hmono ((le_max_left _ _).trans (le_max_right _ _)) hz₁
  have hz₂H : z₂ ∈ approxBasisSeq H ε := hmono ((le_max_right _ _).trans (le_max_right _ _)) hz₂
  exact isAddSidon_approxBasisSeq hε0 hε1 H hy₁H hy₂H hz₁H hz₂H hsum

/-- The limit set `approxBasis ε` is a unique representation basis for `ℤ` whenever
`0 < ε < 1`. -/
theorem isUniqueRepBasis_approxBasis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsUniqueRepBasis (approxBasis ε) := by
  rw [isUniqueRepBasis_iff]
  intro n
  have hSid := isAddSidon_approxBasis hε0 hε1
  refine le_antisymm (repCount_le_one_of_isAddSidon hSid n) ?_
  let h : ℕ := max 1 n.natAbs
  have h1 : 1 ≤ h := le_max_left _ _
  have hn : n.natAbs ≤ h := le_max_right _ _
  have hrep : repCount ((approxBasisSeq (2 * h) ε : Finset ℤ) : Set ℤ) n = 1 :=
    repCount_approxBasisSeq_two_mul hε0 hε1 h1 hn
  rw [← hrep]
  exact repCount_mono (approxBasisSeq_subset_approxBasis ε (2 * h)) n

/-- For `0 < ε < 1`, `approxBasis ε` satisfies `(1 - ε) * √x ≤ symmIntervalCount A x` for
infinitely many `x : ℕ`. -/
theorem approxBasis_frequently_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ᶠ x : ℕ in Filter.atTop,
      (1 - ε) * Real.sqrt x ≤ (symmIntervalCount (approxBasis ε) (x : ℝ) : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  let h : ℕ := max 1 N
  have hh1 : 1 ≤ h := le_max_left _ _
  have hNh : N ≤ approxRadiusSeq h ε :=
    (le_max_right 1 N).trans ((approxRadiusSeq_strictMono hε0 hε1).id_le h)
  refine ⟨approxRadiusSeq h ε, hNh, ?_⟩
  have hstep := approxBasisSeq_symmIntervalCount_ge hε0 hε1 hh1
  have hmono :
      (symmIntervalCount ((approxBasisSeq (2 * h - 1) ε : Finset ℤ) : Set ℤ)
        (approxRadiusSeq h ε : ℝ) : ℝ) ≤
        (symmIntervalCount (approxBasis ε) (approxRadiusSeq h ε : ℝ) : ℝ) := by
    exact_mod_cast symmIntervalCount_mono_set
      (approxBasisSeq_subset_approxBasis ε (2 * h - 1)) (approxRadiusSeq h ε : ℝ)
  exact hstep.trans hmono

/-- For `0 < ε < 1`, `approxBasis ε ∈ denseUniqueRepBases`. -/
theorem approxBasis_mem_denseUniqueRepBases {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    approxBasis ε ∈ denseUniqueRepBases := by
  rw [mem_denseUniqueRepBases_iff_le]
  exact ⟨isUniqueRepBasis_approxBasis hε0 hε1, 1 - ε, sub_pos.mpr hε1,
    approxBasis_frequently_ge hε0 hε1⟩

/-- For `0 < ε < 1`, the growth constant of `approxBasis ε` is at least `1 - ε`. -/
theorem one_sub_le_growthConst_approxBasis {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ growthConst (approxBasis ε) :=
  le_growthConst_of_frequently_le (isAddSidon_approxBasis hε0 hε1)
    (approxBasis_frequently_ge hε0 hε1)

/-- For every `ε > 0`, there exists a unique representation basis `A ⊆ ℤ` such that
`(1 - ε) * √x ≤ symmIntervalCount A x` for infinitely many `x : ℕ`. -/
theorem exists_isUniqueRepBasis_frequently_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℤ, IsUniqueRepBasis A ∧
      ∃ᶠ x : ℕ in Filter.atTop,
        (1 - ε) * Real.sqrt x ≤ (symmIntervalCount A (x : ℝ) : ℝ) := by
  let δ : ℝ := min ε (1 / 2)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hδε : δ ≤ ε := min_le_left ε (1 / 2)
  refine ⟨approxBasis δ, isUniqueRepBasis_approxBasis hδ0 hδ1, ?_⟩
  refine (approxBasis_frequently_ge hδ0 hδ1).mono fun x hx ↦ ?_
  have hmul : (1 - ε) * Real.sqrt x ≤ (1 - δ) * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact hmul.trans hx

/-- Ding–Wang lower bound on the supremum growth constant of dense unique representation bases:
$c_{\mathscr{A}} \ge 1$. -/
theorem one_le_supGrowthConst : (1 : ℝ) ≤ supGrowthConst := by
  by_contra hlt
  have hsup_lt : supGrowthConst < 1 := lt_of_not_ge hlt
  let ε : ℝ := min ((1 - supGrowthConst) / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos (sub_pos.mpr hsup_lt)) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ (1 - supGrowthConst) / 2 := min_le_left _ _
  have hle1 : 1 - ε ≤ growthConst (approxBasis ε) := one_sub_le_growthConst_approxBasis hε0 hε1
  have hle2 : growthConst (approxBasis ε) ≤ supGrowthConst :=
    le_supGrowthConst (approxBasis_mem_denseUniqueRepBases hε0 hε1)
  linarith

/-- Nonemptiness of the dense unique representation basis family $\mathscr{A}$. -/
theorem denseUniqueRepBases_nonempty : denseUniqueRepBases.Nonempty :=
  ⟨approxBasis (1 / 2), approxBasis_mem_denseUniqueRepBases (by norm_num) (by norm_num)⟩

/-- Combined growth constant bounds: $c_{\mathscr{A}} \in [1, \sqrt{2}]$. -/
theorem supGrowthConst_mem_Icc : supGrowthConst ∈ Set.Icc (1 : ℝ) (Real.sqrt 2) :=
  ⟨one_le_supGrowthConst, supGrowthConst_le_sqrt_two⟩

/-- Affirmative resolution of Chen's frequent square-root growth problem: there exist `c > 0`
and a unique representation basis `A ⊆ ℤ` satisfying `c * √x ≤ symmIntervalCount A x` for
infinitely many `x : ℕ`. -/
theorem chenProblem2_holds : chenProblem2 := by
  rw [chenProblem2_def]
  obtain ⟨A, hA, hfreq⟩ := exists_isUniqueRepBasis_frequently_ge (ε := (1 / 2 : ℝ)) (by norm_num)
  refine ⟨1 / 2, by norm_num, A, hA, hfreq.mono fun x hx ↦ ?_⟩
  linarith

/-- Negative resolution of Nathanson's growth problem: there does not exist `θ < 1/2` such that
`symmIntervalCount A x ≤ x ^ θ` for every unique representation basis `A ⊆ ℤ` and all sufficiently
large `x`. -/
theorem not_nathansonProblem1 : ¬ nathansonProblem1 := by
  rw [nathansonProblem1_def]
  rintro ⟨θ, hθ, hAll⟩
  obtain ⟨A, hA, hfreq⟩ := exists_isUniqueRepBasis_frequently_ge (ε := (1 / 2 : ℝ)) (by norm_num)
  have hpow_tend : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 - θ))) Filter.atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (sub_pos.mpr hθ)
  have hpow_ev : ∀ᶠ x : ℝ in Filter.atTop, x ^ (θ - 1 / 2 : ℝ) < 1 / 2 := by
    have hlt := hpow_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    refine hlt.mono fun x hx ↦ ?_
    rwa [show (θ - 1 / 2 : ℝ) = -(1 / 2 - θ) by ring]
  have hevR : ∀ᶠ x : ℝ in Filter.atTop,
      1 ≤ x ∧ (symmIntervalCount A x : ℝ) ≤ x ^ θ ∧ x ^ (θ - 1 / 2 : ℝ) < 1 / 2 :=
    (Filter.eventually_ge_atTop (1 : ℝ)).and ((hAll A hA).and hpow_ev)
  have hevN : ∀ᶠ x : ℕ in Filter.atTop,
      1 ≤ (x : ℝ) ∧ (symmIntervalCount A (x : ℝ) : ℝ) ≤ (x : ℝ) ^ θ ∧
        (x : ℝ) ^ (θ - 1 / 2 : ℝ) < 1 / 2 :=
    tendsto_natCast_atTop_atTop.eventually hevR
  obtain ⟨x, ⟨hx1, hx_up, hx_lt⟩, hx_lo⟩ := (hevN.and_frequently hfreq).exists
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hhalf_pos : (0 : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos (1 / 2)
  have hle_pow : (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) ^ θ := by
    rw [← Real.sqrt_eq_rpow]
    linarith
  have hdiv : (1 / 2 : ℝ) ≤ (x : ℝ) ^ θ / (x : ℝ) ^ (1 / 2 : ℝ) :=
    (le_div_iff₀ hhalf_pos).mpr hle_pow
  rw [← Real.rpow_sub hxpos θ (1 / 2)] at hdiv
  linarith

end MainTheorem

end Papers.arxiv_2602_07743
