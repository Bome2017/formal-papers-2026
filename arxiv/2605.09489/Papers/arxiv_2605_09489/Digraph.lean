module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "$\mathit{SB}(3,n)$ has no
   Hamiltonian cycle when $n$ is even: a sign-of-permutation proof, with extension to all odd
   $m\equiv 3\pmod 4$", arXiv:2605.09489, https://arxiv.org/abs/2605.09489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Words.Necklace
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# The Shift-and-Save-or-Bump Digraph, FSR Reformulation, and Shift Factorization

This module formalizes the definitions, structural properties, feedback-shift-register (FSR)
reformulation, concrete small-order examples, and cyclic-shift factorization for Knuth's
shift-and-save-or-bump digraph $\mathit{SB}(m, n)$ over $\Sigma_m = \{0, \dots, m - 1\}$ under
standard Lean axioms:

1. **The digraph $\mathit{SB}(m, n)$**:
   the left cyclic rotation `shiftPerm m n` ($\sigma$) on words `Fin n → Fin m`, the outgoing
   arc targets `saveWord` and `bumpWord`, the directed graph `sbDigraph m n`, the characterization
   of self-loops as monochromatic words, in-degree and out-degree $2$ for $m \ge 2$ and $n \ge 1$,
   and the inclusion of `sbDigraph m n` into the $m$-ary de Bruijn digraph
   `deBruijnDigraph (Fin m) n` (which is an equality at $m = 2$).
2. **Choice sets, binary feedback functions, and the FSR reformulation**:
   prefix and suffix projections `wordPrefix` and `wordSuffix`, the bijection `choiceFeedbackEquiv`
   between choice sets $S \subseteq \Sigma_m^{n-1}$ and binary feedback functions
   $b : \Sigma_m^{n-1} \to \{0, 1\}$ ($b(y) = [y \notin S]$), the invertible FSR successor
   permutations `feedbackPerm b` and `choicePerm S` ($f_S$), uniqueness of the choice set for any
   directed $1$-factor (`existsUnique_choiceSet_of_isOneFactor`, `oneFactorEquivChoiceSet`), the
   FSR first-coordinate recurrence, the single-cycle characterization of Hamiltonian cycles in
   `sbDigraph m n`, diagonal self-loop pruning, non-Hamiltonicity of $\mathit{SB}(m, 2)$ for
   $m > 2$, and Knuth's Hamiltonian cycle in $\mathit{SB}(3, 3)$ via $|S| = 4$.
3. **The factorization $f_S = A_b \circ \sigma$**:
   the prefix-controlled fiber bump permutation `fiberBumpPerm b` ($A_b$), the identity
   `feedbackPerm b = fiberBumpPerm b * shiftPerm m n`, and the complete permutation-sign and cycle
   analysis of the smallest nontrivial benchmark $m = 3, n = 2$ with $S = \{(0)\}$.

## Main declarations

- `Papers.«arxiv-2605.09489».shiftPerm`, `Papers.«arxiv-2605.09489».saveWord`,
  `Papers.«arxiv-2605.09489».bumpWord`, `Papers.«arxiv-2605.09489».sbDigraph`
- `Papers.«arxiv-2605.09489».sbDigraph_adj_self_iff`,
  `Papers.«arxiv-2605.09489».outDegree_sbDigraph`, `Papers.«arxiv-2605.09489».inDegree_sbDigraph`,
  `Papers.«arxiv-2605.09489».deBruijnDigraph_adj_of_sbDigraph_adj`,
  `Papers.«arxiv-2605.09489».sbDigraph_adj_iff_deBruijnDigraph_adj_two`
- `Papers.«arxiv-2605.09489».wordPrefix`, `Papers.«arxiv-2605.09489».wordSuffix`,
  `Papers.«arxiv-2605.09489».choiceFeedback`, `Papers.«arxiv-2605.09489».choiceSetOfFeedback`,
  `Papers.«arxiv-2605.09489».choiceFeedbackEquiv`
- `Papers.«arxiv-2605.09489».feedbackPerm`, `Papers.«arxiv-2605.09489».choicePerm`,
  `Papers.«arxiv-2605.09489».existsUnique_choiceSet_of_isOneFactor`,
  `Papers.«arxiv-2605.09489».oneFactorEquivChoiceSet`,
  `Papers.«arxiv-2605.09489».oneFactorIsCycleOnEquivChoiceSet`,
  `Papers.«arxiv-2605.09489».card_isOneFactor_isCycleOn_eq_card_choiceSet`,
  `Papers.«arxiv-2605.09489».feedbackPerm_pow_apply_eq_seq`,
  `Papers.«arxiv-2605.09489».feedbackPerm_seq_add_val`
- `Papers.«arxiv-2605.09489».hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm`,
  `Papers.«arxiv-2605.09489».hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm`,
  `Papers.«arxiv-2605.09489».isCycleOn_univ_feedbackPerm_iff_orbitCount_eq_one`,
  `Papers.«arxiv-2605.09489».hasDirectedHamiltonCycle_sbDigraph_iff_exists_arrowWalk_isCycle`
- `Papers.«arxiv-2605.09489».const_notMem_of_isCycleOn_choicePerm`,
  `Papers.«arxiv-2605.09489».not_hasDirectedHamiltonCycle_sbDigraph_two`,
  `Papers.«arxiv-2605.09489».knuthChoiceSet33`,
  `Papers.«arxiv-2605.09489».map_firstCoord_orbit_knuthChoiceSet33`,
  `Papers.«arxiv-2605.09489».hasDirectedHamiltonCycle_sbDigraph_three_three`,
  `Papers.«arxiv-2605.09489».card_choiceSet_isCycleOn_three_three`,
  `Papers.«arxiv-2605.09489».card_isOneFactor_isCycleOn_three_three`,
  `Papers.«arxiv-2605.09489».card_choiceSet_isCycleOn_two_three`,
  `Papers.«arxiv-2605.09489».card_isOneFactor_isCycleOn_two_three`
- `Papers.«arxiv-2605.09489».fiberBumpPerm`,
  `Papers.«arxiv-2605.09489».feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm`,
  `Papers.«arxiv-2605.09489».choicePerm_eq_fiberBumpPerm_mul_shiftPerm`

## Source correspondence

Corresponds to Sections 1–3 of `ex224.tex` (`arXiv:2605.09489`):

- Section 1.1, Definition 1: `shiftPerm`, `saveWord`, `bumpWord`, `sbDigraph`,
  `sbDigraph_adj_self_iff`.
- Section 1.1, Ex. 223(a): `outDegree_sbDigraph`, `inDegree_sbDigraph`.
- Section 1.1, Ex. 223(b): `deBruijnDigraph_adj_of_sbDigraph_adj`,
  `sbDigraph_adj_iff_deBruijnDigraph_adj_two`.
- Section 1.1, Ex. 223(c): `not_hasDirectedHamiltonCycle_sbDigraph_two`.
- Section 1.1, Ex. 223(d), Ex. 223(f) ($m \in \{2, 3\}$), & Section 2, Example 3 (`\label{ex:n3}`):
  `knuthChoiceSet33`, `card_knuthChoiceSet33`, `isCycleOn_choicePerm_knuthChoiceSet33`,
  `map_firstCoord_orbit_knuthChoiceSet33`, `hasDirectedHamiltonCycle_sbDigraph_three_three`,
  `const_notMem_of_isCycleOn_choicePerm`, `card_choiceSet_isCycleOn_three_three`,
  `card_isOneFactor_isCycleOn_three_three`, `card_choiceSet_isCycleOn_two_three`,
  `card_isOneFactor_isCycleOn_two_three`.
- Section 1.1, Ex. 223(e): `existsUnique_choiceSet_of_isOneFactor`, `oneFactorEquivChoiceSet`,
  `oneFactorIsCycleOnEquivChoiceSet`, `card_isOneFactor_isCycleOn_eq_card_choiceSet`.
- Section 2, Eq. (1) (`\label{eq:fS}`) & FSR recurrence: `wordPrefix`, `wordSuffix`,
  `choiceFeedback`, `choiceSetOfFeedback`, `choiceFeedbackEquiv`, `feedbackPerm`, `choicePerm`,
  `feedbackPerm_pow_apply_eq_seq`, `feedbackPerm_seq_add_val`.
- Section 2, Proposition 2 (`\label{prop:reform}`):
  `hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm`,
  `hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm`,
  `isCycleOn_univ_feedbackPerm_iff_orbitCount_eq_one`,
  `hasDirectedHamiltonCycle_sbDigraph_iff_exists_arrowWalk_isCycle`.
- Section 3, Definition 4 (`\label{def:Asigma}`): `shiftPerm`, `fiberBumpPerm`.
- Section 3, Lemma 5 (`\label{lem:factor}`): `feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm`,
  `choicePerm_eq_fiberBumpPerm_mul_shiftPerm`, `coe_choicePerm_eq_comp`.
- Section 3, Example 6 (`\label{ex:n2}`): `exampleChoiceSet32`, `sign_shiftPerm_three_two`,
  `sign_fiberBumpPerm_exampleChoiceSet32`, `sign_choicePerm_exampleChoiceSet32`,
  `choicePerm_exampleChoiceSet32_zero`, `minimalPeriod_choicePerm_exampleChoiceSet32`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09489

open Finset Function

/-! ### Section 1.1: The Shift-and-Save-or-Bump Digraph $\mathit{SB}(m, n)$ -/

/-- Left cyclic rotation $\sigma(x_0, \dots, x_{n-1}) = (x_1, \dots, x_{n-1}, x_0)$ on words
`Fin n → Fin m`, induced by `TauCeti.cyclicShiftPerm n`. -/
def shiftPerm (m n : ℕ) : Equiv.Perm (Fin n → Fin m) :=
  Equiv.arrowCongr (TauCeti.cyclicShiftPerm n).symm (Equiv.refl (Fin m))

/-- Definitional unfolding of `shiftPerm`. -/
lemma shiftPerm_def (m n : ℕ) :
    shiftPerm m n = Equiv.arrowCongr (TauCeti.cyclicShiftPerm n).symm (Equiv.refl (Fin m)) := rfl

/-- Coordinate evaluation of `shiftPerm`: `(shiftPerm m n x) i = x (cyclicShiftPerm n i)`. -/
@[simp, grind =] theorem shiftPerm_apply {m n : ℕ} (x : Fin n → Fin m) (i : Fin n) :
    shiftPerm m n x i = x (TauCeti.cyclicShiftPerm n i) := by
  simp [shiftPerm]

/-- Inverse of `shiftPerm` is the one-step right rotation `wordRotate n 1`. -/
@[simp, grind =] theorem shiftPerm_symm_apply {m n : ℕ} (x : Fin n → Fin m) :
    (shiftPerm m n).symm x = wordRotate n 1 x := by
  ext i
  simp [shiftPerm]

/-- Explicit coordinate formula for `shiftPerm` sending `n - 1` to `x 0` and `i < n - 1` to
`x (i + 1)`. -/
theorem shiftPerm_apply_ite {m n : ℕ} (x : Fin n → Fin m) (i : Fin n) :
    shiftPerm m n x i =
      if h : i.1 = n - 1 then x ⟨0, i.pos⟩ else x ⟨i.1 + 1, by have := i.2; omega⟩ := by
  have hn : NeZero n := ⟨i.pos.ne'⟩
  have hi2 := i.2
  rw [shiftPerm_apply]
  split_ifs with h
  · congr 1; apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_apply_val, show i.1 + 1 = n by omega, Nat.mod_self]
  · congr 1; apply Fin.ext
    rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt (by omega)]

/-- The save-arc target $(x_0, \dots, x_{n-1}) \mapsto (x_1, \dots, x_{n-1}, x_0)$. -/
def saveWord {m n : ℕ} (x : Fin n → Fin m) : Fin n → Fin m :=
  shiftPerm m n x

/-- Definitional unfolding of `saveWord`. -/
lemma saveWord_def {m n : ℕ} (x : Fin n → Fin m) :
    saveWord x = shiftPerm m n x := rfl

/-- Coordinate evaluation of `saveWord`. -/
@[simp, grind =] theorem saveWord_apply {m n : ℕ} (x : Fin n → Fin m) (i : Fin n) :
    saveWord x i = x (TauCeti.cyclicShiftPerm n i) :=
  shiftPerm_apply x i

/-- Explicit coordinate formula for `saveWord`. -/
theorem saveWord_apply_ite {m n : ℕ} (x : Fin n → Fin m) (i : Fin n) :
    saveWord x i =
      if h : i.1 = n - 1 then x ⟨0, i.pos⟩ else x ⟨i.1 + 1, by have := i.2; omega⟩ :=
  shiftPerm_apply_ite x i

/-- The bump-arc target $(x_0, \dots, x_{n-1}) \mapsto (x_1, \dots, x_{n-1}, (x_0 + 1) \bmod m)$. -/
def bumpWord {m n : ℕ} (x : Fin n → Fin m) : Fin n → Fin m :=
  fun i ↦
    if h : i.1 = n - 1 then
      ⟨((x ⟨0, i.pos⟩).1 + 1) % m, Nat.mod_lt _ (x ⟨0, i.pos⟩).pos⟩
    else
      x ⟨i.1 + 1, by have := i.2; omega⟩

/-- Definitional unfolding of `bumpWord`. -/
lemma bumpWord_def {m n : ℕ} (x : Fin n → Fin m) :
    bumpWord x = fun i ↦
      if h : i.1 = n - 1 then
        ⟨((x ⟨0, i.pos⟩).1 + 1) % m, Nat.mod_lt _ (x ⟨0, i.pos⟩).pos⟩
      else
        x ⟨i.1 + 1, by have := i.2; omega⟩ := rfl

/-- Coordinate evaluation of `bumpWord`. -/
@[simp, grind =] theorem bumpWord_apply {m n : ℕ} (x : Fin n → Fin m) (i : Fin n) :
    bumpWord x i =
      if h : i.1 = n - 1 then
        ⟨((x ⟨0, i.pos⟩).1 + 1) % m, Nat.mod_lt _ (x ⟨0, i.pos⟩).pos⟩
      else
        x ⟨i.1 + 1, by have := i.2; omega⟩ := rfl

private lemma mod_succ_ne_self {m a : ℕ} (hm : 2 ≤ m) (ha : a < m) : (a + 1) % m ≠ a := by
  by_cases hlt : a + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show a + 1 = m by omega, Nat.mod_self]; omega

private lemma mod_pred_ne_self {m a : ℕ} (hm : 2 ≤ m) (ha : a < m) : (a + m - 1) % m ≠ a := by
  rcases a with _ | a'
  · rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
  · rw [show a' + 1 + m - 1 = a' + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma add_mod_sub_mod_cancel {m a r : ℕ} (ha : a < m) (hr : r ≤ 1) (hm : 0 < m) :
    ((a + r) % m + m - r) % m = a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · simp [Nat.mod_eq_of_lt ha]
  · by_cases hlt : a + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show a + 1 + m - 1 = a + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha]
    · rw [show a + 1 = m by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      omega

private lemma sub_mod_add_mod_cancel {m a r : ℕ} (ha : a < m) (hr : r ≤ 1) (hm : 0 < m) :
    ((a + m - r) % m + r) % m = a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · simp [Nat.mod_eq_of_lt ha]
  · rcases a with _ | a'
    · rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega,
        Nat.mod_self]
    · rw [show a' + 1 + m - 1 = a' + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a' < m), Nat.mod_eq_of_lt ha]

/-- For $m \ge 2$ and $n \ge 1$, the bump target and save target out of any word `x` are
distinct. -/
theorem bumpWord_ne_saveWord {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → Fin m) :
    bumpWord x ≠ saveWord x := by
  intro h
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast := congrArg (fun w : Fin n → Fin m ↦ (w lastIdx).1) h
  have hb : (bumpWord x lastIdx).1 = ((x ⟨0, by omega⟩).1 + 1) % m := by
    simp [lastIdx, bumpWord_apply]
  have hs : (saveWord x lastIdx).1 = (x ⟨0, by omega⟩).1 := by
    rw [saveWord_apply_ite, dite_eq_left (rfl : lastIdx.1 = n - 1)]
  rw [hb, hs] at hlast
  exact mod_succ_ne_self hm (x ⟨0, by omega⟩).2 hlast

/-- For $m \ge 2$ and $n \ge 1$, no word is adjacent to itself along its bump arc. -/
theorem bumpWord_ne_self {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → Fin m) :
    bumpWord x ≠ x := by
  intro h
  have hall : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk_ne : (⟨k, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      have hstep := congrFun h ⟨k, by omega⟩
      rw [bumpWord_apply, dite_eq_right hk_ne] at hstep
      have hstep' : x ⟨k + 1, hk⟩ = x ⟨k, by omega⟩ := hstep
      exact hstep'.trans (ih (by omega))
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : x lastIdx = x ⟨0, by omega⟩ := hall (n - 1) (by omega)
  have hlast := congrArg (fun w : Fin n → Fin m ↦ (w lastIdx).1) h
  have hb : (bumpWord x lastIdx).1 = ((x ⟨0, by omega⟩).1 + 1) % m := by
    simp [lastIdx, bumpWord_apply]
  rw [hb, hlast_eq] at hlast
  exact mod_succ_ne_self hm (x ⟨0, by omega⟩).2 hlast

/-- Knuth's shift-and-save-or-bump digraph $\mathit{SB}(m, n)$ on vertex set `Fin n → Fin m`,
having outgoing save and bump arcs from each vertex when `1 ≤ n` (and empty arc set at `n = 0`). -/
def sbDigraph (m n : ℕ) : Digraph (Fin n → Fin m) where
  Adj u v := 1 ≤ n ∧ (v = saveWord u ∨ v = bumpWord u)

/-- Definitional unfolding of `sbDigraph`. -/
lemma sbDigraph_def (m n : ℕ) :
    sbDigraph m n = ⟨fun u v ↦ 1 ≤ n ∧ (v = saveWord u ∨ v = bumpWord u)⟩ := rfl

/-- Adjacency in `sbDigraph m n` unpacks to `1 ≤ n` and `v = saveWord u ∨ v = bumpWord u`. -/
@[simp, grind =] theorem sbDigraph_adj {m n : ℕ} {u v : Fin n → Fin m} :
    (sbDigraph m n).Adj u v ↔ 1 ≤ n ∧ (v = saveWord u ∨ v = bumpWord u) := .rfl

/-- For `1 ≤ n`, adjacency in `sbDigraph m n` is given by `v = saveWord u ∨ v = bumpWord u`. -/
theorem sbDigraph_adj_of_one_le {m n : ℕ} (hn : 1 ≤ n) {u v : Fin n → Fin m} :
    (sbDigraph m n).Adj u v ↔ v = saveWord u ∨ v = bumpWord u := by
  simp [hn]

/-- Decidable adjacency instance for `sbDigraph m n`. -/
instance instDecidableRelSbDigraphAdj (m n : ℕ) : DecidableRel (sbDigraph m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (1 ≤ n ∧ (v = saveWord u ∨ v = bumpWord u)))

/-- Self-loop characterization for `sbDigraph m n`: when `1 ≤ n`, a vertex `x` has a self-loop if
and only if all of its coordinates are equal. -/
theorem sbDigraph_adj_self_iff {m n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin m) :
    (sbDigraph m n).Adj x x ↔ ∀ i j : Fin n, x i = x j := by
  rw [sbDigraph_adj_of_one_le hn]
  constructor
  · rintro (hsave | hbump)
    · have h0 : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = x ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hk_ne : (⟨k, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
          have hstep := congrFun hsave.symm ⟨k, by omega⟩
          rw [saveWord_apply_ite, dite_eq_right hk_ne] at hstep
          have hstep' : x ⟨k + 1, hk⟩ = x ⟨k, by omega⟩ := hstep
          exact hstep'.trans (ih (by omega))
      intro i j
      exact (h0 i.1 i.2).trans (h0 j.1 j.2).symm
    · rcases le_or_gt 2 m with hm | hm
      · exact (bumpWord_ne_self hm hn x hbump.symm).elim
      · intro i j
        have hi := (x i).2
        have hj := (x j).2
        exact Fin.ext (by omega)
  · intro hall
    left
    ext i
    rw [saveWord_apply]
    exact congrArg Fin.val (hall i (TauCeti.cyclicShiftPerm n i))

/-- Every vertex in `sbDigraph m n` has out-degree `2` when `2 ≤ m` and `1 ≤ n`. -/
theorem outDegree_sbDigraph {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (x : Fin n → Fin m) :
    (sbDigraph m n).outDegree x = 2 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hset : ({w : Fin n → Fin m | (sbDigraph m n).Adj x w} : Finset (Fin n → Fin m)) =
      {saveWord x, bumpWord x} := by
    ext w
    simp [hn]
  rw [hset, Finset.card_pair (bumpWord_ne_saveWord hm hn x).symm]

private def inPreSave {m n : ℕ} (y : Fin n → Fin m) : Fin n → Fin m :=
  (shiftPerm m n).symm y

private def inPreBump {m n : ℕ} (y : Fin n → Fin m) : Fin n → Fin m :=
  fun i ↦
    if i.1 = 0 then
      ⟨((y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).1 + m - 1) % m,
        Nat.mod_lt _ (y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).pos⟩
    else
      y ⟨i.1 - 1, by have := i.2; omega⟩

private lemma bumpWord_eq_iff_inPreBump {m n : ℕ} (hn : 1 ≤ n) (u y : Fin n → Fin m) :
    y = bumpWord u ↔ u = inPreBump y := by
  constructor
  · rintro rfl
    funext i
    simp only [inPreBump]
    split_ifs with hi0
    · apply Fin.ext
      have hi_eq : (u i).1 = (u ⟨0, by omega⟩).1 := congrArg (fun k ↦ (u k).1) (Fin.ext hi0)
      have hb_last : (bumpWord u ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).1 =
          ((u ⟨0, by omega⟩).1 + 1) % m := by
        rw [bumpWord_apply, dite_eq_left (rfl : (⟨n - 1, _⟩ : Fin n).1 = n - 1)]
      dsimp only
      rw [hi_eq, hb_last]
      exact (add_mod_sub_mod_cancel (u ⟨0, by omega⟩).2 le_rfl (u ⟨0, by omega⟩).pos).symm
    · have hi2 := i.2
      have hne : (⟨i.1 - 1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      have hval := bumpWord_apply u ⟨i.1 - 1, by omega⟩
      rw [dite_eq_right hne] at hval
      have hu_eq : u ⟨(⟨i.1 - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ = u i :=
        congrArg u (Fin.ext (by dsimp; omega))
      rw [hval, hu_eq]
  · rintro rfl
    funext i
    rw [bumpWord_apply]
    split_ifs with hlast
    · apply Fin.ext
      have hy_eq : (y i).1 = (y ⟨n - 1, by omega⟩).1 := congrArg (fun k ↦ (y k).1) (Fin.ext hlast)
      have hp_zero : (inPreBump y ⟨0, i.pos⟩).1 = ((y ⟨n - 1, by omega⟩).1 + m - 1) % m := by
        simp [inPreBump]
      dsimp only
      rw [hy_eq, hp_zero]
      exact (sub_mod_add_mod_cancel (y ⟨n - 1, by omega⟩).2 le_rfl (y ⟨n - 1, by omega⟩).pos).symm
    · simp only [inPreBump, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]

/-- Every vertex in `sbDigraph m n` has in-degree `2` when `2 ≤ m` and `1 ≤ n`. -/
theorem inDegree_sbDigraph {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (y : Fin n → Fin m) :
    (sbDigraph m n).inDegree y = 2 := by
  rw [Digraph.inDegree_eq_card_filter]
  have hsave_iff : ∀ u : Fin n → Fin m, y = saveWord u ↔ u = inPreSave y := by
    intro u
    rw [saveWord_def, inPreSave, Equiv.eq_symm_apply, eq_comm]
  have hset : ({u : Fin n → Fin m | (sbDigraph m n).Adj u y} : Finset (Fin n → Fin m)) =
      {inPreSave y, inPreBump y} := by
    ext u
    simp [hn, hsave_iff, bumpWord_eq_iff_inPreBump hn]
  have hne : inPreSave y ≠ inPreBump y := by
    intro h
    have h0 := congrArg (fun w : Fin n → Fin m ↦ (w ⟨0, by omega⟩).1) h
    have hs : inPreSave y ⟨0, by omega⟩ = y ⟨n - 1, by omega⟩ := by
      have : NeZero n := ⟨by omega⟩
      simp only [inPreSave, shiftPerm_symm_apply, wordRotate_apply, pow_one]
      congr 1; apply Fin.ext
      rw [TauCeti.cyclicShiftPerm_symm_apply_val, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hs] at h0
    simp only [inPreBump, ↓reduceIte] at h0
    exact mod_pred_ne_self hm (y ⟨n - 1, by omega⟩).2 h0.symm
  rw [hset, Finset.card_pair hne]

/-- Under `DeBruijnVertex.equivTuple (Fin m) n`, `sbDigraph m n` is a spanning subdigraph of the
$m$-ary de Bruijn digraph `deBruijnDigraph (Fin m) n`. -/
theorem deBruijnDigraph_adj_of_sbDigraph_adj {m n : ℕ}
    {u v : DeBruijnVertex (Fin m) n}
    (hadj : (sbDigraph m n).Adj
      (DeBruijnVertex.equivTuple (Fin m) n u) (DeBruijnVertex.equivTuple (Fin m) n v)) :
    (deBruijnDigraph (Fin m) n).Adj u v := by
  rcases hadj with ⟨hn, hsave | hbump⟩
  · rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]
    apply List.ext_getElem
    · simp [u.length_val, v.length_val]
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_take]
      have hi_lt : i < n - 1 := by simp [v.length_val] at hi2; omega
      have hne : (⟨i, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      have hstep := congrFun hsave ⟨i, by omega⟩
      rw [saveWord_apply_ite, dite_eq_right hne] at hstep
      simpa [DeBruijnVertex.equivTuple_apply, Nat.add_comm 1 i] using hstep.symm
  · rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn]
    apply List.ext_getElem
    · simp [u.length_val, v.length_val]
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_take]
      have hi_lt : i < n - 1 := by simp [v.length_val] at hi2; omega
      have hne : (⟨i, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      have hstep := congrFun hbump ⟨i, by omega⟩
      rw [bumpWord_apply, dite_eq_right hne] at hstep
      simpa [DeBruijnVertex.equivTuple_apply, Nat.add_comm 1 i] using hstep.symm

/-- For $m = 2$ and $1 \le n$, adjacency in `sbDigraph 2 n` coincides with adjacency in the binary
de Bruijn digraph `deBruijnDigraph (Fin 2) n` under `DeBruijnVertex.equivTuple (Fin 2) n`. -/
theorem sbDigraph_adj_iff_deBruijnDigraph_adj_two {n : ℕ} (hn : 1 ≤ n)
    (u v : DeBruijnVertex (Fin 2) n) :
    (sbDigraph 2 n).Adj
      (DeBruijnVertex.equivTuple (Fin 2) n u) (DeBruijnVertex.equivTuple (Fin 2) n v) ↔
      (deBruijnDigraph (Fin 2) n).Adj u v := by
  refine ⟨deBruijnDigraph_adj_of_sbDigraph_adj, fun hadj ↦ ?_⟩
  rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hn] at hadj
  rw [sbDigraph_adj_of_one_le hn]
  set x := DeBruijnVertex.equivTuple (Fin 2) n u
  set y := DeBruijnVertex.equivTuple (Fin 2) n v
  have hshift : ∀ (i : Fin n) (hi : i.1 ≠ n - 1),
      y i = x ⟨i.1 + 1, by have := i.2; omega⟩ := by
    intro i hi
    have hi2 := i.2
    have hlen_u := u.length_val
    have hlen_v := v.length_val
    have hi_lt : i.1 < (u.val.drop 1).length := by rw [List.length_drop]; omega
    have hi_lt' : i.1 < (v.val.take (n - 1)).length := by rw [List.length_take]; omega
    have hget : (u.val.drop 1)[i.1]'hi_lt = (v.val.take (n - 1))[i.1]'hi_lt' := by
      simp [hadj]
    rw [List.getElem_drop, List.getElem_take] at hget
    dsimp only [x, y, DeBruijnVertex.equivTuple_apply]
    rw [← hget]
    congr 1
    omega
  by_cases hlast : y ⟨n - 1, by omega⟩ = x ⟨0, by omega⟩
  · left
    ext i
    rw [saveWord_apply_ite]
    split_ifs with hi
    · have hy_eq : y i = y ⟨n - 1, by omega⟩ := congrArg y (Fin.ext hi)
      rw [hy_eq, hlast]
    · rw [hshift i hi]
  · right
    ext i
    rw [bumpWord_apply]
    split_ifs with hi
    · have hy_eq : y i = y ⟨n - 1, by omega⟩ := congrArg y (Fin.ext hi)
      rw [hy_eq]
      have hx0 : (x ⟨0, by omega⟩).1 < 2 := (x ⟨0, by omega⟩).2
      have hy0 : (y ⟨n - 1, by omega⟩).1 < 2 := (y ⟨n - 1, by omega⟩).2
      have hne_val : (y ⟨n - 1, by omega⟩).1 ≠ (x ⟨0, by omega⟩).1 :=
        fun heq ↦ hlast (Fin.ext heq)
      dsimp only
      omega
    · rw [hshift i hi]

/-! ### Section 2: Choice Sets, Binary Feedback Functions, and the FSR Reformulation -/

/-- Length-`(n - 1)` prefix $(y_0, \dots, y_{n-2})$ of a word $y \in \Sigma_m^n$. -/
def wordPrefix {m n : ℕ} (y : Fin n → Fin m) : Fin (n - 1) → Fin m :=
  fun j ↦ y ⟨j.1, by have := j.2; omega⟩

/-- Definitional unfolding of `wordPrefix`. -/
lemma wordPrefix_def {m n : ℕ} (y : Fin n → Fin m) :
    wordPrefix y = fun j ↦ y ⟨j.1, by have := j.2; omega⟩ := rfl

/-- Coordinate evaluation of `wordPrefix`. -/
@[simp, grind =] theorem wordPrefix_apply {m n : ℕ} (y : Fin n → Fin m) (j : Fin (n - 1)) :
    wordPrefix y j = y ⟨j.1, by have := j.2; omega⟩ := rfl

/-- Length-`(n - 1)` suffix $(x_1, \dots, x_{n-1})$ of a word $x \in \Sigma_m^n$. -/
def wordSuffix {m n : ℕ} (x : Fin n → Fin m) : Fin (n - 1) → Fin m :=
  fun j ↦ x ⟨j.1 + 1, by have := j.2; omega⟩

/-- Definitional unfolding of `wordSuffix`. -/
lemma wordSuffix_def {m n : ℕ} (x : Fin n → Fin m) :
    wordSuffix x = fun j ↦ x ⟨j.1 + 1, by have := j.2; omega⟩ := rfl

/-- Coordinate evaluation of `wordSuffix`. -/
@[simp, grind =] theorem wordSuffix_apply {m n : ℕ} (x : Fin n → Fin m) (j : Fin (n - 1)) :
    wordSuffix x j = x ⟨j.1 + 1, by have := j.2; omega⟩ := rfl

/-- The length-`(n - 1)` prefix of `shiftPerm m n x` equals the length-`(n - 1)` suffix of `x`. -/
@[simp] theorem wordPrefix_shiftPerm {m n : ℕ} (x : Fin n → Fin m) :
    wordPrefix (shiftPerm m n x) = wordSuffix x := by
  ext j
  have hj := j.2
  have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
  rw [wordPrefix_apply, shiftPerm_apply_ite, dite_eq_right hne, wordSuffix_apply]

/-- Binary feedback indicator $b(y) = [y \notin S]$ associated to a choice set
`S : Finset (Fin (n - 1) → Fin m)`. -/
def choiceFeedback {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m))
    (p : Fin (n - 1) → Fin m) : Fin 2 :=
  if p ∈ S then 0 else 1

/-- Definitional unfolding of `choiceFeedback`. -/
lemma choiceFeedback_def {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m)) :
    choiceFeedback S = fun p ↦ if p ∈ S then 0 else 1 := rfl

/-- Evaluation of `choiceFeedback`. -/
@[simp, grind =] theorem choiceFeedback_apply {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m))
    (p : Fin (n - 1) → Fin m) :
    choiceFeedback S p = if p ∈ S then 0 else 1 := rfl

/-- Choice set $\{p \in \Sigma_m^{n-1} \mid b(p) = 0\}$ recovered from a binary feedback function
`b : (Fin (n - 1) → Fin m) → Fin 2`. -/
def choiceSetOfFeedback {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Finset (Fin (n - 1) → Fin m) :=
  Finset.univ.filter (fun p ↦ b p = 0)

/-- Definitional unfolding of `choiceSetOfFeedback`. -/
lemma choiceSetOfFeedback_def {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2) :
    choiceSetOfFeedback b = Finset.univ.filter (fun p ↦ b p = 0) := rfl

/-- Membership in `choiceSetOfFeedback b`. -/
@[simp, grind =] theorem mem_choiceSetOfFeedback_iff {m n : ℕ}
    {b : (Fin (n - 1) → Fin m) → Fin 2} {p : Fin (n - 1) → Fin m} :
    p ∈ choiceSetOfFeedback b ↔ b p = 0 := by
  simp [choiceSetOfFeedback]

/-- Canonical bijection between choice sets $S \subseteq \Sigma_m^{n-1}$ and binary feedback
functions $b : \Sigma_m^{n-1} \to \{0, 1\}$ via $b(p) = [p \notin S]$. -/
def choiceFeedbackEquiv (m n : ℕ) :
    Finset (Fin (n - 1) → Fin m) ≃ ((Fin (n - 1) → Fin m) → Fin 2) where
  toFun := choiceFeedback
  invFun := choiceSetOfFeedback
  left_inv S := by
    ext p; simp [choiceFeedback]
  right_inv b := by
    ext p
    simp only [choiceFeedback_apply, mem_choiceSetOfFeedback_iff]
    generalize b p = v
    fin_cases v <;> simp

/-- Forward evaluation of `choiceFeedbackEquiv`. -/
@[simp] theorem choiceFeedbackEquiv_apply {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m)) :
    choiceFeedbackEquiv m n S = choiceFeedback S := rfl

/-- Inverse evaluation of `choiceFeedbackEquiv`. -/
@[simp] theorem choiceFeedbackEquiv_symm_apply {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2) :
    (choiceFeedbackEquiv m n).symm b = choiceSetOfFeedback b := rfl

/-- Nonsingular binary-feedback shift-register permutation on `Fin n → Fin m` sending
$(x_0, \dots, x_{n-1}) \mapsto (x_1, \dots, x_{n-1}, (x_0 + b(x_1, \dots, x_{n-1})) \bmod m)$
with inverse $(y_0, \dots, y_{n-1}) \mapsto ((y_{n-1} - b(y_0, \dots, y_{n-2})) \bmod m,
y_0, \dots, y_{n-2})$. -/
def feedbackPerm {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm (Fin n → Fin m) where
  toFun x i :=
    if h : i.1 = n - 1 then
      ⟨((x ⟨0, i.pos⟩).1 + (b (wordSuffix x)).1) % m, Nat.mod_lt _ (x ⟨0, i.pos⟩).pos⟩
    else
      x ⟨i.1 + 1, by have := i.2; omega⟩
  invFun y i :=
    if _h : i.1 = 0 then
      ⟨((y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).1 + m - (b (wordPrefix y)).1) % m,
        Nat.mod_lt _ (y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).pos⟩
    else
      y ⟨i.1 - 1, by have := i.2; omega⟩
  left_inv x := by
    funext i
    dsimp only
    have hpos_m : 0 < m := (x i).pos
    have hpref_eq : wordPrefix (fun k : Fin n ↦
        if h : k.1 = n - 1 then
          (⟨((x ⟨0, k.pos⟩).1 + (b (wordSuffix x)).1) % m,
            Nat.mod_lt _ (x ⟨0, k.pos⟩).pos⟩ : Fin m)
        else x ⟨k.1 + 1, by have := k.2; omega⟩) = wordSuffix x := by
      ext j
      have hj := j.2
      have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      simp only [wordPrefix_apply, wordSuffix_apply, dite_eq_right hne]
    by_cases hi0 : i.1 = 0
    · rw [dite_eq_left hi0]
      apply Fin.ext
      have hx_eq : (x i).1 = (x ⟨0, i.pos⟩).1 := congrArg (fun k ↦ (x k).1) (Fin.ext hi0)
      dsimp only
      rw [hx_eq, hpref_eq, dite_eq_left (rfl : (⟨n - 1, _⟩ : Fin n).1 = n - 1)]
      exact add_mod_sub_mod_cancel (x ⟨0, i.pos⟩).2 (by have := (b (wordSuffix x)).2; omega) hpos_m
    · rw [dite_eq_right hi0]
      have hi2 := i.2
      have hne : (⟨i.1 - 1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      rw [dite_eq_right hne]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv y := by
    funext i
    dsimp only
    have hpos_m : 0 < m := (y i).pos
    have hsuff_eq : wordSuffix (fun k : Fin n ↦
        if _h : k.1 = 0 then
          (⟨((y ⟨n - 1, Nat.sub_lt k.pos Nat.one_pos⟩).1 + m - (b (wordPrefix y)).1) % m,
            Nat.mod_lt _ (y ⟨n - 1, Nat.sub_lt k.pos Nat.one_pos⟩).pos⟩ : Fin m)
        else y ⟨k.1 - 1, by have := k.2; omega⟩) = wordPrefix y := by
      ext j
      have hj := j.2
      have hne : (⟨j.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      simp only [wordSuffix_apply, wordPrefix_apply, dite_eq_right hne, Nat.add_sub_cancel]
    by_cases hilast : i.1 = n - 1
    · rw [dite_eq_left hilast]
      apply Fin.ext
      have hy_eq : (y i).1 = (y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).1 :=
        congrArg (fun k ↦ (y k).1) (Fin.ext hilast)
      dsimp only
      rw [hy_eq, hsuff_eq, dite_eq_left (rfl : (⟨0, i.pos⟩ : Fin n).1 = 0)]
      exact sub_mod_add_mod_cancel (y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).2
        (by have := (b (wordPrefix y)).2; omega) hpos_m
    · rw [dite_eq_right hilast]
      have hi2 := i.2
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
      rw [dite_eq_right hne]
      exact congrArg y (Fin.ext rfl)

/-- Coordinate evaluation of `feedbackPerm b`. -/
@[simp, grind =] theorem feedbackPerm_apply {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) (x : Fin n → Fin m) (i : Fin n) :
    feedbackPerm b x i =
      if h : i.1 = n - 1 then
        ⟨((x ⟨0, i.pos⟩).1 + (b (wordSuffix x)).1) % m, Nat.mod_lt _ (x ⟨0, i.pos⟩).pos⟩
      else
        x ⟨i.1 + 1, by have := i.2; omega⟩ := rfl

/-- Coordinate evaluation of `(feedbackPerm b).symm`. -/
@[simp, grind =] theorem feedbackPerm_symm_apply {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) (y : Fin n → Fin m) (i : Fin n) :
    (feedbackPerm b).symm y i =
      if _h : i.1 = 0 then
        ⟨((y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).1 + m - (b (wordPrefix y)).1) % m,
          Nat.mod_lt _ (y ⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩).pos⟩
      else
        y ⟨i.1 - 1, by have := i.2; omega⟩ := rfl

/-- Successor permutation $f_S$ on `Fin n → Fin m` associated to a choice set
`S : Finset (Fin (n - 1) → Fin m)`. -/
def choicePerm {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m)) : Equiv.Perm (Fin n → Fin m) :=
  feedbackPerm (choiceFeedback S)

/-- Definitional unfolding of `choicePerm`. -/
lemma choicePerm_def {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m)) :
    choicePerm S = feedbackPerm (choiceFeedback S) := rfl

/-- Evaluating `feedbackPerm b x` produces `saveWord x` when `b (wordSuffix x) = 0` and
`bumpWord x` otherwise. -/
theorem feedbackPerm_apply_eq_ite {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2)
    (x : Fin n → Fin m) :
    feedbackPerm b x = if b (wordSuffix x) = 0 then saveWord x else bumpWord x := by
  by_cases hb0 : b (wordSuffix x) = 0
  · rw [ite_eq_left hb0]
    ext i
    rw [feedbackPerm_apply, saveWord_apply_ite, hb0]
    split_ifs with hi
    · dsimp only
      rw [Fin.val_zero, add_zero, Nat.mod_eq_of_lt (x ⟨0, i.pos⟩).2]
    · rfl
  · rw [ite_eq_right hb0]
    have hb1 : (b (wordSuffix x)).1 = 1 := by
      have := (b (wordSuffix x)).2
      have hne : (b (wordSuffix x)).1 ≠ 0 := fun h ↦ hb0 (Fin.ext h)
      omega
    ext i
    rw [feedbackPerm_apply, bumpWord_apply]
    split_ifs with hi
    · dsimp only
      rw [hb1]
    · rfl

/-- Evaluating `choicePerm S x` selects `saveWord x` if `wordSuffix x ∈ S` and `bumpWord x`
otherwise. -/
theorem choicePerm_apply_eq_ite {m n : ℕ} (S : Finset (Fin (n - 1) → Fin m))
    (x : Fin n → Fin m) :
    choicePerm S x = if wordSuffix x ∈ S then saveWord x else bumpWord x := by
  rw [choicePerm_def, feedbackPerm_apply_eq_ite, choiceFeedback_apply]
  by_cases hx : wordSuffix x ∈ S <;> simp [hx]

/-- For `1 ≤ n`, every binary feedback function `b` induces a directed `1`-factor `feedbackPerm b`
of `sbDigraph m n`. -/
theorem isOneFactor_sbDigraph_feedbackPerm {m n : ℕ} (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    (sbDigraph m n).IsOneFactor (feedbackPerm b) := by
  intro x
  rw [sbDigraph_adj_of_one_le hn, feedbackPerm_apply_eq_ite]
  split_ifs <;> simp

/-- For `1 ≤ n`, every choice set `S` induces a directed `1`-factor `choicePerm S` of
`sbDigraph m n`. -/
theorem isOneFactor_sbDigraph_choicePerm {m n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (n - 1) → Fin m)) :
    (sbDigraph m n).IsOneFactor (choicePerm S) :=
  isOneFactor_sbDigraph_feedbackPerm hn (choiceFeedback S)

private def consHeadSuffix {m n : ℕ} (a : Fin m) (y : Fin (n - 1) → Fin m) : Fin n → Fin m :=
  fun i ↦ if h : i.1 = 0 then a else y ⟨i.1 - 1, by have := i.2; omega⟩

private lemma consHeadSuffix_zero {m n : ℕ} (hn : 1 ≤ n) (a : Fin m) (y : Fin (n - 1) → Fin m) :
    consHeadSuffix a y ⟨0, by omega⟩ = a := by
  simp [consHeadSuffix]

private lemma wordSuffix_consHeadSuffix {m n : ℕ} (a : Fin m) (y : Fin (n - 1) → Fin m) :
    wordSuffix (consHeadSuffix a y) = y := by
  ext j
  simp [wordSuffix, consHeadSuffix]

private lemma eq_consHeadSuffix {m n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin m) :
    x = consHeadSuffix (x ⟨0, by omega⟩) (wordSuffix x) := by
  funext i
  simp only [consHeadSuffix, wordSuffix_apply]
  split_ifs with hi0
  · exact congrArg x (Fin.ext hi0)
  · exact congrArg x (Fin.ext (by have := i.2; dsimp; omega))

/-- Choice-set reformulation and uniqueness for directed `1`-factors of `sbDigraph m n`: when
`2 ≤ m` and `1 ≤ n`, every directed `1`-factor `π` of `sbDigraph m n` is induced by a unique
choice set `S ⊆ Σ_m^{n-1}` such that `π x = saveWord x ↔ wordSuffix x ∈ S`, and `π = choicePerm S`.
-/
theorem existsUnique_choiceSet_of_isOneFactor {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n → Fin m)} (hπ : (sbDigraph m n).IsOneFactor π) :
    ∃! S : Finset (Fin (n - 1) → Fin m),
      (∀ x : Fin n → Fin m, π x = saveWord x ↔ wordSuffix x ∈ S) ∧ π = choicePerm S := by
  have hm_pos : 0 < m := by omega
  let predMod (a : Fin m) : Fin m := ⟨(a.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  have hpred_bump : ∀ (a : Fin m) (y : Fin (n - 1) → Fin m),
      bumpWord (consHeadSuffix (predMod a) y) = saveWord (consHeadSuffix a y) := by
    intro a y
    funext i
    rw [bumpWord_apply, saveWord_apply_ite]
    split_ifs with hlast
    · simp only [consHeadSuffix, ↓reduceDIte, predMod]
      exact Fin.ext (sub_mod_add_mod_cancel a.2 le_rfl hm_pos)
    · simp [consHeadSuffix]
  have hstep_pred : ∀ (a : Fin m) (y : Fin (n - 1) → Fin m),
      π (consHeadSuffix a y) = saveWord (consHeadSuffix a y) →
        π (consHeadSuffix (predMod a) y) = saveWord (consHeadSuffix (predMod a) y) := by
    intro a y hsave_a
    rcases (sbDigraph_adj_of_one_le hn).mp (hπ (consHeadSuffix (predMod a) y)) with hs | hb
    · exact hs
    · exfalso
      have heq_pi : π (consHeadSuffix (predMod a) y) = π (consHeadSuffix a y) :=
        hb.trans ((hpred_bump a y).trans hsave_a.symm)
      have heq_in := π.injective heq_pi
      have heq_head := congrFun heq_in ⟨0, by omega⟩
      rw [consHeadSuffix_zero hn, consHeadSuffix_zero hn] at heq_head
      have hval := congrArg Fin.val heq_head
      exact mod_pred_ne_self hm a.2 hval
  have hiter : ∀ (k : ℕ) (a : Fin m) (y : Fin (n - 1) → Fin m),
      π (consHeadSuffix a y) = saveWord (consHeadSuffix a y) →
        π (consHeadSuffix (predMod^[k] a) y) = saveWord (consHeadSuffix (predMod^[k] a) y) := by
    intro k
    induction k with
    | zero => intro a y h; exact h
    | succ k ih =>
      intro a y h
      rw [Function.iterate_succ_apply']
      exact hstep_pred _ y (ih a y h)
  have hpred_iter_val : ∀ (k : ℕ) (a : Fin m),
      (predMod^[k] a).1 = (a.1 + k * (m - 1)) % m := by
    intro k a
    induction k with
    | zero => simp [Nat.mod_eq_of_lt a.2]
    | succ k ih =>
      rw [Function.iterate_succ_apply', show (predMod (predMod^[k] a)).1 =
          ((predMod^[k] a).1 + m - 1) % m from rfl, ih]
      have h1 : (a.1 + k * (m - 1)) % m + m - 1 = (a.1 + k * (m - 1)) % m + (m - 1) := by omega
      rw [h1, Nat.mod_add_mod, Nat.add_assoc, show k * (m - 1) + (m - 1) = (k + 1) * (m - 1) by
        ring]
  have hall_heads : ∀ (a b : Fin m) (y : Fin (n - 1) → Fin m),
      π (consHeadSuffix a y) = saveWord (consHeadSuffix a y) →
        π (consHeadSuffix b y) = saveWord (consHeadSuffix b y) := by
    intro a b y ha
    let k : ℕ := m + a.1 - b.1
    have hreach : predMod^[k] a = b := by
      apply Fin.ext
      rw [hpred_iter_val]
      have hcong : a.1 + k * (m - 1) = b.1 + (k - 1) * m := by
        have hk_pos : 1 ≤ k := by have := b.2; omega
        have hm1 : 1 ≤ m := by omega
        zify [hk_pos, hm1]
        have hkZ : (k : ℤ) = (m : ℤ) + (a.1 : ℤ) - (b.1 : ℤ) := by
          have := b.2; dsimp [k]; omega
        rw [hkZ]; ring
      rw [hcong, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    rw [← hreach]
    exact hiter k a y ha
  let a₀ : Fin m := ⟨0, hm_pos⟩
  let S : Finset (Fin (n - 1) → Fin m) :=
    Finset.univ.filter fun y ↦ π (consHeadSuffix a₀ y) = saveWord (consHeadSuffix a₀ y)
  have hS_iff : ∀ x : Fin n → Fin m, π x = saveWord x ↔ wordSuffix x ∈ S := by
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hx' : π (consHeadSuffix (x ⟨0, by omega⟩) (wordSuffix x)) =
          saveWord (consHeadSuffix (x ⟨0, by omega⟩) (wordSuffix x)) := by
        rwa [← eq_consHeadSuffix hn x]
      exact hall_heads (x ⟨0, by omega⟩) a₀ (wordSuffix x) hx'
    · intro hy
      have hx' := hall_heads a₀ (x ⟨0, by omega⟩) (wordSuffix x) hy
      rwa [← eq_consHeadSuffix hn x] at hx'
  have hπ_eq : π = choicePerm S := by
    ext x i
    rw [choicePerm_apply_eq_ite]
    split_ifs with hmem
    · rw [(hS_iff x).mpr hmem]
    · rcases (sbDigraph_adj_of_one_le hn).mp (hπ x) with hs | hb
      · exact (hmem ((hS_iff x).mp hs)).elim
      · rw [hb]
  refine ⟨S, ⟨hS_iff, hπ_eq⟩, ?_⟩
  rintro S' ⟨hS'_iff, _⟩
  ext y
  have h1 := hS'_iff (consHeadSuffix a₀ y)
  have h2 := hS_iff (consHeadSuffix a₀ y)
  rw [wordSuffix_consHeadSuffix] at h1 h2
  exact h1.symm.trans h2

/-- Canonical equivalence between directed `1`-factors of `sbDigraph m n` and choice sets
`Finset (Fin (n - 1) → Fin m)` when `2 ≤ m` and `1 ≤ n`. -/
noncomputable def oneFactorEquivChoiceSet {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    {π : Equiv.Perm (Fin n → Fin m) // (sbDigraph m n).IsOneFactor π} ≃
      Finset (Fin (n - 1) → Fin m) where
  toFun π := (existsUnique_choiceSet_of_isOneFactor hm hn π.2).choose
  invFun S := ⟨choicePerm S, isOneFactor_sbDigraph_choicePerm hn S⟩
  left_inv π := by
    apply Subtype.ext
    exact (existsUnique_choiceSet_of_isOneFactor hm hn π.2).choose_spec.1.2.symm
  right_inv S := by
    symm
    refine (existsUnique_choiceSet_of_isOneFactor hm hn
      (isOneFactor_sbDigraph_choicePerm hn S)).unique ?_
      (existsUnique_choiceSet_of_isOneFactor hm hn
        (isOneFactor_sbDigraph_choicePerm hn S)).choose_spec.1
    refine ⟨fun x ↦ ?_, rfl⟩
    rw [choicePerm_apply_eq_ite]
    split_ifs with hx
    · simp [hx]
    · simp [hx, bumpWord_ne_saveWord hm hn x]

/-- Under `oneFactorEquivChoiceSet`, the inverse map sends `S` to `choicePerm S`. -/
@[simp] theorem oneFactorEquivChoiceSet_symm_apply {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (S : Finset (Fin (n - 1) → Fin m)) :
    ((oneFactorEquivChoiceSet hm hn).symm S : Equiv.Perm (Fin n → Fin m)) = choicePerm S := rfl

/-- FSR sliding-window coordinate identity: if $s_k = (f^k(v_0))_0$ is the sequence of first
coordinates of iterates of `feedbackPerm b` from $v_0$, then $(f^k(v_0))_i = s_{k + i}$ for all
$k \ge 0$ and $i \in \{0, \dots, n - 1\}$. -/
theorem feedbackPerm_pow_apply_eq_seq {m n : ℕ} (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) (v₀ : Fin n → Fin m) (k : ℕ) (i : Fin n) :
    (((feedbackPerm b) ^ k) v₀) i = (((feedbackPerm b) ^ (k + i.1)) v₀) ⟨0, by omega⟩ := by
  have hrec : ∀ (r : ℕ) (hr : r < n) (k : ℕ),
      (((feedbackPerm b) ^ k) v₀) ⟨r, hr⟩ =
        (((feedbackPerm b) ^ (k + r)) v₀) ⟨0, by omega⟩ := by
    intro r
    induction r with
    | zero => intro _ k; simp
    | succ r ih =>
      intro hr k
      have hr_ne : (⟨r, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      have hstep : (((feedbackPerm b) ^ (k + 1)) v₀) ⟨r, by omega⟩ =
          (((feedbackPerm b) ^ k) v₀) ⟨r + 1, hr⟩ := by
        rw [pow_succ', Equiv.Perm.mul_apply, feedbackPerm_apply, dite_eq_right hr_ne]
      rw [← hstep, ih (by omega) (k + 1)]
      have hidx : k + 1 + r = k + (r + 1) := by omega
      rw [hidx]
  exact hrec i.1 i.2 k

/-- FSR sequence recurrence: for $s_k = (f^k(v_0))_0$, the sequence satisfies
$s_{k + n} = (s_k + b(s_{k + 1}, \dots, s_{k + n - 1})) \bmod m$. -/
theorem feedbackPerm_seq_add_val {m n : ℕ} (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) (v₀ : Fin n → Fin m) (k : ℕ) :
    ((((feedbackPerm b) ^ (k + n)) v₀) ⟨0, by omega⟩).1 =
      (((((feedbackPerm b) ^ k) v₀) ⟨0, by omega⟩).1 +
        (b (fun j ↦ (((feedbackPerm b) ^ (k + 1 + j.1)) v₀) ⟨0, by omega⟩)).1) % m := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast : (((feedbackPerm b) ^ (k + 1)) v₀) lastIdx =
      (((feedbackPerm b) ^ (k + n)) v₀) ⟨0, by omega⟩ := by
    rw [feedbackPerm_pow_apply_eq_seq hn b v₀ (k + 1) lastIdx]
    have hidx : k + 1 + lastIdx.1 = k + n := by dsimp [lastIdx]; omega
    rw [hidx]
  rw [← hlast, pow_succ', Equiv.Perm.mul_apply, feedbackPerm_apply,
    dite_eq_left (rfl : lastIdx.1 = n - 1)]
  have hsuff : wordSuffix (((feedbackPerm b) ^ k) v₀) =
      fun j : Fin (n - 1) ↦ (((feedbackPerm b) ^ (k + 1 + j.1)) v₀) ⟨0, by omega⟩ := by
    ext j
    have hj := j.2
    rw [wordSuffix_apply, feedbackPerm_pow_apply_eq_seq hn b v₀ k ⟨j.1 + 1, by omega⟩]
    have hidx : k + (j.1 + 1) = k + 1 + j.1 := by omega
    rw [hidx]
  rw [hsuff]

private lemma perm_bijOn_univ {α : Type*} (σ : Equiv.Perm α) :
    Set.BijOn σ Set.univ Set.univ :=
  ⟨fun _ _ ↦ Set.mem_univ _, σ.injective.injOn, fun y _ ↦ ⟨σ.symm y, Set.mem_univ _,
    σ.apply_symm_apply y⟩⟩

/-- For `1 ≤ m`, a feedback permutation `feedbackPerm b` is a single cycle on `Set.univ` if and
only if its orbit count equals `1`. -/
theorem isCycleOn_univ_feedbackPerm_iff_orbitCount_eq_one {m n : ℕ} (hm : 1 ≤ m)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    (feedbackPerm b).IsCycleOn Set.univ ↔ TauCeti.orbitCount (feedbackPerm b) = 1 := by
  have hne : Nonempty (Fin n → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  constructor
  · intro hcyc
    exact TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦
      hcyc.2 (Set.mem_univ x) (Set.mem_univ y)
  · intro horb
    refine ⟨perm_bijOn_univ (feedbackPerm b), fun x _ y _ ↦ ?_⟩
    exact (TauCeti.orbitCount_le_one_iff.mp horb.le) x y

private lemma hasDirectedHamiltonCycle_of_isOneFactor_isCycleOn_univ
    {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} {π : Equiv.Perm V}
    (h1f : D.IsOneFactor π) (hcyc : π.IsCycleOn Set.univ) :
    D.HasDirectedHamiltonCycle := by
  classical
  let v₀ : V := Classical.arbitrary V
  let C : List V := Digraph.permCycleList π v₀
  have hC : D.IsDirectedCycle C := h1f.isDirectedCycle_permCycleList v₀
  have hmem : ∀ w : V, w ∈ C := fun w ↦
    (Digraph.mem_permCycleList_iff_sameCycle π v₀ w).mpr (hcyc.2 (Set.mem_univ v₀) (Set.mem_univ w))
  have hlen : C.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hC.nodup,
      Finset.eq_univ_iff_forall.mpr fun w ↦ List.mem_toFinset.mpr (hmem w), Finset.card_univ]
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card hlen

/-- FSR single-cycle characterization of Hamiltonian cycles in `sbDigraph m n`: for `1 ≤ m` and
`1 ≤ n`, `sbDigraph m n` has a directed Hamilton cycle if and only if some binary feedback function
`b : (Fin (n - 1) → Fin m) → Fin 2` makes `feedbackPerm b` a single cycle on `Set.univ`. -/
theorem hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (sbDigraph m n).HasDirectedHamiltonCycle ↔
      ∃ b : (Fin (n - 1) → Fin m) → Fin 2, (feedbackPerm b).IsCycleOn Set.univ := by
  have hne : Nonempty (Fin n → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  refine ⟨?_, fun ⟨b, hb⟩ ↦
    hasDirectedHamiltonCycle_of_isOneFactor_isCycleOn_univ
      (isOneFactor_sbDigraph_feedbackPerm hn b) hb⟩
  intro hham
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have : Subsingleton (Fin n → Fin 1) := inferInstance
    exact ⟨fun _ ↦ 0, Equiv.Perm.isCycleOn_of_subsingleton _ _⟩
  · obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
    have hcard_pos : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos
    have : NeZero (Fintype.card (Fin n → Fin m)) := ⟨hcard_pos.ne'⟩
    let stepZ : Equiv.Perm (ZMod (Fintype.card (Fin n → Fin m))) := Equiv.addRight 1
    let π : Equiv.Perm (Fin n → Fin m) := ψ.symm.trans (stepZ.trans ψ)
    have hπ_apply : ∀ x : Fin n → Fin m, π x = ψ (ψ.symm x + 1) := fun _ ↦ rfl
    have hπ_1f : (sbDigraph m n).IsOneFactor π := fun x ↦ by
      rw [hπ_apply]
      simpa using hψ (ψ.symm x)
    have hπ_cyc : π.IsCycleOn Set.univ := by
      refine ⟨perm_bijOn_univ π, fun x _ y _ ↦ ?_⟩
      let k : ℕ := (ψ.symm y - ψ.symm x).val
      have hpow : ∀ (r : ℕ) (t : ZMod (Fintype.card (Fin n → Fin m))),
          (π ^ r) (ψ t) = ψ (t + r) := by
        intro r
        induction r with
        | zero => intro t; simp
        | succ r ih =>
          intro t
          rw [pow_succ', Equiv.Perm.mul_apply, ih t, hπ_apply, ψ.symm_apply_apply, Nat.cast_succ,
            add_assoc]
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast, ← ψ.apply_symm_apply x, hpow k (ψ.symm x)]
      simp [k]
    obtain ⟨S, ⟨_, hπS⟩, _⟩ := existsUnique_choiceSet_of_isOneFactor hm2 hn hπ_1f
    rw [hπS, choicePerm_def] at hπ_cyc
    exact ⟨choiceFeedback S, hπ_cyc⟩

/-- Choice-set single-cycle characterization of Hamiltonian cycles in `sbDigraph m n`: for `1 ≤ m`
and `1 ≤ n`, `sbDigraph m n` has a directed Hamilton cycle if and only if some choice set
`S ⊆ Σ_m^{n-1}` makes `choicePerm S` a single cycle on `Set.univ`. -/
theorem hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (sbDigraph m n).HasDirectedHamiltonCycle ↔
      ∃ S : Finset (Fin (n - 1) → Fin m), (choicePerm S).IsCycleOn Set.univ := by
  rw [hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm hm hn]
  exact (choiceFeedbackEquiv m n).symm.exists_congr_left.trans (by simp [choicePerm_def])

/-- Equivalence between `HasDirectedHamiltonCycle` on `sbDigraph m n` (`1 ≤ m`) and the existence
of a closed `ArrowWalk` directed cycle of length `m ^ n`. -/
theorem hasDirectedHamiltonCycle_sbDigraph_iff_exists_arrowWalk_isCycle {m n : ℕ}
    (hm : 1 ≤ m) :
    (sbDigraph m n).HasDirectedHamiltonCycle ↔
      ∃ (v : Fin n → Fin m) (c : TauCeti.ArrowWalk (sbDigraph m n).AdjHom v v),
        c.IsCycle ∧ c.length = m ^ n := by
  have hcard : Fintype.card (Fin n → Fin m) = m ^ n := by simp
  rw [← Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle, hcard]
  constructor
  · rintro ⟨C, hC, hlen⟩
    cases C with
    | nil => exact absurd rfl hC.ne_nil
    | cons v vs =>
      have hchain_closed : ((v :: vs) ++ [v]).IsChain (sbDigraph m n).Adj := by
        rw [List.isChain_append]
        refine ⟨hC.isChain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩
        have hx' : (v :: vs).getLast hC.ne_nil = x := by
          simpa [List.getLast?_eq_some_getLast hC.ne_nil] using hx
        have hy' : v = y := by simpa using hy
        rw [← hx', ← hy']
        exact hC.adj_getLast_head
      have hlast_closed : ((v :: vs) ++ [v]).getLast? = some v := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]
        rfl
      obtain ⟨c, hc_vert⟩ :=
        TauCeti.ArrowWalk.exists_vertices_eq_of_isChain (Q := (sbDigraph m n).AdjHom)
          (l := (v :: vs) ++ [v]) (s := v) (t := v)
          (hchain_closed.imp fun _ _ h ↦ ⟨⟨h⟩⟩)
          (by simp)
          hlast_closed
      have hclen : c.length = m ^ n := by
        have hvlen := @Quiver.Path.vertices_length (Fin n → Fin m) ⟨(sbDigraph m n).AdjHom⟩ v v c
        change c.vertices.length = c.length + 1 at hvlen
        rw [hc_vert, List.length_append, hlen, List.length_singleton] at hvlen
        omega
      have hcyc : c.IsCycle := by
        rw [TauCeti.ArrowWalk.isCycle_def, hc_vert]
        refine ⟨hclen ▸ pow_pos hm n, ?_⟩
        simp only [List.cons_append, List.tail_cons]
        have hnd : (v :: vs).Nodup := hC.nodup
        rw [List.nodup_cons] at hnd
        refine List.nodup_append.mpr ⟨hnd.2, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnd.1 hx
      exact ⟨v, c, hcyc, hclen⟩
  · rintro ⟨v, c, hc, hlen⟩
    obtain ⟨_, hc_nd⟩ := TauCeti.ArrowWalk.isCycle_def c |>.mp hc
    have hvlen : c.vertices.length = m ^ n + 1 := by
      have hv := @Quiver.Path.vertices_length (Fin n → Fin m) ⟨(sbDigraph m n).AdjHom⟩ v v c
      change c.vertices.length = c.length + 1 at hv
      omega
    have hhead : c.vertices.head? = some v :=
      @Quiver.Path.vertices_head? (Fin n → Fin m) ⟨(sbDigraph m n).AdjHom⟩ v v c
    have hlast : c.vertices.getLast? = some v := c.vertices_getLast?
    have hchain_v : c.vertices.IsChain (sbDigraph m n).Adj := Digraph.isChain_vertices c
    let C : List (Fin n → Fin m) := c.vertices.tail
    have hveq : c.vertices = v :: C := List.eq_cons_of_mem_head? hhead
    have hClen : C.length = m ^ n := by
      rw [hveq, List.length_cons] at hvlen; omega
    have hCne : C ≠ [] := List.ne_nil_of_length_pos (by rw [hClen]; exact pow_pos hm n)
    have hCchain : C.IsChain (sbDigraph m n).Adj := by
      rw [hveq] at hchain_v; exact hchain_v.tail
    cases hCeq : C with
    | nil => exact absurd hCeq hCne
    | cons w ws =>
      have hCne' : w :: ws ≠ [] := List.cons_ne_nil w ws
      have hClast : (w :: ws).getLast hCne' = v := by
        rw [hveq, hCeq] at hlast
        simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hCne'] using hlast
      have hvw : (sbDigraph m n).Adj v w := by
        rw [hveq, hCeq, List.isChain_cons_cons] at hchain_v
        exact hchain_v.1
      have hCclose : (sbDigraph m n).Adj ((w :: ws).getLast hCne') ((w :: ws).head hCne') := by
        rw [hClast]
        exact hvw
      exact ⟨w :: ws, ⟨hCne', hCeq ▸ hc_nd, hCeq ▸ hCchain, hCclose⟩, hCeq ▸ hClen⟩

/-- Diagonal self-loop pruning: when `2 ≤ m` and `1 ≤ n`, if `choicePerm S` is a single cycle on
`Set.univ`, then `S` contains no constant suffix `(a, ..., a)`. -/
theorem const_notMem_of_isCycleOn_choicePerm {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S : Finset (Fin (n - 1) → Fin m)} (hcyc : (choicePerm S).IsCycleOn Set.univ) (a : Fin m) :
    (fun _ : Fin (n - 1) ↦ a) ∉ S := by
  intro hmem
  let x : Fin n → Fin m := fun _ ↦ a
  have hsuff : wordSuffix x = (fun _ : Fin (n - 1) ↦ a) := rfl
  have hfix : choicePerm S x = x := by
    rw [choicePerm_apply_eq_ite, hsuff, ite_eq_left hmem]
    ext i; simp [x, saveWord]
  have hnt : (Set.univ : Set (Fin n → Fin m)).Nontrivial := by
    refine ⟨fun _ ↦ ⟨0, by omega⟩, Set.mem_univ _, fun _ ↦ ⟨1, by omega⟩, Set.mem_univ _, ?_⟩
    intro h
    have h01 : (0 : ℕ) = 1 := congrArg (fun w : Fin n → Fin m ↦ (w ⟨0, by omega⟩).1) h
    omega
  exact hcyc.apply_ne hnt (Set.mem_univ x) hfix

/-- Non-Hamiltonicity of $\mathit{SB}(m, 2)$ for all $m > 2$: diagonal pruning forces
$S = \emptyset$ ($b \equiv 1$), whose successor map has exponent $2m < m^2$ and therefore cannot
form a single $m^2$-cycle. -/
theorem not_hasDirectedHamiltonCycle_sbDigraph_two {m : ℕ} (hm : 2 < m) :
    ¬ (sbDigraph m 2).HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm (by omega) (by decide)]
  rintro ⟨S, hcyc⟩
  have hS_empty : S = ∅ := by
    ext y
    simp only [Finset.notMem_empty, iff_false]
    have hy : y = fun _ : Fin (2 - 1) ↦ y ⟨0, by decide⟩ :=
      funext fun j ↦ congrArg y (Fin.ext (by have := j.2; omega))
    rw [hy]
    exact const_notMem_of_isCycleOn_choicePerm (by omega) (by decide) hcyc (y ⟨0, by decide⟩)
  subst hS_empty
  let f : Equiv.Perm (Fin 2 → Fin m) := choicePerm (m := m) (n := 2) ∅
  have hf_sq : ∀ (x : Fin 2 → Fin m) (i : Fin 2),
      ((f ^ 2) x i).1 = ((x i).1 + 1) % m := by
    intro x i
    have h1 : ∀ z : Fin 2 → Fin m, f z = bumpWord z := fun z ↦ by
      simp [f, choicePerm_apply_eq_ite]
    rw [sq, Equiv.Perm.mul_apply, h1, h1]
    fin_cases i <;> simp [bumpWord_apply]
  have hf_even : ∀ (r : ℕ) (x : Fin 2 → Fin m) (i : Fin 2),
      ((f ^ (2 * r)) x i).1 = ((x i).1 + r) % m := by
    intro r
    induction r with
    | zero => intro x i; simp [Nat.mod_eq_of_lt (x i).2]
    | succ r ih =>
      intro x i
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih ((f ^ 2) x) i, hf_sq x i,
        Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]
  have hf_pow_two_m : f ^ (2 * m) = 1 := by
    ext x i
    rw [hf_even m x i, Nat.add_mod_right, Nat.mod_eq_of_lt (x i).2, Equiv.Perm.one_apply]
  have hcyc_fin : f.IsCycleOn (Finset.univ : Finset (Fin 2 → Fin m)) := by simpa [f] using hcyc
  let v₀ : Fin 2 → Fin m := fun _ ↦ ⟨0, by omega⟩
  have hdvd : #(Finset.univ : Finset (Fin 2 → Fin m)) ∣ 2 * m :=
    (hcyc_fin.pow_apply_eq (Finset.mem_univ v₀)).mp (by rw [hf_pow_two_m]; rfl)
  have hcard : #(Finset.univ : Finset (Fin 2 → Fin m)) = m ^ 2 := by simp
  rw [hcard] at hdvd
  have hle : m ^ 2 ≤ 2 * m := Nat.le_of_dvd (by omega) hdvd
  nlinarith

/-- Knuth's choice set $S = \{(0, 1), (1, 0), (0, 2), (1, 2)\} \subseteq \Sigma_3^2$ generating a
Hamiltonian cycle in $\mathit{SB}(3, 3)$. -/
def knuthChoiceSet33 : Finset (Fin (3 - 1) → Fin 3) :=
  {![0, 1], ![1, 0], ![0, 2], ![1, 2]}

/-- Definitional unfolding of `knuthChoiceSet33`. -/
lemma knuthChoiceSet33_def :
    knuthChoiceSet33 = ({![0, 1], ![1, 0], ![0, 2], ![1, 2]} : Finset (Fin 2 → Fin 3)) := rfl

/-- Knuth's choice set `knuthChoiceSet33` has cardinality `4`. -/
theorem card_knuthChoiceSet33 : #knuthChoiceSet33 = 4 := by decide

private def orbitList {α : Type*} (f : α → α) (x : α) : ℕ → List α
  | 0 => []
  | k + 1 => x :: orbitList f (f x) k

private lemma orbitList_eq_map_range {α : Type*} (f : α → α) (x : α) :
    ∀ k : ℕ, orbitList f x k = (List.range k).map (fun i ↦ (f^[i]) x)
  | 0 => rfl
  | k + 1 => by
    rw [orbitList, List.range_succ_eq_map, List.map_cons, Function.iterate_zero_apply,
      orbitList_eq_map_range f (f x) k, List.map_map]
    exact congrArg (fun g ↦ x :: List.map g (List.range k))
      (funext fun i ↦ (Function.iterate_succ_apply f i x).symm)

private lemma isCycleOn_univ_iff_nodup_orbitList {V : Type*} [Fintype V]
    (f : Equiv.Perm V) (v₀ : V) :
    f.IsCycleOn Set.univ ↔ (orbitList f v₀ (Fintype.card V)).Nodup := by
  rw [orbitList_eq_map_range]
  constructor
  · intro hcyc
    classical
    have hcyc_fin : f.IsCycleOn (Finset.univ : Finset V) := by simpa using hcyc
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
    have hpow : (f ^ (j - i)) v₀ = v₀ := by
      apply (f ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt),
        Equiv.Perm.coe_pow, ← hij, ← Equiv.Perm.coe_pow]
    have hdvd : #(Finset.univ : Finset V) ∣ j - i :=
      (hcyc_fin.pow_apply_eq (Finset.mem_univ v₀)).mp hpow
    rw [Finset.card_univ] at hdvd
    have hle : Fintype.card V ≤ j - i := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro hnd
    classical
    set L : List V := (List.range (Fintype.card V)).map (fun i ↦ (f^[i]) v₀)
    have hlen : L.length = Fintype.card V := by simp [L]
    have htoFin : L.toFinset = Finset.univ :=
      Finset.eq_univ_of_card L.toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen])
    have hmem_all : ∀ w : V, f.SameCycle v₀ w := by
      intro w
      have hw : w ∈ L := List.mem_toFinset.mp (htoFin ▸ Finset.mem_univ w)
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      exact ⟨(i : ℤ), by simp [Equiv.Perm.coe_pow]⟩
    exact ⟨perm_bijOn_univ f, fun x _ y _ ↦ (hmem_all x).symm.trans (hmem_all y)⟩

/-- For `knuthChoiceSet33`, the successor permutation `choicePerm knuthChoiceSet33` forms a single
`27`-cycle on `Fin 3 → Fin 3`. -/
theorem isCycleOn_choicePerm_knuthChoiceSet33 :
    (choicePerm (m := 3) (n := 3) knuthChoiceSet33).IsCycleOn Set.univ := by
  have hcard : Fintype.card (Fin 3 → Fin 3) = 27 := by decide
  rw [isCycleOn_univ_iff_nodup_orbitList _ (fun _ : Fin 3 ↦ (0 : Fin 3)), hcard]
  decide

/-- The digraph $\mathit{SB}(3, 3)$ admits a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_sbDigraph_three_three :
    (sbDigraph 3 3).HasDirectedHamiltonCycle :=
  (hasDirectedHamiltonCycle_sbDigraph_iff_exists_choicePerm (by decide) (by decide)).mpr
    ⟨knuthChoiceSet33, isCycleOn_choicePerm_knuthChoiceSet33⟩

/-- For `2 ≤ m` and `1 ≤ n`, directed `1`-factors of `sbDigraph m n` that form a single cycle on
`Set.univ` correspond bijectively to choice sets `S` whose successor map `choicePerm S` forms a
single cycle on `Set.univ`. -/
noncomputable def oneFactorIsCycleOnEquivChoiceSet {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    {π : Equiv.Perm (Fin n → Fin m) //
      (sbDigraph m n).IsOneFactor π ∧ π.IsCycleOn Set.univ} ≃
      {S : Finset (Fin (n - 1) → Fin m) // (choicePerm S).IsCycleOn Set.univ} where
  toFun π := ⟨oneFactorEquivChoiceSet hm hn ⟨π.1, π.2.1⟩, by
    have heq : choicePerm (oneFactorEquivChoiceSet hm hn ⟨π.1, π.2.1⟩) = π.1 :=
      (oneFactorEquivChoiceSet_symm_apply hm hn _).symm.trans
        (congrArg Subtype.val ((oneFactorEquivChoiceSet hm hn).left_inv ⟨π.1, π.2.1⟩))
    exact heq.symm ▸ π.2.2⟩
  invFun S := ⟨choicePerm S.1, isOneFactor_sbDigraph_choicePerm hn S.1, S.2⟩
  left_inv π := by
    apply Subtype.ext
    exact (oneFactorEquivChoiceSet_symm_apply hm hn _).symm.trans
      (congrArg Subtype.val ((oneFactorEquivChoiceSet hm hn).left_inv ⟨π.1, π.2.1⟩))
  right_inv S := by
    apply Subtype.ext
    exact (oneFactorEquivChoiceSet hm hn).right_inv S.1

/-- Under `oneFactorIsCycleOnEquivChoiceSet`, the inverse sends `S` to `choicePerm S`. -/
@[simp] theorem oneFactorIsCycleOnEquivChoiceSet_symm_apply {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (S : {S : Finset (Fin (n - 1) → Fin m) // (choicePerm S).IsCycleOn Set.univ}) :
    ((oneFactorIsCycleOnEquivChoiceSet hm hn).symm S : Equiv.Perm (Fin n → Fin m)) =
      choicePerm S.1 := rfl

/-- For `2 ≤ m` and `1 ≤ n`, the number of single-cycle directed `1`-factors of `sbDigraph m n`
equals the number of valid choice sets `S ⊆ Σ_m^{n-1}`. -/
theorem card_isOneFactor_isCycleOn_eq_card_choiceSet {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    Nat.card {π : Equiv.Perm (Fin n → Fin m) //
      (sbDigraph m n).IsOneFactor π ∧ π.IsCycleOn Set.univ} =
      Nat.card {S : Finset (Fin (n - 1) → Fin m) // (choicePerm S).IsCycleOn Set.univ} :=
  Nat.card_congr (oneFactorIsCycleOnEquivChoiceSet hm hn)

private lemma mem_offDiag_three_of_isCycleOn {m : ℕ} (hm : 2 ≤ m)
    {S : Finset (Fin (3 - 1) → Fin m)} (hcyc : (choicePerm S).IsCycleOn Set.univ)
    {y : Fin (3 - 1) → Fin m} (hy : y ∈ S) : y 0 ≠ y 1 := by
  intro h01
  have hy_const : y = fun _ : Fin (3 - 1) ↦ y 0 := by
    ext j; fin_cases j <;> simp [h01]
  exact const_notMem_of_isCycleOn_choicePerm hm (by decide) hcyc (y 0) (hy_const ▸ hy)

private lemma card_choiceSet_isCycleOn_three_eq {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {S : Finset (Fin (3 - 1) → Fin m) //
      (choicePerm (m := m) (n := 3) S).IsCycleOn Set.univ} =
      #((Finset.univ.filter fun y : Fin (3 - 1) → Fin m ↦ y 0 ≠ y 1).powerset.filter fun S ↦
        (orbitList (choicePerm (m := m) (n := 3) S) (fun _ ↦ ⟨0, by omega⟩) (m ^ 3)).Nodup) := by
  set validFinset : Finset (Finset (Fin (3 - 1) → Fin m)) :=
    (Finset.univ.filter fun y : Fin (3 - 1) → Fin m ↦ y 0 ≠ y 1).powerset.filter fun S ↦
      (orbitList (choicePerm (m := m) (n := 3) S) (fun _ ↦ ⟨0, by omega⟩) (m ^ 3)).Nodup
  have hcard : Fintype.card (Fin 3 → Fin m) = m ^ 3 := by simp
  have hiff : ∀ S : Finset (Fin (3 - 1) → Fin m),
      (choicePerm (m := m) (n := 3) S).IsCycleOn Set.univ ↔ S ∈ validFinset := by
    intro S
    simp only [validFinset, Finset.mem_filter, Finset.mem_powerset,
      isCycleOn_univ_iff_nodup_orbitList _ (fun _ : Fin 3 ↦ (⟨0, by omega⟩ : Fin m)), hcard]
    refine ⟨fun hnd ↦ ⟨fun y hy ↦ ?_, hnd⟩, fun h ↦ h.2⟩
    have hcyc : (choicePerm (m := m) (n := 3) S).IsCycleOn Set.univ := by
      rw [isCycleOn_univ_iff_nodup_orbitList _ (fun _ : Fin 3 ↦ (⟨0, by omega⟩ : Fin m)), hcard]
      exact hnd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, mem_offDiag_three_of_isCycleOn hm hcyc hy⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Iterating `choicePerm knuthChoiceSet33` from `(0, 0, 0)` generates Knuth's $27$-letter ternary
cycle `000100201202210211011121222` in first coordinates. -/
theorem map_firstCoord_orbit_knuthChoiceSet33 :
    (List.range 27).map (fun k ↦
      ((choicePerm (m := 3) (n := 3) knuthChoiceSet33) ^ k) (fun _ ↦ 0) 0) =
      [0, 0, 0, 1, 0, 0, 2, 0, 1, 2, 0, 2, 2, 1, 0, 2, 1, 1, 0, 1, 1, 1, 2, 1, 2, 2, 2] := by
  have h : (List.range 27).map (fun k ↦
      ((choicePerm (m := 3) (n := 3) knuthChoiceSet33) ^ k) (fun _ ↦ 0) 0) =
      (orbitList (choicePerm (m := 3) (n := 3) knuthChoiceSet33) (fun _ ↦ 0) 27).map (· 0) := by
    rw [orbitList_eq_map_range, List.map_map]
    exact congrArg (fun g ↦ List.map g (List.range 27))
      (funext fun k ↦ by simp [Function.comp_apply, Equiv.Perm.coe_pow])
  rw [h]
  decide

/-- Exactly `12` choice sets $S \subseteq \Sigma_3^2$ yield a single $27$-cycle `choicePerm S` on
$\Sigma_3^3$. -/
theorem card_choiceSet_isCycleOn_three_three :
    Nat.card {S : Finset (Fin (3 - 1) → Fin 3) //
      (choicePerm (m := 3) (n := 3) S).IsCycleOn Set.univ} = 12 := by
  rw [card_choiceSet_isCycleOn_three_eq (by decide)]
  decide

/-- The digraph $\mathit{SB}(3, 3)$ has exactly `12` Hamiltonian-cycle successor permutations. -/
theorem card_isOneFactor_isCycleOn_three_three :
    Nat.card {π : Equiv.Perm (Fin 3 → Fin 3) //
      (sbDigraph 3 3).IsOneFactor π ∧ π.IsCycleOn Set.univ} = 12 := by
  rw [card_isOneFactor_isCycleOn_eq_card_choiceSet (by decide) (by decide),
    card_choiceSet_isCycleOn_three_three]

/-- Exactly `2` choice sets $S \subseteq \Sigma_2^2$ yield a single $8$-cycle `choicePerm S` on
$\Sigma_2^3$. -/
theorem card_choiceSet_isCycleOn_two_three :
    Nat.card {S : Finset (Fin (3 - 1) → Fin 2) //
      (choicePerm (m := 2) (n := 3) S).IsCycleOn Set.univ} = 2 := by
  rw [card_choiceSet_isCycleOn_three_eq (by decide)]
  decide

/-- The digraph $\mathit{SB}(2, 3)$ has exactly `2` Hamiltonian-cycle successor permutations. -/
theorem card_isOneFactor_isCycleOn_two_three :
    Nat.card {π : Equiv.Perm (Fin 3 → Fin 2) //
      (sbDigraph 2 3).IsOneFactor π ∧ π.IsCycleOn Set.univ} = 2 := by
  rw [card_isOneFactor_isCycleOn_eq_card_choiceSet (by decide) (by decide),
    card_choiceSet_isCycleOn_two_three]

/-! ### Section 3: The Factorization $f_S = A_b \circ \sigma$ -/

/-- Prefix-controlled fiber bump permutation $A_b$ on `Fin n → Fin m`, sending
$(y_0, \dots, y_{n-1}) \mapsto (y_0, \dots, y_{n-2}, (y_{n-1} + b(y_0, \dots, y_{n-2})) \bmod m)$.
-/
def fiberBumpPerm {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm (Fin n → Fin m) where
  toFun y i :=
    if i.1 = n - 1 then
      ⟨((y i).1 + (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y i).pos⟩
    else
      y i
  invFun y i :=
    if i.1 = n - 1 then
      ⟨((y i).1 + m - (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y i).pos⟩
    else
      y i
  left_inv y := by
    funext i
    dsimp only
    have hpref : wordPrefix (fun k : Fin n ↦
        if k.1 = n - 1 then
          (⟨((y k).1 + (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y k).pos⟩ : Fin m)
        else y k) = wordPrefix y := by
      ext j
      have hj := j.2
      have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      simp only [wordPrefix_apply, ite_eq_right hne]
    split_ifs with hi
    · rw [hpref]
      exact Fin.ext (add_mod_sub_mod_cancel (y i).2 (by have := (b (wordPrefix y)).2; omega)
        (y i).pos)
    · rfl
  right_inv y := by
    funext i
    dsimp only
    have hpref : wordPrefix (fun k : Fin n ↦
        if k.1 = n - 1 then
          (⟨((y k).1 + m - (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y k).pos⟩ : Fin m)
        else y k) = wordPrefix y := by
      ext j
      have hj := j.2
      have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      simp only [wordPrefix_apply, ite_eq_right hne]
    split_ifs with hi
    · rw [hpref]
      exact Fin.ext (sub_mod_add_mod_cancel (y i).2 (by have := (b (wordPrefix y)).2; omega)
        (y i).pos)
    · rfl

/-- Definitional characterization of `fiberBumpPerm` on coordinates. -/
lemma fiberBumpPerm_def {m n : ℕ} (b : (Fin (n - 1) → Fin m) → Fin 2)
    (y : Fin n → Fin m) :
    ⇑(fiberBumpPerm b) y = fun i ↦
      if i.1 = n - 1 then
        ⟨((y i).1 + (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y i).pos⟩
      else
        y i := rfl

/-- Coordinate evaluation of `fiberBumpPerm b`. -/
@[simp, grind =] theorem fiberBumpPerm_apply {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) (y : Fin n → Fin m) (i : Fin n) :
    fiberBumpPerm b y i =
      if i.1 = n - 1 then
        ⟨((y i).1 + (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y i).pos⟩
      else
        y i := rfl

/-- Coordinate evaluation of `(fiberBumpPerm b).symm`. -/
@[simp, grind =] theorem fiberBumpPerm_symm_apply {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) (y : Fin n → Fin m) (i : Fin n) :
    (fiberBumpPerm b).symm y i =
      if i.1 = n - 1 then
        ⟨((y i).1 + m - (b (wordPrefix y)).1) % m, Nat.mod_lt _ (y i).pos⟩
      else
        y i := rfl

/-- Applying `fiberBumpPerm b` leaves the length-`(n - 1)` prefix unchanged. -/
@[simp] theorem wordPrefix_fiberBumpPerm {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) (y : Fin n → Fin m) :
    wordPrefix (fiberBumpPerm b y) = wordPrefix y := by
  ext j
  have hj := j.2
  have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
  rw [wordPrefix_apply, fiberBumpPerm_apply, ite_eq_right hne, wordPrefix_apply]

/-- Factorization of the FSR successor permutation:
`feedbackPerm b = fiberBumpPerm b * shiftPerm m n`. -/
theorem feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm {m n : ℕ}
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    feedbackPerm b = fiberBumpPerm b * shiftPerm m n := by
  ext x i
  rw [Equiv.Perm.mul_apply, fiberBumpPerm_apply, wordPrefix_shiftPerm, feedbackPerm_apply]
  split_ifs with hi
  · rw [shiftPerm_apply_ite, dite_eq_left hi]
  · rw [shiftPerm_apply_ite, dite_eq_right hi]

/-- Factorization of the choice-set successor permutation:
`choicePerm S = fiberBumpPerm (choiceFeedback S) * shiftPerm m n`. -/
theorem choicePerm_eq_fiberBumpPerm_mul_shiftPerm {m n : ℕ}
    (S : Finset (Fin (n - 1) → Fin m)) :
    choicePerm S = fiberBumpPerm (choiceFeedback S) * shiftPerm m n :=
  feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm (choiceFeedback S)

/-- Function-level composition form of the factorization $f_S = A_b \circ \sigma$. -/
theorem coe_choicePerm_eq_comp {m n : ℕ}
    (S : Finset (Fin (n - 1) → Fin m)) :
    ⇑(choicePerm S) = ⇑(fiberBumpPerm (choiceFeedback S)) ∘ ⇑(shiftPerm m n) := by
  rw [choicePerm_eq_fiberBumpPerm_mul_shiftPerm, Equiv.Perm.coe_mul]

/-- The benchmark choice set $S = \{(0)\} \subseteq \Sigma_3^1$ for $m = 3, n = 2$. -/
def exampleChoiceSet32 : Finset (Fin (2 - 1) → Fin 3) :=
  {fun _ : Fin 1 ↦ (0 : Fin 3)}

/-- On $\Sigma_3^2$, the cyclic shift $\sigma$ has three fixed points and three transpositions,
hence permutation sign $-1$. -/
theorem sign_shiftPerm_three_two :
    Equiv.Perm.sign (shiftPerm 3 2) = -1 := by decide

/-- On $\Sigma_3^2$ with $S = \{(0)\}$, the fiber bump permutation $A_b$ acts by two disjoint
$3$-cycles and has permutation sign $+1$. -/
theorem sign_fiberBumpPerm_exampleChoiceSet32 :
    Equiv.Perm.sign (fiberBumpPerm (m := 3) (n := 2) (choiceFeedback (m := 3) (n := 2)
      exampleChoiceSet32)) = 1 := by decide

/-- On $\Sigma_3^2$ with $S = \{(0)\}$, the successor permutation $f_S$ has permutation sign $-1$.
-/
theorem sign_choicePerm_exampleChoiceSet32 :
    Equiv.Perm.sign (choicePerm (m := 3) (n := 2) exampleChoiceSet32) = -1 := by decide

/-- On $\Sigma_3^2$ with $S = \{(0)\}$, the monochromatic word $(0, 0)$ is a fixed point of $f_S$.
-/
theorem choicePerm_exampleChoiceSet32_zero :
    choicePerm (m := 3) (n := 2) exampleChoiceSet32 (fun _ ↦ 0) = (fun _ ↦ 0) := by decide

/-- On $\Sigma_3^2$ with $S = \{(0)\}$, the state $(0, 1)$ lies on an $8$-cycle of $f_S$. -/
theorem minimalPeriod_choicePerm_exampleChoiceSet32 :
    Function.minimalPeriod (choicePerm (m := 3) (n := 2) exampleChoiceSet32) ![0, 1] = 8 := by
  let f : Equiv.Perm (Fin 2 → Fin 3) := choicePerm (m := 3) (n := 2) exampleChoiceSet32
  have h8 : (f ^ 8) ![0, 1] = ![0, 1] := by decide
  have hper_pt : Function.IsPeriodicPt f 8 ![0, 1] := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    exact h8
  have hne : ∀ k ∈ Finset.Icc 1 7, (f ^ k) ![0, 1] ≠ ![0, 1] := by decide
  set p : ℕ := Function.minimalPeriod f ![0, 1]
  have hle : p ≤ 8 := hper_pt.minimalPeriod_le (by decide)
  have hpos : 0 < p := hper_pt.minimalPeriod_pos (by decide)
  by_contra hlt
  have hmem : p ∈ Finset.Icc 1 7 := Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  have hfix : (f ^ p) ![0, 1] = ![0, 1] := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  exact hne _ hmem hfix

end Papers.arxiv_2605_09489
