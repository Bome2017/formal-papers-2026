module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08012.MarkedStates
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tight-Path Case of the Shadow Bound for Tight Trees

This module formalizes the tight-path case of Kalai's shadow bound for `r`-uniform hypergraphs
`H` on a vertex type `V` (`2 ≤ r`, `1 ≤ k`): if `H` contains no copy of the `k`-edge `r`-uniform
tight path `TauCeti.UniformHypergraph.tightPath r (k + r - 1)`, then
`r * #H.edges ≤ (k - 1) * #H.shadow`, and on a finite vertex type `V` over `ℝ` and `ℚ`,
`#H.edges ≤ ((k - 1) / r) * #H.shadow ≤ ((k - 1) / r) * (Fintype.card V).choose (r - 1)`.

For `r ≤ Fintype.card V`:
- `KalaiTightTrees.IsPathState` and `KalaiTightTrees.pathStates` define the subset `\mathcal{S}_l`
  of `markedStates H hr hn` consisting of states `(π, j)` whose prefix `permPrefixVerts π j`
  supports an `l`-edge tight path ending with the initial `(r - 1)`-tuple of `π`.
- `KalaiTightTrees.pathStates_one_eq_markedStates` proves the base case `\mathcal{S}_1 = \Omega`.
- `KalaiTightTrees.pathRotPerm` and `KalaiTightTrees.pathRotation` define the cyclic rotation map
  `Φ(π, j) = (π', j)` on marked states, preserving `permPrefixVerts π j` and the marked hyperedge
  while shifting the terminal `(r - 1)`-tuple.
- `KalaiTightTrees.card_pathStates_le_succ_add` establishes the transfer inequality
  `#(pathStates H hr hn l) ≤ #(pathStates H hr hn (l + 1)) + #(goodPermutations H hr hn)` by
  discarding the earliest state in each permutation fiber and mapping the remainder injectively via
  `pathRotation`.
- Iterating this transfer inequality when `tightPath r (k + r - 1)` does not embed into `H`
  (`pathStates_eq_empty_of_not_embeds_tightPath`) yields `card_edges_mul_le_of_tightPath_free`
  (handling `Fintype.card V < r` and restricting to the finite vertex support `H.edges.biUnion id`)
  and the real and rational bounds `card_edges_le_of_tightPath_free_real` and
  `card_edges_le_of_tightPath_free_rat`.

## Main declarations

- `KalaiTightTrees.IsPathState`, `KalaiTightTrees.isPathState_def`,
  `KalaiTightTrees.isPathState_iff`, `KalaiTightTrees.pathStates`, `KalaiTightTrees.pathStates_def`,
  `KalaiTightTrees.mem_pathStates_iff`, `KalaiTightTrees.pathStates_subset_markedStates`:
  path-supporting states `\mathcal{S}_l` and membership API.
- `KalaiTightTrees.pathStates_one_eq_markedStates`: base case `\mathcal{S}_1 = \Omega`.
- `KalaiTightTrees.pathRotPerm`, `KalaiTightTrees.pathRotation`, `KalaiTightTrees.pathRotation_def`,
  `KalaiTightTrees.permPrefixVerts_pathRotPerm_trans`,
  `KalaiTightTrees.insert_permShadowSet_pathRotPerm_trans`,
  `KalaiTightTrees.pathRotation_maps_markedStates`, `KalaiTightTrees.pathRotation_injective`,
  `KalaiTightTrees.pathRotation_injective_on_markedStates`: cyclic rotation `Φ` on permutations and
  marked states.
- `KalaiTightTrees.card_pathStates_le_succ_add`,
  `KalaiTightTrees.card_markedStates_le_pathStates_add`: path-transfer inequality and iterated
  marked-state upper bound.
- `KalaiTightTrees.pathStates_eq_empty_of_not_embeds_tightPath`,
  `KalaiTightTrees.card_edges_mul_le_of_tightPath_free`,
  `KalaiTightTrees.card_edges_le_of_tightPath_free_real`,
  `KalaiTightTrees.card_edges_le_choose_of_tightPath_free_real`,
  `KalaiTightTrees.card_edges_le_of_tightPath_free_rat`: vanishing of `pathStates` for
  tight-path-free hypergraphs and the tight-path shadow and binomial bounds.
- `KalaiTightTrees.singleEdge_three_fin4_tightPath_witness`,
  `KalaiTightTrees.complete_three_fin4_tightPath_witness`,
  `KalaiTightTrees.triangle_two_fin4_tightPath_witness`: concrete non-vacuity and equality-case
  tightness witnesses on `Fin 4`.

## Source correspondence

- `TightTreesArxiv.tex` (Section 3, lines 214–287):
  - Path-supporting states $\mathcal{S}_\ell$ (, lines 214–225):
    `KalaiTightTrees.IsPathState`, `KalaiTightTrees.pathStates`.
  - Base case $\mathcal{S}_1 = \Omega$ (, lines 226–230):
    `KalaiTightTrees.pathStates_one_eq_markedStates`.
  - Cyclic path rotation $\Phi$ and prefix/edge invariance (,
    , lines 247–264): `KalaiTightTrees.pathRotPerm`,
    `KalaiTightTrees.pathRotation`, `KalaiTightTrees.permPrefixVerts_pathRotPerm_trans`,
    `KalaiTightTrees.insert_permShadowSet_pathRotPerm_trans`,
    `KalaiTightTrees.pathRotation_maps_markedStates`,
    `KalaiTightTrees.pathRotation_injective_on_markedStates`.
  - Path-transfer lemma (, , lines 234–275):
    `KalaiTightTrees.card_pathStates_le_succ_add`.
  - Tight-path case of Kalai's shadow bound (`thm:main`, , lines 277–286):
    `KalaiTightTrees.pathStates_eq_empty_of_not_embeds_tightPath`,
    `KalaiTightTrees.card_edges_mul_le_of_tightPath_free`,
    `KalaiTightTrees.card_edges_le_of_tightPath_free_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section PathStates

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A marked state `s = (π, j) ∈ markedStates H hr hn` is a **path-supporting state** of length
`l` if `permPrefixVerts s.1 s.2` contains `l + r - 1` distinct vertices `x 0, ..., x (l + r - 2)`
whose consecutive `r`-element windows lie in `H.edges` and whose final `r - 1` vertices equal
`(s.1 0, ..., s.1 (r - 2))`. -/
def IsPathState (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (l : ℕ) (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) : Prop :=
  s ∈ markedStates H hr hn ∧
    ∃ x : Fin (l + r - 1) → V,
      Function.Injective x ∧
      (∀ a, x a ∈ permPrefixVerts s.1 s.2) ∧
      (∀ (i : ℕ) (hi : i + r ≤ l + r - 1),
        (Finset.univ.image fun k : Fin r ↦ x ⟨i + k.1, by omega⟩) ∈ H.edges) ∧
      (∀ k : Fin (r - 1), x ⟨l + k.1, by omega⟩ = s.1 ⟨k.1, by omega⟩)

/-- Definitional unfolding of `IsPathState H hr hn l s`. -/
lemma isPathState_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (l : ℕ)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    IsPathState H hr hn l s =
      (s ∈ markedStates H hr hn ∧
        ∃ x : Fin (l + r - 1) → V,
          Function.Injective x ∧
          (∀ a, x a ∈ permPrefixVerts s.1 s.2) ∧
          (∀ (i : ℕ) (hi : i + r ≤ l + r - 1),
            (Finset.univ.image fun k : Fin r ↦ x ⟨i + k.1, by omega⟩) ∈ H.edges) ∧
          (∀ k : Fin (r - 1), x ⟨l + k.1, by omega⟩ = s.1 ⟨k.1, by omega⟩)) :=
  rfl

/-- Logical characterization of `IsPathState H hr hn l s`. -/
@[simp, grind =]
lemma isPathState_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {l : ℕ}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} :
    IsPathState H hr hn l s ↔
      s ∈ markedStates H hr hn ∧
        ∃ x : Fin (l + r - 1) → V,
          Function.Injective x ∧
          (∀ a, x a ∈ permPrefixVerts s.1 s.2) ∧
          (∀ (i : ℕ) (hi : i + r ≤ l + r - 1),
            (Finset.univ.image fun k : Fin r ↦ x ⟨i + k.1, by omega⟩) ∈ H.edges) ∧
          (∀ k : Fin (r - 1), x ⟨l + k.1, by omega⟩ = s.1 ⟨k.1, by omega⟩) :=
  Iff.rfl

/-- The finset `\mathcal{S}_l` of marked states supporting an `l`-edge tight path ending at the
initial `(r - 1)`-tuple of `s.1`. -/
noncomputable def pathStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (l : ℕ) :
    Finset ((Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) := by
  classical
  exact (markedStates H hr hn).filter (IsPathState H hr hn l)

/-- Definitional unfolding of `pathStates H hr hn l`. -/
lemma pathStates_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (l : ℕ) :
    pathStates H hr hn l =
      @Finset.filter _ (IsPathState H hr hn l) (Classical.decPred _) (markedStates H hr hn) := by
  classical
  ext s
  simp [pathStates]

/-- A state `s` belongs to `pathStates H hr hn l` iff `IsPathState H hr hn l s`. -/
@[simp, grind =]
lemma mem_pathStates_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {l : ℕ}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} :
    s ∈ pathStates H hr hn l ↔ IsPathState H hr hn l s := by
  rw [pathStates_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨And.right, fun hs ↦ ⟨(isPathState_iff.mp hs).1, hs⟩⟩

/-- Every path-supporting state belongs to `markedStates H hr hn`. -/
lemma pathStates_subset_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (l : ℕ) :
    pathStates H hr hn l ⊆ markedStates H hr hn := by
  intro s hs
  exact (isPathState_iff.mp (mem_pathStates_iff.mp hs)).1

/-- Base case: every marked state `(π, j)` supports the one-edge tight path
`(π j, π 0, ..., π (r - 2))`, so `pathStates H hr hn 1 = markedStates H hr hn`. -/
theorem pathStates_one_eq_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    pathStates H hr hn 1 = markedStates H hr hn := by
  apply Finset.Subset.antisymm (pathStates_subset_markedStates H hr hn 1)
  intro s hs
  rcases s with ⟨π, j⟩
  obtain ⟨hrj, hed⟩ := mem_markedStates_iff.mp hs
  dsimp only at hrj hed
  refine mem_pathStates_iff.mpr (isPathState_iff.mpr ⟨hs, ?_⟩)
  let x : Fin (1 + r - 1) → V := fun a ↦
    if ha : a.1 = 0 then π j else π ⟨a.1 - 1, by omega⟩
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro a b hEq
    dsimp only [x] at hEq
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hEq
      have hval : j.1 = b.1 - 1 := congrArg Fin.val (π.injective hEq)
      omega
    · simp only [ha, hb, ↓reduceDIte] at hEq
      have hval : a.1 - 1 = j.1 := congrArg Fin.val (π.injective hEq)
      omega
    · simp only [ha, hb, ↓reduceDIte] at hEq
      have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val (π.injective hEq)
      exact Fin.ext (by omega)
  · intro a
    dsimp only [x]
    by_cases ha : a.1 = 0
    · simp only [ha, ↓reduceDIte]
      exact apply_mem_permPrefixVerts π j
    · simp only [ha, ↓reduceDIte]
      refine permShadowSet_subset_permPrefixVerts hr hn π hrj ?_
      rw [mem_permShadowSet_iff, π.symm_apply_apply]
      dsimp only
      omega
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have himg :
        (Finset.univ.image fun k : Fin r ↦ x ⟨0 + k.1, by omega⟩) =
          insert (π j) (permShadowSet hr hn π) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        mem_permShadowSet_iff, x]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : (0 + k.1) = 0
        · simp [hk]
        · right
          simp only [hk, ↓reduceDIte, π.symm_apply_apply]
          omega
      · intro hv
        rcases hv with rfl | hv
        · exact ⟨⟨0, by omega⟩, by simp⟩
        · refine ⟨⟨(π.symm v).1 + 1, by omega⟩, ?_⟩
          have hne : 0 + ((π.symm v).1 + 1) ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          have hidx :
              (⟨0 + ((π.symm v).1 + 1) - 1, by omega⟩ : Fin (Fintype.card V)) = π.symm v :=
            Fin.ext (by simp)
          rw [hidx, π.apply_symm_apply]
    rwa [himg]
  · intro k
    have hne : 1 + k.1 ≠ 0 := by omega
    dsimp only [x]
    simp only [hne, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)

end PathStates

section PathRotation

variable {r : ℕ} {V : Type*} [Fintype V]

/-- Cyclic index permutation `σ` on `Fin (Fintype.card V)` rotating `0 ↦ 1 ↦ ... ↦ r - 2 ↦ j ↦ 0`
and fixing all other indices (for `r = 2`, the transposition swapping `0` and `j`). Under
`σ.trans π`, the initial `(r - 1)`-tuple and `j`-th entry of `π` rotate from
`(a_1, a_2, ..., a_{r-1}, ..., x)` to `(a_2, ..., a_{r-1}, x, ..., a_1)`. -/
def pathRotPerm (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) : Equiv.Perm (Fin (Fintype.card V)) where
  toFun k :=
    if h1 : k.1 + 1 < r - 1 then ⟨k.1 + 1, by omega⟩
    else if h2 : k.1 = r - 2 then j
    else if h3 : k = j then ⟨0, by omega⟩
    else k
  invFun m :=
    if h1 : m.1 = 0 then j
    else if h2 : m.1 < r - 1 then ⟨m.1 - 1, by omega⟩
    else if h3 : m = j then ⟨r - 2, by omega⟩
    else m
  left_inv k := by
    dsimp only
    by_cases h1 : k.1 + 1 < r - 1
    · simp only [h1, ↓reduceDIte]
      have hne0 : k.1 + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · by_cases h2 : k.1 = r - 2
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        have hj0 : j.1 ≠ 0 := by omega
        have hjlt : ¬ j.1 < r - 1 := by omega
        simp only [hj0, hjlt, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · by_cases h3 : k = j
        · subst h3
          simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, h2, h3, ↓reduceDIte]
          have hk0 : k.1 ≠ 0 := by omega
          have hklt : ¬ k.1 < r - 1 := by omega
          simp only [hk0, hklt, ↓reduceDIte]
  right_inv m := by
    dsimp only
    by_cases h1 : m.1 = 0
    · simp only [h1, ↓reduceDIte]
      have hj1 : ¬ j.1 + 1 < r - 1 := by omega
      have hj2 : j.1 ≠ r - 2 := by omega
      simp only [hj1, hj2, ↓reduceDIte]
      exact Fin.ext h1.symm
    · by_cases h2 : m.1 < r - 1
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte]
        have hm1 : m.1 - 1 + 1 < r - 1 := by omega
        simp only [hm1, ↓reduceDIte]
        exact Fin.ext (by dsimp only; omega)
      · by_cases h3 : m = j
        · subst h3
          simp only [h1, h2, ↓reduceDIte]
          split_ifs <;> first | rfl | omega
        · simp only [h1, h2, h3, ↓reduceDIte]
          have hm1 : ¬ m.1 + 1 < r - 1 := by omega
          have hm2 : m.1 ≠ r - 2 := by omega
          simp only [hm1, hm2, ↓reduceDIte]

/-- Evaluation of `pathRotPerm` at indices `k` with `k.1 + 1 < r - 1`. -/
lemma pathRotPerm_apply_lt (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) {k : Fin (Fintype.card V)} (hk : k.1 + 1 < r - 1) :
    pathRotPerm hr hn hj k = ⟨k.1 + 1, by omega⟩ := by
  dsimp only [pathRotPerm, Equiv.coe_fn_mk]
  split_ifs
  rfl

/-- Evaluation of `pathRotPerm` at `k.1 = r - 2`. -/
lemma pathRotPerm_apply_sub_two (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) {k : Fin (Fintype.card V)} (hk : k.1 = r - 2) :
    pathRotPerm hr hn hj k = j := by
  dsimp only [pathRotPerm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `pathRotPerm` at the marked index `j`. -/
@[simp]
lemma pathRotPerm_apply_self (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) :
    pathRotPerm hr hn hj j = ⟨0, by omega⟩ := by
  dsimp only [pathRotPerm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `pathRotPerm` away from `{0, ..., r - 2, j}`. -/
lemma pathRotPerm_apply_other (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) {k : Fin (Fintype.card V)} (hk : r - 1 ≤ k.1) (hkj : k ≠ j) :
    pathRotPerm hr hn hj k = k := by
  dsimp only [pathRotPerm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- Inverse evaluation of `pathRotPerm` at `m.1 = 0`. -/
lemma pathRotPerm_symm_apply_zero (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) {m : Fin (Fintype.card V)} (hm : m.1 = 0) :
    (pathRotPerm hr hn hj).symm m = j := by
  dsimp only [pathRotPerm, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs
  rfl

/-- Inverse evaluation of `pathRotPerm` at `0 < m.1 < r - 1`. -/
lemma pathRotPerm_symm_apply_lt (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) {m : Fin (Fintype.card V)}
    (hm0 : 0 < m.1) (hm : m.1 < r - 1) :
    (pathRotPerm hr hn hj).symm m = ⟨m.1 - 1, by omega⟩ := by
  dsimp only [pathRotPerm, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- Inverse evaluation of `pathRotPerm` at `j`. -/
@[simp]
lemma pathRotPerm_symm_apply_self (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    (pathRotPerm hr hn hj).symm j = ⟨r - 2, by omega⟩ := by
  dsimp only [pathRotPerm, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- Inverse evaluation of `pathRotPerm` away from `{0, ..., r - 2, j}`. -/
lemma pathRotPerm_symm_apply_other (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) {m : Fin (Fintype.card V)}
    (hm : r - 1 ≤ m.1) (hmj : m ≠ j) :
    (pathRotPerm hr hn hj).symm m = m := by
  dsimp only [pathRotPerm, Equiv.symm, Equiv.coe_fn_mk]
  split_ifs <;> first | rfl | omega

/-- `pathRotPerm` preserves the initial prefix `{k | k ≤ j}`. -/
lemma pathRotPerm_le_iff (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) (k : Fin (Fintype.card V)) :
    pathRotPerm hr hn hj k ≤ j ↔ k ≤ j := by
  by_cases h1 : k.1 + 1 < r - 1
  · rw [pathRotPerm_apply_lt hr hn hj h1]
    simp only [Fin.le_def]
    omega
  · by_cases h2 : k.1 = r - 2
    · rw [pathRotPerm_apply_sub_two hr hn hj h2]
      simp only [le_refl, Fin.le_def, true_iff]
      omega
    · by_cases h3 : k = j
      · subst h3
        rw [pathRotPerm_apply_self]
        simp [Fin.le_def]
      · rw [pathRotPerm_apply_other hr hn hj (by omega) h3]

/-- The inverse of `pathRotPerm` preserves the initial prefix `{m | m ≤ j}`. -/
lemma pathRotPerm_symm_le_iff (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : r - 1 ≤ j.1) (m : Fin (Fintype.card V)) :
    (pathRotPerm hr hn hj).symm m ≤ j ↔ m ≤ j := by
  have h := pathRotPerm_le_iff hr hn hj ((pathRotPerm hr hn hj).symm m)
  simpa using h.symm

/-- The path-rotation map `Φ` sending `(π, j)` with `r - 1 ≤ j.1` to
`((pathRotPerm hr hn hj).trans π, j)` (and fixing states with `j.1 < r - 1`). -/
def pathRotation (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V) :=
  if hj : r - 1 ≤ s.2.1 then ((pathRotPerm hr hn hj).trans s.1, s.2) else s

/-- Definitional unfolding of `pathRotation hr hn s`. -/
lemma pathRotation_def (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    pathRotation hr hn s =
      if hj : r - 1 ≤ s.2.1 then ((pathRotPerm hr hn hj).trans s.1, s.2) else s :=
  rfl

/-- Explicit evaluation of `pathRotation hr hn s` when `r - 1 ≤ s.2.1`. -/
lemma pathRotation_of_le (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} (hj : r - 1 ≤ s.2.1) :
    pathRotation hr hn s = ((pathRotPerm hr hn hj).trans s.1, s.2) := by
  simp only [pathRotation_def, hj, ↓reduceDIte]

/-- `pathRotation` preserves the marked index `s.2`. -/
@[simp, grind =]
lemma pathRotation_snd (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :
    (pathRotation hr hn s).2 = s.2 := by
  rw [pathRotation_def]
  split_ifs <;> rfl

/-- `pathRotation` is globally injective on `(Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)`.
-/
theorem pathRotation_injective (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) :
    Function.Injective (pathRotation hr hn) := by
  intro s₁ s₂ hEq
  have hsnd : s₁.2 = s₂.2 := by
    have h2 := congrArg Prod.snd hEq
    simpa using h2
  rcases s₁ with ⟨π₁, j₁⟩
  rcases s₂ with ⟨π₂, j₂⟩
  dsimp only at hsnd
  subst hsnd
  by_cases hj : r - 1 ≤ j₁.1
  · rw [pathRotation_of_le hr hn hj, pathRotation_of_le hr hn hj] at hEq
    have hfst := congrArg Prod.fst hEq
    dsimp only at hfst
    have hπ : π₁ = π₂ := by
      ext k
      have h' := DFunLike.congr_fun hfst ((pathRotPerm hr hn hj).symm k)
      simpa using h'
    rw [hπ]
  · simp only [pathRotation_def, hj, ↓reduceDIte] at hEq
    exact hEq

variable [DecidableEq V]

/-- Rotating by `pathRotPerm` preserves the prefix vertex set `permPrefixVerts π j`. -/
theorem permPrefixVerts_pathRotPerm_trans (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    permPrefixVerts ((pathRotPerm hr hn hj).trans π) j = permPrefixVerts π j := by
  ext v
  rw [mem_permPrefixVerts_iff, mem_permPrefixVerts_iff, Equiv.symm_trans_apply,
    pathRotPerm_symm_le_iff]

/-- Membership in the initial `(r - 1)`-set after applying `pathRotPerm`. -/
lemma mem_permShadowSet_pathRotPerm_trans_iff (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) (v : V) :
    v ∈ permShadowSet hr hn ((pathRotPerm hr hn hj).trans π) ↔
      (v ∈ permShadowSet hr hn π ∧ v ≠ π ⟨0, by omega⟩) ∨ v = π j := by
  rw [mem_permShadowSet_iff, mem_permShadowSet_iff, Equiv.symm_trans_apply]
  set m := π.symm v
  by_cases hm0 : m.1 = 0
  · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
    have hv_eq : v = π ⟨0, by omega⟩ := by
      rw [← π.apply_symm_apply v]
      exact congrArg π hm_eq
    have hne0j : π ⟨0, by omega⟩ ≠ π j := fun h ↦ by
      have hval := congrArg Fin.val (π.injective h)
      dsimp only at hval
      omega
    rw [pathRotPerm_symm_apply_zero hr hn hj hm0]
    simp only [hv_eq, hne0j, ne_eq, not_true_eq_false, and_false, false_or, iff_false, not_lt]
    exact hj
  · by_cases hmlt : m.1 < r - 1
    · rw [pathRotPerm_symm_apply_lt hr hn hj (by omega) hmlt]
      have hv_ne : v ≠ π ⟨0, by omega⟩ := fun h ↦ by
        have hm_eq : m = ⟨0, by omega⟩ := π.symm_apply_eq.mpr h
        exact hm0 (congrArg Fin.val hm_eq)
      exact ⟨fun _ ↦ Or.inl ⟨hmlt, hv_ne⟩, fun _ ↦ by dsimp only; omega⟩
    · by_cases hmj : m = j
      · subst hmj
        rw [pathRotPerm_symm_apply_self hr hn hj]
        have hv_eq : v = π m := (π.apply_symm_apply v).symm
        exact ⟨fun _ ↦ Or.inr hv_eq, fun _ ↦ by dsimp only; omega⟩
      · rw [pathRotPerm_symm_apply_other hr hn hj (by omega) hmj]
        have hv_nej : v ≠ π j := fun h ↦ hmj (π.symm_apply_eq.mpr h)
        exact ⟨fun h ↦ absurd h hmlt,
          fun h ↦ h.elim (fun h' ↦ absurd h'.1 hmlt) (fun h' ↦ absurd h' hv_nej)⟩

/-- Rotating by `pathRotPerm` preserves the marked `r`-element vertex set
`insert (π j) (permShadowSet hr hn π)`. -/
theorem insert_permShadowSet_pathRotPerm_trans (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    insert (((pathRotPerm hr hn hj).trans π) j)
        (permShadowSet hr hn ((pathRotPerm hr hn hj).trans π)) =
      insert (π j) (permShadowSet hr hn π) := by
  ext v
  have happ : ((pathRotPerm hr hn hj).trans π) j = π ⟨0, by omega⟩ := by
    rw [Equiv.trans_apply, pathRotPerm_apply_self]
  have h0_mem : π ⟨0, by omega⟩ ∈ permShadowSet hr hn π := by
    rw [mem_permShadowSet_iff, π.symm_apply_apply]
    dsimp only
    omega
  rw [Finset.mem_insert, Finset.mem_insert, happ, mem_permShadowSet_pathRotPerm_trans_iff]
  constructor
  · rintro (rfl | ⟨hv, _⟩ | rfl)
    · exact Or.inr h0_mem
    · exact Or.inr hv
    · exact Or.inl rfl
  · rintro (rfl | hv)
    · exact Or.inr (Or.inr rfl)
    · by_cases hv0 : v = π ⟨0, by omega⟩
      · exact Or.inl hv0
      · exact Or.inr (Or.inl ⟨hv, hv0⟩)

/-- `pathRotation` maps `markedStates H hr hn` into itself. -/
theorem pathRotation_maps_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)}
    (hs : s ∈ markedStates H hr hn) :
    pathRotation hr hn s ∈ markedStates H hr hn := by
  rcases s with ⟨π, j⟩
  obtain ⟨hj, hed⟩ := mem_markedStates_iff.mp hs
  dsimp only at hj hed
  rw [pathRotation_of_le hr hn hj, mem_markedStates_iff]
  refine ⟨hj, ?_⟩
  dsimp only
  rwa [insert_permShadowSet_pathRotPerm_trans hr hn π hj]

/-- `pathRotation` is injective on `markedStates H hr hn`. -/
theorem pathRotation_injective_on_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    Set.InjOn (pathRotation hr hn) (markedStates H hr hn) :=
  (pathRotation_injective hr hn).injOn

end PathRotation

section PathTransfer

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma pathRotation_mem_pathStates_succ {H : TauCeti.UniformHypergraph r V}
    {hr : 2 ≤ r} {hn : r ≤ Fintype.card V} {l : ℕ} (hl : 1 ≤ l)
    {π : Fin (Fintype.card V) ≃ V} {i j : Fin (Fintype.card V)} (hij : i < j)
    (hi : (π, i) ∈ pathStates H hr hn l) (hj : (π, j) ∈ pathStates H hr hn l) :
    pathRotation hr hn (π, j) ∈ pathStates H hr hn (l + 1) := by
  have hj_marked : (π, j) ∈ markedStates H hr hn := pathStates_subset_markedStates H hr hn l hj
  obtain ⟨hrj, hed⟩ := mem_markedStates_iff.mp hj_marked
  dsimp only at hrj hed
  have hrot_marked : pathRotation hr hn (π, j) ∈ markedStates H hr hn :=
    pathRotation_maps_markedStates H hr hn hj_marked
  rw [pathRotation_of_le hr hn hrj] at hrot_marked ⊢
  set π' := (pathRotPerm hr hn hrj).trans π
  obtain ⟨_, x, hx_inj, hx_pref, hx_edges, hx_end⟩ := isPathState_iff.mp (mem_pathStates_iff.mp hi)
  dsimp only at hx_pref hx_end
  refine mem_pathStates_iff.mpr (isPathState_iff.mpr ⟨hrot_marked, ?_⟩)
  let y : Fin ((l + 1) + r - 1) → V := fun a ↦
    if ha : a.1 < l + r - 1 then x ⟨a.1, ha⟩ else π j
  have hnot_range : ∀ a : Fin (l + r - 1), x a ≠ π j := fun a hEq ↦ by
    have ha_pref : x a ∈ permPrefixVerts π i := hx_pref a
    rw [mem_permPrefixVerts_iff, hEq, π.symm_apply_apply] at ha_pref
    exact absurd ha_pref (not_le_of_gt hij)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro a b hEq
    dsimp only [y] at hEq
    by_cases ha : a.1 < l + r - 1 <;> by_cases hb : b.1 < l + r - 1
    · simp only [ha, hb, ↓reduceDIte] at hEq
      have hinj : (⟨a.1, ha⟩ : Fin (l + r - 1)) = ⟨b.1, hb⟩ := hx_inj hEq
      have hval := congrArg (Fin.val : Fin (l + r - 1) → ℕ) hinj
      exact Fin.ext hval
    · simp only [ha, hb, ↓reduceDIte] at hEq
      exact absurd hEq (hnot_range ⟨a.1, ha⟩)
    · simp only [ha, hb, ↓reduceDIte] at hEq
      exact absurd hEq.symm (hnot_range ⟨b.1, hb⟩)
    · exact Fin.ext (by omega)
  · intro a
    dsimp only [y]
    rw [permPrefixVerts_pathRotPerm_trans hr hn π hrj]
    by_cases ha : a.1 < l + r - 1
    · simp only [ha, ↓reduceDIte]
      exact permPrefixVerts_mono π hij.le (hx_pref ⟨a.1, ha⟩)
    · simp only [ha, ↓reduceDIte]
      exact apply_mem_permPrefixVerts π j
  · intro m hm
    by_cases hml : m < l
    · have hm_le : m + r ≤ l + r - 1 := by omega
      have himg :
          (Finset.univ.image fun k : Fin r ↦ y ⟨m + k.1, by omega⟩) =
            Finset.univ.image fun k : Fin r ↦ x ⟨m + k.1, by omega⟩ := by
        congr 1
        ext k
        dsimp only [y]
        have hlt : m + k.1 < l + r - 1 := by omega
        simp [hlt]
      rw [himg]
      exact hx_edges m hm_le
    · have hml_eq : m = l := by omega
      have himg_shift :
          (Finset.univ.image fun k : Fin r ↦ y ⟨m + k.1, by omega⟩) =
            Finset.univ.image fun k : Fin r ↦ y ⟨l + k.1, by omega⟩ := by
        congr 1
        ext k
        congr 1
        exact Fin.ext (by dsimp only; omega)
      have himg :
          (Finset.univ.image fun k : Fin r ↦ y ⟨l + k.1, by omega⟩) =
            insert (π j) (permShadowSet hr hn π) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          mem_permShadowSet_iff, y]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk : l + k.1 < l + r - 1
          · right
            simp only [hk, ↓reduceDIte]
            have hk' : k.1 < r - 1 := by omega
            have hidx :
                (⟨l + k.1, hk⟩ : Fin (l + r - 1)) =
                  ⟨l + (⟨k.1, hk'⟩ : Fin (r - 1)).1, by omega⟩ :=
              rfl
            rw [hidx, hx_end ⟨k.1, hk'⟩, π.symm_apply_apply]
            exact hk'
          · left
            simp [hk]
        · intro hv
          rcases hv with rfl | hv
          · refine ⟨⟨r - 1, by omega⟩, ?_⟩
            have hlt_eq : ¬ l + (⟨r - 1, by omega⟩ : Fin r).1 < l + r - 1 := by
              dsimp only
              omega
            simp [hlt_eq]
          · refine ⟨⟨(π.symm v).1, by omega⟩, ?_⟩
            have hlt : l + (⟨(π.symm v).1, by omega⟩ : Fin r).1 < l + r - 1 := by
              dsimp only
              omega
            simp only [hlt, ↓reduceDIte]
            have hidx :
                (⟨l + (⟨(π.symm v).1, by omega⟩ : Fin r).1, hlt⟩ : Fin (l + r - 1)) =
                  ⟨l + (⟨(π.symm v).1, hv⟩ : Fin (r - 1)).1, by omega⟩ :=
              Fin.ext rfl
            rw [hidx, hx_end ⟨(π.symm v).1, hv⟩]
            have hidx2 : (⟨(π.symm v).1, by omega⟩ : Fin (Fintype.card V)) = π.symm v :=
              Fin.ext rfl
            rw [hidx2, π.apply_symm_apply]
      rw [himg_shift, himg]
      exact hed
  · intro k
    dsimp only [y]
    change (if ha : (l + 1) + k.1 < l + r - 1 then _ else _) = π' ⟨k.1, by omega⟩
    by_cases hk : k.1 + 1 < r - 1
    · have hlt : (l + 1) + k.1 < l + r - 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx :
          (⟨(l + 1) + k.1, hlt⟩ : Fin (l + r - 1)) =
            ⟨l + (⟨k.1 + 1, hk⟩ : Fin (r - 1)).1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hx_end ⟨k.1 + 1, hk⟩]
      dsimp only [π']
      rw [Equiv.trans_apply, pathRotPerm_apply_lt hr hn hrj hk]
    · have hk2 : k.1 = r - 2 := by omega
      have hnot : ¬ (l + 1) + k.1 < l + r - 1 := by omega
      simp only [hnot, ↓reduceDIte]
      dsimp only [π']
      rw [Equiv.trans_apply, pathRotPerm_apply_sub_two hr hn hrj hk2]

/-- **Path-transfer lemma**: for every `l ≥ 1`,
`#(pathStates H hr hn l) ≤ #(pathStates H hr hn (l + 1)) + #(goodPermutations H hr hn)`. -/
theorem card_pathStates_le_succ_add (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {l : ℕ} (hl : 1 ≤ l) :
    #(pathStates H hr hn l) ≤ #(pathStates H hr hn (l + 1)) + #(goodPermutations H hr hn) := by
  classical
  let D : Finset ((Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :=
    (pathStates H hr hn l).filter fun s ↦
      ∀ i : Fin (Fintype.card V), i < s.2 → (s.1, i) ∉ pathStates H hr hn l
  have hD_sub : D ⊆ pathStates H hr hn l := Finset.filter_subset _ _
  have hD_card : #D ≤ #(goodPermutations H hr hn) := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro s hs
      exact fst_mem_goodPermutations_of_mem_markedStates
        (pathStates_subset_markedStates H hr hn l (hD_sub hs))
    · intro s₁ hs₁ s₂ hs₂ hEq
      have hs₁_f := Finset.mem_filter.mp hs₁
      have hs₂_f := Finset.mem_filter.mp hs₂
      rcases s₁ with ⟨π₁, j₁⟩
      rcases s₂ with ⟨π₂, j₂⟩
      dsimp only at hEq hs₁_f hs₂_f
      subst hEq
      rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
      · exact absurd hs₁_f.1 (hs₂_f.2 j₁ h12)
      · rfl
      · exact absurd hs₂_f.1 (hs₁_f.2 j₂ h21)
  have hR_card : #(pathStates H hr hn l \ D) ≤ #(pathStates H hr hn (l + 1)) := by
    refine Finset.card_le_card_of_injOn (pathRotation hr hn) ?_ ?_
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hs_mem, hs_notD⟩
      have hnot : ¬ ∀ i : Fin (Fintype.card V), i < s.2 → (s.1, i) ∉ pathStates H hr hn l :=
        fun h ↦ hs_notD (Finset.mem_filter.mpr ⟨hs_mem, h⟩)
      push Not at hnot
      rcases hnot with ⟨i, hij, hi⟩
      rcases s with ⟨π, j⟩
      exact pathRotation_mem_pathStates_succ hl hij hi hs_mem
    · intro s₁ hs₁ s₂ hs₂ hEq
      exact pathRotation_injective_on_markedStates H hr hn
        (pathStates_subset_markedStates H hr hn l (Finset.mem_sdiff.mp hs₁).1)
        (pathStates_subset_markedStates H hr hn l (Finset.mem_sdiff.mp hs₂).1) hEq
  have hsplit := Finset.card_sdiff_add_card_eq_card hD_sub
  omega

/-- Iterating the path-transfer inequality from `1` to `k ≥ 1`:
`#(markedStates H hr hn) ≤ #(pathStates H hr hn k) + (k - 1) * #(goodPermutations H hr hn)`. -/
theorem card_markedStates_le_pathStates_add (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    #(markedStates H hr hn) ≤
      #(pathStates H hr hn k) + (k - 1) * #(goodPermutations H hr hn) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pathStates_one_eq_markedStates]
    simp
  | @succ m hm ih =>
    have hstep := card_pathStates_le_succ_add H hr hn hm
    have hsub : m - 1 + 1 = m := by omega
    calc
      #(markedStates H hr hn)
          ≤ #(pathStates H hr hn m) + (m - 1) * #(goodPermutations H hr hn) := ih
      _ ≤ (#(pathStates H hr hn (m + 1)) + #(goodPermutations H hr hn)) +
            (m - 1) * #(goodPermutations H hr hn) := Nat.add_le_add_right hstep _
      _ = #(pathStates H hr hn (m + 1)) + (m - 1 + 1) * #(goodPermutations H hr hn) := by ring
      _ = #(pathStates H hr hn (m + 1)) + (m + 1 - 1) * #(goodPermutations H hr hn) := by
        rw [hsub, Nat.add_sub_cancel]

/-- If the `k`-edge `r`-uniform tight path `tightPath r (k + r - 1)` does not embed into `H`,
then `pathStates H hr hn k = ∅`. -/
theorem pathStates_eq_empty_of_not_embeds_tightPath (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) {k : ℕ}
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    pathStates H hr hn k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨_, x, hx_inj, _, hx_edges, _⟩ := isPathState_iff.mp (mem_pathStates_iff.mp hs)
  apply hfree
  rw [TauCeti.UniformHypergraph.embeds_iff]
  refine ⟨x, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hx_inj, ?_⟩⟩
  rw [TauCeti.UniformHypergraph.isHom_iff]
  intro e he
  rcases TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  have himg :
      (TauCeti.UniformHypergraph.tightPathEdge r (k + r - 1) i).image x =
        Finset.univ.image fun m : Fin r ↦ x ⟨i + m.1, by omega⟩ := by
    ext v
    simp only [Finset.mem_image, TauCeti.UniformHypergraph.mem_tightPathEdge_iff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨hij, hjr⟩, rfl⟩
      refine ⟨⟨j.1 - i, by omega⟩, ?_⟩
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · rintro ⟨m, rfl⟩
      exact ⟨⟨i + m.1, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  rw [himg]
  exact hx_edges i hi

end PathTransfer

section MainTheorem

private lemma card_edges_mul_le_of_tightPath_free_subtype {r k : ℕ} {V : Type*} [DecidableEq V]
    (S : Finset V) (H : TauCeti.UniformHypergraph r ↥S) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    r * #H.edges ≤ (k - 1) * #H.shadow := by
  by_cases hn : r ≤ Fintype.card ↥S
  · have hM := card_markedStates_le_pathStates_add H hr hn hk
    rw [pathStates_eq_empty_of_not_embeds_tightPath H hr hn hfree, Finset.card_empty, zero_add]
      at hM
    rw [card_markedStates, card_goodPermutations] at hM
    have hfact : r * (r - 1)! = r ! := Nat.mul_factorial_pred (by omega)
    have hM' :
        (r * #H.edges) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) ≤
          ((k - 1) * #H.shadow) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) := by
      calc
        (r * #H.edges) * ((r - 1)! * (Fintype.card ↥S - r + 1)!)
            = (r * (r - 1)!) * #H.edges * (Fintype.card ↥S - r + 1)! := by ring
        _ = r ! * #H.edges * (Fintype.card ↥S - r + 1)! := by rw [hfact]
        _ ≤ (k - 1) * ((r - 1)! * #H.shadow * (Fintype.card ↥S - r + 1)!) := hM
        _ = ((k - 1) * #H.shadow) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) := by ring
    have hpos : 0 < (r - 1)! * (Fintype.card ↥S - r + 1)! :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.le_of_mul_le_mul_right hM' hpos
  · have hem : H.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hcard : #e = r := H.edge_card e he
      have hle : #e ≤ Fintype.card ↥S := (Finset.card_le_univ e).trans_eq Finset.card_univ
      omega
    rw [hem, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- **Tight-path case of the shadow bound** (integral form): for `2 ≤ r` and `1 ≤ k`, every
`tightPath r (k + r - 1)`-free `r`-uniform hypergraph `H` on a vertex type `V` satisfies
`r * #H.edges ≤ (k - 1) * #H.shadow`. -/
theorem card_edges_mul_le_of_tightPath_free {r k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    r * #H.edges ≤ (k - 1) * #H.shadow := by
  let S : Finset V := H.edges.biUnion id
  let emb : ↥S ↪ V := Function.Embedding.subtype _
  let mapUp : Finset ↥S ↪ Finset V := (Finset.mapEmbedding emb).toEmbedding
  have hpre_map :
      ∀ e ∈ H.edges,
        (e.preimage Subtype.val Subtype.val_injective.injOn).map emb = e := by
    intro e he
    ext v
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype, emb]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
      fun hv ↦ ⟨⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩, hv, rfl⟩⟩
  let H_S : TauCeti.UniformHypergraph r ↥S :=
    { edges := H.edges.attach.image fun e ↦
        e.1.preimage Subtype.val Subtype.val_injective.injOn
      edge_card f hf := by
        rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
        rw [← Finset.card_map emb, hpre_map e.1 e.2]
        exact H.edge_card e.1 e.2 }
  have hEdges_eq : H.edges = H_S.edges.map mapUp := by
    ext e
    simp only [Finset.mem_map, H_S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro he
      refine ⟨e.preimage Subtype.val Subtype.val_injective.injOn, ⟨e, he, rfl⟩, ?_⟩
      change (e.preimage Subtype.val Subtype.val_injective.injOn).map emb = e
      exact hpre_map e he
    · rintro ⟨f, ⟨e', he', rfl⟩, rfl⟩
      change (e'.preimage Subtype.val Subtype.val_injective.injOn).map emb ∈ H.edges
      rwa [hpre_map e' he']
  have hShadow_eq : H.shadow = H_S.shadow.map mapUp := by
    ext A
    simp only [Finset.mem_map, TauCeti.UniformHypergraph.mem_shadow_iff_exists_erase]
    constructor
    · rintro ⟨e, he, x, hx, rfl⟩
      have he' : e ∈ H_S.edges.map mapUp := hEdges_eq ▸ he
      rcases Finset.mem_map.mp he' with ⟨f, hf, rfl⟩
      have hxf : x ∈ f.map emb := hx
      rw [Finset.mem_map] at hxf
      rcases hxf with ⟨y, hy, rfl⟩
      refine ⟨f.erase y, ⟨f, hf, y, hy, rfl⟩, ?_⟩
      exact Finset.map_erase emb f y
    · rintro ⟨B, ⟨f, hf, y, hy, rfl⟩, rfl⟩
      have hmem : f.map emb ∈ H.edges := by
        rw [hEdges_eq]
        exact Finset.mem_map.mpr ⟨f, hf, rfl⟩
      refine ⟨f.map emb, hmem, emb y, Finset.mem_map_of_mem emb hy, ?_⟩
      exact (Finset.map_erase emb f y).symm
  have hfree_S : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H_S := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨g, hg⟩
    obtain ⟨hginj, hghom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hg
    rw [TauCeti.UniformHypergraph.isHom_iff] at hghom
    apply hfree
    rw [TauCeti.UniformHypergraph.embeds_iff]
    refine ⟨Subtype.val ∘ g, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp hginj, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    have him : mapUp (e.image g) ∈ H.edges := by
      rw [hEdges_eq]
      exact Finset.mem_map_of_mem mapUp (hghom e he)
    have hmap : mapUp (e.image g) = e.image (Subtype.val ∘ g) := by
      change (e.image g).map emb = _
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rwa [← hmap]
  have hbound := card_edges_mul_le_of_tightPath_free_subtype S H_S hr hk hfree_S
  have hcE : #H.edges = #H_S.edges := by rw [hEdges_eq, Finset.card_map]
  have hcS : #H.shadow = #H_S.shadow := by rw [hShadow_eq, Finset.card_map]
  rw [hcE, hcS]
  exact hbound

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- **Tight-path case of the shadow and binomial bound** over `ℝ`: for `2 ≤ r` and `1 ≤ k`, every
`tightPath r (k + r - 1)`-free `r`-uniform hypergraph `H` on a finite vertex type `V` satisfies
`(#H.edges : ℝ) ≤ ((k - 1 : ℝ) / r) * (#H.shadow : ℝ)` and
`((k - 1 : ℝ) / r) * (#H.shadow : ℝ) ≤ ((k - 1 : ℝ) / r) * ((Fintype.card V).choose (r - 1) : ℝ)`.
-/
theorem card_edges_le_of_tightPath_free_real {k : ℕ}
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    (#H.edges : ℝ) ≤ ((k - 1 : ℝ) / r) * (#H.shadow : ℝ) ∧
      ((k - 1 : ℝ) / r) * (#H.shadow : ℝ) ≤
        ((k - 1 : ℝ) / r) * ((Fintype.card V).choose (r - 1) : ℝ) := by
  have hnat := card_edges_mul_le_of_tightPath_free H hr hk hfree
  have hreal : (r : ℝ) * (#H.edges : ℝ) ≤ ((k : ℝ) - 1) * (#H.shadow : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub hk] at h
    exact h
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcoef_nonneg : 0 ≤ ((k : ℝ) - 1) / (r : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) hr_pos.le
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm (#H.edges : ℝ) (r : ℝ)]
    exact hreal
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card_shadow_le) hcoef_nonneg

/-- **Tight-path case of Kalai's binomial bound** over `ℝ`: for `2 ≤ r` and `1 ≤ k`, every
`tightPath r (k + r - 1)`-free `r`-uniform hypergraph `H` on a finite vertex type `V` satisfies
`(#H.edges : ℝ) ≤ ((k - 1 : ℝ) / r) * ((Fintype.card V).choose (r - 1) : ℝ)`. -/
theorem card_edges_le_choose_of_tightPath_free_real {k : ℕ}
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    (#H.edges : ℝ) ≤ ((k - 1 : ℝ) / r) * ((Fintype.card V).choose (r - 1) : ℝ) :=
  let h := card_edges_le_of_tightPath_free_real H hr hk hfree
  h.1.trans h.2

/-- **Tight-path case of the shadow and binomial bound** over `ℚ`: for `2 ≤ r` and `1 ≤ k`, every
`tightPath r (k + r - 1)`-free `r`-uniform hypergraph `H` on a finite vertex type `V` satisfies
`(#H.edges : ℚ) ≤ ((k - 1 : ℚ) / r) * (#H.shadow : ℚ)` and
`((k - 1 : ℚ) / r) * (#H.shadow : ℚ) ≤ ((k - 1 : ℚ) / r) * ((Fintype.card V).choose (r - 1) : ℚ)`.
-/
theorem card_edges_le_of_tightPath_free_rat {k : ℕ}
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hfree : ¬ (TauCeti.UniformHypergraph.tightPath r (k + r - 1)).Embeds H) :
    (#H.edges : ℚ) ≤ ((k - 1 : ℚ) / r) * (#H.shadow : ℚ) ∧
      ((k - 1 : ℚ) / r) * (#H.shadow : ℚ) ≤
        ((k - 1 : ℚ) / r) * ((Fintype.card V).choose (r - 1) : ℚ) := by
  have hnat := card_edges_mul_le_of_tightPath_free H hr hk hfree
  have hrat : (r : ℚ) * (#H.edges : ℚ) ≤ ((k : ℚ) - 1) * (#H.shadow : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast [Nat.cast_sub hk] at h
    exact h
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hcoef_nonneg : 0 ≤ ((k : ℚ) - 1) / (r : ℚ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) hr_pos.le
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm (#H.edges : ℚ) (r : ℚ)]
    exact hrat
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card_shadow_le) hcoef_nonneg

end MainTheorem

section Witnesses

/-- Concrete non-vacuity and tightness witness on `Fin 4`: a single-edge `3`-uniform hypergraph
`H` is `tightPath 3 4`-free (`k = 2, r = 3`, matching `Fintype.card (Fin 4) = k + r - 1`) and
attains exact equality `3 * #H.edges = (2 - 1) * #H.shadow` as well as exact equality
`#(pathStates H 1) = #(pathStates H 2) + #(goodPermutations H)` (`12 = 0 + 12`). -/
theorem singleEdge_three_fin4_tightPath_witness :
    let H := (TauCeti.UniformHypergraph.empty 3 (Fin 4)).insertEdge {0, 1, 2} (by decide);
    ¬ (TauCeti.UniformHypergraph.tightPath 3 (2 + 3 - 1)).Embeds H ∧
      #H.edges = 1 ∧
      #H.shadow = 3 ∧
      3 * #H.edges = (2 - 1) * #H.shadow ∧
      (#H.edges : ℝ) = ((2 - 1 : ℝ) / 3) * (#H.shadow : ℝ) ∧
      #(pathStates H (by decide) (by decide) 1) =
        #(pathStates H (by decide) (by decide) 2) +
          #(goodPermutations H (by decide) (by decide)) := by
  intro H
  have hfree : ¬ (TauCeti.UniformHypergraph.tightPath 3 (2 + 3 - 1)).Embeds H := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    obtain ⟨hinj, hhom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hf
    rw [TauCeti.UniformHypergraph.isHom_iff] at hhom
    have he0 : TauCeti.UniformHypergraph.tightPathEdge 3 4 0 ∈
        (TauCeti.UniformHypergraph.tightPath 3 (2 + 3 - 1)).edges :=
      TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨0, by decide, rfl⟩
    have he1 : TauCeti.UniformHypergraph.tightPathEdge 3 4 1 ∈
        (TauCeti.UniformHypergraph.tightPath 3 (2 + 3 - 1)).edges :=
      TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨1, by decide, rfl⟩
    have him0 : (TauCeti.UniformHypergraph.tightPathEdge 3 4 0).image f ∈ H.edges := hhom _ he0
    have him1 : (TauCeti.UniformHypergraph.tightPathEdge 3 4 1).image f ∈ H.edges := hhom _ he1
    simp only [H, TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty,
      Finset.mem_insert, Finset.notMem_empty, or_false] at him0 him1
    have hEdgeEq :
        TauCeti.UniformHypergraph.tightPathEdge 3 4 0 =
          TauCeti.UniformHypergraph.tightPathEdge 3 4 1 :=
      Finset.image_injective hinj (him0.trans him1.symm)
    have h01 := TauCeti.UniformHypergraph.tightPathEdge_injective
      (by decide : 1 ≤ 3) (by decide) (by decide) hEdgeEq
    omega
  have hed : #H.edges = 1 := by
    simp [H]
  have hsh_eq : H.shadow = ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide), Finset.mem_powersetCard]
    simp only [H, TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty,
      Finset.mem_insert, Finset.notMem_empty, or_false, exists_eq_left]
    exact and_comm
  have hsh : #H.shadow = 3 := by
    rw [hsh_eq, Finset.card_powersetCard]
    decide
  refine ⟨hfree, hed, hsh, ?_, ?_, ?_⟩
  · rw [hed, hsh]
  · rw [hed, hsh]
    norm_num
  · rw [pathStates_one_eq_markedStates,
      pathStates_eq_empty_of_not_embeds_tightPath H (by decide) (by decide) hfree,
      Finset.card_empty, zero_add, card_markedStates, card_goodPermutations, hed, hsh,
      Fintype.card_fin]
    decide

/-- Concrete non-vacuity and full-equality witness on `Fin 4`: `complete 3 (Fin 4)` is
`tightPath 3 5`-free (`k = 3, r = 3`) and attains exact equality in both the shadow bound and the
binomial bound: `4 = ((3 - 1) / 3) * 6 = ((3 - 1) / 3) * (4.choose 2)`. -/
theorem complete_three_fin4_tightPath_witness :
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 4);
    ¬ (TauCeti.UniformHypergraph.tightPath 3 (3 + 3 - 1)).Embeds H ∧
      #H.edges = 4 ∧
      #H.shadow = 6 ∧
      3 * #H.edges = (3 - 1) * #H.shadow ∧
      (#H.edges : ℝ) = ((3 - 1 : ℝ) / 3) * (#H.shadow : ℝ) ∧
      ((3 - 1 : ℝ) / 3) * (#H.shadow : ℝ) =
        ((3 - 1 : ℝ) / 3) * ((Fintype.card (Fin 4)).choose (3 - 1) : ℝ) := by
  intro H
  have hfree : ¬ (TauCeti.UniformHypergraph.tightPath 3 (3 + 3 - 1)).Embeds H := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    have hinj := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hed : #H.edges = 4 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hsh_eq : H.shadow = (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide), Finset.mem_powersetCard]
    refine ⟨fun ⟨hA, _⟩ ↦ ⟨Finset.subset_univ A, hA⟩, fun ⟨_, hA⟩ ↦ ⟨hA, ?_⟩⟩
    have hcompl : 0 < #(Finset.univ \ A) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcompl
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    refine ⟨insert v A, ?_, Finset.subset_insert v A⟩
    rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_insert_of_notMem hvA, hA]
  have hsh : #H.shadow = 6 := by
    rw [hsh_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hc : Nat.choose 4 (3 - 1) = 6 := by decide
  refine ⟨hfree, hed, hsh, ?_, ?_, ?_⟩
  · rw [hed, hsh]
  · rw [hed, hsh]
    norm_num
  · rw [hsh, Fintype.card_fin, hc]

/-- Concrete `r = 2` (graph case) tightness witness on `Fin 4`: a triangle on `{0, 1, 2}` with an
isolated vertex `3` is `tightPath 2 4`-free (`k = 3, r = 2`, `Fintype.card (Fin 4) = k + r - 1`)
and attains exact equality `2 * #H.edges = (3 - 1) * #H.shadow` (`6 = 2 * 3`). -/
theorem triangle_two_fin4_tightPath_witness :
    let H :=
      (((TauCeti.UniformHypergraph.empty 2 (Fin 4)).insertEdge {0, 1} (by decide)).insertEdge
        {0, 2} (by decide)).insertEdge {1, 2} (by decide);
    ¬ (TauCeti.UniformHypergraph.tightPath 2 (3 + 2 - 1)).Embeds H ∧
      #H.edges = 3 ∧
      #H.shadow = 3 ∧
      2 * #H.edges = (3 - 1) * #H.shadow := by
  intro H
  have hsub3 : ∀ e ∈ H.edges, e ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
    intro e he
    simp only [H, TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty,
      Finset.mem_insert, Finset.notMem_empty, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hfree : ¬ (TauCeti.UniformHypergraph.tightPath 2 (3 + 2 - 1)).Embeds H := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    obtain ⟨hinj, hhom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hf
    rw [TauCeti.UniformHypergraph.isHom_iff] at hhom
    have hbi := TauCeti.UniformHypergraph.biUnion_tightPath_eq_univ (r := 2) (l := 4)
      (by decide) (by decide)
    have himg_sub : (Finset.univ : Finset (Fin 4)).image f ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      have ha_bi : a ∈ (TauCeti.UniformHypergraph.tightPath 2 4).edges.biUnion id := by
        rw [hbi]
        exact Finset.mem_univ a
      rcases Finset.mem_biUnion.mp ha_bi with ⟨e, he, hae⟩
      exact hsub3 (e.image f) (hhom e he) (Finset.mem_image_of_mem f hae)
    have hcard := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    have h3 : #({0, 1, 2} : Finset (Fin 4)) = 3 := by decide
    omega
  have hed : #H.edges = 3 := by
    simp only [H, TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty]
    decide
  have hsh_eq : H.shadow = ({0, 1, 2} : Finset (Fin 4)).powersetCard 1 := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide), Finset.mem_powersetCard]
    constructor
    · rintro ⟨hA, e, he, hAe⟩
      exact ⟨hAe.trans (hsub3 e he), hA⟩
    · rintro ⟨hsub, hA⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
      have hx : x ∈ ({0, 1, 2} : Finset (Fin 4)) := hsub (Finset.mem_singleton_self x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by decide, {0, 1}, by simp [H], by decide⟩
      · exact ⟨by decide, {0, 1}, by simp [H], by decide⟩
      · exact ⟨by decide, {0, 2}, by simp [H], by decide⟩
  have hsh : #H.shadow = 3 := by
    rw [hsh_eq, Finset.card_powersetCard]
    decide
  refine ⟨hfree, hed, hsh, ?_⟩
  rw [hed, hsh]

end Witnesses

end KalaiTightTrees
