module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import Papers.arxiv_2608_14802.BoundaryMessages
public import Papers.arxiv_2608_14802.PottsFixedPoints
public import Papers.arxiv_2608_14802.TimeDependentContraction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_14802.TreeContractionDecay

/-!
# Long-Time Recovery of Quasilocal Gibbsianness for `f`-Stable Boundary Laws

This module proves long-time recovery of quasilocal Gibbsianness for spin-flip-evolved
tree-indexed Markov chains associated with `f`-stable boundary laws on locally finite `(d + 1)`-
regular trees under standard Lean axioms (`arXiv:2608.14802v1`):

1. **Boundary-message oscillation sets and global ball trapping**:
   `boundaryMessageL1OscSet`, `boundaryMessageAdaptedOscSet`, nonemptiness and `BddAbove`
   guarantees, comparison via norm equivalence on `simplexTangent S`, and global trapping of all
   non-root inward messages `boundaryMessage` inside `adaptedSimplexBall Q l r` (`adaptedBall`)
   whenever `inhomRecursion Q` and `timeDepInhomRecursion Q t k` preserve that ball.
2. **Exponential decay of boundary-condition influence on incoming root messages**:
   `adaptedNorm_boundaryMessage_sub_le`, `sSup_boundaryMessageAdaptedOscSet_le`,
   `exists_time_sSup_boundaryMessageAdaptedOscSet_le`, `tendsto_sSup_boundaryMessageL1OscSet_zero`,
   and `exists_time_tendsto_boundaryMessageL1OscSet_zero`.
3. **Long-time recovery of quasilocal Gibbsianness and continuous specification kernels**:
   `isQuasilocallyGibbs_of_tendsto_boundaryMessageL1OscSet`,
   `exists_quasilocallyGibbs_of_isFStable` (for all branching numbers `d : ℕ`), and
   `exists_continuous_quasilocalKernel_of_isFStable`.
4. **Concrete `(d + 1)`-regular Cayley tree, Ising, and three-state Potts recovery**:
   `exists_quasilocallyGibbs_regularTreeGraph`, `exists_quasilocallyGibbs_isingBenchmark`,
   `exists_quasilocallyGibbs_pottsFixedPlus`, `exists_quasilocallyGibbs_pottsFreeFixed`,
   `exists_quasilocallyGibbs_pottsFixedPlus_regularTree`, and
   `exists_quasilocallyGibbs_pottsFreeFixed_regularTree`.

## Main declarations

- `Papers.arxiv_2608_14802.boundaryMessageL1OscSet`,
  `Papers.arxiv_2608_14802.boundaryMessageAdaptedOscSet`,
  `Papers.arxiv_2608_14802.sSup_boundaryMessageL1OscSet_le_adaptedOscSet`
- `Papers.arxiv_2608_14802.boundaryMessage_mem_adaptedSimplexBall`,
  `Papers.arxiv_2608_14802.adaptedNorm_boundaryMessage_sub_le`,
  `Papers.arxiv_2608_14802.sSup_boundaryMessageAdaptedOscSet_le`,
  `Papers.arxiv_2608_14802.exists_time_sSup_boundaryMessageAdaptedOscSet_le`
- `Papers.arxiv_2608_14802.tendsto_sSup_boundaryMessageL1OscSet_zero`,
  `Papers.arxiv_2608_14802.exists_time_tendsto_boundaryMessageL1OscSet_zero`
- `Papers.arxiv_2608_14802.isQuasilocallyGibbs_of_tendsto_boundaryMessageL1OscSet`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_of_isFStable`,
  `Papers.arxiv_2608_14802.exists_continuous_quasilocalKernel_of_isFStable`
- `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_regularTreeGraph`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_isingBenchmark`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFixedPlus`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFreeFixed`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFixedPlus_regularTree`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFreeFixed_regularTree`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`:
- `\label{eq: decay of b.c. influence on boundary law}`:
  `Papers.arxiv_2608_14802.boundaryMessageL1OscSet`,
  `Papers.arxiv_2608_14802.tendsto_sSup_boundaryMessageL1OscSet_zero`,
  `Papers.arxiv_2608_14802.exists_time_tendsto_boundaryMessageL1OscSet_zero`.
- `\label{eq: exponential decay of b.c. influence on boundary laws}`:
  `Papers.arxiv_2608_14802.boundaryMessageAdaptedOscSet`,
  `Papers.arxiv_2608_14802.boundaryMessage_mem_adaptedSimplexBall`,
  `Papers.arxiv_2608_14802.adaptedNorm_boundaryMessage_sub_le`,
  `Papers.arxiv_2608_14802.sSup_boundaryMessageAdaptedOscSet_le`,
  `Papers.arxiv_2608_14802.exists_time_sSup_boundaryMessageAdaptedOscSet_le`.
- `\label{thm: Goodness at large times}` and `\label{rk: Goodness implies Gibbs}`:
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_of_isFStable`,
  `Papers.arxiv_2608_14802.exists_continuous_quasilocalKernel_of_isFStable`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_regularTreeGraph`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFixedPlus`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFreeFixed`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFixedPlus_regularTree`,
  `Papers.arxiv_2608_14802.exists_quasilocallyGibbs_pottsFreeFixed_regularTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph Topology

/-! ### 1. Boundary-Message Oscillation Sets and Global Ball Trapping -/

section BoundaryMessageOscillations

variable {V S : Type*} [Fintype S] {G : SimpleGraph V} [G.LocallyFinite]

private theorem l1Norm_sub_le_add (u w : S → ℝ) : l1Norm (u - w) ≤ l1Norm u + l1Norm w := by
  have hneg : l1Norm (-w) = l1Norm w := by
    simpa [neg_one_smul] using l1Norm_smul (-1 : ℝ) w
  simpa [sub_eq_add_neg, hneg] using l1Norm_add_le u (-w)

private theorem l1Norm_sub_le_two_of_mem_simplex {u w : S → ℝ}
    (hu : u ∈ simplex S) (hw : w ∈ simplex S) : l1Norm (u - w) ≤ 2 := by
  have hle := l1Norm_sub_le_add u w
  rw [l1Norm_eq_one_of_mem_simplex hu, l1Norm_eq_one_of_mem_simplex hw] at hle
  linarith

/-- Set of `ℓ¹` boundary-condition oscillations of the inward message `boundaryMessage` at `y`
toward `x` across exterior configurations agreeing with `η` on `A`. -/
noncomputable def boundaryMessageL1OscSet (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) : Set ℝ :=
  {s : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
    s = l1Norm (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
      boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y)}

theorem boundaryMessageL1OscSet_def (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) :
    boundaryMessageL1OscSet hTree Q l t η x y A =
      {s : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
        s = l1Norm (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
          boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y)} := rfl

theorem zero_mem_boundaryMessageL1OscSet (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) :
    0 ∈ boundaryMessageL1OscSet hTree Q l t η x y A :=
  ⟨η, η, A, Finset.Subset.rfl, (l1Norm_eq_zero_iff.mpr (sub_self _)).symm⟩

/-- Every `boundaryMessageL1OscSet` is bounded above by `2` when `0 ≤ t` and `l ∈ simplex S`. -/
theorem bddAbove_boundaryMessageL1OscSet [Nontrivial S] {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t) (hTree : G.IsTree)
    (η : V → S) (x y : V) (A : Finset V) :
    BddAbove (boundaryMessageL1OscSet hTree Q l t η x y A) := by
  refine ⟨2, ?_⟩
  rintro s ⟨ξ₁, ξ₂, Δ, -, rfl⟩
  exact l1Norm_sub_le_two_of_mem_simplex
    (boundaryMessage_mem_simplex hQ hl ht hTree x Δ (concatConfig A η ξ₁) y)
    (boundaryMessage_mem_simplex hQ hl ht hTree x Δ (concatConfig A η ξ₂) y)

theorem sSup_boundaryMessageL1OscSet_nonneg [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (η : V → S) (x y : V) (A : Finset V) :
    0 ≤ sSup (boundaryMessageL1OscSet hTree Q l t η x y A) :=
  le_csSup (bddAbove_boundaryMessageL1OscSet hQ hl ht hTree η x y A)
    (zero_mem_boundaryMessageL1OscSet hTree Q l t η x y A)

/-- Set of `(Q, l)`-adapted Hilbert norm oscillations of the inward message `boundaryMessage` at `y`
toward `x` across exterior configurations agreeing with `η` on `A`. -/
noncomputable def boundaryMessageAdaptedOscSet (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) : Set ℝ :=
  {s : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
    s = adaptedNorm Q l (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
      boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y)}

theorem boundaryMessageAdaptedOscSet_def (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) :
    boundaryMessageAdaptedOscSet hTree Q l t η x y A =
      {s : ℝ | ∃ (ξ₁ ξ₂ : V → S) (Δ : Finset V), A ⊆ Δ ∧
        s = adaptedNorm Q l (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
          boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y)} := rfl

theorem zero_mem_boundaryMessageAdaptedOscSet (hTree : G.IsTree) (Q : S → S → ℝ) (l : S → ℝ)
    (t : ℝ) (η : V → S) (x y : V) (A : Finset V) :
    0 ∈ boundaryMessageAdaptedOscSet hTree Q l t η x y A :=
  ⟨η, η, A, Finset.Subset.rfl, by simp⟩

/-- Every `boundaryMessageAdaptedOscSet` is bounded above when `0 ≤ t` and `l ∈ simplex S`. -/
theorem bddAbove_boundaryMessageAdaptedOscSet [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (η : V → S) (x y : V) (A : Finset V) :
    BddAbove (boundaryMessageAdaptedOscSet hTree Q l t η x y A) := by
  refine ⟨adaptedL1UpperConst Q l * 2, ?_⟩
  rintro s ⟨ξ₁, ξ₂, Δ, -, rfl⟩
  have hl1 := l1Norm_sub_le_two_of_mem_simplex
    (boundaryMessage_mem_simplex hQ hl ht hTree x Δ (concatConfig A η ξ₁) y)
    (boundaryMessage_mem_simplex hQ hl ht hTree x Δ (concatConfig A η ξ₂) y)
  exact (adaptedNorm_le_adaptedL1UpperConst_mul_l1Norm Q l _).trans
    (mul_le_mul_of_nonneg_left hl1 (adaptedL1UpperConst_pos Q l).le)

theorem sSup_boundaryMessageAdaptedOscSet_nonneg [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl : l ∈ simplex S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (η : V → S) (x y : V) (A : Finset V) :
    0 ≤ sSup (boundaryMessageAdaptedOscSet hTree Q l t η x y A) :=
  le_csSup (bddAbove_boundaryMessageAdaptedOscSet hQ hl ht hTree η x y A)
    (zero_mem_boundaryMessageAdaptedOscSet hTree Q l t η x y A)

/-- Tangent-space norm comparison bounding the `ℓ¹` boundary-message oscillation supremum by a
constant multiple of the `(Q, l)`-adapted oscillation supremum. -/
theorem sSup_boundaryMessageL1OscSet_le_adaptedOscSet [Nontrivial S] {Q : S → S → ℝ}
    (hQ : ∀ a b, 0 < Q a b) {l : S → ℝ} (hl_ri : l ∈ simplexRelInterior S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) (η : V → S) (x y : V) (A : Finset V) :
    sSup (boundaryMessageL1OscSet hTree Q l t η x y A) ≤
      (adaptedL1LowerConst hQ hl_ri)⁻¹ *
        sSup (boundaryMessageAdaptedOscSet hTree Q l t η x y A) := by
  have hc₁_pos : 0 < adaptedL1LowerConst hQ hl_ri := adaptedL1LowerConst_pos hQ hl_ri
  refine csSup_le ⟨0, zero_mem_boundaryMessageL1OscSet hTree Q l t η x y A⟩ ?_
  rintro s ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩
  have hm₁ := boundaryMessage_mem_simplex hQ hl_ri.1 ht hTree x Δ (concatConfig A η ξ₁) y
  have hm₂ := boundaryMessage_mem_simplex hQ hl_ri.1 ht hTree x Δ (concatConfig A η ξ₂) y
  have htan := sub_mem_simplexTangent hm₁ hm₂
  have hl1 : l1Norm (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
      boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y) ≤
      (adaptedL1LowerConst hQ hl_ri)⁻¹ *
        adaptedNorm Q l (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
          boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y) :=
    (le_inv_mul_iff₀ hc₁_pos).mpr (adaptedL1LowerConst_mul_l1Norm_le hQ hl_ri htan)
  exact hl1.trans (mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_boundaryMessageAdaptedOscSet hQ hl_ri.1 ht hTree η x y A)
      ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩)
    (inv_nonneg.mpr hc₁_pos.le))

/-- Global trapping of inward boundary messages: whenever `inhomRecursion Q` and every
`timeDepInhomRecursion Q t k` map `(adaptedSimplexBall Q l r)^d` into `adaptedSimplexBall Q l r`
around a fixed point `homRecursion Q d l = l` (`0 < r`), every non-root inward message
`boundaryMessage hTree Q l t x Δ ζ w` (`w ≠ x`) lies in `adaptedSimplexBall Q l r`. -/
theorem boundaryMessage_mem_adaptedSimplexBall {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF_inv : ∀ v : Fin d → S → ℝ,
      (∀ j, v j ∈ adaptedSimplexBall Q l r) → inhomRecursion Q v ∈ adaptedSimplexBall Q l r)
    (hG_inv : ∀ (k : S) (v : Fin d → S → ℝ),
      (∀ j, v j ∈ adaptedSimplexBall Q l r) →
        timeDepInhomRecursion Q t k v ∈ adaptedSimplexBall Q l r)
    (x : V) (Δ : Finset V) (ζ : V → S) {w : V} (hwx : w ≠ x) :
    boundaryMessage hTree Q l t x Δ ζ w ∈ adaptedSimplexBall Q l r := by
  classical
  let R : ℕ := (Δ.erase x).sup (G.dist x)
  have haux (rem : ℕ) : ∀ {z : V}, R + 1 - G.dist x z = rem → z ≠ x →
      boundaryMessage hTree Q l t x Δ ζ z ∈ adaptedSimplexBall Q l r := by
    induction rem with
    | zero =>
      intro z hrem hzx
      have hgt : R < G.dist x z := by omega
      have hsec : ∀ u ∈ Δ, u ≠ x → ¬hTree.IsAncestor x z u := fun u huΔ hux hzu ↦ by
        have huR : G.dist x u ≤ R :=
          Finset.le_sup (f := G.dist x) (Finset.mem_erase.mpr ⟨hux, huΔ⟩)
        have hdist := hTree.isAncestor_iff_dist_add_dist_eq.mp hzu
        omega
      rw [boundaryMessage_eq_of_notMem_sector hTree hReg hl_fp t x Δ ζ hzx hsec]
      exact mem_adaptedSimplexBall_iff.mpr ⟨hl_mem, by simpa using hr⟩
    | succ rem ih =>
      intro z hrem hzx
      let C := hTree.childrenFinset x z
      have hcard : Fintype.card C = d :=
        (Fintype.card_coe C).trans (card_childrenFinset_of_ne hTree hReg hzx)
      let e : Fin d ≃ C := (Fintype.equivFinOfCardEq hcard).symm
      have hch_mem : ∀ j : Fin d,
          boundaryMessage hTree Q l t x Δ ζ (e j).1 ∈ adaptedSimplexBall Q l r := fun j ↦ by
        have hc := hTree.mem_childrenFinset_iff.mp (e j).2
        have hd : G.dist x (e j).1 = G.dist x z + 1 :=
          (hTree.isChild_iff_adj_and_dist_eq.mp hc).2
        exact ih (by omega) hc.ne_root
      by_cases hzΔ : z ∈ Δ
      · rw [boundaryMessage_of_mem hTree hReg hl_fp t x Δ ζ hzΔ hzx,
          timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t (ζ z) _ e]
        exact hG_inv (ζ z) _ hch_mem
      · rw [boundaryMessage_of_notMem hTree hReg hl_fp t x Δ ζ hzΔ hzx,
          inhomRecursionFinset_eq_inhomRecursion Q _ e]
        exact hF_inv _ hch_mem
  exact haux (R + 1 - G.dist x w) rfl hwx

end BoundaryMessageOscillations

/-! ### 2. Exponential Decay of Boundary-Condition Influence on Root Messages -/

section ExponentialMessageDecay

variable {V S : Type*} [Fintype S] [Nontrivial S] {G : SimpleGraph V} [G.LocallyFinite]

/-- Exponential decay of boundary-condition influence in `adaptedNorm Q l`: when `inhomRecursion`
and `timeDepInhomRecursion` preserve `adaptedBall` (`0 < r`) and every `timeDepInhomRecursion`
contracts on `adaptedBall` with constant `lamG`, any finite volume `A` containing
`hTree.ballFinset x m` and any `Δ ⊇ A` satisfy
`‖l^t_{yx}[concatConfig A η ξ₁] - l^t_{yx}[concatConfig A η ξ₂]‖_l ≤ lamG ^ m * diam(U_r)`
for every neighbor `y ∈ G.neighborFinset x`. -/
theorem adaptedNorm_boundaryMessage_sub_le {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {lamG : ℝ}
    (hF_inv : ∀ v : Fin d →
      AdaptedSimplex hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp),
      (∀ j, v j ∈ adaptedBall hQ.pos
        (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) →
        adaptedInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) v ∈
          adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r)
    (hG_contr : ∀ k : S,
      IsTreeContractionOnWith d
        (adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) lamG
        (adaptedTimeDepInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) ht k))
    (hG_inv : ∀ (k : S) (v : Fin d →
      AdaptedSimplex hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp)),
      (∀ j, v j ∈ adaptedBall hQ.pos
        (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) →
        adaptedTimeDepInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) ht k v ∈
          adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r)
    (x : V) {y : V} (hy : y ∈ G.neighborFinset x) {m : ℕ} {A Δ : Finset V}
    (hBm : hTree.ballFinset x m ⊆ A) (hAΔ : A ⊆ Δ) (η ξ₁ ξ₂ : V → S) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp
    adaptedNorm Q l (boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₁) y -
      boundaryMessage hTree Q l t x Δ (concatConfig A η ξ₂) y) ≤
      lamG ^ m * Metric.diam (adaptedBall hQ.pos hl_ri r) := by
  intro hl_ri
  let U₀ := adaptedBall hQ.pos hl_ri r
  let ζ₁ := concatConfig A η ξ₁
  let ζ₂ := concatConfig A η ξ₂
  let m₁ : V → AdaptedSimplex hQ.pos hl_ri := fun v ↦
    ⟨boundaryMessage hTree Q l t x Δ ζ₁ v,
      boundaryMessage_mem_simplex hQ.pos hl_mem ht hTree x Δ ζ₁ v⟩
  let m₂ : V → AdaptedSimplex hQ.pos hl_ri := fun v ↦
    ⟨boundaryMessage hTree Q l t x Δ ζ₂ v,
      boundaryMessage_mem_simplex hQ.pos hl_mem ht hTree x Δ ζ₂ v⟩
  have hF_val : ∀ v : Fin d → S → ℝ,
      (∀ j, v j ∈ adaptedSimplexBall Q l r) → inhomRecursion Q v ∈ adaptedSimplexBall Q l r :=
    fun v hv ↦ mem_adaptedBall_iff.mp
      (hF_inv (fun j ↦ ⟨v j, (hv j).1⟩) fun j ↦ mem_adaptedBall_iff.mpr (hv j))
  have hG_val : ∀ (k : S) (v : Fin d → S → ℝ),
      (∀ j, v j ∈ adaptedSimplexBall Q l r) →
        timeDepInhomRecursion Q t k v ∈ adaptedSimplexBall Q l r :=
    fun k v hv ↦ mem_adaptedBall_iff.mp
      (hG_inv k (fun j ↦ ⟨v j, (hv j).1⟩) fun j ↦ mem_adaptedBall_iff.mpr (hv j))
  have htrap₁ : ∀ {v : V}, v ≠ x → m₁ v ∈ U₀ := fun hvx ↦ mem_adaptedBall_iff.mpr
    (boundaryMessage_mem_adaptedSimplexBall hTree hReg hl_mem hl_fp hr t hF_val hG_val x Δ ζ₁ hvx)
  have htrap₂ : ∀ {v : V}, v ≠ x → m₂ v ∈ U₀ := fun hvx ↦ mem_adaptedBall_iff.mpr
    (boundaryMessage_mem_adaptedSimplexBall hTree hReg hl_mem hl_fp hr t hF_val hG_val x Δ ζ₂ hvx)
  have hdist_xy : G.dist x y = 1 :=
    G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)
  have hsec_dist : ∀ {v : V}, v ∈ hTree.sector x y → G.dist x v = 1 + G.dist y v := fun hv ↦ by
    have hadd := hTree.isAncestor_iff_dist_add_dist_eq.mp (hTree.mem_sector_iff.mp hv)
    omega
  have hsec_ne : ∀ {v : V}, v ∈ hTree.sector x y → v ≠ x := fun hv hvx ↦ by
    have hd := hsec_dist hv
    rw [hvx, G.dist_self] at hd
    omega
  let k₀ : S := Classical.arbitrary S
  have hlamG0 : 0 ≤ lamG := (hG_contr k₀).nonneg
  rw [← AdaptedSimplex.dist_eq hQ.pos hl_ri (m₁ y) (m₂ y)]
  refine dist_finsetTreeContraction_le hTree x y (isBounded_adaptedBall hQ.pos hl_ri r)
    hlamG0 m (fun v hv _ ↦ htrap₁ (hsec_ne hv)) (fun v hv _ ↦ htrap₂ (hsec_ne hv)) ?_
  intro w hw hw_lt
  have hwx : w ≠ x := hsec_ne hw
  have hw_dist : G.dist x w ≤ m := by
    have hd := hsec_dist hw
    omega
  have hwA : w ∈ A := hBm (hTree.mem_ballFinset_iff.mpr (by rw [vertexLength_def]; exact hw_dist))
  have hwΔ : w ∈ Δ := hAΔ hwA
  let C := hTree.childrenFinset x w
  have hcard : Fintype.card C = d :=
    (Fintype.card_coe C).trans (card_childrenFinset_of_ne hTree hReg hwx)
  let e : Fin d ≃ C := (Fintype.equivFinOfCardEq hcard).symm
  have hm₁_eq : m₁ w = adaptedTimeDepInhomRecursion hQ.pos hl_ri ht (η w)
      (fun j ↦ m₁ (e j).1) := by
    apply AdaptedSimplex.ext
    change boundaryMessage hTree Q l t x Δ ζ₁ w = _
    rw [boundaryMessage_of_mem hTree hReg hl_fp t x Δ ζ₁ hwΔ hwx,
      show ζ₁ w = η w from concatConfig_of_mem hwA,
      timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t (η w) _ e,
      val_adaptedTimeDepInhomRecursion]
  have hm₂_eq : m₂ w = adaptedTimeDepInhomRecursion hQ.pos hl_ri ht (η w)
      (fun j ↦ m₂ (e j).1) := by
    apply AdaptedSimplex.ext
    change boundaryMessage hTree Q l t x Δ ζ₂ w = _
    rw [boundaryMessage_of_mem hTree hReg hl_fp t x Δ ζ₂ hwΔ hwx,
      show ζ₂ w = η w from concatConfig_of_mem hwA,
      timeDepInhomRecursionFinset_eq_timeDepInhomRecursion Q t (η w) _ e,
      val_adaptedTimeDepInhomRecursion]
  have hch₁ : ∀ j : Fin d, m₁ (e j).1 ∈ U₀ :=
    fun j ↦ htrap₁ (hTree.mem_childrenFinset_iff.mp (e j).2).ne_root
  have hch₂ : ∀ j : Fin d, m₂ (e j).1 ∈ U₀ :=
    fun j ↦ htrap₂ (hTree.mem_childrenFinset_iff.mp (e j).2).ne_root
  rw [hm₁_eq, hm₂_eq]
  exact ((hG_contr (η w)).dist_le hch₁ hch₂).trans_eq
    (by rw [maxTupleDist_comp_finsetEquiv e m₁ m₂])

/-- Supremum exponential decay estimate on `boundaryMessageAdaptedOscSet` across any finite volume
`A` containing `hTree.ballFinset x m`. -/
theorem sSup_boundaryMessageAdaptedOscSet_le {d : ℕ} (hTree : G.IsTree)
    (hReg : G.IsRegularOfDegree (d + 1)) {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) {lamG : ℝ}
    (hF_inv : ∀ v : Fin d →
      AdaptedSimplex hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp),
      (∀ j, v j ∈ adaptedBall hQ.pos
        (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) →
        adaptedInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) v ∈
          adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r)
    (hG_contr : ∀ k : S,
      IsTreeContractionOnWith d
        (adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) lamG
        (adaptedTimeDepInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) ht k))
    (hG_inv : ∀ (k : S) (v : Fin d →
      AdaptedSimplex hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp)),
      (∀ j, v j ∈ adaptedBall hQ.pos
        (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r) →
        adaptedTimeDepInhomRecursion hQ.pos
          (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) ht k v ∈
          adaptedBall hQ.pos (mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp) r)
    (x : V) {y : V} (hy : y ∈ G.neighborFinset x) (η : V → S) {m : ℕ} {A : Finset V}
    (hBm : hTree.ballFinset x m ⊆ A) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp
    sSup (boundaryMessageAdaptedOscSet hTree Q l t η x y A) ≤
      lamG ^ m * Metric.diam (adaptedBall hQ.pos hl_ri r) := by
  intro hl_ri
  refine csSup_le ⟨0, zero_mem_boundaryMessageAdaptedOscSet hTree Q l t η x y A⟩ ?_
  rintro s ⟨ξ₁, ξ₂, Δ, hAΔ, rfl⟩
  exact adaptedNorm_boundaryMessage_sub_le hTree hReg hQ hl_mem hl_fp hr ht
    hF_inv hG_contr hG_inv x hy hBm hAΔ η ξ₁ ξ₂

/-- Long-time exponential decay of boundary-condition influence on incoming root messages around an
`f`-stable fixed point (`1 ≤ d`, `lamG ∈ (homSpectralRadius Q d l, 1)`). -/
theorem exists_time_sSup_boundaryMessageAdaptedOscSet_le {d : ℕ} (hd : 1 ≤ d)
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) {lamG : ℝ} (hlamG : lamG ∈ Set.Ioo (homSpectralRadius Q d l) 1) :
    let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∃ tR : ℝ, 0 ≤ tR ∧
      ∀ (t : ℝ), tR ≤ t → ∀ (x : V) {y : V}, y ∈ G.neighborFinset x →
        ∀ (η : V → S) {m : ℕ} {A : Finset V}, hTree.ballFinset x m ⊆ A →
          sSup (boundaryMessageAdaptedOscSet hTree Q l t η x y A) ≤
            lamG ^ m * Metric.diam (adaptedBall hQ.pos hl_ri r) := by
  intro hl_ri
  obtain ⟨r₀, hr₀_pos, hprop⟩ :=
    exists_radius_time_isTreeContractionOnWith_adaptedTimeDep hQ hd hl_mem hl_fp hl_stab hlamG
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  obtain ⟨_, hF_inv, tR, htR, hG⟩ := hprop r hr
  exact ⟨tR, htR, fun t ht x {y} hy η {m} {A} hBm ↦
    sSup_boundaryMessageAdaptedOscSet_le hTree hReg hQ hl_mem hl_fp hr.1 (htR.trans ht)
      hF_inv (fun k ↦ (hG t ht k).1) (fun k ↦ (hG t ht k).2) x hy η hBm⟩

/-- Exhausting-volume `ℓ¹` decay of incoming boundary-message oscillations from exponential ball
decay in `adaptedNorm Q l`. -/
theorem tendsto_sSup_boundaryMessageL1OscSet_zero {Q : S → S → ℝ} (hQ : ∀ a b, 0 < Q a b)
    {l : S → ℝ} (hl_ri : l ∈ simplexRelInterior S) {t : ℝ} (ht : 0 ≤ t)
    (hTree : G.IsTree) {lamG D : ℝ} (hlamG0 : 0 ≤ lamG) (hlamG1 : lamG < 1)
    {x y : V} {η : V → S}
    (hdecay : ∀ {m : ℕ} {A : Finset V}, hTree.ballFinset x m ⊆ A →
      sSup (boundaryMessageAdaptedOscSet hTree Q l t η x y A) ≤ lamG ^ m * D)
    {Λ : ℕ → Finset V} (hΛ : IsExhaustingSeq Λ) :
    Tendsto (fun n ↦ sSup (boundaryMessageL1OscSet hTree Q l t η x y (Λ n))) atTop (𝓝 0) := by
  let c₁ := adaptedL1LowerConst hQ hl_ri
  have hc₁_pos : 0 < c₁ := adaptedL1LowerConst_pos hQ hl_ri
  have hpow : Tendsto (fun m : ℕ ↦ c₁⁻¹ * (lamG ^ m * D)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hlamG0 hlamG1).mul_const D).const_mul c₁⁻¹
    simpa using h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  obtain ⟨N, hN⟩ := isExhaustingSeq_iff_forall_finset.mp hΛ (hTree.ballFinset x m)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg := sSup_boundaryMessageL1OscSet_nonneg hQ hl_ri.1 ht hTree η x y (Λ n)
  have hle : sSup (boundaryMessageL1OscSet hTree Q l t η x y (Λ n)) ≤ c₁⁻¹ * (lamG ^ m * D) :=
    (sSup_boundaryMessageL1OscSet_le_adaptedOscSet hQ hl_ri ht hTree η x y (Λ n)).trans
      (mul_le_mul_of_nonneg_left (hdecay (hN n hn)) (inv_nonneg.mpr hc₁_pos.le))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (by simpa using hm)

/-- For every `f`-stable fixed point `l` (`1 ≤ d`), there exists `tR ≥ 0` such that for all
`t ≥ tR`, every site `x : V`, every neighbor `y ∈ G.neighborFinset x`, every configuration
`η : V → S`, and every exhausting sequence `Λ : ℕ → Finset V`, the `ℓ¹` boundary-message
oscillation supremum converges to `0` as `n → ∞`. -/
theorem exists_time_tendsto_boundaryMessageL1OscSet_zero {d : ℕ} (hd : 1 ≤ d)
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) :
    ∃ tR : ℝ, 0 ≤ tR ∧ ∀ (t : ℝ), tR ≤ t →
      ∀ (x : V) {y : V}, y ∈ G.neighborFinset x → ∀ (η : V → S) {Λ : ℕ → Finset V},
        IsExhaustingSeq Λ →
          Tendsto (fun n ↦ sSup (boundaryMessageL1OscSet hTree Q l t η x y (Λ n)))
            atTop (𝓝 0) := by
  let hl_ri := mem_simplexRelInterior_of_homRecursion_eq hQ.pos hl_mem hl_fp
  let lamG : ℝ := (homSpectralRadius Q d l + 1) / 2
  have hlam0 : 0 ≤ homSpectralRadius Q d l := homSpectralRadius_nonneg Q d l
  have hlam1 : homSpectralRadius Q d l < 1 := isFStable_iff.mp hl_stab
  have hlamG_mem : lamG ∈ Set.Ioo (homSpectralRadius Q d l) 1 := ⟨by dsimp [lamG]; linarith,
    by dsimp [lamG]; linarith⟩
  have hlamG_nonneg : 0 ≤ lamG := by dsimp [lamG]; linarith
  obtain ⟨r₀, hr₀_pos, hdec⟩ :=
    exists_time_sSup_boundaryMessageAdaptedOscSet_le hd hTree hReg hQ hl_mem hl_fp hl_stab hlamG_mem
  have hr_mem : r₀ / 2 ∈ Set.Ioo 0 r₀ := ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  obtain ⟨tR, htR, htR_dec⟩ := hdec (r₀ / 2) hr_mem
  refine ⟨tR, htR, fun t ht x {y} hy η {Λ} hΛ ↦ ?_⟩
  exact tendsto_sSup_boundaryMessageL1OscSet_zero hQ.pos hl_ri (htR.trans ht) hTree
    hlamG_nonneg hlamG_mem.2 (fun hBm ↦ htR_dec t ht x hy η hBm) hΛ

end ExponentialMessageDecay

/-! ### 3. Long-Time Recovery of Quasilocal Gibbsianness -/

section LongTimeRecovery

private theorem tendsto_sum_zero {ι α : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    simpa using (h j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem mem_ballFinset_one_of_isRegularOfDegree_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 1) (o₀ v : V) :
    v ∈ hTree.ballFinset o₀ 1 := by
  by_contra hv
  have hgt : 1 < G.dist o₀ v := by
    rw [hTree.mem_ballFinset_iff, vertexLength_def] at hv
    omega
  have hvo : v ≠ o₀ := by
    rintro rfl
    simp at hgt
  let w := hTree.treeParent o₀ v
  have hchild : hTree.IsChild o₀ w v := hTree.isChild_treeParent hvo
  have hw_dist : G.dist o₀ v = G.dist o₀ w + 1 := (hTree.isChild_iff_adj_and_dist_eq.mp hchild).2
  have hwo : w ≠ o₀ := fun hwo ↦ by
    have h1 : G.dist o₀ v = 1 := by simpa [hwo] using hw_dist
    omega
  have hcard0 : (hTree.childrenFinset o₀ w).card = 0 :=
    card_childrenFinset_of_ne (d := 0) hTree hReg hwo
  have hv_mem : v ∈ hTree.childrenFinset o₀ w := hTree.mem_childrenFinset_iff.mpr hchild
  exact (Finset.card_eq_zero.mp hcard0 ▸ hv_mem : v ∈ (∅ : Finset V)) |> Finset.notMem_empty v

private theorem isQuasilocallyGibbs_of_forall_mem_finset {V S : Type*} [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {μ : Measure (V → S)}
    {K₀ : Finset V} (hK₀ : ∀ v : V, v ∈ K₀) : IsQuasilocallyGibbs μ := by
  intro η
  rw [isGoodConfig_iff_singleSite]
  intro x a Λ hΛ
  obtain ⟨N, hN⟩ := isExhaustingSeq_iff_forall_finset.mp hΛ K₀
  have heq0 : ∀ n ≥ N, sSup (singleSiteOscSet μ η x a (Λ n)) = 0 := fun n hn ↦ by
    refine le_antisymm (csSup_le ⟨0, zero_mem_singleSiteOscSet μ η x a (Λ n)⟩ ?_)
      (sSup_singleSiteOscSet_nonneg μ η x a (Λ n))
    rintro r ⟨ξ₁, ξ₂, Δ, -, rfl⟩
    have hc₁ : concatConfig (Λ n) η ξ₁ = η := funext fun v ↦ concatConfig_of_mem (hN n hn (hK₀ v))
    have hc₂ : concatConfig (Λ n) η ξ₂ = η := funext fun v ↦ concatConfig_of_mem (hN n hn (hK₀ v))
    simp [hc₁, hc₂]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (heq0 n hn).symm⟩)

variable {V S : Type*} [Fintype S] [Nontrivial S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Reduction of `IsQuasilocallyGibbs` for `timeEvolvedTreeMeasure` to `ℓ¹` decay of incoming
`boundaryMessage` oscillations across neighbors of every site `x : V`. -/
theorem isQuasilocallyGibbs_of_tendsto_boundaryMessageL1OscSet (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q) {l : S → ℝ} (hl_mem : l ∈ simplex S)
    (hl_fp : homRecursion Q d l = l) {t : ℝ} (ht : 0 ≤ t)
    (hmsg : ∀ (x : V) {y : V}, y ∈ G.neighborFinset x → ∀ (η : V → S) {Λ : ℕ → Finset V},
      IsExhaustingSeq Λ →
        Tendsto (fun n ↦ sSup (boundaryMessageL1OscSet hTree Q l t η x y (Λ n))) atTop (𝓝 0)) :
    IsQuasilocallyGibbs (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht) := by
  let μ := timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t ht
  intro η
  rw [isGoodConfig_iff_singleSite]
  intro x a Λ hΛ
  have hN : Fintype.card (G.neighborFinset x) = d + 1 :=
    (Fintype.card_coe _).trans ((G.card_neighborFinset_eq_degree x).trans (hReg x))
  let e_x : Fin (d + 1) ≃ G.neighborFinset x := (Fintype.equivFinOfCardEq hN).symm
  let L : ℝ := 2 * (maxTransfer Q / minTransfer Q) ^ (d + 1)
  have hL_nonneg : 0 ≤ L := by
    have hmin : 0 < minTransfer Q := minTransfer_pos hQ.pos
    have i₀ : S := Classical.arbitrary S
    have hmax : 0 ≤ maxTransfer Q := (hQ.pos i₀ i₀).le.trans (le_maxTransfer Q i₀ i₀)
    dsimp [L]
    positivity
  have hub : ∀ n : ℕ, sSup (singleSiteOscSet μ η x a (Λ n)) ≤
      L * ∑ j : Fin (d + 1), sSup (boundaryMessageL1OscSet hTree Q l t η x (e_x j).1 (Λ n)) := by
    intro n
    refine csSup_le ⟨0, zero_mem_singleSiteOscSet μ η x a (Λ n)⟩ ?_
    rintro s ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩
    let ζ₁ := concatConfig (Λ n) η ξ₁
    let ζ₂ := concatConfig (Λ n) η ξ₂
    rw [singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
        hTree hReg hQ hl_mem hl_fp t ht x Δ ζ₁ a e_x,
      singleSiteCondProb_timeEvolvedTreeMeasure_eq_rootMarginal
        hTree hReg hQ hl_mem hl_fp t ht x Δ ζ₂ a e_x]
    have hlip := abs_rootMarginal_sub_le hQ.pos ht a
      (fun j ↦ boundaryMessage_mem_simplex hQ.pos hl_mem ht hTree x Δ ζ₁ (e_x j).1)
      (fun j ↦ boundaryMessage_mem_simplex hQ.pos hl_mem ht hTree x Δ ζ₂ (e_x j).1)
    exact hlip.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      le_csSup (bddAbove_boundaryMessageL1OscSet hQ.pos hl_mem ht hTree η x (e_x j).1 (Λ n))
        ⟨ξ₁, ξ₂, Δ, hΔ, rfl⟩) hL_nonneg)
  have hrhs : Tendsto (fun n ↦
      L * ∑ j : Fin (d + 1), sSup (boundaryMessageL1OscSet hTree Q l t η x (e_x j).1 (Λ n)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_sum_zero (s := Finset.univ) fun j _ ↦ hmsg x (e_x j).2 η hΛ).const_mul L
  exact squeeze_zero (fun n ↦ sSup_singleSiteOscSet_nonneg μ η x a (Λ n)) hub hrhs

/-- **Long-time recovery of quasilocal Gibbsianness**: for any locally finite `(d + 1)`-regular tree
`G`, any symmetric entrywise positive transfer operator `Q : S → S → ℝ` on a nontrivial finite
alphabet `S`, and any `f`-stable fixed point `l ∈ simplex S` of `homRecursion Q d`, there exists a
finite recovery time `tR ≥ 0` such that `timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t _` is
quasilocally Gibbs for all `t ≥ tR`. -/
theorem exists_quasilocallyGibbs_of_isFStable (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) :
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs
        (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t (htR.trans ht)) := by
  cases d with
  | zero =>
    let o₀ : V := Classical.choice hTree.connected.nonempty
    exact ⟨0, le_rfl, fun t ht ↦ isQuasilocallyGibbs_of_forall_mem_finset
      (mem_ballFinset_one_of_isRegularOfDegree_one hTree hReg o₀)⟩
  | succ k =>
    have hd : 1 ≤ k + 1 := Nat.succ_pos k
    obtain ⟨tR, htR, hmsg⟩ :=
      exists_time_tendsto_boundaryMessageL1OscSet_zero hd hTree hReg hQ hl_mem hl_fp hl_stab
    exact ⟨tR, htR, fun t ht ↦
      isQuasilocallyGibbs_of_tendsto_boundaryMessageL1OscSet G hTree hReg hQ hl_mem hl_fp
        (htR.trans ht) (hmsg t ht)⟩

/-- Long-time continuity (quasilocality) of the limiting single-site specification kernel
`quasilocalSingleSiteKernel` associated with an `f`-stable fixed point `l`. -/
theorem exists_continuous_quasilocalKernel_of_isFStable [TopologicalSpace S] [DiscreteTopology S]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree (d + 1))
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) :
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t) (x : V) (a : S),
      Continuous (quasilocalSingleSiteKernel hTree
        (timeEvolvedTreeMeasure G hTree hReg hQ hl_mem hl_fp t (htR.trans ht)) x a) := by
  obtain ⟨tR, htR, hGibbs⟩ :=
    exists_quasilocallyGibbs_of_isFStable G hTree hReg hQ hl_mem hl_fp hl_stab
  exact ⟨tR, htR, fun t ht x a ↦ continuous_quasilocalSingleSiteKernel_timeEvolved
    hTree hReg hQ hl_mem hl_fp t (htR.trans ht) (hGibbs t ht) x a⟩

end LongTimeRecovery

/-! ### 4. Concrete Cayley Tree, Ising Benchmark, and Three-State Potts Recovery -/

section ConcreteApplications

/-- Specialization of long-time recovery to the canonical `(d + 1)`-regular Cayley tree
`SimpleGraph.regularTreeGraph (d + 1)` (`d : ℕ`). -/
theorem exists_quasilocallyGibbs_regularTreeGraph {S : Type*} [Fintype S] [Nontrivial S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (d : ℕ)
    {Q : S → S → ℝ} (hQ : IsPosSymmetricTransfer Q)
    {l : S → ℝ} (hl_mem : l ∈ simplex S) (hl_fp : homRecursion Q d l = l)
    (hl_stab : IsFStable Q d l) :
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs
        (timeEvolvedTreeMeasure (SimpleGraph.regularTreeGraph (d + 1))
          (SimpleGraph.isTree_regularTreeGraph (d + 1))
          (SimpleGraph.isRegularOfDegree_regularTreeGraph (d + 1))
          hQ hl_mem hl_fp t (htR.trans ht)) :=
  exists_quasilocallyGibbs_of_isFStable (SimpleGraph.regularTreeGraph (d + 1))
    (SimpleGraph.isTree_regularTreeGraph (d + 1))
    (SimpleGraph.isRegularOfDegree_regularTreeGraph (d + 1)) hQ hl_mem hl_fp hl_stab

/-- Concrete intended-domain non-vacuity instantiation on the infinite `3`-regular Cayley tree
`SimpleGraph.regularTreeGraph 3` (`d = 2`, `S = Fin 2`) for the ferromagnetic Ising fixed point. -/
theorem exists_quasilocallyGibbs_isingBenchmark :
    let ⟨hQ, hl_mem, hl_fp, _, _⟩ := homSpectralRadius_isingBenchmark
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) hQ hl_mem hl_fp t (htR.trans ht)) := by
  obtain ⟨hQ, hl_mem, hl_fp, _, hl_stab⟩ := homSpectralRadius_isingBenchmark
  exact exists_quasilocallyGibbs_regularTreeGraph 2 hQ hl_mem hl_fp hl_stab

private theorem pottsFixedPlus_isFStable {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    IsFStable (pottsTransfer θ) 2 (pottsFixedPlus θ i) := by
  obtain ⟨h1a, h1b⟩ := pottsEig1_pottsUPlus_mem_Ioo hθ
  obtain ⟨h2a, h2b⟩ := pottsEig2_pottsUPlus_mem_Ioo hθ
  let c₁ : (Fin 3 → ℝ) → ℝ := fun v ↦ (v (i + 1) - v (i + 2)) / 2
  let c₂ : (Fin 3 → ℝ) → ℝ := fun v ↦ v i / 2
  let N : simplexTangent (Fin 3) → ℝ := fun h ↦ |c₁ h.1| + |c₂ h.1|
  let γ : ℝ := max (pottsEig1 (pottsUPlus θ)) (pottsEig2 (pottsUPlus θ))
  have hc₁_basis : ∀ a b : ℝ,
      c₁ (a • pottsTangentSwap i + b • pottsTangentContrast i) = a := fun a b ↦ by
    fin_cases i <;> simp [c₁, pottsTangentSwap_def, pottsTangentContrast_def]
  have hc₂_basis : ∀ a b : ℝ,
      c₂ (a • pottsTangentSwap i + b • pottsTangentContrast i) = b := fun a b ↦ by
    fin_cases i <;> simp [c₂, pottsTangentContrast_def, pottsTangentSwap_def]
  rw [isFStable_iff_exists_lyapunov_norm]
  refine ⟨N, fun h ↦ by positivity, fun h ↦ ⟨fun h0 ↦ ?_, fun hh ↦ by simp [hh, N, c₁, c₂]⟩,
    fun a h ↦ ?_, fun u v ↦ ?_, γ, max_lt h1b h2b, fun h ↦ ?_⟩
  · have ha0 : c₁ h.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (c₁ h.1), abs_nonneg (c₂ h.1)])
    have hb0 : c₂ h.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (c₁ h.1), abs_nonneg (c₂ h.1)])
    apply Subtype.ext
    change h.1 = 0
    have hdec := eq_smul_pottsTangentSwap_add_contrast h.2 i
    change h.1 = c₁ h.1 • pottsTangentSwap i + c₂ h.1 • pottsTangentContrast i at hdec
    rw [hdec, ha0, hb0, zero_smul, zero_smul, add_zero]
  · have h1 : c₁ (a • h.1) = a * c₁ h.1 := by dsimp [c₁]; ring
    have h2 : c₂ (a • h.1) = a * c₂ h.1 := by dsimp [c₂]; ring
    change |c₁ (a • h.1)| + |c₂ (a • h.1)| = |a| * (|c₁ h.1| + |c₂ h.1|)
    rw [h1, h2, abs_mul, abs_mul, mul_add]
  · have h1 : c₁ (u.1 + v.1) = c₁ u.1 + c₁ v.1 := by dsimp [c₁]; ring
    have h2 : c₂ (u.1 + v.1) = c₂ u.1 + c₂ v.1 := by dsimp [c₂]; ring
    change |c₁ (u.1 + v.1)| + |c₂ (u.1 + v.1)| ≤ (|c₁ u.1| + |c₂ u.1|) + (|c₁ v.1| + |c₂ v.1|)
    rw [h1, h2]
    linarith [abs_add_le (c₁ u.1) (c₁ v.1), abs_add_le (c₂ u.1) (c₂ v.1)]
  · have hdf := fderiv_homRecursion_pottsFixedPlus_of_mem_simplexTangent hθ i h.2
    change |c₁ (fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedPlus θ i) h.1)| +
        |c₂ (fderiv ℝ (homRecursion (pottsTransfer θ) 2) (pottsFixedPlus θ i) h.1)| ≤
      γ * (|c₁ h.1| + |c₂ h.1|)
    rw [hdf, hc₁_basis, hc₂_basis, abs_mul, abs_mul, abs_of_pos h1a, abs_of_pos h2a, mul_add]
    have hle1 : |c₁ h.1| * pottsEig1 (pottsUPlus θ) ≤ γ * |c₁ h.1| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hle2 : |c₂ h.1| * pottsEig2 (pottsUPlus θ) ≤ γ * |c₂ h.1| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    linarith

private theorem pottsFreeFixed_isFStable {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 4) :
    IsFStable (pottsTransfer θ) 2 pottsFreeFixed := by
  obtain ⟨hf0, hf1⟩ := pottsFreeEig_mem_Ioo_of_lt_four hθ₁ hθ₂
  rw [isFStable_iff_exists_lyapunov_norm]
  refine ⟨fun h ↦ ‖h‖, fun h ↦ norm_nonneg h, fun h ↦ norm_eq_zero,
    fun c h ↦ by dsimp only; rw [norm_smul, Real.norm_eq_abs], norm_add_le, pottsFreeEig θ, hf1,
    fun h ↦ ?_⟩
  have hdiff : homRecursionDiff (pottsTransfer θ) 2 pottsFreeFixed h = pottsFreeEig θ • h := by
    apply Subtype.ext
    exact fderiv_homRecursion_pottsFreeFixed (zero_lt_one.trans hθ₁) h.2
  dsimp only
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hf0]

/-- Long-time recovery for the symmetry-breaking three-state ferromagnetic Potts measures
associated with `pottsFixedPlus θ i` (`i : Fin 3`) for all `θ > 1 + 2 √2` on any locally finite
`3`-regular tree `G`. -/
theorem exists_quasilocallyGibbs_pottsFixedPlus {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 3)
    {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    let hθ_pos : 0 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs
        (timeEvolvedTreeMeasure G hTree hReg (isPosSymmetricTransfer_pottsTransfer hθ_pos)
          (pottsFixedPlus_mem_simplex hθ i) (homRecursion_pottsFixedPlus hθ i) t (htR.trans ht)) :=
  exists_quasilocallyGibbs_of_isFStable G hTree hReg
    (isPosSymmetricTransfer_pottsTransfer (by linarith [three_lt_one_add_two_mul_sqrt_two.1]))
    (pottsFixedPlus_mem_simplex hθ i) (homRecursion_pottsFixedPlus hθ i)
    (pottsFixedPlus_isFStable hθ i)

/-- Long-time recovery for the free three-state ferromagnetic Potts measure associated with
`pottsFreeFixed` in the `f`-stable ferromagnetic regime `1 < θ < 4` on any locally finite
`3`-regular tree `G`. -/
theorem exists_quasilocallyGibbs_pottsFreeFixed {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hTree : G.IsTree) (hReg : G.IsRegularOfDegree 3)
    {θ : ℝ} (hθ₁ : 1 < θ) (hθ₂ : θ < 4) :
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs
        (timeEvolvedTreeMeasure G hTree hReg
          (isPosSymmetricTransfer_pottsTransfer (zero_lt_one.trans hθ₁))
          pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by linarith))
          t (htR.trans ht)) :=
  exists_quasilocallyGibbs_of_isFStable G hTree hReg
    (isPosSymmetricTransfer_pottsTransfer (zero_lt_one.trans hθ₁))
    pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by linarith))
    (pottsFreeFixed_isFStable hθ₁ hθ₂)

/-- Concrete instantiation on the `3`-regular infinite Cayley tree `SimpleGraph.regularTreeGraph 3`:
for every `θ > 1 + 2 √2` and every dominant spin `i : Fin 3`, the spin-flip evolution starting from
`pottsFixedPlus θ i` recovers quasilocal Gibbsianness at all sufficiently large times. -/
theorem exists_quasilocallyGibbs_pottsFixedPlus_regularTree
    {θ : ℝ} (hθ : 1 + 2 * Real.sqrt 2 < θ) (i : Fin 3) :
    let hθ_pos : 0 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1]
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3) (isPosSymmetricTransfer_pottsTransfer hθ_pos)
        (pottsFixedPlus_mem_simplex hθ i) (homRecursion_pottsFixedPlus hθ i) t (htR.trans ht)) :=
  exists_quasilocallyGibbs_pottsFixedPlus (regularTreeGraph 3) (isTree_regularTreeGraph 3)
    (isRegularOfDegree_regularTreeGraph 3) hθ i

/-- Concrete instantiation on the `3`-regular infinite Cayley tree `SimpleGraph.regularTreeGraph 3`:
for every `θ ∈ Set.Ioo (1 + 2 * Real.sqrt 2) 4`, the spin-flip evolution starting from
`pottsFreeFixed` recovers quasilocal Gibbsianness at all sufficiently large times. -/
theorem exists_quasilocallyGibbs_pottsFreeFixed_regularTree
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (1 + 2 * Real.sqrt 2) 4) :
    let hθ₁ : 1 < θ := by linarith [three_lt_one_add_two_mul_sqrt_two.1, hθ.1]
    ∃ (tR : ℝ) (htR : 0 ≤ tR), ∀ (t : ℝ) (ht : tR ≤ t),
      IsQuasilocallyGibbs (timeEvolvedTreeMeasure (regularTreeGraph 3) (isTree_regularTreeGraph 3)
        (isRegularOfDegree_regularTreeGraph 3)
        (isPosSymmetricTransfer_pottsTransfer (zero_lt_one.trans hθ₁))
        pottsFreeFixed_mem_simplex (homRecursion_pottsFreeFixed (by linarith [hθ₁]))
        t (htR.trans ht)) :=
  exists_quasilocallyGibbs_pottsFreeFixed (regularTreeGraph 3) (isTree_regularTreeGraph 3)
    (isRegularOfDegree_regularTreeGraph 3)
    (by linarith [three_lt_one_add_two_mul_sqrt_two.1, hθ.1]) hθ.2

end ConcreteApplications

end Papers.arxiv_2608_14802
