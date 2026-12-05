module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import PaperLib.Algebra.Polynomial.GammaPositivity
public import PaperLib.Algebra.Polynomial.GammaUnimodality
public import Papers.arxiv_2608_13247.OctopusDiagram

/-!
# Primitive Octopus Diagrams and Bijective Proof of Proposition 1.1

This module completes Section 2 and proves Proposition 1.1
of Krishna Menon, *"Gamma-positivity for octopuses: a bijective proof"*, `arXiv:2608.13247v1`,
establishing Athanasiadis, Xiao, and Yan's $\gamma$-expansion formula for Chapoton's generating
polynomial $h(\tau_{n, k}, t)$ of an octopus arbor $\tau_{n, k}$ ($0 \le k \le n$):

1. **Primitive diagrams, retraction, and Example 2.5**
   (`Papers.arxiv_2608_13247.OctopusDiagram.IsPrimitive`,
   `Papers.arxiv_2608_13247.OctopusDiagram.toPrimitive`,
   `Papers.arxiv_2608_13247.example25Diagram`,
   `Papers.arxiv_2608_13247.example25Primitive`): removing black circles and pairs of red
   circles on the same vertical index.
2. **Fiber bijection and primitive enumeration**
   (`Papers.arxiv_2608_13247.octopusPrimitiveFiberEquiv`,
   `Papers.arxiv_2608_13247.sum_fiber_octopusToPrimitive`,
   `Papers.arxiv_2608_13247.card_primitive_octopusDiagram`): each primitive fiber contributes
   `Polynomial.gammaBasis R n P.circledDotCount`, and primitive diagrams with $j$ circled dots
   are enumerated by $\binom{n - k}{j} \binom{n - j}{j}$.
3. **Explicit $\gamma$-expansion, $\gamma$-positivity, palindromicity, unimodality, and Lefschetz
   property** (`Papers.arxiv_2608_13247.octopusGammaCoeff`,
   `Papers.arxiv_2608_13247.octopusBlockTree_hPoly_eq`,
   `Papers.arxiv_2608_13247.octopusArbor_hPoly_eq`,
   `Papers.arxiv_2608_13247.isGammaPositiveAt_octopusArbor_hPoly`,
   `Papers.arxiv_2608_13247.isSelfReciprocal_octopusArbor_hPoly`,
   `Papers.arxiv_2608_13247.isUnimodalFin_octopusArbor_hPoly`,
   `Papers.arxiv_2608_13247.isLefschetzAt_octopusArbor_hPoly`).

## Main declarations

- `Papers.arxiv_2608_13247.OctopusDiagram.IsPrimitive`,
  `Papers.arxiv_2608_13247.OctopusDiagram.toPrimitive`,
  `Papers.arxiv_2608_13247.example25Diagram`,
  `Papers.arxiv_2608_13247.example25Primitive`
- `Papers.arxiv_2608_13247.octopusPrimitiveFiberEquiv`,
  `Papers.arxiv_2608_13247.sum_fiber_octopusToPrimitive`,
  `Papers.arxiv_2608_13247.card_primitive_octopusDiagram`,
  `Papers.arxiv_2608_13247.fintype_card_primitive_octopusDiagram`
- `Papers.arxiv_2608_13247.octopusGammaCoeff`,
  `Papers.arxiv_2608_13247.octopusBlockTree_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.octopusBlockTree_hPoly_eq`,
  `Papers.arxiv_2608_13247.octopusArbor_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.octopusArbor_hPoly_eq`,
  `Papers.arxiv_2608_13247.eq_octopusGammaCoeff_of_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.isGammaPositiveAt_octopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isGammaPositiveAt_octopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.isSelfReciprocal_octopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isSelfReciprocal_octopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.isUnimodalFin_octopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isUnimodalFin_octopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.isLefschetzAt_octopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isLefschetzAt_octopusArbor_hPoly`

## Source correspondence

- `arXiv:2608.13247v1`, Section 2, primitive objects, Example 2.5, fiber
  decomposition, & primitive count: `OctopusDiagram.IsPrimitive`,
  `OctopusDiagram.toPrimitive`, `toPrimitive_example25Diagram`,
  `octopusPrimitiveFiberEquiv`, `sum_fiber_octopusToPrimitive`, `card_primitive_octopusDiagram`.
- `arXiv:2608.13247v1`, Section 1, Proposition 1.1 & Section 2 conclusion:
  `octopusGammaCoeff`, `octopusBlockTree_hPoly_eq_gammaExpand`, `octopusBlockTree_hPoly_eq`,
  `octopusArbor_hPoly_eq_gammaExpand`, `octopusArbor_hPoly_eq`,
  `isGammaPositiveAt_octopusBlockTree_hPoly`, `isGammaPositiveAt_octopusArbor_hPoly`,
  `isSelfReciprocal_octopusArbor_hPoly`, `isUnimodalFin_octopusArbor_hPoly`,
  `isLefschetzAt_octopusArbor_hPoly`.

## Formalization Notes

- Proposition 1.1 writes "For any $n, k$" while referring to $\tau_{n, k}$
  defined in the preceding sentence for $0 \le k \le n$ (and with nonempty partition blocks
  strictly when $k < n$). Both regimes are formalized explicitly: `octopusBlockTree` for all
  $0 \le k \le n$ and `octopusArbor` for all $0 \le k < n$.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Primitive diagrams, fiber decomposition, and primitive enumeration -/

namespace OctopusDiagram

/-- An octopus diagram `O : OctopusDiagram n k` is *primitive* if it has no black-circled dots
and its sets of red-circled dots and red-circled labels are disjoint (no vertical line carries two
red circles). -/
def IsPrimitive {n k : ℕ} (O : OctopusDiagram n k) : Prop :=
  O.blackDots = ∅ ∧ Disjoint O.redDots O.redLabels

/-- Definitional expansion of `OctopusDiagram.IsPrimitive`. -/
theorem isPrimitive_def {n k : ℕ} (O : OctopusDiagram n k) :
    O.IsPrimitive = (O.blackDots = ∅ ∧ Disjoint O.redDots O.redLabels) := rfl

/-- Unfolding equivalence for `OctopusDiagram.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {n k : ℕ} {O : OctopusDiagram n k} :
    O.IsPrimitive ↔ O.blackDots = ∅ ∧ Disjoint O.redDots O.redLabels := Iff.rfl

/-- Computable decidability of `OctopusDiagram.IsPrimitive`. -/
instance instDecidablePredIsPrimitive (n k : ℕ) : DecidablePred (@IsPrimitive n k) :=
  fun _ ↦ instDecidableAnd

/-- Tail-index formulation of `OctopusDiagram.IsPrimitive`: `O` is primitive if and only if
`O.blackDots = ∅` and no index `i` with `k ≤ i.1` belongs to both `O.redDots` and
`O.redLabels`. -/
theorem isPrimitive_iff_forall_ge {n k : ℕ} {O : OctopusDiagram n k} :
    O.IsPrimitive ↔
      O.blackDots = ∅ ∧ ∀ i : Fin n, k ≤ i.1 → ¬(i ∈ O.redDots ∧ i ∈ O.redLabels) := by
  rw [isPrimitive_iff, Finset.disjoint_left]
  refine and_congr_right' ⟨fun h i _ ⟨hR, hL⟩ ↦ h hR hL, fun h i hR hL ↦ ?_⟩
  exact h i (O.le_redLabels i hL) ⟨hR, hL⟩

/-- For any primitive diagram `P : OctopusDiagram n k`, `P.circledDotCount` equals
`P.redDots.card`. -/
theorem circledDotCount_eq_card_redDots_of_isPrimitive {n k : ℕ} {P : OctopusDiagram n k}
    (hP : P.IsPrimitive) : P.circledDotCount = P.redDots.card := by
  rw [circledDotCount_eq_add, hP.1, Finset.card_empty, zero_add]

/-- Every primitive diagram `P : OctopusDiagram n k` satisfies `2 * P.circledDotCount ≤ n`. -/
theorem two_mul_circledDotCount_le_of_isPrimitive {n k : ℕ} {P : OctopusDiagram n k}
    (hP : P.IsPrimitive) : 2 * P.circledDotCount ≤ n := by
  have hcard : (P.redDots ∪ P.redLabels).card = 2 * P.circledDotCount := by
    rw [Finset.card_union_of_disjoint hP.2, P.card_redLabels,
      circledDotCount_eq_card_redDots_of_isPrimitive hP, two_mul]
  have hle : (P.redDots ∪ P.redLabels).card ≤ n := by
    simpa using Finset.card_le_univ (P.redDots ∪ P.redLabels)
  omega

/-- Retraction sending any `O : OctopusDiagram n k` to its associated primitive diagram by
removing all black circles and removing every pair of red circles lying on the same vertical
index. -/
def toPrimitive {n k : ℕ} (O : OctopusDiagram n k) : OctopusDiagram n k where
  blackDots := ∅
  redDots := O.redDots \ O.redLabels
  redLabels := O.redLabels \ O.redDots
  disjoint_dots := Finset.disjoint_empty_left _
  blackDots_lt := by simp
  le_redLabels i hi := O.le_redLabels i (Finset.sdiff_subset hi)
  card_redLabels := by
    have h1 := Finset.card_sdiff_add_card_inter O.redLabels O.redDots
    have h2 := Finset.card_sdiff_add_card_inter O.redDots O.redLabels
    rw [Finset.inter_comm] at h1
    have hcard := O.card_redLabels; omega

/-- `O.toPrimitive` has no black-circled dots. -/
@[simp]
theorem blackDots_toPrimitive {n k : ℕ} (O : OctopusDiagram n k) :
    O.toPrimitive.blackDots = ∅ := rfl

/-- The red-circled dots of `O.toPrimitive` are `O.redDots \ O.redLabels`. -/
@[simp]
theorem redDots_toPrimitive {n k : ℕ} (O : OctopusDiagram n k) :
    O.toPrimitive.redDots = O.redDots \ O.redLabels := rfl

/-- The red-circled labels of `O.toPrimitive` are `O.redLabels \ O.redDots`. -/
@[simp]
theorem redLabels_toPrimitive {n k : ℕ} (O : OctopusDiagram n k) :
    O.toPrimitive.redLabels = O.redLabels \ O.redDots := rfl

/-- `O.toPrimitive` is always primitive. -/
theorem isPrimitive_toPrimitive {n k : ℕ} (O : OctopusDiagram n k) :
    O.toPrimitive.IsPrimitive :=
  ⟨rfl, Finset.disjoint_left.mpr fun _ hiR hiL ↦
    (Finset.mem_sdiff.mp hiR).2 (Finset.mem_sdiff.mp hiL).1⟩

/-- `O.toPrimitive = O` if and only if `O` is primitive. -/
@[simp]
theorem toPrimitive_eq_self_iff_isPrimitive {n k : ℕ} {O : OctopusDiagram n k} :
    O.toPrimitive = O ↔ O.IsPrimitive := by
  refine ⟨fun h ↦ h ▸ O.isPrimitive_toPrimitive, fun ⟨hB, hdisj⟩ ↦ ?_⟩
  ext d
  · simp [hB]
  · simp [Finset.sdiff_eq_self_of_disjoint hdisj]
  · simp [Finset.sdiff_eq_self_of_disjoint hdisj.symm]

/-- `OctopusDiagram.toPrimitive` is idempotent. -/
@[simp]
theorem toPrimitive_toPrimitive {n k : ℕ} (O : OctopusDiagram n k) :
    O.toPrimitive.toPrimitive = O.toPrimitive :=
  toPrimitive_eq_self_iff_isPrimitive.mpr O.isPrimitive_toPrimitive

end OctopusDiagram

/-- Concrete diagram in $\mathcal{O}_{8, 3}$ on `Fin 8` with 0-indexed black-circled dot `{2}`
(1-based `{3}`), red-circled dots `{1, 5, 6}` (1-based `{2, 6, 7}`), and red-circled labels
`{4, 5, 7}` (1-based `{5, 6, 8}`). -/
def example25Diagram : OctopusDiagram 8 3 :=
  ⟨{2}, {1, 5, 6}, {4, 5, 7}, by decide, by decide, by decide, by decide⟩

/-- Concrete primitive diagram in $\mathcal{O}_{8, 3}$ obtained from `example25Diagram` by
deleting the black circle at `2` and the vertical red-circle pair at `5`. -/
def example25Primitive : OctopusDiagram 8 3 :=
  ⟨∅, {1, 6}, {4, 7}, by decide, by decide, by decide, by decide⟩

/-- `example25Diagram.toPrimitive` evaluates to `example25Primitive`. -/
theorem toPrimitive_example25Diagram : example25Diagram.toPrimitive = example25Primitive := by
  decide

/-- `example25Primitive` is primitive. -/
theorem isPrimitive_example25Primitive : example25Primitive.IsPrimitive := by decide

/-- Explicit fiber bijection over a primitive diagram `P : OctopusDiagram n k`: diagrams `O` with
`O.toPrimitive = P` correspond bijectively to subsets `M ⊆ Fin n` disjoint from
`P.redDots ∪ P.redLabels` (where indices `i ∈ M` with `i.1 < k` receive a black circle on dot `i`
and indices `i ∈ M` with `k ≤ i.1` receive red circles on both dot `i` and label `i`). -/
def octopusPrimitiveFiberEquiv {n k : ℕ} {P : OctopusDiagram n k} (hP : P.IsPrimitive) :
    {O : OctopusDiagram n k // O.toPrimitive = P} ≃
      {M : Finset (Fin n) // Disjoint M (P.redDots ∪ P.redLabels)} where
  toFun O :=
    ⟨O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels), by
      have hPR : P.redDots = O.1.redDots \ O.1.redLabels :=
        (congrArg OctopusDiagram.redDots O.2).symm
      have hPL : P.redLabels = O.1.redLabels \ O.1.redDots :=
        (congrArg OctopusDiagram.redLabels O.2).symm
      rw [hPR, hPL, Finset.disjoint_left]
      intro i hiM hiP
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hiM hiP
      rcases hiM with hiB | ⟨hiR, hiL⟩
      · rcases hiP with ⟨hiR, _⟩ | ⟨hiL, _⟩
        · exact Finset.disjoint_left.mp O.1.disjoint_dots hiB hiR
        · have := O.1.blackDots_lt i hiB; have := O.1.le_redLabels i hiL; omega
      · exact hiP.elim (fun h ↦ h.2 hiL) fun h ↦ h.2 hiR⟩
  invFun M :=
    let M_lt := M.1.filter fun i : Fin n ↦ i.1 < k
    let M_ge := M.1.filter fun i : Fin n ↦ k ≤ i.1
    have hM_R : Disjoint M_ge P.redDots :=
      (Finset.disjoint_union_right.mp M.2).1.mono_left (Finset.filter_subset _ M.1)
    have hM_L : Disjoint M_ge P.redLabels :=
      (Finset.disjoint_union_right.mp M.2).2.mono_left (Finset.filter_subset _ M.1)
    ⟨{ blackDots := M_lt
       redDots := P.redDots ∪ M_ge
       redLabels := P.redLabels ∪ M_ge
       disjoint_dots := Finset.disjoint_union_right.mpr
         ⟨(Finset.disjoint_union_right.mp M.2).1.mono_left (Finset.filter_subset _ M.1),
          Finset.disjoint_filter.mpr fun _ _ hlt hge ↦ by omega⟩
       blackDots_lt := fun _ hd ↦ (Finset.mem_filter.mp hd).2
       le_redLabels := fun i hi ↦ (Finset.mem_union.mp hi).elim (P.le_redLabels i)
         fun hiM ↦ (Finset.mem_filter.mp hiM).2
       card_redLabels := by
         rw [Finset.card_union_of_disjoint hM_L.symm, Finset.card_union_of_disjoint hM_R.symm,
           P.card_redLabels] },
     by
       ext d
       · simp [hP.1]
       · simp only [OctopusDiagram.redDots_toPrimitive, Finset.mem_sdiff, Finset.mem_union]
         exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id fun hdM ↦ absurd (Or.inr hdM) hnot,
           fun hdR ↦ ⟨Or.inl hdR, fun h ↦ h.elim (Finset.disjoint_left.mp hP.2 hdR)
             fun hdM ↦ Finset.disjoint_left.mp hM_R hdM hdR⟩⟩
       · simp only [OctopusDiagram.redLabels_toPrimitive, Finset.mem_sdiff, Finset.mem_union]
         exact ⟨fun ⟨h, hnot⟩ ↦ h.elim id fun hdM ↦ absurd (Or.inr hdM) hnot,
           fun hdL ↦ ⟨Or.inl hdL, fun h ↦ h.elim (Finset.disjoint_right.mp hP.2 hdL)
             fun hdM ↦ Finset.disjoint_left.mp hM_L hdM hdL⟩⟩⟩
  left_inv O := by
    apply Subtype.ext
    have hPB : P.redDots = O.1.redDots \ O.1.redLabels :=
      (congrArg OctopusDiagram.redDots O.2).symm
    have hPL : P.redLabels = O.1.redLabels \ O.1.redDots :=
      (congrArg OctopusDiagram.redLabels O.2).symm
    have hflt_lt :
        (O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels)).filter (fun i : Fin n ↦ i.1 < k) =
          O.1.blackDots := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      refine ⟨fun ⟨h, _⟩ ↦ h.elim id fun ⟨_, hiL⟩ ↦ ?_,
        fun hiB ↦ ⟨Or.inl hiB, O.1.blackDots_lt i hiB⟩⟩
      have := O.1.le_redLabels i hiL; omega
    have hflt_ge :
        (O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels)).filter (fun i : Fin n ↦ k ≤ i.1) =
          O.1.redDots ∩ O.1.redLabels := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      refine ⟨fun ⟨h, _⟩ ↦ h.elim (fun hiB ↦ ?_) id, fun h ↦ ⟨Or.inr h, O.1.le_redLabels i h.2⟩⟩
      have := O.1.blackDots_lt i hiB; omega
    ext d
    · exact Finset.ext_iff.mp hflt_lt d
    · change d ∈ P.redDots ∪
          (O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels)).filter (fun i : Fin n ↦ k ≤ i.1) ↔ _
      rw [hflt_ge, hPB, Finset.sdiff_union_inter]
    · change d ∈ P.redLabels ∪
          (O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels)).filter (fun i : Fin n ↦ k ≤ i.1) ↔ _
      rw [hflt_ge, hPL, Finset.inter_comm, Finset.sdiff_union_inter]
  right_inv M := by
    apply Subtype.ext; ext i; dsimp only
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    refine ⟨?_, fun hiM ↦ if hik : i.1 < k then Or.inl ⟨hiM, hik⟩
      else Or.inr ⟨Or.inr ⟨hiM, by omega⟩, Or.inr ⟨hiM, by omega⟩⟩⟩
    rintro (⟨hiM, _⟩ | ⟨hiR | ⟨hiM, _⟩, hiL | ⟨hiM2, _⟩⟩)
    · exact hiM
    · exact absurd hiL (Finset.disjoint_left.mp hP.2 hiR)
    · exact hiM2
    · exact hiM
    · exact hiM

/-- Underlying modification `Finset` produced by `octopusPrimitiveFiberEquiv`. -/
@[simp]
theorem val_octopusPrimitiveFiberEquiv_apply {n k : ℕ} {P : OctopusDiagram n k}
    (hP : P.IsPrimitive) (O : {O : OctopusDiagram n k // O.toPrimitive = P}) :
    (octopusPrimitiveFiberEquiv hP O).1 = O.1.blackDots ∪ (O.1.redDots ∩ O.1.redLabels) := rfl

/-- Applying `(octopusPrimitiveFiberEquiv hP).symm` to a disjoint modification set `M` increases
`P.circledDotCount` by `M.1.card`. -/
theorem circledDotCount_octopusPrimitiveFiberEquiv_symm {n k : ℕ} {P : OctopusDiagram n k}
    (hP : P.IsPrimitive) (M : {M : Finset (Fin n) // Disjoint M (P.redDots ∪ P.redLabels)}) :
    ((octopusPrimitiveFiberEquiv hP).symm M).1.circledDotCount =
      P.circledDotCount + M.1.card := by
  have hM_R : Disjoint (M.1.filter fun i : Fin n ↦ k ≤ i.1) P.redDots :=
    (Finset.disjoint_union_right.mp M.2).1.mono_left (Finset.filter_subset _ M.1)
  have hpart :
      (M.1.filter fun i : Fin n ↦ i.1 < k).card +
        (M.1.filter fun i : Fin n ↦ k ≤ i.1).card = M.1.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ hlt hge ↦ by omega)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hi ↦ if hik : i.1 < k then Or.inl ⟨hi, hik⟩ else Or.inr ⟨hi, by omega⟩⟩
  rw [OctopusDiagram.circledDotCount_eq_add, P.circledDotCount_eq_card_redDots_of_isPrimitive hP]
  change (M.1.filter fun i : Fin n ↦ i.1 < k).card +
      (P.redDots ∪ M.1.filter fun i : Fin n ↦ k ≤ i.1).card = P.redDots.card + M.1.card
  rw [Finset.card_union_of_disjoint hM_R.symm]; omega

private lemma oct_sum_powerset_X_pow (R : Type*) [Semiring R] {α : Type*} (U : Finset α) :
    ∑ M ∈ U.powerset, (X : R[X]) ^ M.card = (1 + X : R[X]) ^ U.card := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u)))]
    have himg : ∑ M ∈ s.powerset.image (insert a), (X : R[X]) ^ M.card =
        (∑ M ∈ s.powerset, (X : R[X]) ^ M.card) * X := by
      rw [Finset.sum_image (fun u hu v hv huv ↦ by
        have hau : a ∉ u := fun h ↦ ha (Finset.mem_powerset.mp hu h)
        have hav : a ∉ v := fun h ↦ ha (Finset.mem_powerset.mp hv h)
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [hau, hav]
        · simpa [hxa] using Finset.ext_iff.mp huv x), Finset.sum_mul]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hu h)), pow_succ]
    rw [himg, ih, Finset.card_insert_of_notMem ha, pow_succ]
    nth_rw 1 [← mul_one ((1 + X : R[X]) ^ s.card)]
    rw [← mul_add]

/-- Summing `X ^ O.circledDotCount` over the fiber `{O : OctopusDiagram n k | O.toPrimitive = P}`
above a primitive diagram `P` yields `Polynomial.gammaBasis R n P.circledDotCount`
($X^j (1 + X)^{n - 2j}$ where $j = P.\text{circledDotCount}$). -/
theorem sum_fiber_octopusToPrimitive (R : Type*) [Semiring R] {n k : ℕ}
    {P : OctopusDiagram n k} (hP : P.IsPrimitive) :
    (∑ O : OctopusDiagram n k with O.toPrimitive = P, (X : R[X]) ^ O.circledDotCount) =
      Polynomial.gammaBasis R n P.circledDotCount := by
  let S := P.redDots ∪ P.redLabels
  let U : Finset (Fin n) := Finset.univ \ S
  have hcoe : (∑ O : OctopusDiagram n k with O.toPrimitive = P, (X : R[X]) ^ O.circledDotCount) =
      ∑ O : {O : OctopusDiagram n k // O.toPrimitive = P}, (X : R[X]) ^ O.1.circledDotCount := by
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  have hfib :
      (∑ O : {O : OctopusDiagram n k // O.toPrimitive = P}, (X : R[X]) ^ O.1.circledDotCount) =
        ∑ M : {M : Finset (Fin n) // Disjoint M S},
          (X : R[X]) ^ (P.circledDotCount + M.1.card) := by
    refine Fintype.sum_equiv (octopusPrimitiveFiberEquiv hP) _ _ fun O ↦ ?_
    have h := circledDotCount_octopusPrimitiveFiberEquiv_symm hP (octopusPrimitiveFiberEquiv hP O)
    rw [Equiv.symm_apply_apply] at h; rw [h]
  have hpow :
      (∑ M : {M : Finset (Fin n) // Disjoint M S}, (X : R[X]) ^ (P.circledDotCount + M.1.card)) =
        ∑ M ∈ U.powerset, (X : R[X]) ^ (P.circledDotCount + M.card) := by
    rw [← Finset.sum_coe_sort U.powerset]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun _ ↦ by simp [U, Finset.mem_powerset, Finset.subset_sdiff]) _ _
      fun _ ↦ rfl
  have hUcard : U.card = n - 2 * P.circledDotCount := by
    have hScard : S.card = 2 * P.circledDotCount := by
      rw [Finset.card_union_of_disjoint hP.2, P.card_redLabels,
        P.circledDotCount_eq_card_redDots_of_isPrimitive hP, two_mul]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  rw [hcoe, hfib, hpow]
  calc
    ∑ M ∈ U.powerset, (X : R[X]) ^ (P.circledDotCount + M.card)
        = (X : R[X]) ^ P.circledDotCount * ∑ M ∈ U.powerset, (X : R[X]) ^ M.card := by
          simp only [pow_add, Finset.mul_sum]
    _ = (X : R[X]) ^ P.circledDotCount * (1 + X) ^ (n - 2 * P.circledDotCount) := by
          rw [oct_sum_powerset_X_pow R U, hUcard]
    _ = Polynomial.gammaBasis R n P.circledDotCount :=
          (Polynomial.gammaBasis_def R n P.circledDotCount).symm

/-- For $0 \le k \le n$ and every $j \in \mathbb{N}$, the number of primitive diagrams in
`OctopusDiagram n k` with `j` circled dots equals $\binom{n - k}{j} \binom{n - j}{j}$: first
choosing `j` red-circled labels from the $n - k$ tail indices, then choosing `j` red-circled dots
from the remaining $n - j$ indices. -/
theorem card_primitive_octopusDiagram {n k : ℕ} (hk : k ≤ n) (j : ℕ) :
    (Finset.univ.filter fun P : OctopusDiagram n k ↦ P.IsPrimitive ∧ P.circledDotCount = j).card =
      (n - k).choose j * (n - j).choose j := by
  let S := ((octopusRootBlock n k).powersetCard j).sigma
    fun L ↦ (Finset.univ \ L).powersetCard j
  have hbij :
      (Finset.univ.filter
        fun P : OctopusDiagram n k ↦ P.IsPrimitive ∧ P.circledDotCount = j).card = S.card := by
    refine Finset.card_bij (fun P _ ↦ ⟨P.redLabels, P.redDots⟩) ?_ ?_ ?_
    · intro P hP
      obtain ⟨-, hprim, hj⟩ := Finset.mem_filter.mp hP
      have hDcard : P.redDots.card = j := by
        rwa [P.circledDotCount_eq_card_redDots_of_isPrimitive hprim] at hj
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨fun i hi ↦ mem_octopusRootBlock.mpr (P.le_redLabels i hi),
           P.card_redLabels.trans hDcard⟩,
         Finset.mem_powersetCard.mpr
          ⟨fun d hd ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, Finset.disjoint_left.mp hprim.2 hd⟩,
           hDcard⟩⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      obtain ⟨-, hp₁, -⟩ := Finset.mem_filter.mp hP₁
      obtain ⟨-, hp₂, -⟩ := Finset.mem_filter.mp hP₂
      ext d
      · rw [hp₁.1, hp₂.1]
      · rw [eq_of_heq (Sigma.mk.inj heq).2]
      · rw [(Sigma.mk.inj heq).1]
    · rintro ⟨L, D⟩ hp
      obtain ⟨hL, hD⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hLsub, hLcard⟩ := Finset.mem_powersetCard.mp hL
      obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.mp hD
      let P : OctopusDiagram n k :=
        ⟨∅, D, L, Finset.disjoint_empty_left _, by simp,
          fun i hi ↦ mem_octopusRootBlock.mp (hLsub hi), hLcard.trans hDcard.symm⟩
      refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, ⟨rfl, ?_⟩, ?_⟩, rfl⟩
      · exact Finset.disjoint_left.mpr fun d hd ↦ (Finset.mem_sdiff.mp (hDsub hd)).2
      · simp [P, hDcard]
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ L ∈ (octopusRootBlock n k).powersetCard j,
      ((Finset.univ \ L).powersetCard j).card = (n - j).choose j := fun L hL ↦ by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, (Finset.mem_powersetCard.mp hL).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    card_octopusRootBlock hk]

/-- Subtype cardinality form of `card_primitive_octopusDiagram`: for $0 \le k \le n$,
`Fintype.card {P : OctopusDiagram n k // P.IsPrimitive ∧ P.circledDotCount = j}` equals
$\binom{n - k}{j} \binom{n - j}{j}$. -/
theorem fintype_card_primitive_octopusDiagram {n k : ℕ} (hk : k ≤ n) (j : ℕ) :
    Fintype.card {P : OctopusDiagram n k // P.IsPrimitive ∧ P.circledDotCount = j} =
      (n - k).choose j * (n - j).choose j := by
  rw [Fintype.card_of_subtype
    (Finset.univ.filter fun P : OctopusDiagram n k ↦ P.IsPrimitive ∧ P.circledDotCount = j)
    (fun _ ↦ by simp), card_primitive_octopusDiagram hk j]

/-! ### 2. Explicit $\gamma$-expansion, $\gamma$-positivity, and Chapoton corollaries -/

/-- The $j$-th $\gamma$-coefficient $\binom{n - k}{j} \binom{n - j}{j}$ of the octopus generating
polynomial $h(\tau_{n, k}, X)$. -/
def octopusGammaCoeff (n k j : ℕ) : ℕ :=
  (n - k).choose j * (n - j).choose j

/-- Definitional expansion of `octopusGammaCoeff`. -/
theorem octopusGammaCoeff_def (n k j : ℕ) :
    octopusGammaCoeff n k j = (n - k).choose j * (n - j).choose j := rfl

/-- At $j = 0$, `octopusGammaCoeff n k 0` equals `1`. -/
@[simp]
theorem octopusGammaCoeff_zero (n k : ℕ) : octopusGammaCoeff n k 0 = 1 := by
  simp [octopusGammaCoeff]

/-- Bijective $\gamma$-expansion of `(octopusBlockTree n k hk).hPoly R` over any semiring `R` for
all $0 \le k \le n$: `(octopusBlockTree n k hk).hPoly R` equals
`Polynomial.gammaExpand n (fun j ↦ (octopusGammaCoeff n k j : R))`. -/
theorem octopusBlockTree_hPoly_eq_gammaExpand (R : Type*) [Semiring R] {n k : ℕ} (hk : k ≤ n) :
    (octopusBlockTree n k hk).hPoly R =
      Polynomial.gammaExpand n (fun j ↦ (octopusGammaCoeff n k j : R)) := by
  rw [octopusBlockTree_hPoly_eq_sum_octopusDiagram R hk]
  let prims := Finset.univ.filter (OctopusDiagram.IsPrimitive (n := n) (k := k))
  have hfib1 : (∑ O : OctopusDiagram n k, (X : R[X]) ^ O.circledDotCount) =
      ∑ P ∈ prims,
        ∑ O : OctopusDiagram n k with O.toPrimitive = P, (X : R[X]) ^ O.circledDotCount :=
    (Finset.sum_fiberwise_of_maps_to
      (fun O _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.isPrimitive_toPrimitive⟩) _).symm
  have hfib_eval :
      (∑ P ∈ prims,
          ∑ O : OctopusDiagram n k with O.toPrimitive = P, (X : R[X]) ^ O.circledDotCount) =
        ∑ P ∈ prims, Polynomial.gammaBasis R n P.circledDotCount :=
    Finset.sum_congr rfl fun P hP ↦ sum_fiber_octopusToPrimitive R (Finset.mem_filter.mp hP).2
  have hfib2 : (∑ P ∈ prims, Polynomial.gammaBasis R n P.circledDotCount) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        ∑ P ∈ prims with P.circledDotCount = j, Polynomial.gammaBasis R n P.circledDotCount :=
    (Finset.sum_fiberwise_of_maps_to (fun P hP ↦ Finset.mem_range.mpr <| by
      have := OctopusDiagram.two_mul_circledDotCount_le_of_isPrimitive (Finset.mem_filter.mp hP).2
      omega) _).symm
  rw [hfib1, hfib_eval, hfib2, Polynomial.gammaExpand_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      (∑ P ∈ prims with P.circledDotCount = j, Polynomial.gammaBasis R n P.circledDotCount) =
        (∑ P ∈ Finset.univ.filter
            (fun P : OctopusDiagram n k ↦ P.IsPrimitive ∧ P.circledDotCount = j),
          Polynomial.gammaBasis R n j) := by
    rw [Finset.filter_filter]
    exact Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast,
    card_primitive_octopusDiagram hk j, ← octopusGammaCoeff_def]

/-- Explicit binomial $\gamma$-basis expansion of `(octopusBlockTree n k hk).hPoly R` over any
semiring `R` for all $0 \le k \le n$:
$$h_R(\tau_{n, k}, X) = \sum_{j = 0}^{\lfloor n / 2 \rfloor} \binom{n - k}{j} \binom{n - j}{j}
  X^j (1 + X)^{n - 2j}.$$ -/
theorem octopusBlockTree_hPoly_eq (R : Type*) [Semiring R] {n k : ℕ} (hk : k ≤ n) :
    (octopusBlockTree n k hk).hPoly R =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (((n - k).choose j * (n - j).choose j : ℕ) : R) *
          (Polynomial.X : R[X]) ^ j * (1 + Polynomial.X) ^ (n - 2 * j) := by
  rw [octopusBlockTree_hPoly_eq_gammaExpand R hk, Polynomial.gammaExpand_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [octopusGammaCoeff_def, Polynomial.gammaBasis_def, mul_assoc]

/-- Bijective $\gamma$-expansion of `(octopusArbor n k hkn).hPoly R` over any semiring `R` for all
strict octopus arbors ($0 \le k < n$). -/
theorem octopusArbor_hPoly_eq_gammaExpand (R : Type*) [Semiring R] {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).hPoly R =
      Polynomial.gammaExpand n (fun j ↦ (octopusGammaCoeff n k j : R)) := by
  rw [octopusArbor_hPoly, octopusBlockTree_hPoly_eq_gammaExpand R hkn.le]

/-- Explicit binomial $\gamma$-basis expansion of `(octopusArbor n k hkn).hPoly R` over any
semiring `R` for all strict octopus arbors ($0 \le k < n$):
$$h_R(\tau_{n, k}, X) = \sum_{j = 0}^{\lfloor n / 2 \rfloor} \binom{n - k}{j} \binom{n - j}{j}
  X^j (1 + X)^{n - 2j}.$$ -/
theorem octopusArbor_hPoly_eq (R : Type*) [Semiring R] {n k : ℕ} (hkn : k < n) :
    (octopusArbor n k hkn).hPoly R =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (((n - k).choose j * (n - j).choose j : ℕ) : R) *
          (Polynomial.X : R[X]) ^ j * (1 + Polynomial.X) ^ (n - 2 * j) := by
  rw [octopusArbor_hPoly, octopusBlockTree_hPoly_eq R hkn.le]

/-- Over any additively cancellative semiring `R`, the $\gamma$-coefficients of
`(octopusBlockTree n k hk).hPoly R` on $\{0, \dots, \lfloor n / 2 \rfloor\}$ are uniquely equal to
`octopusGammaCoeff n k j`. -/
theorem eq_octopusGammaCoeff_of_hPoly_eq_gammaExpand {R : Type*} [Semiring R] [IsCancelAdd R]
    {n k : ℕ} (hk : k ≤ n) {γ : ℕ → R}
    (hγ : (octopusBlockTree n k hk).hPoly R = Polynomial.gammaExpand n γ) :
    ∀ j ≤ n / 2, γ j = (octopusGammaCoeff n k j : R) :=
  Polynomial.eq_of_gammaExpand_eq (hγ.symm.trans (octopusBlockTree_hPoly_eq_gammaExpand R hk))

/-- Over any ordered semiring `R`, `(octopusBlockTree n k hk).hPoly R` is $\gamma$-positive at
formal degree `n` for all $0 \le k \le n$. -/
theorem isGammaPositiveAt_octopusBlockTree_hPoly (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n k : ℕ} (hk : k ≤ n) :
    Polynomial.IsGammaPositiveAt n ((octopusBlockTree n k hk).hPoly R) := by
  rw [octopusBlockTree_hPoly_eq_gammaExpand R hk]
  exact Polynomial.isGammaPositiveAt_gammaExpand_of_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Over any ordered semiring `R`, `(octopusArbor n k hkn).hPoly R` is $\gamma$-positive at formal
degree `n` for all $0 \le k < n$. -/
theorem isGammaPositiveAt_octopusArbor_hPoly (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n k : ℕ} (hkn : k < n) :
    Polynomial.IsGammaPositiveAt n ((octopusArbor n k hkn).hPoly R) := by
  rw [octopusArbor_hPoly]
  exact isGammaPositiveAt_octopusBlockTree_hPoly R hkn.le

/-- For all $0 \le k \le n$, the integer generating polynomial `(octopusBlockTree n k hk).hPoly ℤ`
is self-reciprocal (palindromic). -/
theorem isSelfReciprocal_octopusBlockTree_hPoly {n k : ℕ} (hk : k ≤ n) :
    ((octopusBlockTree n k hk).hPoly ℤ).IsSelfReciprocal := by
  refine (isGammaPositiveAt_octopusBlockTree_hPoly ℤ hk).isSelfReciprocal_of_coeff_ne_zero ?_
  rw [octopusBlockTree_hPoly_eq_gammaExpand ℤ hk, Polynomial.coeff_self_gammaExpand,
    octopusGammaCoeff_zero, Nat.cast_one]
  exact one_ne_zero

/-- For all $0 \le k < n$, the integer generating polynomial `(octopusArbor n k hkn).hPoly ℤ` is
self-reciprocal (verifying the palindromicity half of Chapoton's conjecture for all octopus
arbors). -/
theorem isSelfReciprocal_octopusArbor_hPoly {n k : ℕ} (hkn : k < n) :
    ((octopusArbor n k hkn).hPoly ℤ).IsSelfReciprocal := by
  rw [octopusArbor_hPoly]; exact isSelfReciprocal_octopusBlockTree_hPoly hkn.le

/-- For all $0 \le k \le n$, the coefficient sequence of `(octopusBlockTree n k hk).hPoly ℤ` on
`Fin (n + 1)` is unimodal. -/
theorem isUnimodalFin_octopusBlockTree_hPoly {n k : ℕ} (hk : k ≤ n) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ ((octopusBlockTree n k hk).hPoly ℤ).coeff i.1) :=
  (isGammaPositiveAt_octopusBlockTree_hPoly ℤ hk).isUnimodalFin_coeff

/-- For all $0 \le k < n$, the coefficient sequence of `(octopusArbor n k hkn).hPoly ℤ` on
`Fin (n + 1)` is unimodal (verifying the unimodality half of Chapoton's conjecture for all octopus
arbors). -/
theorem isUnimodalFin_octopusArbor_hPoly {n k : ℕ} (hkn : k < n) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ ((octopusArbor n k hkn).hPoly ℤ).coeff i.1) := by
  rw [octopusArbor_hPoly]; exact isUnimodalFin_octopusBlockTree_hPoly hkn.le

/-- For all $0 \le k \le n$, `(octopusBlockTree n k hk).hPoly ℤ` is Lefschetz at formal degree
`n`. -/
theorem isLefschetzAt_octopusBlockTree_hPoly {n k : ℕ} (hk : k ≤ n) :
    ((octopusBlockTree n k hk).hPoly ℤ).IsLefschetzAt n :=
  (isGammaPositiveAt_octopusBlockTree_hPoly ℤ hk).isLefschetzAt

/-- For all $0 \le k < n$, `(octopusArbor n k hkn).hPoly ℤ` is Lefschetz at formal degree `n`. -/
theorem isLefschetzAt_octopusArbor_hPoly {n k : ℕ} (hkn : k < n) :
    ((octopusArbor n k hkn).hPoly ℤ).IsLefschetzAt n := by
  rw [octopusArbor_hPoly]; exact isLefschetzAt_octopusBlockTree_hPoly hkn.le

end Papers.arxiv_2608_13247
