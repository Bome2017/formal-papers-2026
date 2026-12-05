module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Niederer, Christoph Hansknecht,
   Andreas Potschka, Ekaterina Kostina, "Constraint Qualifications and Gradient Flows for Block
   Vanishing Constraint Problems", arXiv:2609.20368, https://arxiv.org/abs/2609.20368. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20368.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Data.Fintype.Pigeonhole

/-!
# BVC Constraint Qualifications: Abadie, Guignard, MFCQ, and LICQ

Sections 2.2–2.3 of Niederer, Hansknecht, Potschka, and Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
(`arXiv:2609.20368`), proved under standard Lean axioms:

- Partitioned subproblems `subNLP` (`vanishing: NLP_beta`), `superLinearizedCone`
  (`vanishing: L(x)_super`), and `subNLPLinearizedCone` (`vanishing: L(x)_beta`).
- **Definition 3** (`vanishing: def: BVC-linearized cone`): `bvcLinearizedCone`.
- **Lemma 4** (`vanishing: lem. T(x) and L(x) beta`): `tangentConeAt_feasibleSet_eq_iUnion_subNLP`,
  `bvcLinearizedCone_eq_iUnion_subNLP`, and `tangentConeAt_feasibleSet_subset_bvcLinearizedCone`.
- **Definition 4** (`vanishing: def: BVC-ACQ`), **Lemma 5**
  (`vanishing: lem: BVC-ACQ implies BVC-GCQ`), and **Lemma 6** (`vanishing: cor: BVC-ACQ = ACQ`):
  `HasBVCACQ`, `HasBVCGCQ`, subproblem sufficiency, and equivalence with `HasACQ`/`HasGCQ` when
  `indexSet00` is empty.
- **Definition 5** (`vanishing: def: BVC-MFCQ`), **Lemma 7** (`vanishing: lem: BVC-MFCQ`), and
  **Theorem 8** (`vanishing: thm: BVC-MFCQ implies BVC-ACQ`): `HasBVCMFCQ`, subproblem MFCQ
  equivalence, feasible curve existence (strictly differentiable and $C^1$), and
  `HasBVCMFCQ.hasBVCACQ`.
- **Definition 6** (`vanishing: def: BVC-LICQ`), **Lemma 9**
  (`vanishing: lem: BVC-LICQ implies BVC-MFCQ`), and **Theorem 10**
  (`vanishing: thm: BVC-LICQ implies ACQ`): `HasBVCLICQ`, implication to `HasBVCMFCQ`,
  `HasBVCACQ`, `HasBVCGCQ`, and strong-stationarity multiplier uniqueness.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace NNReal ContDiff

namespace Papers.arxiv_2609_20368

namespace BlockVanishingProgram

/-! ### 1. Partitioned Subproblem `subNLP` and Linearized Cones -/

section SubNLP

variable {E ιEq ιIneq ιH ιG : Type*}

/-- Partitioned nonlinear program subproblem associated to a bi-active partition
`Bpos ∪̇ Bzero = P.indexSet00H x`. -/
def subNLP (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) (Bpos Bzero : Set ιH) :
    Optimization.NonlinearProgram E
      (ιEq ⊕ {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero})
      (ιIneq ⊕ {i : ιH // i ∉ P.indexSet0NegH x ∪ Bzero} ⊕
        {p : ιH × ιG // p ∈ P.indexSetPosPos x ∪ P.indexSet0Pos x ∪ P.indexSetPos0 x ∪
          P.biActiveVC x Bpos}) where
  obj := P.obj
  eqCon := Sum.elim P.eqCon (fun i ↦ P.controlCon i.1)
  ineqCon := Sum.elim P.ineqCon
    (Sum.elim (fun i ↦ P.controlCon i.1) (fun p ↦ P.vanishCon p.1.1 p.1.2))

theorem subNLP_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) (Bpos Bzero : Set ιH) :
    P.subNLP x Bpos Bzero =
      { obj := P.obj, eqCon := Sum.elim P.eqCon (fun i ↦ P.controlCon i.1)
        ineqCon := Sum.elim P.ineqCon
          (Sum.elim (fun i ↦ P.controlCon i.1) (fun p ↦ P.vanishCon p.1.1 p.1.2)) } := by rfl

@[simp] theorem subNLP_obj (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) : (P.subNLP x Bpos Bzero).obj = P.obj := by rfl

@[simp] theorem subNLP_eqCon_inl (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) (k : ιEq) :
    (P.subNLP x Bpos Bzero).eqCon (Sum.inl k) = P.eqCon k := by rfl

@[simp] theorem subNLP_eqCon_inr (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) (i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero}) :
    (P.subNLP x Bpos Bzero).eqCon (Sum.inr i) = P.controlCon i.1 := by rfl

@[simp] theorem subNLP_ineqCon_inl (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) (l : ιIneq) :
    (P.subNLP x Bpos Bzero).ineqCon (Sum.inl l) = P.ineqCon l := by rfl

@[simp] theorem subNLP_ineqCon_inr_inl (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) (i : {i : ιH // i ∉ P.indexSet0NegH x ∪ Bzero}) :
    (P.subNLP x Bpos Bzero).ineqCon (Sum.inr (Sum.inl i)) = P.controlCon i.1 := by rfl

@[simp] theorem subNLP_ineqCon_inr_inr (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH)
    (p : {p : ιH × ιG // p ∈ P.indexSetPosPos x ∪ P.indexSet0Pos x ∪ P.indexSetPos0 x ∪
      P.biActiveVC x Bpos}) :
    (P.subNLP x Bpos Bzero).ineqCon (Sum.inr (Sum.inr p)) = P.vanishCon p.1.1 p.1.2 := by rfl

/-- Any feasible point `x` of `P` is feasible for every partitioned subproblem `P.subNLP x`. -/
theorem subNLP_isFeasible_self (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {Bpos Bzero : Set ιH} (hx : P.IsFeasible x) (hpart : P.IsBiActivePartition x Bpos Bzero) :
    (P.subNLP x Bpos Bzero).IsFeasible x := by
  have hx' := (P.isFeasible_iff x).1 hx
  have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · rcases s with k | ⟨i, hi⟩
    · exact hx'.1 k
    · rcases hi with hi | hi
      · exact ((P.mem_indexSet0NegH_iff).1 hi).choose_spec.1
      · have hi00 : i ∈ P.indexSet00H x := by rw [← hpart'.2]; exact Or.inr hi
        exact ((P.mem_indexSet00H_iff).1 hi00).choose_spec.1
  · rcases s with l | ⟨i, _⟩ | ⟨p, hp⟩
    · exact hx'.2.1 l
    · exact hx'.2.2.1 i
    · rcases hp with ((h | h) | h) | h
      · exact ((P.mem_indexSetPosPos_iff).1 h).2.le
      · exact ((P.mem_indexSet0Pos_iff).1 h).2.le
      · exact ((P.mem_indexSetPos0_iff).1 h).2.ge
      · exact ((P.mem_indexSet00_iff).1 ((P.mem_biActiveVC_iff).1 h).1).2.ge

/-- The feasible set of every partitioned subproblem is contained in `P.feasibleSet`. -/
theorem subNLP_feasibleSet_subset (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    {Bpos Bzero : Set ιH} (hx : P.IsFeasible x) (hpart : P.IsBiActivePartition x Bpos Bzero) :
    (P.subNLP x Bpos Bzero).feasibleSet ⊆ P.feasibleSet := by
  have hx' := (P.isFeasible_iff x).1 hx
  have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
  intro y hy
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff] at hy
  rw [mem_feasibleSet_iff, isFeasible_iff]
  have hH_nn : ∀ i, 0 ≤ P.controlCon i y := fun i ↦ by
    by_cases hi : i ∈ P.indexSet0NegH x ∪ Bzero
    · exact (hy.1 (Sum.inr ⟨i, hi⟩)).ge
    · exact hy.2 (Sum.inr (Sum.inl ⟨i, hi⟩))
  refine ⟨fun k ↦ hy.1 (Sum.inl k), fun l ↦ hy.2 (Sum.inl l), hH_nn, fun i j ↦ ?_⟩
  by_cases hi : i ∈ P.indexSet0NegH x ∪ Bzero
  · rw [show P.controlCon i y = 0 from hy.1 (Sum.inr ⟨i, hi⟩), mul_zero]
  · have hmem : (i, j) ∈ P.indexSetPosPos x ∪ P.indexSet0Pos x ∪ P.indexSetPos0 x ∪
        P.biActiveVC x Bpos := by
      rcases eq_or_lt_of_le (hx'.2.2.1 i) with hH0 | hHpos
      · rcases lt_trichotomy (P.vanishCon i j x) 0 with hGneg | hG0 | hGpos
        · exact absurd (Or.inl ((P.mem_indexSet0NegH_iff).2 ⟨j, hH0.symm, hGneg⟩)) hi
        · have hi00 : i ∈ P.indexSet00H x := (P.mem_indexSet00H_iff).2 ⟨j, hH0.symm, hG0⟩
          rw [← hpart'.2] at hi00
          refine Or.inr ((P.mem_biActiveVC_iff).2
            ⟨(P.mem_indexSet00_iff).2 ⟨hH0.symm, hG0⟩, hi00.resolve_right fun hB ↦ hi (Or.inr hB)⟩)
        · exact Or.inl (Or.inl (Or.inr ((P.mem_indexSet0Pos_iff).2 ⟨hH0.symm, hGpos⟩)))
      · rcases eq_or_lt_of_le (vanishCon_nonneg_of_controlCon_pos hx (j := j) hHpos) with
            hG0 | hGpos
        · exact Or.inl (Or.inr ((P.mem_indexSetPos0_iff).2 ⟨hHpos, hG0.symm⟩))
        · exact Or.inl (Or.inl (Or.inl ((P.mem_indexSetPosPos_iff).2 ⟨hHpos, hGpos⟩)))
    exact mul_nonneg (hy.2 (Sum.inr (Sum.inr ⟨(i, j), hmem⟩))) (hH_nn i)

end SubNLP

section Cones

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The super-linearized cone collecting all linearized constraints shared across every
bi-active partition subproblem. -/
def superLinearizedCone (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set E :=
  {d | (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
    (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
    (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
    (∀ i ∈ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
    (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d)}

theorem superLinearizedCone_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.superLinearizedCone x =
      {d | (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
        (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
        (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d)} := by rfl

@[simp] theorem mem_superLinearizedCone_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    {x d : E} :
    d ∈ P.superLinearizedCone x ↔
      (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
        (∀ l ∈ P.activeIneqSet x, 0 ≤ fderiv ℝ (P.ineqCon l) x d) ∧
        (∀ i ∈ P.indexSet0NegH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.indexSet0PosH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSetPos0 x, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d) := by rfl

/-- The linearized cone associated to the partitioned subproblem `P.subNLP x Bpos Bzero`. -/
def subNLPLinearizedCone (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) : Set E :=
  {d | d ∈ P.superLinearizedCone x ∧
    (∀ i ∈ Bpos, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
    (∀ p ∈ P.biActiveVC x Bpos, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d) ∧
    (∀ i ∈ Bzero, fderiv ℝ (P.controlCon i) x d = 0)}

theorem subNLPLinearizedCone_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) :
    P.subNLPLinearizedCone x Bpos Bzero =
      {d | d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ Bpos, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.biActiveVC x Bpos, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d) ∧
        (∀ i ∈ Bzero, fderiv ℝ (P.controlCon i) x d = 0)} := by rfl

@[simp] theorem mem_subNLPLinearizedCone_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    {x d : E} {Bpos Bzero : Set ιH} :
    d ∈ P.subNLPLinearizedCone x Bpos Bzero ↔
      d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ Bpos, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.biActiveVC x Bpos, 0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d) ∧
        (∀ i ∈ Bzero, fderiv ℝ (P.controlCon i) x d = 0) := by rfl

/-- Identification of the standard NLP linearized cone of `P.subNLP x Bpos Bzero` with
`P.subNLPLinearizedCone x Bpos Bzero`. -/
theorem subNLP_linearizedFeasibleCone_eq [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {Bpos Bzero : Set ιH}
    (hpart : P.IsBiActivePartition x Bpos Bzero) :
    (P.subNLP x Bpos Bzero).linearizedFeasibleCone x = P.subNLPLinearizedCone x Bpos Bzero := by
  have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
  ext d
  rw [Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff, mem_subNLPLinearizedCone_iff,
    mem_superLinearizedCone_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have hH0_nn : ∀ i, P.controlCon i x = 0 → 0 ≤ fderiv ℝ (P.controlCon i) x d := fun i h0 ↦ by
      by_cases hi : i ∈ P.indexSet0NegH x ∪ Bzero
      · exact (heq (Sum.inr ⟨i, hi⟩)).ge
      · exact hineq (Sum.inr (Sum.inl ⟨i, hi⟩)) h0
    refine ⟨⟨fun k ↦ heq (Sum.inl k),
      fun l hl ↦ hineq (Sum.inl l) ((P.mem_activeIneqSet_iff).1 hl),
      fun i hi ↦ heq (Sum.inr ⟨i, Or.inl hi⟩),
      fun i hi ↦ hH0_nn i ((P.mem_indexSet0PosH_iff).1 hi).choose_spec.1,
      fun p hp ↦ hineq (Sum.inr (Sum.inr ⟨p, Or.inl (Or.inr hp)⟩))
        ((P.mem_indexSetPos0_iff).1 hp).2⟩,
      fun i hi ↦ hH0_nn i (((P.mem_indexSet00H_iff).1 (by
        rw [← hpart'.2]; exact Or.inl hi)).choose_spec.1),
      fun p hp ↦ hineq (Sum.inr (Sum.inr ⟨p, Or.inr hp⟩))
        ((P.mem_indexSet00_iff).1 ((P.mem_biActiveVC_iff).1 hp).1).2,
      fun i hi ↦ heq (Sum.inr ⟨i, Or.inr hi⟩)⟩
  · rintro ⟨⟨hEq', hIneq', h0Neg, h0Pos, hPos0⟩, hBpos, hBposVC, hBzero⟩
    refine ⟨fun s ↦ match s with
      | Sum.inl k => hEq' k
      | Sum.inr ⟨i, Or.inl hi⟩ => h0Neg i hi
      | Sum.inr ⟨i, Or.inr hi⟩ => hBzero i hi, fun s hs ↦ ?_⟩
    rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hs
    rcases s with l | ⟨i, hi⟩ | ⟨p, hp⟩
    · exact hIneq' l ((P.mem_activeIneqSet_iff).2 hs)
    · rcases (P.mem_indexSet0H_iff_or).1 ((P.mem_indexSet0H_iff_eq_zero).2 hs) with
        hi00 | hi0p | hi0n
      · rw [← hpart'.2] at hi00
        exact hBpos i (hi00.resolve_right fun hB ↦ hi (Or.inr hB))
      · exact h0Pos i hi0p
      · exact absurd (Or.inl hi0n) hi
    · rw [subNLP_ineqCon_inr_inr] at hs ⊢
      rcases hp with ((h | h) | hP0) | hBV
      · exact absurd hs ((P.mem_indexSetPosPos_iff).1 h).2.ne'
      · exact absurd hs ((P.mem_indexSet0Pos_iff).1 h).2.ne'
      · exact hPos0 p hP0
      · exact hBposVC p hBV

/-! ### 2. BVC-Linearized Cone and Cone Decompositions -/

/-- The BVC-linearized cone at `x`, imposing nonnegative directional derivatives on bi-active
controlling constraints and nonnegative derivative products on bi-active vanishing pairs. -/
def bvcLinearizedCone (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set E :=
  {d | d ∈ P.superLinearizedCone x ∧
    (∀ i ∈ P.indexSet00H x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
    (∀ p ∈ P.indexSet00 x,
      0 ≤ fderiv ℝ (P.controlCon p.1) x d * fderiv ℝ (P.vanishCon p.1 p.2) x d)}

theorem bvcLinearizedCone_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.bvcLinearizedCone x =
      {d | d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ P.indexSet00H x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSet00 x,
          0 ≤ fderiv ℝ (P.controlCon p.1) x d * fderiv ℝ (P.vanishCon p.1 p.2) x d)} := by rfl

@[simp] theorem mem_bvcLinearizedCone_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x d : E} :
    d ∈ P.bvcLinearizedCone x ↔
      d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ P.indexSet00H x, 0 ≤ fderiv ℝ (P.controlCon i) x d) ∧
        (∀ p ∈ P.indexSet00 x,
          0 ≤ fderiv ℝ (P.controlCon p.1) x d * fderiv ℝ (P.vanishCon p.1 p.2) x d) := by rfl

/-- The BVC-linearized cone is contained in the standard MPBVC linearized cone. -/
theorem bvcLinearizedCone_subset_mpbvcLinearizedCone
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.bvcLinearizedCone x ⊆ P.mpbvcLinearizedCone x := by
  intro d hd
  rw [mem_bvcLinearizedCone_iff, mem_superLinearizedCone_iff] at hd
  rw [mem_mpbvcLinearizedCone_iff]
  exact ⟨hd.1.1, hd.1.2.1, hd.1.2.2.1, fun i hi ↦ hi.elim (hd.2.1 i) (hd.1.2.2.2.1 i),
    hd.1.2.2.2.2⟩

/-- When `P.indexSet00 x` is empty, `bvcLinearizedCone` coincides with `mpbvcLinearizedCone`. -/
theorem bvcLinearizedCone_eq_mpbvcLinearizedCone_of_indexSet00_eq_empty
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (h00 : P.indexSet00 x = ∅) :
    P.bvcLinearizedCone x = P.mpbvcLinearizedCone x := by
  refine Subset.antisymm (P.bvcLinearizedCone_subset_mpbvcLinearizedCone x) fun d hd ↦ ?_
  rw [mem_mpbvcLinearizedCone_iff] at hd
  rw [mem_bvcLinearizedCone_iff, mem_superLinearizedCone_iff]
  refine ⟨⟨hd.1, hd.2.1, hd.2.2.1, fun i hi ↦ hd.2.2.2.1 i (Or.inr hi), hd.2.2.2.2⟩,
    fun i hi ↦ hd.2.2.2.1 i (Or.inl hi), fun p hp ↦ by rw [h00] at hp; exact hp.elim⟩

/-- Union decomposition of the Bouligand tangent cone of `P.feasibleSet` over all bi-active
partitions. -/
theorem tangentConeAt_feasibleSet_eq_iUnion_subNLP [Finite ιH] [Finite ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hH : ∀ i, ContinuousAt (P.controlCon i) x)
    (hG : ∀ i j, ContinuousAt (P.vanishCon i j) x) :
    tangentConeAt ℝ≥0 P.feasibleSet x =
      ⋃ (Bpos : Set ιH) (Bzero : Set ιH) (_ : P.IsBiActivePartition x Bpos Bzero),
        tangentConeAt ℝ≥0 (P.subNLP x Bpos Bzero).feasibleSet x := by
  classical
  refine Subset.antisymm ?_ (Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦
    Set.iUnion_subset fun hpart ↦ tangentConeAt_mono (P.subNLP_feasibleSet_subset hx hpart))
  intro d hd
  rcases mem_tangentConeAt_iff_exists_seq.1 hd with ⟨c, u, hu0, hmem, hcu⟩
  have hxu : Tendsto (fun n ↦ x + u n) atTop (𝓝 x) := by simpa using tendsto_const_nhds.add hu0
  let Bz : ℕ → Set ιH := fun n ↦
    {i | ∃ j, (i, j) ∈ P.indexSet00 x ∧ P.vanishCon i j (x + u n) < 0}
  obtain ⟨Bzero, hinf⟩ := Finite.exists_infinite_fiber Bz
  let Bpos : Set ιH := P.indexSet00H x \ Bzero
  have hBzero_sub : Bzero ⊆ P.indexSet00H x := by
    obtain ⟨n, hn⟩ := hinf.nonempty
    intro i hi; rw [← hn] at hi; rcases hi with ⟨j, hij, _⟩
    exact (P.mem_indexSet00H_iff).2 ⟨j, (P.mem_indexSet00_iff).1 hij⟩
  have hpart : P.IsBiActivePartition x Bpos Bzero :=
    (P.isBiActivePartition_iff x Bpos Bzero).2
      ⟨disjoint_sdiff_self_left, Set.sdiff_union_of_subset hBzero_sub⟩
  have hev_0Neg : ∀ᶠ n in atTop, ∀ i ∈ P.indexSet0NegH x,
      ∃ j, P.vanishCon i j (x + u n) < 0 :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hi : i ∈ P.indexSet0NegH x
      · rcases (P.mem_indexSet0NegH_iff).1 hi with ⟨j, _, hGneg⟩
        exact (((hG i j).tendsto.comp hxu).eventually (Iio_mem_nhds hGneg)).mono
          fun _ hn _ ↦ ⟨j, hn⟩
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
  have hev_posG : ∀ᶠ n in atTop, ∀ p : ιH × ιG,
      p ∈ P.indexSetPosPos x ∪ P.indexSet0Pos x → 0 < P.vanishCon p.1 p.2 (x + u n) :=
    Filter.eventually_all.2 fun p ↦ by
      by_cases hp : p ∈ P.indexSetPosPos x ∪ P.indexSet0Pos x
      · have hGp : 0 < P.vanishCon p.1 p.2 x :=
          hp.elim (fun h ↦ ((P.mem_indexSetPosPos_iff).1 h).2)
            (fun h ↦ ((P.mem_indexSet0Pos_iff).1 h).2)
        exact (((hG p.1 p.2).tendsto.comp hxu).eventually (Ioi_mem_nhds hGp)).mono
          fun _ hn _ ↦ hn
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
  have hev_posH : ∀ᶠ n in atTop, ∀ i : ιH,
      0 < P.controlCon i x → 0 < P.controlCon i (x + u n) :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hi : 0 < P.controlCon i x
      · exact (((hH i).tendsto.comp hxu).eventually (Ioi_mem_nhds hi)).mono fun _ hn _ ↦ hn
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
  have hfreq_eq : ∃ᶠ n in atTop, Bz n = Bzero := Filter.frequently_atTop.2 fun N ↦ by
    obtain ⟨n, hn, hnot⟩ := ((Set.infinite_coe_iff.1 hinf).sdiff (Set.finite_Iio N)).nonempty
    exact ⟨n, not_lt.1 hnot, hn⟩
  have hfreq_feas : ∃ᶠ n in atTop, x + u n ∈ (P.subNLP x Bpos Bzero).feasibleSet := by
    refine (hfreq_eq.and_eventually
      (hmem.and (hev_0Neg.and (hev_posG.and hev_posH)))).mono ?_
    rintro n ⟨hBzn, hfeas_n, h0Neg_n, hposG_n, hposH_n⟩
    have hfeas' := (P.isFeasible_iff (x + u n)).1 ((P.mem_feasibleSet_iff).1 hfeas_n)
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rcases s with k | ⟨i, hi⟩
      · exact hfeas'.1 k
      · have hex : ∃ j, P.vanishCon i j (x + u n) < 0 := by
          rcases hi with hi | hi
          · exact h0Neg_n i hi
          · rw [← hBzn] at hi; rcases hi with ⟨j, _, hGneg⟩; exact ⟨j, hGneg⟩
        rcases hex with ⟨j, hGneg⟩
        have hle : P.controlCon i (x + u n) ≤ 0 := by
          by_contra! hgt
          linarith [mul_neg_of_neg_of_pos hGneg hgt, hfeas'.2.2.2 i j]
        exact le_antisymm hle (hfeas'.2.2.1 i)
    · rcases s with l | ⟨i, _⟩ | ⟨p, hp⟩
      · exact hfeas'.2.1 l
      · exact hfeas'.2.2.1 i
      · rcases hp with ((hPP | h0P) | hP0) | hBV
        · exact (hposG_n p (Or.inl hPP)).le
        · exact (hposG_n p (Or.inr h0P)).le
        · exact vanishCon_nonneg_of_controlCon_pos ((P.mem_feasibleSet_iff).1 hfeas_n)
            (hposH_n p.1 ((P.mem_indexSetPos0_iff).1 hP0).1)
        · have hBV' := (P.mem_biActiveVC_iff).1 hBV
          by_contra! hGneg
          exact hBV'.2.2 (by rw [← hBzn]; exact ⟨p.2, hBV'.1, hGneg⟩)
  exact Set.mem_iUnion.2 ⟨Bpos, Set.mem_iUnion.2 ⟨Bzero, Set.mem_iUnion.2 ⟨hpart,
    mem_tangentConeAt_of_frequently atTop c u hu0 hfreq_feas hcu⟩⟩⟩

/-- Union decomposition of the BVC-linearized cone over all bi-active partitions. -/
theorem bvcLinearizedCone_eq_iUnion_subNLP (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.bvcLinearizedCone x =
      ⋃ (Bpos : Set ιH) (Bzero : Set ιH) (_ : P.IsBiActivePartition x Bpos Bzero),
        P.subNLPLinearizedCone x Bpos Bzero := by
  ext d
  simp only [Set.mem_iUnion, mem_bvcLinearizedCone_iff, mem_subNLPLinearizedCone_iff]
  constructor
  · rintro ⟨hsup, h00H, hprod⟩
    let Bzero : Set ιH := {i | ∃ j, (i, j) ∈ P.indexSet00 x ∧ fderiv ℝ (P.vanishCon i j) x d < 0}
    let Bpos : Set ιH := P.indexSet00H x \ Bzero
    have hBzero_sub : Bzero ⊆ P.indexSet00H x := fun i ⟨j, hij, _⟩ ↦
      (P.mem_indexSet00H_iff).2 ⟨j, (P.mem_indexSet00_iff).1 hij⟩
    have hpart : P.IsBiActivePartition x Bpos Bzero :=
      (P.isBiActivePartition_iff x Bpos Bzero).2
        ⟨disjoint_sdiff_self_left, Set.sdiff_union_of_subset hBzero_sub⟩
    refine ⟨Bpos, Bzero, hpart, hsup, fun i hi ↦ h00H i hi.1, fun p hp ↦ ?_, fun i hi ↦ ?_⟩
    · have hp' := (P.mem_biActiveVC_iff).1 hp
      by_contra! hneg; exact hp'.2.2 ⟨p.2, hp'.1, hneg⟩
    · rcases hi with ⟨j, hij, hGneg⟩
      have hH_nn : 0 ≤ fderiv ℝ (P.controlCon i) x d :=
        h00H i ((P.mem_indexSet00H_iff).2 ⟨j, (P.mem_indexSet00_iff).1 hij⟩)
      have hle : fderiv ℝ (P.controlCon i) x d ≤ 0 := by
        by_contra! hgt; linarith [mul_neg_of_pos_of_neg hgt hGneg, hprod (i, j) hij]
      exact le_antisymm hle hH_nn
  · rintro ⟨Bpos, Bzero, hpart, hsup, hBpos, hBposVC, hBzero⟩
    have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
    refine ⟨hsup, fun i hi ↦ ?_, fun p hp ↦ ?_⟩
    · rw [← hpart'.2] at hi
      exact hi.elim (hBpos i) fun h ↦ (hBzero i h).ge
    · have hp1 : p.1 ∈ P.indexSet00H x :=
        (P.mem_indexSet00H_iff).2 ⟨p.2, (P.mem_indexSet00_iff).1 hp⟩
      rw [← hpart'.2] at hp1
      rcases hp1 with hPos | hZero
      · exact mul_nonneg (hBpos p.1 hPos) (hBposVC p ((P.mem_biActiveVC_iff).2 ⟨hp, hPos⟩))
      · rw [hBzero p.1 hZero, zero_mul]

/-- The Bouligand tangent cone to `P.feasibleSet` at `x` is contained in `P.bvcLinearizedCone x`. -/
theorem tangentConeAt_feasibleSet_subset_bvcLinearizedCone [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    tangentConeAt ℝ≥0 P.feasibleSet x ⊆ P.bvcLinearizedCone x := by
  rw [P.tangentConeAt_feasibleSet_eq_iUnion_subNLP hx (fun i ↦ (hH i).continuousAt)
    (fun i j ↦ (hG i j).continuousAt), P.bvcLinearizedCone_eq_iUnion_subNLP]
  refine Set.iUnion_mono fun Bpos ↦ Set.iUnion_mono fun Bzero ↦ Set.iUnion_mono fun hpart ↦ ?_
  rw [← P.subNLP_linearizedFeasibleCone_eq hpart]
  exact (P.subNLP x Bpos Bzero).tangentConeAt_feasibleSet_subset_linearizedFeasibleCone
    (P.subNLP_isFeasible_self hx hpart)
    (fun s ↦ match s with | Sum.inl k => hEq k | Sum.inr i => hH i.1)
    (fun s ↦ match s with
      | Sum.inl l => hIneq l
      | Sum.inr (Sum.inl i) => hH i.1
      | Sum.inr (Sum.inr p) => hG p.1.1 p.1.2)

end Cones

/-! ### 3. BVC-Abadie and BVC-Guignard Constraint Qualifications -/

section BVCACQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- BVC-Abadie Constraint Qualification (`BVC-ACQ`) at `x`: `x` is feasible and the Bouligand
tangent cone equals the BVC-linearized cone. -/
def HasBVCACQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.bvcLinearizedCone x

theorem hasBVCACQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCACQ x =
      (P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.bvcLinearizedCone x) := by rfl

@[simp] theorem hasBVCACQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCACQ x ↔
      P.IsFeasible x ∧ tangentConeAt ℝ≥0 P.feasibleSet x = P.bvcLinearizedCone x := by rfl

/-- If standard ACQ holds for every partitioned subproblem `P.subNLP x Bpos Bzero`, then
`P.HasBVCACQ x` holds. -/
theorem hasBVCACQ_of_forall_subNLP_hasACQ [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hH : ∀ i, ContinuousAt (P.controlCon i) x)
    (hG : ∀ i j, ContinuousAt (P.vanishCon i j) x)
    (hsub : ∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero →
      tangentConeAt ℝ≥0 (P.subNLP x Bpos Bzero).feasibleSet x =
        (P.subNLP x Bpos Bzero).linearizedFeasibleCone x) :
    P.HasBVCACQ x := by
  refine ⟨hx, ?_⟩
  rw [P.tangentConeAt_feasibleSet_eq_iUnion_subNLP hx hH hG, P.bvcLinearizedCone_eq_iUnion_subNLP]
  refine Set.iUnion_congr fun Bpos ↦ Set.iUnion_congr fun Bzero ↦ Set.iUnion_congr fun hpart ↦ ?_
  rw [hsub Bpos Bzero hpart, P.subNLP_linearizedFeasibleCone_eq hpart]

end BVCACQ

section BVCGCQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- BVC-Guignard Constraint Qualification (`BVC-GCQ`) at `x`: `x` is feasible and the polar cones
of the Bouligand tangent cone and the BVC-linearized cone coincide. -/
def HasBVCGCQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  P.IsFeasible x ∧
    Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
      Optimization.polarCone (P.bvcLinearizedCone x)

theorem hasBVCGCQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCGCQ x = (P.IsFeasible x ∧
      Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        Optimization.polarCone (P.bvcLinearizedCone x)) := by rfl

@[simp] theorem hasBVCGCQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCGCQ x ↔ P.IsFeasible x ∧
      Optimization.polarCone (tangentConeAt ℝ≥0 P.feasibleSet x) =
        Optimization.polarCone (P.bvcLinearizedCone x) := by rfl

/-- `BVC-ACQ` implies `BVC-GCQ`. -/
theorem HasBVCACQ.hasBVCGCQ {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (h : P.HasBVCACQ x) : P.HasBVCGCQ x :=
  ⟨h.1, by rw [h.2]⟩

private theorem polarCone_iUnion {ι : Sort*} (S : ι → Set E) :
    Optimization.polarCone (⋃ i, S i) = ⋂ i, Optimization.polarCone (S i) := by
  ext v
  simp only [Optimization.mem_polarCone_iff, Set.mem_iInter, Set.mem_iUnion]
  exact ⟨fun h i y hy ↦ h y ⟨i, hy⟩, fun h y ⟨i, hy⟩ ↦ h i y hy⟩

/-- If Guignard CQ holds for every partitioned subproblem `P.subNLP x Bpos Bzero`, then
`P.HasBVCGCQ x` holds. -/
theorem hasBVCGCQ_of_forall_subNLP_hasGCQ [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (hx : P.IsFeasible x)
    (hH : ∀ i, ContinuousAt (P.controlCon i) x)
    (hG : ∀ i j, ContinuousAt (P.vanishCon i j) x)
    (hsub : ∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero →
      PaperLib.Optimization.NonlinearProgram.HasGCQ (P.subNLP x Bpos Bzero) x) :
    P.HasBVCGCQ x := by
  refine ⟨hx, ?_⟩
  rw [P.tangentConeAt_feasibleSet_eq_iUnion_subNLP hx hH hG, P.bvcLinearizedCone_eq_iUnion_subNLP]
  simp only [polarCone_iUnion]
  refine Set.iInter_congr fun Bpos ↦ Set.iInter_congr fun Bzero ↦ Set.iInter_congr fun hpart ↦ ?_
  rw [(hsub Bpos Bzero hpart).polarCone_eq, P.subNLP_linearizedFeasibleCone_eq hpart]

/-- When `P.indexSet00 x = ∅`, `BVC-ACQ` is equivalent to standard `ACQ`. -/
theorem hasBVCACQ_iff_hasACQ_of_indexSet00_eq_empty
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (h00 : P.indexSet00 x = ∅) :
    P.HasBVCACQ x ↔ P.HasACQ x := by
  rw [hasBVCACQ_iff, hasACQ_iff,
    P.bvcLinearizedCone_eq_mpbvcLinearizedCone_of_indexSet00_eq_empty h00]

/-- When `P.indexSet00 x = ∅`, `BVC-GCQ` is equivalent to standard `GCQ`. -/
theorem hasBVCGCQ_iff_hasGCQ_of_indexSet00_eq_empty
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} (h00 : P.indexSet00 x = ∅) :
    P.HasBVCGCQ x ↔ P.HasGCQ x := by
  rw [hasBVCGCQ_iff, hasGCQ_iff,
    P.bvcLinearizedCone_eq_mpbvcLinearizedCone_of_indexSet00_eq_empty h00]

end BVCGCQ

/-! ### 4. BVC-MFCQ, Feasible Curves, and BVC-ACQ -/

section BVCMFCQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- BVC-Mangasarian–Fromovitz Constraint Qualification (`BVC-MFCQ`) at `x`. -/
def HasBVCMFCQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  ∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero →
    LinearIndependent ℝ
      (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (fun i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦ fderiv ℝ (P.controlCon i.1) x)) ∧
    ∃ d : E, (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
      (∀ l ∈ P.activeIneqSet x, 0 < fderiv ℝ (P.ineqCon l) x d) ∧
      (∀ i ∈ P.indexSet0NegH x ∪ Bzero, fderiv ℝ (P.controlCon i) x d = 0) ∧
      (∀ i ∈ P.indexSet0H x \ (P.indexSet0NegH x ∪ Bzero), 0 < fderiv ℝ (P.controlCon i) x d) ∧
      (∀ p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos, 0 < fderiv ℝ (P.vanishCon p.1 p.2) x d)

theorem hasBVCMFCQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCMFCQ x =
      (∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero →
        LinearIndependent ℝ
          (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
            (fun i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦
              fderiv ℝ (P.controlCon i.1) x)) ∧
        ∃ d : E, (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
          (∀ l ∈ P.activeIneqSet x, 0 < fderiv ℝ (P.ineqCon l) x d) ∧
          (∀ i ∈ P.indexSet0NegH x ∪ Bzero, fderiv ℝ (P.controlCon i) x d = 0) ∧
          (∀ i ∈ P.indexSet0H x \ (P.indexSet0NegH x ∪ Bzero),
            0 < fderiv ℝ (P.controlCon i) x d) ∧
          (∀ p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos,
            0 < fderiv ℝ (P.vanishCon p.1 p.2) x d)) := by rfl

@[simp] theorem hasBVCMFCQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCMFCQ x ↔
      ∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero →
        LinearIndependent ℝ
          (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
            (fun i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦
              fderiv ℝ (P.controlCon i.1) x)) ∧
        ∃ d : E, (∀ k, fderiv ℝ (P.eqCon k) x d = 0) ∧
          (∀ l ∈ P.activeIneqSet x, 0 < fderiv ℝ (P.ineqCon l) x d) ∧
          (∀ i ∈ P.indexSet0NegH x ∪ Bzero, fderiv ℝ (P.controlCon i) x d = 0) ∧
          (∀ i ∈ P.indexSet0H x \ (P.indexSet0NegH x ∪ Bzero),
            0 < fderiv ℝ (P.controlCon i) x d) ∧
          (∀ p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos,
            0 < fderiv ℝ (P.vanishCon p.1 p.2) x d) := by rfl

private lemma subNLP_eqCon_fderiv_eq (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH) :
    (fun s : ιEq ⊕ {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦
        fderiv ℝ ((P.subNLP x Bpos Bzero).eqCon s) x) =
      Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (fun i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦
          fderiv ℝ (P.controlCon i.1) x) := by
  ext s v; rcases s with k | i <;> rfl

/-- `BVC-MFCQ` holds at `x` iff standard `MFCQ` holds for every partitioned subproblem. -/
theorem hasBVCMFCQ_iff_forall_subNLP_hasMFCQ [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCMFCQ x ↔
      ∀ Bpos Bzero, P.IsBiActivePartition x Bpos Bzero → (P.subNLP x Bpos Bzero).HasMFCQ x := by
  rw [hasBVCMFCQ_iff]
  refine forall_congr' fun Bpos ↦ forall_congr' fun Bzero ↦ imp_congr_right fun _ ↦ ?_
  rw [Optimization.NonlinearProgram.hasMFCQ_iff, P.subNLP_eqCon_fderiv_eq x Bpos Bzero]
  refine and_congr_right fun _ ↦ exists_congr fun d ↦ ?_
  constructor
  · rintro ⟨hdEq, hdIneq, hdH0, hdHpos, hdGpos⟩
    refine ⟨fun | Sum.inl k => hdEq k | Sum.inr ⟨i, hi⟩ => hdH0 i hi, fun s hs ↦ ?_⟩
    rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hs
    rcases s with l | ⟨i, hi⟩ | ⟨p, hp⟩
    · exact hdIneq l ((P.mem_activeIneqSet_iff).2 hs)
    · exact hdHpos i ⟨(P.mem_indexSet0H_iff_eq_zero).2 hs, hi⟩
    · rw [subNLP_ineqCon_inr_inr] at hs ⊢
      rcases hp with ((h | h) | hP0) | hBV
      · exact absurd hs ((P.mem_indexSetPosPos_iff).1 h).2.ne'
      · exact absurd hs ((P.mem_indexSet0Pos_iff).1 h).2.ne'
      · exact hdGpos p (Or.inl hP0)
      · exact hdGpos p (Or.inr hBV)
  · rintro ⟨hdEq, hdIneq⟩
    refine ⟨fun k ↦ hdEq (Sum.inl k),
      fun l hl ↦ hdIneq (Sum.inl l) ((P.mem_activeIneqSet_iff).1 hl),
      fun i hi ↦ hdEq (Sum.inr ⟨i, hi⟩),
      fun i hi ↦ hdIneq (Sum.inr (Sum.inl ⟨i, hi.2⟩)) ((P.mem_indexSet0H_iff_eq_zero).1 hi.1),
      fun p hp ↦ ?_⟩
    rcases hp with hP0 | hBV
    · exact hdIneq (Sum.inr (Sum.inr ⟨p, Or.inl (Or.inr hP0)⟩)) ((P.mem_indexSetPos0_iff).1 hP0).2
    · exact hdIneq (Sum.inr (Sum.inr ⟨p, Or.inr hBV⟩))
        ((P.mem_indexSet00_iff).1 ((P.mem_biActiveVC_iff).1 hBV).1).2

/-- Directional feasible-curve existence under `BVC-MFCQ`: any direction `d` satisfying the
`BVC-MFCQ` strict conditions for a bi-active partition is tangent to a feasible curve on `[0, ε)`.
-/
theorem exists_feasible_curve_of_bvcMFCQ_dir [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x d : E} {Bpos Bzero : Set ιH}
    (hx : P.IsFeasible x) (hpart : P.IsBiActivePartition x Bpos Bzero)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x)
    (hIndep : LinearIndependent ℝ
      (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (fun i : {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero} ↦ fderiv ℝ (P.controlCon i.1) x)))
    (hdEq : ∀ k, fderiv ℝ (P.eqCon k) x d = 0)
    (hdIneq : ∀ l ∈ P.activeIneqSet x, 0 < fderiv ℝ (P.ineqCon l) x d)
    (hdH0 : ∀ i ∈ P.indexSet0NegH x ∪ Bzero, fderiv ℝ (P.controlCon i) x d = 0)
    (hdHpos : ∀ i ∈ P.indexSet0H x \ (P.indexSet0NegH x ∪ Bzero),
      0 < fderiv ℝ (P.controlCon i) x d)
    (hdGpos : ∀ p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos,
      0 < fderiv ℝ (P.vanishCon p.1 p.2) x d) :
    ∃ ε > 0, ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ t ∈ Set.Ico 0 ε, γ t ∈ P.feasibleSet := by
  have hsub_indep : LinearIndependent ℝ
      (fun s ↦ fderiv ℝ ((P.subNLP x Bpos Bzero).eqCon s) x) := by
    rwa [P.subNLP_eqCon_fderiv_eq x Bpos Bzero]
  obtain ⟨γ, hγ0, hγ_deriv, hfeas⟩ :=
    (P.subNLP x Bpos Bzero).exists_feasible_curve_strict_of_hasMFCQ
      (P.subNLP_isFeasible_self hx hpart)
      (fun s ↦ match s with | Sum.inl k => hEq k | Sum.inr i => hH i.1)
      (fun s ↦ match s with
        | Sum.inl l => hIneq l
        | Sum.inr (Sum.inl i) => (hH i.1).differentiableAt
        | Sum.inr (Sum.inr p) => hG p.1.1 p.1.2)
      hsub_indep (fun s ↦ match s with | Sum.inl k => hdEq k | Sum.inr i => hdH0 i.1 i.2)
      (fun s hs ↦ by
        rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hs
        rcases s with l | ⟨i, hi⟩ | ⟨p, hp⟩
        · exact hdIneq l ((P.mem_activeIneqSet_iff).2 hs)
        · exact hdHpos i ⟨(P.mem_indexSet0H_iff_eq_zero).2 hs, hi⟩
        · rw [subNLP_ineqCon_inr_inr] at hs ⊢
          rcases hp with ((h | h) | hP0) | hBV
          · exact absurd hs ((P.mem_indexSetPosPos_iff).1 h).2.ne'
          · exact absurd hs ((P.mem_indexSet0Pos_iff).1 h).2.ne'
          · exact hdGpos p (Or.inl hP0)
          · exact hdGpos p (Or.inr hBV))
  obtain ⟨ε, hε, hIco⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfeas)
  refine ⟨ε, hε, γ, hγ0, hγ_deriv, fun t ht ↦ P.subNLP_feasibleSet_subset hx hpart
    (hIco ?_ ht.1)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2

/-- Existence of a feasible curve starting at `x` under `BVC-MFCQ` and strict differentiability of
equality and controlling constraints. -/
theorem exists_feasible_curve_of_hasBVCMFCQ [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hx : P.IsFeasible x) (hmfcq : P.HasBVCMFCQ x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    ∃ ε > 0, ∃ d : E, ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ d 0 ∧
      ∀ t ∈ Set.Ico 0 ε, γ t ∈ P.feasibleSet := by
  have hpart : P.IsBiActivePartition x (P.indexSet00H x) ∅ :=
    (P.isBiActivePartition_iff x (P.indexSet00H x) ∅).2 ⟨disjoint_empty _, Set.union_empty _⟩
  obtain ⟨hIndep, d, hdEq, hdIneq, hdH0, hdHpos, hdGpos⟩ := hmfcq (P.indexSet00H x) ∅ hpart
  obtain ⟨ε, hε, γ, hγ0, hγ_deriv, hfeas⟩ :=
    P.exists_feasible_curve_of_bvcMFCQ_dir hx hpart hEq hH hIneq hG hIndep
      hdEq hdIneq hdH0 hdHpos hdGpos
  exact ⟨ε, hε, d, γ, hγ0, hγ_deriv, hfeas⟩

private lemma range_pi_eq_top_of_linearIndependent {κ : Type*} [Finite κ]
    (f : κ → StrongDual ℝ E) (hf : LinearIndependent ℝ f) :
    (ContinuousLinearMap.pi f).range = ⊤ := by
  classical
  cases nonempty_fintype κ
  by_contra hne
  obtain ⟨Λ, hΛ0, hker⟩ :=
    Submodule.exists_le_ker_of_lt_top (ContinuousLinearMap.pi f).range (lt_top_iff_ne_top.2 hne)
  obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ κ ℝ).symm.surjective Λ
  have hc_sum : ∑ k : κ, c k • f k = 0 := by
    ext v; simpa [FunLike.coe_sum, Finset.sum_apply, mul_comm] using
      (LinearMap.mem_ker.1 (hker ⟨v, rfl⟩))
  exact hΛ0 (by simp [show c = 0 from funext ((Fintype.linearIndependent_iff.1 hf) c hc_sum)])

/-- Continuously differentiable feasible curve on `(-ε, ε)` under `BVC-MFCQ` when equality and
controlling constraints are $C^1$ at `x` and inequality/vanishing constraints are differentiable.
-/
theorem exists_contDiff_feasible_curve_of_hasBVCMFCQ [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hx : P.IsFeasible x) (hmfcq : P.HasBVCMFCQ x)
    (hEq : ∀ k, ContDiffAt ℝ 1 (P.eqCon k) x)
    (hH : ∀ i, ContDiffAt ℝ 1 (P.controlCon i) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    ∃ ε > 0, ∃ d : E, ∃ γ : ℝ → E,
      ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧ γ 0 = x ∧ HasDerivAt γ d 0 ∧
        ∀ t ∈ Set.Ico 0 ε, γ t ∈ P.feasibleSet := by
  classical
  cases nonempty_fintype ιEq; cases nonempty_fintype ιIneq
  cases nonempty_fintype ιH; cases nonempty_fintype ιG
  have hpart : P.IsBiActivePartition x (P.indexSet00H x) ∅ :=
    (P.isBiActivePartition_iff x (P.indexSet00H x) ∅).2 ⟨disjoint_empty _, Set.union_empty _⟩
  let Q := P.subNLP x (P.indexSet00H x) ∅
  have hQfeas : Q.IsFeasible x := P.subNLP_isFeasible_self hx hpart
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ :=
    (P.hasBVCMFCQ_iff_forall_subNLP_hasMFCQ x).1 hmfcq (P.indexSet00H x) ∅ hpart
  have hQEq_cd : ∀ s, ContDiffAt ℝ 1 (Q.eqCon s) x := fun | Sum.inl k => hEq k | Sum.inr i => hH i.1
  have hQIneq_diff : ∀ s, DifferentiableAt ℝ (Q.ineqCon s) x := fun
    | Sum.inl l => hIneq l | Sum.inr (Sum.inl i) => (hH i.1).differentiableAt one_ne_zero
    | Sum.inr (Sum.inr p) => hG p.1.1 p.1.2
  let H : E → _ → ℝ := fun y s ↦ Q.eqCon s y
  let DH : E →L[ℝ] (_ → ℝ) := ContinuousLinearMap.pi (fun s ↦ fderiv ℝ (Q.eqCon s) x)
  obtain ⟨Pker, hPker⟩ := DH.ker_closedComplemented_of_finiteDimensional_range
  let L : E ≃L[ℝ] (_ → ℝ) × DH.ker := DH.equivProdOfSurjectiveOfIsCompl Pker
    (range_pi_eq_top_of_linearIndependent _ hEqIndep)
    (LinearMap.range_eq_of_proj hPker) (LinearMap.isCompl_of_proj hPker)
  let prodFun : E → (_ → ℝ) × DH.ker := fun u ↦ (H u, Pker (u - x))
  have hProd_cd : ContDiffAt ℝ 1 prodFun x :=
    (contDiffAt_pi.2 hQEq_cd).prodMk
      (Pker.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  have hProd : HasStrictFDerivAt prodFun (L : E →L[ℝ] (_ → ℝ) × DH.ker) x :=
    (hasStrictFDerivAt_pi.2 fun s ↦ (hQEq_cd s).hasStrictFDerivAt_fderiv one_ne_zero).prodMk
      (Pker.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x))
  let inv := hProd.localInverse prodFun L x
  let line : ℝ → (_ → ℝ) × DH.ker := fun t ↦ prodFun x + t • L d
  let γ : ℝ → E := fun t ↦ inv (line t)
  have hline0 : line 0 = prodFun x := by simp [line]
  have hγ0 : γ 0 = x := by
    change inv (line 0) = x; rw [hline0]; exact hProd.localInverse_apply_image
  have hγ_cd0 : ContDiffAt ℝ 1 γ 0 :=
    (hline0.symm ▸ hProd_cd.to_localInverse hProd.hasFDerivAt one_ne_zero).comp 0
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hline_deriv : HasDerivAt line (L d) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (L d); rw [one_smul] at h1
    exact h1.const_add (prodFun x)
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hinv : HasFDerivAt inv (L.symm : (_ → ℝ) × DH.ker →L[ℝ] E) (line 0) := by
      rw [hline0]; exact hProd.to_localInverse.hasFDerivAt
    simpa [γ, Function.comp_def, L.symm_apply_apply d] using hinv.comp_hasDerivAt 0 hline_deriv
  have hHγ : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), H (γ t) = 0 := by
    filter_upwards [(by simpa [hline0] using hline_deriv.continuousAt.tendsto :
        Tendsto line (𝓝 0) (𝓝 (prodFun x))).eventually hProd.eventually_right_inverse] with t ht
    have hfst : H (γ t) = H x + t • (L d).1 := congr_arg Prod.fst ht
    rwa [show H x = 0 from funext hQfeas.1, show (L d).1 = 0 from funext hdEq,
      smul_zero, add_zero] at hfst
  have hineq_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), ∀ s, 0 ≤ Q.ineqCon s (γ t) :=
    Filter.eventually_all.2 fun s ↦ by
      by_cases hs : s ∈ Q.activeSet x
      · have hcomp : HasDerivAt (Q.ineqCon s ∘ γ) (fderiv ℝ (Q.ineqCon s) x d) 0 :=
          (by rw [hγ0]; exact (hQIneq_diff s).hasFDerivAt :
            HasFDerivAt (Q.ineqCon s) _ (γ 0)).comp_hasDerivAt 0 hγ_deriv
        have hslope : Tendsto (fun t : ℝ ↦ (Q.ineqCon s (γ t) - Q.ineqCon s x) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (Q.ineqCon s) x d)) :=
          ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
            (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr'
            (Filter.Eventually.of_forall fun _ ↦ by simp [slope_def_field, hγ0])
        have hpos_Ioi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < Q.ineqCon s (γ t) := by
          filter_upwards [hslope.eventually (Ioi_mem_nhds (hdIneq s hs)),
            self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
          have hmul := mul_pos ht ht0
          rwa [div_mul_cancel₀ _ ht0.ne', show Q.ineqCon s x = 0 from hs, sub_zero] at hmul
        rw [eventually_nhdsWithin_iff] at hpos_Ioi ⊢
        filter_upwards [hpos_Ioi] with t ht ht0
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht0) with rfl | hlt
        · rw [hγ0]; exact hQfeas.2 s
        · exact (ht hlt).le
      · have hc : Tendsto (fun t ↦ Q.ineqCon s (γ t)) (𝓝 (0 : ℝ)) (𝓝 (Q.ineqCon s x)) :=
          (hQIneq_diff s).continuousAt.tendsto.comp
            (by simpa [hγ0] using hγ_deriv.continuousAt.tendsto)
        exact nhdsWithin_le_nhds
          ((hc.eventually (Ioi_mem_nhds (hQfeas.ineqCon_pos_of_not_mem_activeSet hs))).mono
            fun _ h ↦ h.le)
  have hQfeas_ev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), γ t ∈ Q.feasibleSet := by
    filter_upwards [nhdsWithin_le_nhds hHγ, hineq_ev] with t htH htI
    exact ⟨fun s ↦ congr_fun htH s, htI⟩
  obtain ⟨ε₁, hε₁, hcd_ball⟩ :=
    Metric.eventually_nhds_iff.1 (hγ_cd0.eventually (by decide : (1 : WithTop ℕ∞) ≠ ∞))
  obtain ⟨ε₂, hε₂, hfeas_ball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hQfeas_ev)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, d, γ, ?_, hγ0, hγ_deriv, ?_⟩
  · intro t ht
    have hdist : dist t 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨neg_lt.1 (lt_of_lt_of_le (neg_lt.1 ht.1) (min_le_left _ _)),
        lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    exact (hcd_ball hdist).contDiffWithinAt
  · intro t ht
    refine P.subNLP_feasibleSet_subset hx hpart (hfeas_ball ?_ ht.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_lt_of_le ht.2 (min_le_right _ _)

/-- `BVC-MFCQ` implies `BVC-ACQ` at a feasible point `x` when equality and controlling
constraints are strictly differentiable and inequality/vanishing constraints are differentiable. -/
theorem HasBVCMFCQ.hasBVCACQ [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hmfcq : P.HasBVCMFCQ x) (hx : P.IsFeasible x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasBVCACQ x :=
  P.hasBVCACQ_of_forall_subNLP_hasACQ hx (fun i ↦ (hH i).continuousAt)
    (fun i j ↦ (hG i j).continuousAt) fun Bpos Bzero hpart ↦
      (P.subNLP x Bpos Bzero).tangentConeAt_feasibleSet_eq_linearizedFeasibleCone_of_hasMFCQ
        (P.subNLP_isFeasible_self hx hpart)
        (fun s ↦ match s with | Sum.inl k => hEq k | Sum.inr i => hH i.1)
        (fun s ↦ match s with
          | Sum.inl l => hIneq l
          | Sum.inr (Sum.inl i) => (hH i.1).differentiableAt
          | Sum.inr (Sum.inr p) => hG p.1.1 p.1.2)
        ((P.hasBVCMFCQ_iff_forall_subNLP_hasMFCQ x).1 hmfcq Bpos Bzero hpart)

end BVCMFCQ

/-! ### 5. BVC-LICQ, BVC-MFCQ, and Multiplier Uniqueness -/

section BVCLICQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- BVC-Linear Independence Constraint Qualification (`BVC-LICQ`) at `x`. -/
def HasBVCLICQ (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
      (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
        (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
          (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
            fderiv ℝ (P.vanishCon p.1.1 p.1.2) x))))

theorem hasBVCLICQ_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCLICQ x =
      LinearIndependent ℝ
        (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
          (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
            (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
              (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
                fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))) := by rfl

@[simp] theorem hasBVCLICQ_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasBVCLICQ x ↔
      LinearIndependent ℝ
        (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
          (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
            (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
              (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
                fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))) := by rfl

/-- `BVC-LICQ` implies standard `LICQ` for every partitioned subproblem `P.subNLP x Bpos Bzero`. -/
theorem HasBVCLICQ.subNLP_hasLICQ [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hlicq : P.HasBVCLICQ x) {Bpos Bzero : Set ιH}
    (hpart : P.IsBiActivePartition x Bpos Bzero) :
    (P.subNLP x Bpos Bzero).HasLICQ x := by
  have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
  have hmem0H : ∀ i ∈ P.indexSet0NegH x ∪ Bzero, i ∈ P.indexSet0H x := fun i hi ↦ by
    rcases hi with hi | hi
    · rcases (P.mem_indexSet0NegH_iff).1 hi with ⟨j, h0, _⟩
      exact (P.mem_indexSet0H_iff).2 ⟨j, h0⟩
    · have hi00 : i ∈ P.indexSet00H x := by rw [← hpart'.2]; exact Or.inr hi
      rcases (P.mem_indexSet00H_iff).1 hi00 with ⟨j, h0, _⟩
      exact (P.mem_indexSet0H_iff).2 ⟨j, h0⟩
  let emb : (ιEq ⊕ {i : ιH // i ∈ P.indexSet0NegH x ∪ Bzero}) ⊕
      {s // (P.subNLP x Bpos Bzero).ineqCon s x = 0} →
      ιEq ⊕ {l : ιIneq // l ∈ P.activeIneqSet x} ⊕ {i : ιH // i ∈ P.indexSet0H x} ⊕
        {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} := fun
    | Sum.inl (Sum.inl k) => Sum.inl k
    | Sum.inl (Sum.inr ⟨i, hi⟩) => Sum.inr (Sum.inr (Sum.inl ⟨i, hmem0H i hi⟩))
    | Sum.inr ⟨Sum.inl l, hl⟩ => Sum.inr (Sum.inl ⟨l, (P.mem_activeIneqSet_iff).2 hl⟩)
    | Sum.inr ⟨Sum.inr (Sum.inl ⟨i, _⟩), hi0⟩ =>
        Sum.inr (Sum.inr (Sum.inl ⟨i, (P.mem_indexSet0H_iff_eq_zero).2 hi0⟩))
    | Sum.inr ⟨Sum.inr (Sum.inr ⟨p, hp⟩), hp0⟩ =>
        have hp' : p ∈ P.indexSet00 x ∪ P.indexSetPos0 x := by
          rcases hp with ((h | h) | hP0) | hBV
          · exact absurd hp0 ((P.mem_indexSetPosPos_iff).1 h).2.ne'
          · exact absurd hp0 ((P.mem_indexSet0Pos_iff).1 h).2.ne'
          · exact Or.inr hP0
          · exact Or.inl ((P.mem_biActiveVC_iff).1 hBV).1
        Sum.inr (Sum.inr (Sum.inr ⟨p, hp'⟩))
  have hemb_inj : Function.Injective emb := by
    rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
    · rcases a with k₁ | ⟨i₁, hi₁⟩ <;> rcases b with k₂ | ⟨i₂, hi₂⟩ <;>
        simp only [emb] at h <;> cases h
      · rfl
      · rfl
    · rcases a with k₁ | ⟨i₁, hi₁⟩ <;> rcases b with l₂ | ⟨i₂, hi₂⟩ | ⟨p₂, hp₂⟩ <;>
        simp only [emb] at h <;> cases h
      exact absurd hi₁ hi₂
    · rcases a with l₁ | ⟨i₁, hi₁⟩ | ⟨p₁, hp₁⟩ <;> rcases b with k₂ | ⟨i₂, hi₂⟩ <;>
        simp only [emb] at h <;> cases h
      exact absurd hi₂ hi₁
    · rcases a with l₁ | ⟨i₁, hi₁⟩ | ⟨p₁, hp₁⟩ <;>
        rcases b with l₂ | ⟨i₂, hi₂⟩ | ⟨p₂, hp₂⟩ <;>
        simp only [emb] at h <;> cases h
      · rfl
      · rfl
      · rfl
  have hcomp :
      Sum.elim (fun s ↦ fderiv ℝ ((P.subNLP x Bpos Bzero).eqCon s) x)
        (fun s : {s // (P.subNLP x Bpos Bzero).ineqCon s x = 0} ↦
          fderiv ℝ ((P.subNLP x Bpos Bzero).ineqCon s.1) x) =
      (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
          (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
            (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
              fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))) ∘ emb := by
    ext s v; rcases s with (k | ⟨i, hi⟩) | ⟨l | ⟨i, hi⟩ | ⟨p, hp⟩, hs⟩ <;> rfl
  rw [Optimization.NonlinearProgram.hasLICQ_iff, hcomp]
  exact hlicq.comp emb hemb_inj

/-- `BVC-LICQ` implies `BVC-MFCQ`. -/
theorem HasBVCLICQ.hasBVCMFCQ [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E} (hlicq : P.HasBVCLICQ x) :
    P.HasBVCMFCQ x :=
  (P.hasBVCMFCQ_iff_forall_subNLP_hasMFCQ x).2 fun _ _ hpart ↦
    (hlicq.subNLP_hasLICQ hpart).hasMFCQ

private lemma sum_subtype_eq_sum_of_eq_zero {α : Type*} [Fintype α] (S : Set α)
    [Fintype {z : α // z ∈ S}] (a : α → ℝ) (v : α → StrongDual ℝ E) (ha : ∀ z ∉ S, a z = 0) :
    ∑ z : {z : α // z ∈ S}, a z.1 • v z.1 = ∑ z : α, a z • v z := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : α ↦ z ∈ S)]
  have hzero : ∑ z ∈ Finset.univ.filter (fun z : α ↦ z ∉ S), a z • v z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by rw [ha z (Finset.mem_filter.1 hz).2, zero_smul]
  rw [hzero, add_zero]
  exact Finset.sum_bij (fun z _ ↦ z.1)
    (fun z _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, z.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.1 hz).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_sub_smul {α : Type*} [Fintype α] (a b : α → ℝ) (v : α → StrongDual ℝ E) :
    ∑ z : α, (a z - b z) • v z = (∑ z : α, a z • v z) - (∑ z : α, b z • v z) := by
  simp only [sub_smul, Finset.sum_sub_distrib]

/-- Under `BVC-LICQ`, strong-stationarity multipliers `(μEq, μIneq, μG, μH)` at `x` are unique. -/
theorem IsStronglyStationary.unique_multipliers_of_hasBVCLICQ
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    {μEq₁ μEq₂ : ιEq → ℝ} {μIneq₁ μIneq₂ : ιIneq → ℝ}
    {μG₁ μG₂ : ιH → ιG → ℝ} {μH₁ μH₂ : ιH → ℝ}
    (hlicq : P.HasBVCLICQ x)
    (h₁ : P.IsStronglyStationary x μEq₁ μIneq₁ μG₁ μH₁)
    (h₂ : P.IsStronglyStationary x μEq₂ μIneq₂ μG₂ μH₂) :
    μEq₁ = μEq₂ ∧ μIneq₁ = μIneq₂ ∧ μG₁ = μG₂ ∧ μH₁ = μH₂ := by
  classical
  have h₁' := (P.isStronglyStationary_iff x μEq₁ μIneq₁ μG₁ μH₁).1 h₁
  have h₂' := (P.isStronglyStationary_iff x μEq₂ μIneq₂ μG₂ μH₂).1 h₂
  have hs₁ := (P.hasStrongStationarySigns_iff x μIneq₁ μG₁ μH₁).1 h₁'.2.1
  have hs₂ := (P.hasStrongStationarySigns_iff x μIneq₂ μG₂ μH₂).1 h₂'.2.1
  have hx : P.IsFeasible x := h₁'.1
  have hx' := (P.isFeasible_iff x).1 hx
  have hIneq_zero : ∀ l ∉ P.activeIneqSet x, μIneq₁ l - μIneq₂ l = 0 := fun l hl ↦ by
    have hne : P.ineqCon l x ≠ 0 := fun h0 ↦ hl ((P.mem_activeIneqSet_iff).2 h0)
    rw [(mul_eq_zero.1 (hs₁.2.1 l)).resolve_right hne,
      (mul_eq_zero.1 (hs₂.2.1 l)).resolve_right hne, sub_self]
  have hH_zero : ∀ i ∉ P.indexSet0H x, μH₁ i - μH₂ i = 0 := fun i hi ↦ by
    have hpos : 0 < P.controlCon i x :=
      lt_of_le_of_ne (hx'.2.2.1 i) (Ne.symm fun h0 ↦ hi ((P.mem_indexSet0H_iff_eq_zero).2 h0))
    have hmem := (controlCon_pos_iff_mem_posH hx).1 hpos
    rw [hs₁.2.2.1 i hmem, hs₂.2.2.1 i hmem, sub_self]
  have hG_zero : ∀ p ∉ P.indexSet00 x ∪ P.indexSetPos0 x, μG₁ p.1 p.2 - μG₂ p.1 p.2 = 0 :=
    fun p hp ↦ by
      have hp' : p ∉ P.indexSetPos0 x := fun h ↦ hp (Or.inr h)
      rw [hs₁.2.2.2.2.2 p.1 p.2 hp', hs₂.2.2.2.2.2 p.1 p.2 hp', sub_self]
  let c : (ιEq ⊕ {l : ιIneq // l ∈ P.activeIneqSet x} ⊕ {i : ιH // i ∈ P.indexSet0H x} ⊕
      {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x}) → ℝ :=
    Sum.elim (fun k ↦ μEq₁ k - μEq₂ k)
      (Sum.elim (fun l ↦ μIneq₁ l.1 - μIneq₂ l.1)
        (Sum.elim (fun i ↦ μH₁ i.1 - μH₂ i.1)
          (fun p ↦ μG₁ p.1.1 p.1.2 - μG₂ p.1.1 p.1.2)))
  have hlin : ∑ s, c s •
      (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
          (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
            (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
              fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))) s = 0 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, c]
    rw [sum_subtype_eq_sum_of_eq_zero (P.activeIneqSet x) (fun l ↦ μIneq₁ l - μIneq₂ l)
        (fun l ↦ fderiv ℝ (P.ineqCon l) x) hIneq_zero,
      sum_subtype_eq_sum_of_eq_zero (P.indexSet0H x) (fun i ↦ μH₁ i - μH₂ i)
        (fun i ↦ fderiv ℝ (P.controlCon i) x) hH_zero,
      sum_subtype_eq_sum_of_eq_zero (P.indexSet00 x ∪ P.indexSetPos0 x)
        (fun p ↦ μG₁ p.1 p.2 - μG₂ p.1 p.2) (fun p ↦ fderiv ℝ (P.vanishCon p.1 p.2) x) hG_zero,
      sum_sub_smul, sum_sub_smul, sum_sub_smul, sum_sub_smul]
    have hdiff : (fderiv ℝ P.obj x - (∑ k, μEq₂ k • fderiv ℝ (P.eqCon k) x) -
        (∑ l, μIneq₂ l • fderiv ℝ (P.ineqCon l) x) -
        (∑ p : ιH × ιG, μG₂ p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
        (∑ i, μH₂ i • fderiv ℝ (P.controlCon i) x)) -
      (fderiv ℝ P.obj x - (∑ k, μEq₁ k • fderiv ℝ (P.eqCon k) x) -
        (∑ l, μIneq₁ l • fderiv ℝ (P.ineqCon l) x) -
        (∑ p : ιH × ιG, μG₁ p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) -
        (∑ i, μH₁ i • fderiv ℝ (P.controlCon i) x)) = 0 := by rw [h₁'.2.2, h₂'.2.2, sub_self]
    rw [← hdiff]; abel
  have hc0 := Fintype.linearIndependent_iff.1 hlicq c hlin
  refine ⟨funext fun k ↦ sub_eq_zero.1 (hc0 (Sum.inl k)),
    funext fun l ↦ sub_eq_zero.1 ?_,
    funext fun i ↦ funext fun j ↦ sub_eq_zero.1 ?_,
    funext fun i ↦ sub_eq_zero.1 ?_⟩
  · by_cases hl : l ∈ P.activeIneqSet x
    · exact hc0 (Sum.inr (Sum.inl ⟨l, hl⟩))
    · exact hIneq_zero l hl
  · by_cases hp : (i, j) ∈ P.indexSet00 x ∪ P.indexSetPos0 x
    · exact hc0 (Sum.inr (Sum.inr (Sum.inr ⟨(i, j), hp⟩)))
    · exact hG_zero (i, j) hp
  · by_cases hi : i ∈ P.indexSet0H x
    · exact hc0 (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩)))
    · exact hH_zero i hi

end BVCLICQ

section BVCLICQTheorem

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- `BVC-LICQ` at a feasible point `x` implies `BVC-ACQ`, `BVC-GCQ`, and uniqueness of
strong-stationarity multipliers. -/
theorem HasBVCLICQ.hasBVCACQ_hasBVCGCQ_and_unique_multipliers
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hlicq : P.HasBVCLICQ x) (hx : P.IsFeasible x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasBVCACQ x ∧ P.HasBVCGCQ x ∧
      ∀ {μEq₁ μEq₂ : ιEq → ℝ} {μIneq₁ μIneq₂ : ιIneq → ℝ}
        {μG₁ μG₂ : ιH → ιG → ℝ} {μH₁ μH₂ : ιH → ℝ},
        P.IsStronglyStationary x μEq₁ μIneq₁ μG₁ μH₁ →
        P.IsStronglyStationary x μEq₂ μIneq₂ μG₂ μH₂ →
        μEq₁ = μEq₂ ∧ μIneq₁ = μIneq₂ ∧ μG₁ = μG₂ ∧ μH₁ = μH₂ := by
  have hacq : P.HasBVCACQ x := (hlicq.hasBVCMFCQ).hasBVCACQ hx hEq hH hIneq hG
  exact ⟨hacq, hacq.hasBVCGCQ, fun h₁ h₂ ↦ h₁.unique_multipliers_of_hasBVCLICQ hlicq h₂⟩

end BVCLICQTheorem

end BlockVanishingProgram

end Papers.arxiv_2609_20368
