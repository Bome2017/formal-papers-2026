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

public import Papers.arxiv_2609_20368.ConstraintQualifications
public import Papers.arxiv_2609_20368.StrongStationarity

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Deriving Guignard CQ from BVC Constraint Qualifications

Section 2.4 of Niederer, Hansknecht, Potschka, and Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
(`arXiv:2609.20368`), proved under standard Lean axioms:

- **Definition 7** (`vanishing: def: nonsingular ineq`): nonsingular and singular inequalities in
  linear systems (`IsNonsingularIneq`, `IsSingularIneq`, `IsNonsingularMatrixIneq`,
  `IsSingularMatrixIneq`, `isSingularIneq_iff_forall_eq`).
- **Nonsingular / singular bi-active partition and `L^{sg}`** (`vanishing: def: betaH`,
  `vanishing: LLxstar with betaH`): `nonsingularBiActiveH`, `singularBiActiveH`,
  `singularLinearizedCone`, and `singularLinearizedCone_eq_mpbvcLinearizedCone`.
- **Definition 8** (`vanishing: partial LICQ`) and **Lemma 11**
  (`vanishing: lem: BVC-LICQ implies P-LICQ`): `HasPartialBVCLICQ`, equivalence with the
  three-block split-sum form (`hasPartialBVCLICQ_iff_split_sums`), and
  `HasBVCLICQ.hasPartialBVCLICQ`.
- **Theorem 12** (`vanishing: thm: BVC-GCQ+partialLICQ`): `BVC-GCQ` together with partial
  `BVC-LICQ` implies standard `GCQ` (`HasBVCGCQ.hasGCQ`).
- **Corollary 13** (`vanishing: cor: BVC-LICQ implies strong stat`): `BVC-LICQ` at a local minimum
  implies `GCQ`, unique strong-stationarity multipliers, and classical KKT stationarity
  (`HasBVCLICQ.hasGCQ`, `exists_isStronglyStationary_of_isLocalMinOn_hasBVCLICQ`,
  `existsUnique_isStronglyStationary_and_isKKTPoint_of_isLocalMinOn_hasBVCLICQ`).
- Concrete bi-active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` where `HasBVCLICQ` holds
  and `toNonlinearProgram.HasLICQ` fails
  (`exists_biactive_hasBVCLICQ_hasGCQ_and_isStronglyStationary_fin2`).
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_20368

/-! ### 1. Definition 7: Nonsingular/Singular Inequalities (`vanishing: def: nonsingular ineq`) -/

section NonsingularInequality

variable {E ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 7** (`vanishing: def: nonsingular ineq`): in the linear system
`r i' ≤ A i' d` and `B k d = q k`, the inequality indexed by `i` is *nonsingular* if there exists
a solution `d` with strict inequality `r i < A i d`. -/
def IsNonsingularIneq (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) : Prop :=
  ∃ d : E, (∀ i', r i' ≤ A i' d) ∧ (∀ k, B k d = q k) ∧ r i < A i d

theorem isNonsingularIneq_def (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) :
    IsNonsingularIneq A r B q i =
      (∃ d : E, (∀ i', r i' ≤ A i' d) ∧ (∀ k, B k d = q k) ∧ r i < A i d) := by rfl

@[simp] theorem isNonsingularIneq_iff (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) :
    IsNonsingularIneq A r B q i ↔
      ∃ d : E, (∀ i', r i' ≤ A i' d) ∧ (∀ k, B k d = q k) ∧ r i < A i d := by rfl

/-- **Definition 7** (`vanishing: def: nonsingular ineq`): an inequality in a linear system is
*singular* if it is not nonsingular, i.e., `A i d = r i` holds on every solution `d`. -/
def IsSingularIneq (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) : Prop :=
  ¬ IsNonsingularIneq A r B q i

theorem isSingularIneq_def (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) :
    IsSingularIneq A r B q i = ¬ IsNonsingularIneq A r B q i := by rfl

@[simp] theorem isSingularIneq_iff (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) :
    IsSingularIneq A r B q i ↔ ¬ IsNonsingularIneq A r B q i := by rfl

/-- Characterization of singular inequalities: `A i d = r i` for every solution `d`. -/
theorem isSingularIneq_iff_forall_eq (A : ι₁ → StrongDual ℝ E) (r : ι₁ → ℝ)
    (B : ι₂ → StrongDual ℝ E) (q : ι₂ → ℝ) (i : ι₁) :
    IsSingularIneq A r B q i ↔
      ∀ d : E, (∀ i', r i' ≤ A i' d) → (∀ k, B k d = q k) → A i d = r i := by
  rw [isSingularIneq_iff, isNonsingularIneq_iff]
  constructor
  · intro hns d hA hB
    exact le_antisymm (not_lt.1 fun hlt ↦ hns ⟨d, hA, hB, hlt⟩) (hA i)
  · rintro heq ⟨d, hA, hB, hlt⟩
    exact hlt.ne' (heq d hA hB)

end NonsingularInequality

section NonsingularMatrixInequality

/-- Matrix formulation of **Definition 7** (`vanishing: def: nonsingular ineq`): for
`A *ᵥ d ≥ r` and `B *ᵥ d = q`, row `i` of `A` is nonsingular iff some solution satisfies
`r i < (A *ᵥ d) i`. -/
def IsNonsingularMatrixIneq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) : Prop :=
  ∃ d : Fin n → ℝ, (∀ i', r i' ≤ (A *ᵥ d) i') ∧ B *ᵥ d = q ∧ r i < (A *ᵥ d) i

theorem isNonsingularMatrixIneq_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsNonsingularMatrixIneq A r B q i =
      (∃ d : Fin n → ℝ, (∀ i', r i' ≤ (A *ᵥ d) i') ∧ B *ᵥ d = q ∧ r i < (A *ᵥ d) i) := by rfl

@[simp] theorem isNonsingularMatrixIneq_iff {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsNonsingularMatrixIneq A r B q i ↔
      ∃ d : Fin n → ℝ, (∀ i', r i' ≤ (A *ᵥ d) i') ∧ B *ᵥ d = q ∧ r i < (A *ᵥ d) i := by rfl

/-- Matrix formulation of singular inequality in **Definition 7**. -/
def IsSingularMatrixIneq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) : Prop :=
  ¬ IsNonsingularMatrixIneq A r B q i

theorem isSingularMatrixIneq_def {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsSingularMatrixIneq A r B q i = ¬ IsNonsingularMatrixIneq A r B q i := by rfl

@[simp] theorem isSingularMatrixIneq_iff {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsSingularMatrixIneq A r B q i ↔ ¬ IsNonsingularMatrixIneq A r B q i := by rfl

/-- Characterization of singular matrix inequalities: `(A *ᵥ d) i = r i` on every solution. -/
theorem isSingularMatrixIneq_iff_forall_eq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsSingularMatrixIneq A r B q i ↔
      ∀ d : Fin n → ℝ, (∀ i', r i' ≤ (A *ᵥ d) i') → B *ᵥ d = q → (A *ᵥ d) i = r i := by
  rw [isSingularMatrixIneq_iff, isNonsingularMatrixIneq_iff]
  constructor
  · intro hns d hA hB
    exact le_antisymm (not_lt.1 fun hlt ↦ hns ⟨d, hA, hB, hlt⟩) (hA i)
  · rintro heq ⟨d, hA, hB, hlt⟩
    exact hlt.ne' (heq d hA hB)

/-- Equivalence between `IsNonsingularMatrixIneq` and `IsNonsingularIneq` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isNonsingularMatrixIneq_iff_isNonsingularIneq {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (q : Fin p → ℝ) (i : Fin m) :
    IsNonsingularMatrixIneq A r B q i ↔
      IsNonsingularIneq
        (fun i' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (A i')))
        r
        (fun k ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (B k)))
        q i := by
  have hrow : ∀ {q' : ℕ} (M : Matrix (Fin q') (Fin n) ℝ) (k : Fin q')
      (d : EuclideanSpace ℝ (Fin n)),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (M k)) d =
        (M *ᵥ d.ofLp) k := fun M k d ↦ by
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · rintro ⟨d, hA, hB, hlt⟩
    refine ⟨WithLp.toLp 2 d, fun i' ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [hrow]; exact hA i'
    · rw [hrow]; exact congr_fun hB k
    · rw [hrow]; exact hlt
  · rintro ⟨d, hA, hB, hlt⟩
    refine ⟨d.ofLp, fun i' ↦ ?_, ?_, ?_⟩
    · simpa only [hrow] using hA i'
    · ext k; simpa only [hrow] using hB k
    · simpa only [hrow] using hlt

end NonsingularMatrixInequality

namespace BlockVanishingProgram

/-! ### 2. Nonsingular / Singular Bi-Active Partition and `L^{sg}` (`vanishing: def: betaH`) -/

section SingularPartition

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonsingular bi-active controlling constraint indices `ℬ_nsg^H(x)` (`vanishing: def: betaH`):
bi-active indices `i ∈ ℐ_{(0,0)}^H(x)` for which `∇H_i(x)^T d > 0` for some
`d ∈ ℒ(x)`. -/
def nonsingularBiActiveH (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  {i | i ∈ P.indexSet00H x ∧ ∃ d ∈ P.mpbvcLinearizedCone x, 0 < fderiv ℝ (P.controlCon i) x d}

theorem nonsingularBiActiveH_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.nonsingularBiActiveH x =
      {i | i ∈ P.indexSet00H x ∧
        ∃ d ∈ P.mpbvcLinearizedCone x, 0 < fderiv ℝ (P.controlCon i) x d} := by rfl

@[simp] theorem mem_nonsingularBiActiveH_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    {x : E} {i : ιH} :
    i ∈ P.nonsingularBiActiveH x ↔
      i ∈ P.indexSet00H x ∧ ∃ d ∈ P.mpbvcLinearizedCone x, 0 < fderiv ℝ (P.controlCon i) x d := by
  rfl

/-- Singular bi-active controlling constraint indices `ℬ_sg^H(x) = ℐ_{(0,0)}^H(x) \ ℬ_nsg^H(x)`
(`vanishing: def: betaH`). -/
def singularBiActiveH (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set ιH :=
  P.indexSet00H x \ P.nonsingularBiActiveH x

theorem singularBiActiveH_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.singularBiActiveH x = P.indexSet00H x \ P.nonsingularBiActiveH x := by rfl

@[simp] theorem mem_singularBiActiveH_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    {x : E} {i : ιH} :
    i ∈ P.singularBiActiveH x ↔
      i ∈ P.indexSet00H x ∧ ∀ d ∈ P.mpbvcLinearizedCone x, fderiv ℝ (P.controlCon i) x d ≤ 0 := by
  simp only [singularBiActiveH_def, Set.mem_sdiff, mem_nonsingularBiActiveH_iff]
  constructor
  · rintro ⟨hi, hnot⟩
    refine ⟨hi, fun d hd ↦ not_lt.1 fun hlt ↦ hnot ⟨hi, d, hd, hlt⟩⟩
  · rintro ⟨hi, hle⟩
    exact ⟨hi, fun ⟨_, d, hd, hlt⟩ ↦ (hle d hd).not_gt hlt⟩

/-- Equivalence of `i ∈ P.nonsingularBiActiveH x` with Definition 7 (`IsNonsingularIneq`) applied
to the linear inequality/equality system defining `P.mpbvcLinearizedCone x`
(`doc_bvc.tex:678–694`). -/
theorem mem_nonsingularBiActiveH_iff_isNonsingularIneq
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} (hi : i ∈ P.indexSet00H x) :
    i ∈ P.nonsingularBiActiveH x ↔
      IsNonsingularIneq
        (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
          (Sum.elim
            (fun i' : {i' : ιH // i' ∈ P.indexSet00H x ∪ P.indexSet0PosH x} ↦
              fderiv ℝ (P.controlCon i'.1) x)
            (fun p : {p : ιH × ιG // p ∈ P.indexSetPos0 x} ↦
              fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))
        0
        (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
          (fun i' : {i' : ιH // i' ∈ P.indexSet0NegH x} ↦ fderiv ℝ (P.controlCon i'.1) x))
        0 (Sum.inr (Sum.inl ⟨i, Or.inl hi⟩)) := by
  have hsys : ∀ d : E,
      ((∀ a, (0 : ℝ) ≤
          (Sum.elim
            (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
            (Sum.elim
              (fun i' : {i' : ιH // i' ∈ P.indexSet00H x ∪ P.indexSet0PosH x} ↦
                fderiv ℝ (P.controlCon i'.1) x)
              (fun p : {p : ιH × ιG // p ∈ P.indexSetPos0 x} ↦
                fderiv ℝ (P.vanishCon p.1.1 p.1.2) x))) a d) ∧
        (∀ b, (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
          (fun i' : {i' : ιH // i' ∈ P.indexSet0NegH x} ↦
            fderiv ℝ (P.controlCon i'.1) x)) b d = (0 : ℝ))) ↔
        d ∈ P.mpbvcLinearizedCone x := fun d ↦ by
    rw [P.mem_mpbvcLinearizedCone_iff]
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨fun k ↦ hB (Sum.inl k),
        fun l hl ↦ hA (Sum.inl ⟨l, hl⟩),
        fun i' hi' ↦ hB (Sum.inr ⟨i', hi'⟩),
        fun i' hi' ↦ hA (Sum.inr (Sum.inl ⟨i', hi'⟩)),
        fun p hp ↦ hA (Sum.inr (Sum.inr ⟨p, hp⟩))⟩
    · rintro ⟨hEq, hIneq, h0Neg, h00p, hPos0⟩
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · rcases a with l | i' | p
        · exact hIneq l.1 l.2
        · exact h00p i'.1 i'.2
        · exact hPos0 p.1 p.2
      · rcases b with k | i'
        · exact hEq k
        · exact h0Neg i'.1 i'.2
  rw [mem_nonsingularBiActiveH_iff, isNonsingularIneq_iff]
  constructor
  · rintro ⟨_, d, hd, hpos⟩
    obtain ⟨hA, hB⟩ := (hsys d).2 hd
    exact ⟨d, fun i' ↦ by simpa using hA i', fun k ↦ by simpa using hB k, hpos⟩
  · rintro ⟨d, hA, hB, hpos⟩
    exact ⟨hi, d, (hsys d).1 ⟨fun i' ↦ by simpa using hA i', fun k ↦ by simpa using hB k⟩, hpos⟩

/-- Equivalence of `i ∈ P.singularBiActiveH x` with `IsSingularIneq` on the linearized-cone system.
-/
theorem mem_singularBiActiveH_iff_isSingularIneq
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E} {i : ιH} (hi : i ∈ P.indexSet00H x) :
    i ∈ P.singularBiActiveH x ↔
      IsSingularIneq
        (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
          (Sum.elim
            (fun i' : {i' : ιH // i' ∈ P.indexSet00H x ∪ P.indexSet0PosH x} ↦
              fderiv ℝ (P.controlCon i'.1) x)
            (fun p : {p : ιH × ιG // p ∈ P.indexSetPos0 x} ↦
              fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))
        0
        (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
          (fun i' : {i' : ιH // i' ∈ P.indexSet0NegH x} ↦ fderiv ℝ (P.controlCon i'.1) x))
        0 (Sum.inr (Sum.inl ⟨i, Or.inl hi⟩)) := by
  rw [singularBiActiveH_def, Set.mem_sdiff, isSingularIneq_iff,
    ← P.mem_nonsingularBiActiveH_iff_isNonsingularIneq hi]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hi, h⟩⟩

/-- `(P.nonsingularBiActiveH x, P.singularBiActiveH x)` is a bi-active partition of
`P.indexSet00H x`. -/
theorem isBiActivePartition_nonsingularBiActiveH
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.IsBiActivePartition x (P.nonsingularBiActiveH x) (P.singularBiActiveH x) := by
  rw [P.isBiActivePartition_iff]
  refine ⟨disjoint_sdiff_self_right, Set.union_sdiff_cancel fun _ h ↦ h.1⟩

/-- The swapped partition `(P.singularBiActiveH x, P.nonsingularBiActiveH x)` is also a bi-active
partition of `P.indexSet00H x`. -/
theorem isBiActivePartition_singularBiActiveH
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.IsBiActivePartition x (P.singularBiActiveH x) (P.nonsingularBiActiveH x) := by
  have h := (P.isBiActivePartition_iff x _ _).1 (P.isBiActivePartition_nonsingularBiActiveH x)
  exact (P.isBiActivePartition_iff x _ _).2 ⟨h.1.symm, by rw [Set.union_comm, h.2]⟩

/-- Every nonsingular bi-active block index is disjoint from `P.indexSet0NegH x`. -/
theorem nonsingularBiActiveH_disjoint_indexSet0NegH
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    Disjoint (P.nonsingularBiActiveH x) (P.indexSet0NegH x) := by
  rw [Set.disjoint_left]
  rintro i ⟨_, d, hd, hpos⟩ hiNeg
  rw [(P.mem_mpbvcLinearizedCone_iff.1 hd).2.2.1 i hiNeg] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- Singular linearized cone `ℒ^{sg}(x)` (`vanishing: LLxstar with betaH`). -/
def singularLinearizedCone (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Set E :=
  {d | d ∈ P.superLinearizedCone x ∧
    (∀ i ∈ P.singularBiActiveH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
    (∀ i ∈ P.nonsingularBiActiveH x, 0 ≤ fderiv ℝ (P.controlCon i) x d)}

theorem singularLinearizedCone_def (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.singularLinearizedCone x =
      {d | d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ P.singularBiActiveH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.nonsingularBiActiveH x, 0 ≤ fderiv ℝ (P.controlCon i) x d)} := by rfl

@[simp] theorem mem_singularLinearizedCone_iff (P : BlockVanishingProgram E ιEq ιIneq ιH ιG)
    {x d : E} :
    d ∈ P.singularLinearizedCone x ↔
      d ∈ P.superLinearizedCone x ∧
        (∀ i ∈ P.singularBiActiveH x, fderiv ℝ (P.controlCon i) x d = 0) ∧
        (∀ i ∈ P.nonsingularBiActiveH x, 0 ≤ fderiv ℝ (P.controlCon i) x d) := by rfl

/-- Exact identification `ℒ^{sg}(x) = ℒ(x)` (`doc_bvc.tex:707–715`). -/
theorem singularLinearizedCone_eq_mpbvcLinearizedCone
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.singularLinearizedCone x = P.mpbvcLinearizedCone x := by
  ext d
  rw [mem_singularLinearizedCone_iff, mem_superLinearizedCone_iff, mem_mpbvcLinearizedCone_iff]
  have hpart := (P.isBiActivePartition_iff x _ _).1 (P.isBiActivePartition_nonsingularBiActiveH x)
  constructor
  · rintro ⟨⟨hEq, hIneq, h0Neg, h0Pos, hPos0⟩, hsg, hnsg⟩
    refine ⟨hEq, hIneq, h0Neg, fun i hi ↦ ?_, hPos0⟩
    rcases hi with hi00 | hi0p
    · rw [← hpart.2] at hi00
      exact hi00.elim (hnsg i) fun h ↦ (hsg i h).ge
    · exact h0Pos i hi0p
  · rintro ⟨hEq, hIneq, h0Neg, h00p, hPos0⟩
    refine ⟨⟨hEq, hIneq, h0Neg, fun i hi ↦ h00p i (Or.inr hi), hPos0⟩, fun i hi ↦ ?_,
      fun i hi ↦ h00p i (Or.inl hi.1)⟩
    have hi' := (P.mem_singularBiActiveH_iff).1 hi
    exact le_antisymm (hi'.2 d ((P.mem_mpbvcLinearizedCone_iff).2
      ⟨hEq, hIneq, h0Neg, h00p, hPos0⟩)) (h00p i (Or.inl hi'.1))

end SingularPartition

/-! ### 3. Definition 8 (Partial BVC-LICQ) and Lemma 11 (`vanishing: partial LICQ`) -/

section PartialBVCLICQ

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 8** (`vanishing: partial LICQ`): *partial BVC-LICQ* with `ℬ_nsg^H(x)` holds at
`x` if any zero linear combination of the gradients of `eqCon`, active `ineqCon`, `vanishCon` on
`ℐ_{(+,0)}(x) ∪ ℐ_{(0,0)}(x)`, and `controlCon` on `ℐ_0^H(x)` forces `μ^G_{ij} = 0` for all
`(i, j) ∈ ℬ_nsg(x)`. -/
def HasPartialBVCLICQ [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) : Prop :=
  ∀ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
    (∀ l, l ∉ P.activeIneqSet x → μIneq l = 0) →
    (∀ i j, (i, j) ∉ P.indexSetPos0 x ∪ P.indexSet00 x → μG i j = 0) →
    (∀ i, i ∉ P.indexSet0H x → μH i = 0) →
    (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
      (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
      (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
      (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0 →
    ∀ p ∈ P.biActiveVC x (P.nonsingularBiActiveH x), μG p.1 p.2 = 0

theorem hasPartialBVCLICQ_def [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasPartialBVCLICQ x =
      (∀ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
        (∀ l, l ∉ P.activeIneqSet x → μIneq l = 0) →
        (∀ i j, (i, j) ∉ P.indexSetPos0 x ∪ P.indexSet00 x → μG i j = 0) →
        (∀ i, i ∉ P.indexSet0H x → μH i = 0) →
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
          (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
          (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0 →
        ∀ p ∈ P.biActiveVC x (P.nonsingularBiActiveH x), μG p.1 p.2 = 0) := by rfl

@[simp] theorem hasPartialBVCLICQ_iff [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) :
    P.HasPartialBVCLICQ x ↔
      ∀ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
        (∀ l, l ∉ P.activeIneqSet x → μIneq l = 0) →
        (∀ i j, (i, j) ∉ P.indexSetPos0 x ∪ P.indexSet00 x → μG i j = 0) →
        (∀ i, i ∉ P.indexSet0H x → μH i = 0) →
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
          (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
          (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ i, μH i • fderiv ℝ (P.controlCon i) x) = 0 →
        ∀ p ∈ P.biActiveVC x (P.nonsingularBiActiveH x), μG p.1 p.2 = 0 := by rfl

/-- Exact equivalence of `HasPartialBVCLICQ` with the verbatim three-block split sum over
`ℐ_{(0,-)}^H`, `ℐ_{(0,0)}^H`, and `ℐ_{(0,+)}^H` written in `doc_bvc.tex:722–731` (since each
`i ∈ ℐ_0^H(x)` has multiplicity `1`, `2`, or `3` across the three index sets over `ℝ`). -/
theorem hasPartialBVCLICQ_iff_split_sums [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    [DecidablePred (· ∈ P.activeIneqSet x)]
    [DecidablePred (· ∈ P.indexSetPos0 x)]
    [DecidablePred (· ∈ P.indexSet00 x)]
    [DecidablePred (· ∈ P.indexSet0NegH x)]
    [DecidablePred (· ∈ P.indexSet00H x)]
    [DecidablePred (· ∈ P.indexSet0PosH x)] :
    P.HasPartialBVCLICQ x ↔
      ∀ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
          (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
            μIneq l • fderiv ℝ (P.ineqCon l) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
            μH i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
            μH i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
            μH i • fderiv ℝ (P.controlCon i) x) = 0 →
        ∀ p ∈ P.biActiveVC x (P.nonsingularBiActiveH x), μG p.1 p.2 = 0 := by
  classical
  let mult : ιH → ℝ := fun i ↦
    (if i ∈ P.indexSet0NegH x then (1 : ℝ) else 0) +
      (if i ∈ P.indexSet00H x then (1 : ℝ) else 0) +
      (if i ∈ P.indexSet0PosH x then (1 : ℝ) else 0)
  have hmult_pos : ∀ i ∈ P.indexSet0H x, 0 < mult i := fun i hi ↦ by
    rcases (P.mem_indexSet0H_iff_or).1 hi with h00 | h0p | h0n <;>
      dsimp only [mult] <;> split_ifs <;> linarith
  have hmult_zero : ∀ i ∉ P.indexSet0H x, mult i = 0 := fun i hi ↦ by
    have h1 : i ∉ P.indexSet0NegH x := fun h ↦ hi ((P.mem_indexSet0H_iff_or).2 (Or.inr (Or.inr h)))
    have h2 : i ∉ P.indexSet00H x := fun h ↦ hi ((P.mem_indexSet0H_iff_or).2 (Or.inl h))
    have h3 : i ∉ P.indexSet0PosH x := fun h ↦ hi ((P.mem_indexSet0H_iff_or).2 (Or.inr (Or.inl h)))
    simp only [mult, h1, h2, h3, ↓reduceIte, add_zero]
  have hH_split : ∀ (v : ιH → StrongDual ℝ E) (f : ιH → ℝ),
      (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x), f i • v i) +
        (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x), f i • v i) +
        (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x), f i • v i) =
        ∑ i, (mult i * f i) • v i := fun v f ↦ by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [mult]
    split_ifs <;> simp only [add_mul, one_mul, zero_mul, add_zero, zero_add, add_smul, zero_smul]
  have hG_split : ∀ (w : ιH × ιG → StrongDual ℝ E) (g : ιH → ιG → ℝ),
      (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x), g p.1 p.2 • w p) +
        (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x), g p.1 p.2 • w p) =
        ∑ p : ιH × ιG,
          (if p ∈ P.indexSetPos0 x ∪ P.indexSet00 x then g p.1 p.2 else 0) • w p := fun w g ↦ by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : p ∈ P.indexSetPos0 x
    · have hp2 : p ∉ P.indexSet00 x := fun h ↦
        (P.mem_indexSetPos0_iff.1 hp1).1.ne' (P.mem_indexSet00_iff.1 h).1
      simp [hp1, hp2]
    · by_cases hp2 : p ∈ P.indexSet00 x
      · simp [hp1, hp2]
      · simp [hp1, hp2]
  constructor
  · intro hplicq μEq μIneq μG μH hsum p hp
    let μIneq' : ιIneq → ℝ := fun l ↦ if l ∈ P.activeIneqSet x then μIneq l else 0
    let μG' : ιH → ιG → ℝ := fun i j ↦
      if (i, j) ∈ P.indexSetPos0 x ∪ P.indexSet00 x then μG i j else 0
    let μH' : ιH → ℝ := fun i ↦ mult i * μH i
    have hsum' :
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
          (∑ l, μIneq' l • fderiv ℝ (P.ineqCon l) x) +
          (∑ p : ιH × ιG, μG' p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ i, μH' i • fderiv ℝ (P.controlCon i) x) = 0 := by
      have h1 : (∑ l, μIneq' l • fderiv ℝ (P.ineqCon l) x) =
          ∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
            μIneq l • fderiv ℝ (P.ineqCon l) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [μIneq']; split_ifs <;> simp
      have h2 : (∑ p : ιH × ιG, μG' p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) =
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) := by
        rw [hG_split]
      have h3 : (∑ i, μH' i • fderiv ℝ (P.controlCon i) x) =
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
            μH i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
            μH i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
            μH i • fderiv ℝ (P.controlCon i) x) :=
        (hH_split (fun i ↦ fderiv ℝ (P.controlCon i) x) μH).symm
      calc (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
            (∑ l, μIneq' l • fderiv ℝ (P.ineqCon l) x) +
            (∑ p : ιH × ιG, μG' p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
            (∑ i, μH' i • fderiv ℝ (P.controlCon i) x)
        _ = (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
              (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
                μIneq l • fderiv ℝ (P.ineqCon l) x) +
              (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
                μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
              (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
                μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
              (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
                μH i • fderiv ℝ (P.controlCon i) x) +
              (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
                μH i • fderiv ℝ (P.controlCon i) x) +
              (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
                μH i • fderiv ℝ (P.controlCon i) x) := by rw [h1, h2, h3]; abel
        _ = 0 := hsum
    have hzero := hplicq μEq μIneq' μG' μH'
      (fun l hl ↦ by simp only [μIneq', hl, ↓reduceIte])
      (fun i j hij ↦ by simp only [μG', hij, ↓reduceIte])
      (fun i hi ↦ by simp only [μH', hmult_zero i hi, zero_mul])
      hsum' p hp
    have hp_mem : p ∈ P.indexSetPos0 x ∪ P.indexSet00 x :=
      Or.inr (P.mem_biActiveVC_iff.1 hp).1
    simpa only [μG', hp_mem, ↓reduceIte] using hzero
  · intro hsplit μEq μIneq μG μH hIneq0 hG0 hH0 hsum p hp
    let μH' : ιH → ℝ := fun i ↦ if i ∈ P.indexSet0H x then μH i / mult i else 0
    have hsum' :
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
          (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
            μIneq l • fderiv ℝ (P.ineqCon l) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
            μH' i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
            μH' i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
            μH' i • fderiv ℝ (P.controlCon i) x) = 0 := by
      have h1 : (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
          μIneq l • fderiv ℝ (P.ineqCon l) x) = ∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with hl
        · rfl
        · rw [hIneq0 l hl, zero_smul]
      have h2 : (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
          μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
          (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
            μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) =
          ∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x := by
        rw [hG_split]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with hq
        · rfl
        · rw [hG0 q.1 q.2 hq, zero_smul]
      have h3 : (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
          μH' i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
            μH' i • fderiv ℝ (P.controlCon i) x) +
          (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
            μH' i • fderiv ℝ (P.controlCon i) x) =
          ∑ i, μH i • fderiv ℝ (P.controlCon i) x := by
        rw [add_assoc, ← add_assoc (∑ i ∈ Finset.univ.filter _, _)]
        rw [hH_split (fun i ↦ fderiv ℝ (P.controlCon i) x) μH']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ P.indexSet0H x
        · simp only [μH', hi, ↓reduceIte, mul_div_cancel₀ _ (hmult_pos i hi).ne']
        · rw [hmult_zero i hi, zero_mul, hH0 i hi]
      rw [← hsum]
      calc (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
            (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
              μIneq l • fderiv ℝ (P.ineqCon l) x) +
            (∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
              μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
            (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
              μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
            (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
              μH' i • fderiv ℝ (P.controlCon i) x) +
            (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
              μH' i • fderiv ℝ (P.controlCon i) x) +
            (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
              μH' i • fderiv ℝ (P.controlCon i) x)
        _ = ((∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
              (∑ l ∈ Finset.univ.filter (· ∈ P.activeIneqSet x),
                μIneq l • fderiv ℝ (P.ineqCon l) x)) +
            ((∑ p ∈ Finset.univ.filter (· ∈ P.indexSetPos0 x),
              μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
              (∑ p ∈ Finset.univ.filter (· ∈ P.indexSet00 x),
                μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x)) +
            ((∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0NegH x),
              μH' i • fderiv ℝ (P.controlCon i) x) +
              (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet00H x),
                μH' i • fderiv ℝ (P.controlCon i) x) +
              (∑ i ∈ Finset.univ.filter (· ∈ P.indexSet0PosH x),
                μH' i • fderiv ℝ (P.controlCon i) x)) := by abel
        _ = (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
              (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
              (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
              (∑ i, μH i • fderiv ℝ (P.controlCon i) x) := by rw [h1, h2, h3]
    exact hsplit μEq μIneq μG μH' hsum' p hp

private lemma sum_subtype_eq_sum_of_support {α : Type*} [Fintype α] (S : Set α)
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

/-- **Lemma 11** (`vanishing: lem: BVC-LICQ implies P-LICQ`): `BVC-LICQ` at `x` implies partial
`BVC-LICQ` with `ℬ_nsg^H(x)`. -/
theorem HasBVCLICQ.hasPartialBVCLICQ [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E} (hlicq : P.HasBVCLICQ x) :
    P.HasPartialBVCLICQ x := by
  classical
  rw [hasPartialBVCLICQ_iff]
  intro μEq μIneq μG μH hIneq0 hG0 hH0 hsum p hp
  let c : (ιEq ⊕ {l : ιIneq // l ∈ P.activeIneqSet x} ⊕ {i : ιH // i ∈ P.indexSet0H x} ⊕
      {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x}) → ℝ :=
    Sum.elim μEq (Sum.elim (fun l ↦ μIneq l.1)
      (Sum.elim (fun i ↦ μH i.1) (fun p ↦ μG p.1.1 p.1.2)))
  have hlin : ∑ s, c s •
      (Sum.elim (fun k : ιEq ↦ fderiv ℝ (P.eqCon k) x)
        (Sum.elim (fun l : {l : ιIneq // l ∈ P.activeIneqSet x} ↦ fderiv ℝ (P.ineqCon l.1) x)
          (Sum.elim (fun i : {i : ιH // i ∈ P.indexSet0H x} ↦ fderiv ℝ (P.controlCon i.1) x)
            (fun p : {p : ιH × ιG // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x} ↦
              fderiv ℝ (P.vanishCon p.1.1 p.1.2) x)))) s = 0 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, c]
    rw [sum_subtype_eq_sum_of_support (P.activeIneqSet x) μIneq (fun l ↦ fderiv ℝ (P.ineqCon l) x)
        hIneq0,
      sum_subtype_eq_sum_of_support (P.indexSet0H x) μH (fun i ↦ fderiv ℝ (P.controlCon i) x) hH0,
      sum_subtype_eq_sum_of_support (P.indexSet00 x ∪ P.indexSetPos0 x)
        (fun p ↦ μG p.1 p.2) (fun p ↦ fderiv ℝ (P.vanishCon p.1 p.2) x)
        (fun q hq ↦ hG0 q.1 q.2 fun h ↦ hq (h.elim Or.inr Or.inl))]
    rw [← hsum]; abel
  have hc0 := Fintype.linearIndependent_iff.1 ((P.hasBVCLICQ_iff x).1 hlicq) c hlin
  have hp_mem : p ∈ P.indexSet00 x ∪ P.indexSetPos0 x := Or.inl (P.mem_biActiveVC_iff.1 hp).1
  exact hc0 (Sum.inr (Sum.inr (Sum.inr ⟨p, hp_mem⟩)))

end PartialBVCLICQ

/-! ### 4. Theorem 12 and Corollary 13 (`vanishing: thm: BVC-GCQ+partialLICQ`, Corollary 13) -/

section GuignardDerivation

variable {E ιEq ιIneq ιH ιG : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev SubNLPActiveIdx (ιEq ιIneq ιH ιG : Type*) :=
  (ιEq ⊕ ιEq) ⊕ ιIneq ⊕ ιH ⊕ (ιH ⊕ ιH) ⊕ (ιH × ιG)

private noncomputable def subNLPActiveDuals (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E)
    (Bpos Bzero : Set ιH)
    [DecidablePred (· ∈ P.activeIneqSet x)]
    [DecidablePred (· ∈ P.indexSet0PosH x ∪ Bpos)]
    [DecidablePred (· ∈ P.indexSet0NegH x ∪ Bzero)]
    [DecidablePred (· ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos)] :
    SubNLPActiveIdx ιEq ιIneq ιH ιG → StrongDual ℝ E
  | Sum.inl (Sum.inl k) => fderiv ℝ (P.eqCon k) x
  | Sum.inl (Sum.inr k) => -fderiv ℝ (P.eqCon k) x
  | Sum.inr (Sum.inl l) => if l ∈ P.activeIneqSet x then fderiv ℝ (P.ineqCon l) x else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      if i ∈ P.indexSet0PosH x ∪ Bpos then fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) =>
      if i ∈ P.indexSet0NegH x ∪ Bzero then fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) =>
      if i ∈ P.indexSet0NegH x ∪ Bzero then -fderiv ℝ (P.controlCon i) x else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) =>
      if p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos then fderiv ℝ (P.vanishCon p.1 p.2) x else 0

private lemma forall_subNLPActiveDuals_nonneg_iff
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) (x : E) (Bpos Bzero : Set ιH) (d : E)
    [DecidablePred (· ∈ P.activeIneqSet x)]
    [DecidablePred (· ∈ P.indexSet0PosH x ∪ Bpos)]
    [DecidablePred (· ∈ P.indexSet0NegH x ∪ Bzero)]
    [DecidablePred (· ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos)] :
    (∀ a : SubNLPActiveIdx ιEq ιIneq ιH ιG, 0 ≤ subNLPActiveDuals P x Bpos Bzero a d) ↔
      d ∈ P.subNLPLinearizedCone x Bpos Bzero := by
  rw [P.mem_subNLPLinearizedCone_iff, P.mem_superLinearizedCone_iff]
  constructor
  · intro ha
    have hneg : ∀ i ∈ P.indexSet0NegH x ∪ Bzero, fderiv ℝ (P.controlCon i) x d = 0 := by
      intro i hi
      have h1 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))))
      have h2 := ha (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))
      simp only [subNLPActiveDuals, hi, ↓reduceIte, neg_apply] at h1 h2
      linarith
    have hpos : ∀ i ∈ P.indexSet0PosH x ∪ Bpos, 0 ≤ fderiv ℝ (P.controlCon i) x d := by
      intro i hi
      simpa [subNLPActiveDuals, hi] using ha (Sum.inr (Sum.inr (Sum.inl i)))
    have hG : ∀ p ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos,
        0 ≤ fderiv ℝ (P.vanishCon p.1 p.2) x d := by
      intro p hp
      simpa [subNLPActiveDuals, hp] using ha (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))
    refine ⟨⟨fun k ↦ ?_, fun l hl ↦ ?_, fun i hi ↦ hneg i (Or.inl hi),
        fun i hi ↦ hpos i (Or.inl hi), fun p hp ↦ hG p (Or.inl hp)⟩,
      fun i hi ↦ hpos i (Or.inr hi), fun p hp ↦ hG p (Or.inr hp), fun i hi ↦ hneg i (Or.inr hi)⟩
    · have h1 := ha (Sum.inl (Sum.inl k))
      have h2 := ha (Sum.inl (Sum.inr k))
      dsimp only [subNLPActiveDuals] at h1 h2
      change 0 ≤ -(fderiv ℝ (P.eqCon k) x d) at h2
      linarith
    · simpa [subNLPActiveDuals, hl] using ha (Sum.inr (Sum.inl l))
  · rintro ⟨⟨hEq, hIneq, h0Neg, h0Pos, hPos0⟩, hBpos, hBposVC, hBzero⟩ a
    rcases a with (k | k) | l | i | (i | i) | p <;> dsimp only [subNLPActiveDuals]
    · rw [hEq k]
    · change 0 ≤ -(fderiv ℝ (P.eqCon k) x d); rw [hEq k, neg_zero]
    · split_ifs with h <;> [exact hIneq l h; exact le_rfl]
    · split_ifs with h
      · exact h.elim (h0Pos i) (hBpos i)
      · exact le_rfl
    · split_ifs with h
      · rw [h.elim (h0Neg i) (hBzero i)]
      · exact le_rfl
    · split_ifs with h
      · change 0 ≤ -(fderiv ℝ (P.controlCon i) x d)
        rw [h.elim (h0Neg i) (hBzero i), neg_zero]
      · exact le_rfl
    · split_ifs with h
      · exact h.elim (hPos0 p) (hBposVC p)
      · exact le_rfl

private lemma exists_subNLP_polarCone_multipliers
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x v : E} {Bpos Bzero : Set ιH}
    (hpart : P.IsBiActivePartition x Bpos Bzero)
    (hv : v ∈ Optimization.polarCone (P.subNLPLinearizedCone x Bpos Bzero)) :
    ∃ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
      (∀ l, l ∉ P.activeIneqSet x → μIneq l = 0) ∧
      (∀ l, 0 ≤ μIneq l) ∧
      (∀ i j, (i, j) ∉ P.indexSetPos0 x ∪ P.biActiveVC x Bpos → μG i j = 0) ∧
      (∀ i j, 0 ≤ μG i j) ∧
      (∀ i, i ∉ P.indexSet0H x → μH i = 0) ∧
      (∀ i, i ∉ P.indexSet0NegH x ∪ Bzero → 0 ≤ μH i) ∧
      -(innerSL ℝ v) =
        (∑ k, μEq k • fderiv ℝ (P.eqCon k) x) +
        (∑ l, μIneq l • fderiv ℝ (P.ineqCon l) x) +
        (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
        (∑ i, μH i • fderiv ℝ (P.controlCon i) x) := by
  classical
  have hpart' := (P.isBiActivePartition_iff x Bpos Bzero).1 hpart
  have hnonneg : ∀ d : E,
      (∀ a : SubNLPActiveIdx ιEq ιIneq ιH ιG, 0 ≤ subNLPActiveDuals P x Bpos Bzero a d) →
      0 ≤ (-(innerSL ℝ v)) d := fun d hd ↦ by
    have hd_sub := (forall_subNLPActiveDuals_nonneg_iff P x Bpos Bzero d).1 hd
    have hle : ⟪v, d⟫_ℝ ≤ 0 := (Optimization.mem_polarCone_iff.1 hv) d hd_sub
    change -(innerSL ℝ v d) ≥ 0
    rw [coe_innerSL_apply]
    linarith
  obtain ⟨c, hc, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
    (subNLPActiveDuals P x Bpos Bzero) (-(innerSL ℝ v)) hnonneg
  let μEq : ιEq → ℝ := fun k ↦ c (Sum.inl (Sum.inl k)) - c (Sum.inl (Sum.inr k))
  let μIneq : ιIneq → ℝ := fun l ↦
    if l ∈ P.activeIneqSet x then c (Sum.inr (Sum.inl l)) else 0
  let μG : ιH → ιG → ℝ := fun i j ↦
    if (i, j) ∈ P.indexSetPos0 x ∪ P.biActiveVC x Bpos then
      c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))
    else 0
  let μH : ιH → ℝ := fun i ↦
    (if i ∈ P.indexSet0PosH x ∪ Bpos then c (Sum.inr (Sum.inr (Sum.inl i))) else 0) +
      (if i ∈ P.indexSet0NegH x ∪ Bzero then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) -
          c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))))
      else 0)
  refine ⟨μEq, μIneq, μG, μH, fun l hl ↦ by simp only [μIneq, hl, ↓reduceIte], fun l ↦ ?_,
    fun i j hij ↦ by simp only [μG, hij, ↓reduceIte], fun i j ↦ ?_, fun i hi ↦ ?_, fun i hnot ↦ ?_,
    ?_⟩
  · dsimp only [μIneq]; split_ifs <;> [exact hc _; exact le_rfl]
  · dsimp only [μG]; split_ifs <;> [exact hc _; exact le_rfl]
  · have h1 : i ∉ P.indexSet0PosH x ∪ Bpos := by
      rintro (h | h)
      · exact hi ((P.mem_indexSet0H_iff_or).2 (Or.inr (Or.inl h)))
      · have hi00 : i ∈ P.indexSet00H x := by rw [← hpart'.2]; exact Or.inl h
        exact hi ((P.mem_indexSet0H_iff_or).2 (Or.inl hi00))
    have h2 : i ∉ P.indexSet0NegH x ∪ Bzero := by
      rintro (h | h)
      · exact hi ((P.mem_indexSet0H_iff_or).2 (Or.inr (Or.inr h)))
      · have hi00 : i ∈ P.indexSet00H x := by rw [← hpart'.2]; exact Or.inr h
        exact hi ((P.mem_indexSet0H_iff_or).2 (Or.inl hi00))
    simp only [μH, h1, h2, ↓reduceIte, add_zero]
  · simp only [μH, hnot, ↓reduceIte, add_zero]
    split_ifs <;> [exact hc _; exact le_rfl]
  · have hEq : (∑ k : ιEq, μEq k • fderiv ℝ (P.eqCon k) x) =
        ∑ k : ιEq,
          (c (Sum.inl (Sum.inl k)) • subNLPActiveDuals P x Bpos Bzero (Sum.inl (Sum.inl k)) +
          c (Sum.inl (Sum.inr k)) • subNLPActiveDuals P x Bpos Bzero (Sum.inl (Sum.inr k))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [μEq, subNLPActiveDuals]; rw [sub_smul, smul_neg, sub_eq_add_neg]
    have hIneq : (∑ l : ιIneq, μIneq l • fderiv ℝ (P.ineqCon l) x) =
        ∑ l : ιIneq,
          c (Sum.inr (Sum.inl l)) • subNLPActiveDuals P x Bpos Bzero (Sum.inr (Sum.inl l)) :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [μIneq, subNLPActiveDuals]; split_ifs <;> simp
    have hH : (∑ i : ιH, μH i • fderiv ℝ (P.controlCon i) x) =
        ∑ i : ιH, (c (Sum.inr (Sum.inr (Sum.inl i))) •
          subNLPActiveDuals P x Bpos Bzero (Sum.inr (Sum.inr (Sum.inl i))) +
        (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) •
          subNLPActiveDuals P x Bpos Bzero (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))) +
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))) •
          subNLPActiveDuals P x Bpos Bzero (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [μH, subNLPActiveDuals]
        rw [add_smul]
        congr 1
        · split_ifs <;> simp
        · by_cases hi : i ∈ P.indexSet0NegH x ∪ Bzero
          · simp only [hi, ↓reduceIte]
            rw [sub_smul, smul_neg, sub_eq_add_neg]
          · simp only [hi, ↓reduceIte, zero_smul, smul_zero, add_zero]
    have hG : (∑ p : ιH × ιG, μG p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) =
        ∑ p : ιH × ιG, c (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) •
          subNLPActiveDuals P x Bpos Bzero (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) :=
      Finset.sum_congr rfl fun p _ ↦ by
        dsimp only [μG, subNLPActiveDuals]; split_ifs <;> simp
    rw [← hcsum, hEq, hIneq, hH, hG]
    simp only [Finset.sum_add_distrib, Fintype.sum_sum_type]
    abel

/-- **Theorem 12** (`vanishing: thm: BVC-GCQ+partialLICQ`): if `BVC-GCQ` and partial `BVC-LICQ`
hold at a differentiable feasible point `x`, then standard Guignard CQ (`P.HasGCQ x`) holds at `x`.
-/
theorem HasBVCGCQ.hasGCQ [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hbvc : P.HasBVCGCQ x) (hplicq : P.HasPartialBVCLICQ x)
    (hEq : ∀ k, DifferentiableAt ℝ (P.eqCon k) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hH : ∀ i, DifferentiableAt ℝ (P.controlCon i) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasGCQ x := by
  rcases (P.hasBVCGCQ_iff x).1 hbvc with ⟨hx, hpol⟩
  refine (P.hasGCQ_iff x).2 ⟨hx, Subset.antisymm ?_
    (Optimization.polarCone_antitone (P.tangentConeAt_feasibleSet_subset_mpbvcLinearizedCone
      hx hEq hIneq hH hG))⟩
  intro v hv
  have hv_bvc : v ∈ Optimization.polarCone (P.bvcLinearizedCone x) := by rwa [← hpol]
  have hv_part : ∀ (Bpos Bzero : Set ιH), P.IsBiActivePartition x Bpos Bzero →
      v ∈ Optimization.polarCone (P.subNLPLinearizedCone x Bpos Bzero) := fun Bpos Bzero hpart ↦
    Optimization.polarCone_antitone (by
      rw [P.bvcLinearizedCone_eq_iUnion_subNLP]
      exact Set.subset_iUnion_of_subset Bpos
        (Set.subset_iUnion_of_subset Bzero (Set.subset_iUnion_of_subset hpart Subset.rfl))) hv_bvc
  let Bnsg := P.nonsingularBiActiveH x
  let Bsg := P.singularBiActiveH x
  have hpart1 := P.isBiActivePartition_nonsingularBiActiveH x
  have hpart2 := P.isBiActivePartition_singularBiActiveH x
  obtain ⟨μEq₁, μIneq₁, μG₁, μH₁, hIneq₁0, hIneq₁nn, hG₁0, hG₁nn, hH₁0, hH₁nn, hrep₁⟩ :=
    exists_subNLP_polarCone_multipliers P hpart1 (hv_part Bnsg Bsg hpart1)
  obtain ⟨μEq₂, μIneq₂, μG₂, μH₂, hIneq₂0, _, hG₂0, _, hH₂0, _, hrep₂⟩ :=
    exists_subNLP_polarCone_multipliers P hpart2 (hv_part Bsg Bnsg hpart2)
  have hdiff :
      (∑ k, (μEq₁ k - μEq₂ k) • fderiv ℝ (P.eqCon k) x) +
        (∑ l, (μIneq₁ l - μIneq₂ l) • fderiv ℝ (P.ineqCon l) x) +
        (∑ p : ιH × ιG, (μG₁ p.1 p.2 - μG₂ p.1 p.2) • fderiv ℝ (P.vanishCon p.1 p.2) x) +
        (∑ i, (μH₁ i - μH₂ i) • fderiv ℝ (P.controlCon i) x) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    have hsub : ((∑ k, μEq₁ k • fderiv ℝ (P.eqCon k) x) +
        (∑ l, μIneq₁ l • fderiv ℝ (P.ineqCon l) x) +
        (∑ p : ιH × ιG, μG₁ p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
        (∑ i, μH₁ i • fderiv ℝ (P.controlCon i) x)) -
      ((∑ k, μEq₂ k • fderiv ℝ (P.eqCon k) x) +
        (∑ l, μIneq₂ l • fderiv ℝ (P.ineqCon l) x) +
        (∑ p : ιH × ιG, μG₂ p.1 p.2 • fderiv ℝ (P.vanishCon p.1 p.2) x) +
        (∑ i, μH₂ i • fderiv ℝ (P.controlCon i) x)) = 0 := by
      rw [← hrep₁, ← hrep₂, sub_self]
    rw [← hsub]; abel
  have hG_diff_zero := (P.hasPartialBVCLICQ_iff x).1 hplicq
    (fun k ↦ μEq₁ k - μEq₂ k) (fun l ↦ μIneq₁ l - μIneq₂ l)
    (fun i j ↦ μG₁ i j - μG₂ i j) (fun i ↦ μH₁ i - μH₂ i)
    (fun l hl ↦ by rw [hIneq₁0 l hl, hIneq₂0 l hl, sub_self])
    (fun i j hij ↦ by
      have hij1 : (i, j) ∉ P.indexSetPos0 x ∪ P.biActiveVC x Bnsg := fun h ↦
        hij (h.elim Or.inl fun hbv ↦ Or.inr (P.mem_biActiveVC_iff.1 hbv).1)
      have hij2 : (i, j) ∉ P.indexSetPos0 x ∪ P.biActiveVC x Bsg := fun h ↦
        hij (h.elim Or.inl fun hbv ↦ Or.inr (P.mem_biActiveVC_iff.1 hbv).1)
      rw [hG₁0 i j hij1, hG₂0 i j hij2, sub_self])
    (fun i hi ↦ by rw [hH₁0 i hi, hH₂0 i hi, sub_self])
    hdiff
  have hG₁_nsg0 : ∀ p ∈ P.biActiveVC x Bnsg, μG₁ p.1 p.2 = 0 := by
    intro p hp
    have hnot2 : p ∉ P.indexSetPos0 x ∪ P.biActiveVC x Bsg := by
      have hp' := P.mem_biActiveVC_iff.1 hp
      rintro (hp0 | hbv2)
      · exact (P.mem_indexSetPos0_iff.1 hp0).1.ne' (P.mem_indexSet00_iff.1 hp'.1).1
      · have hdisj := ((P.isBiActivePartition_iff x Bnsg Bsg).1 hpart1).1
        exact Set.disjoint_left.1 hdisj hp'.2 (P.mem_biActiveVC_iff.1 hbv2).2
    have h2 : μG₂ p.1 p.2 = 0 := hG₂0 p.1 p.2 hnot2
    linarith [hG_diff_zero p hp]
  rw [← P.singularLinearizedCone_eq_mpbvcLinearizedCone x, Optimization.mem_polarCone_iff]
  intro d hd
  rw [mem_singularLinearizedCone_iff, mem_superLinearizedCone_iff] at hd
  rcases hd with ⟨⟨hdEq, hdIneq, hd0Neg, hd0Pos, hdPos0⟩, hdsg, hdnsg⟩
  have heval := congr_arg (fun L : StrongDual ℝ E ↦ L d) hrep₁
  simp only [neg_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, coe_innerSL_apply] at heval
  have hsum_nn :
      0 ≤ (∑ k, μEq₁ k * fderiv ℝ (P.eqCon k) x d) +
        (∑ l, μIneq₁ l * fderiv ℝ (P.ineqCon l) x d) +
        (∑ p : ιH × ιG, μG₁ p.1 p.2 * fderiv ℝ (P.vanishCon p.1 p.2) x d) +
        (∑ i, μH₁ i * fderiv ℝ (P.controlCon i) x d) := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · rw [Finset.sum_eq_zero fun k _ ↦ by rw [hdEq k, mul_zero]]
    · refine Finset.sum_nonneg fun l _ ↦ ?_
      by_cases hl : l ∈ P.activeIneqSet x
      · exact mul_nonneg (hIneq₁nn l) (hdIneq l hl)
      · rw [hIneq₁0 l hl, zero_mul]
    · refine Finset.sum_nonneg fun p _ ↦ ?_
      by_cases hp : p ∈ P.indexSetPos0 x
      · exact mul_nonneg (hG₁nn p.1 p.2) (hdPos0 p hp)
      · by_cases hbv : p ∈ P.biActiveVC x Bnsg
        · rw [hG₁_nsg0 p hbv, zero_mul]
        · rw [hG₁0 p.1 p.2 (fun h ↦ h.elim hp hbv), zero_mul]
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases hi : i ∈ P.indexSet0H x
      · by_cases hnot : i ∈ P.indexSet0NegH x ∪ Bsg
        · have hH0 : fderiv ℝ (P.controlCon i) x d = 0 :=
            hnot.elim (hd0Neg i) (hdsg i)
          rw [hH0, mul_zero]
        · have hi_pos : i ∈ P.indexSet0PosH x ∪ Bnsg := by
            rcases (P.mem_indexSet0H_iff_or).1 hi with hi00 | hi0p | hi0n
            · have hpart' := ((P.isBiActivePartition_iff x Bnsg Bsg).1 hpart1).2
              rw [← hpart'] at hi00
              exact Or.inr (hi00.resolve_right fun h ↦ hnot (Or.inr h))
            · exact Or.inl hi0p
            · exact absurd (Or.inl hi0n) hnot
          exact mul_nonneg (hH₁nn i hnot) (hi_pos.elim (hd0Pos i) (hdnsg i))
      · rw [hH₁0 i hi, zero_mul]
  linarith

/-- Combining Theorem 10, Lemma 11, and Theorem 12: `BVC-LICQ` at a feasible point `x` implies
standard Guignard CQ (`P.HasGCQ x`) (`doc_bvc.tex:814–817`). -/
theorem HasBVCLICQ.hasGCQ [CompleteSpace E]
    [Finite ιEq] [Finite ιIneq] [Finite ιH] [Finite ιG] [Nonempty ιG]
    {P : BlockVanishingProgram E ιEq ιIneq ιH ιG} {x : E}
    (hlicq : P.HasBVCLICQ x) (hx : P.IsFeasible x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasGCQ x := by
  cases nonempty_fintype ιEq
  cases nonempty_fintype ιIneq
  cases nonempty_fintype ιH
  cases nonempty_fintype ιG
  exact (hlicq.hasBVCACQ_hasBVCGCQ_and_unique_multipliers hx hEq hH hIneq hG).2.1.hasGCQ
    hlicq.hasPartialBVCLICQ
    (fun k ↦ (hEq k).differentiableAt) hIneq (fun i ↦ (hH i).differentiableAt) hG

/-- **Corollary 13** (`vanishing: cor: BVC-LICQ implies strong stat`): if `x` is a locally optimal
feasible point where `BVC-LICQ` holds, then `x` is strongly stationary for `(MPBVC)`. -/
theorem exists_isStronglyStationary_of_isLocalMinOn_hasBVCLICQ [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hlicq : P.HasBVCLICQ x) (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    ∃ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
      P.IsStronglyStationary x μEq μIneq μG μH :=
  P.exists_isStronglyStationary_of_isLocalMinOn_hasGCQ
    (hlicq.hasGCQ hx hEq hH hIneq hG) hmin hObj

/-- Combined consequence of Theorem 12, Corollary 13, Theorem 10, and Theorem 3: under `BVC-LICQ` at
a locally optimal feasible point `x`, `P.HasGCQ x` holds, there exist unique strong-stationarity
multipliers, and `x` is a classical KKT point of `P.toNonlinearProgram` (`doc_bvc.tex:814–817`). -/
theorem existsUnique_isStronglyStationary_and_isKKTPoint_of_isLocalMinOn_hasBVCLICQ
    [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq] [Fintype ιH] [Fintype ιG] [Nonempty ιG]
    (P : BlockVanishingProgram E ιEq ιIneq ιH ιG) {x : E}
    (hlicq : P.HasBVCLICQ x) (hx : P.IsFeasible x)
    (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ k, HasStrictFDerivAt (P.eqCon k) (fderiv ℝ (P.eqCon k) x) x)
    (hH : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineqCon l) x)
    (hG : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x) :
    P.HasGCQ x ∧
      (∃ (μEq : ιEq → ℝ) (μIneq : ιIneq → ℝ) (μG : ιH → ιG → ℝ) (μH : ιH → ℝ),
        P.IsStronglyStationary x μEq μIneq μG μH ∧
          ∀ μEq' μIneq' μG' μH', P.IsStronglyStationary x μEq' μIneq' μG' μH' →
            μEq' = μEq ∧ μIneq' = μIneq ∧ μG' = μG ∧ μH' = μH) ∧
      (∃ μ lam, P.toNonlinearProgram.IsKKTPoint x μ lam) := by
  have hgcq : P.HasGCQ x := hlicq.hasGCQ hx hEq hH hIneq hG
  obtain ⟨μEq, μIneq, μG, μH, hss⟩ :=
    P.exists_isStronglyStationary_of_isLocalMinOn_hasGCQ hgcq hmin hObj
  have hkkt := (P.exists_isKKTPoint_iff_exists_isStronglyStationary
    (fun i ↦ (hH i).differentiableAt) hG).2 ⟨μEq, μIneq, μG, μH, hss⟩
  exact ⟨hgcq, ⟨μEq, μIneq, μG, μH, hss, fun _ _ _ _ h' ↦
    h'.unique_multipliers_of_hasBVCLICQ hlicq hss⟩, hkkt⟩

end GuignardDerivation

/-! ### 5. Bi-Active Non-Vacuity Witness (`EuclideanSpace ℝ (Fin 2)`) -/

section NonVacuityWitness

/-- Concrete bi-active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`nH = 1`, `nG = 2`):
at `x = 0`, `(0, 0)` is bi-active (`indexSet00`) with `(0 : Fin 1) ∈ nonsingularBiActiveH`,
`x` is a global minimum on `P.feasibleSet`, `HasBVCLICQ`, `HasBVCMFCQ`, `HasBVCACQ`, `HasBVCGCQ`,
`HasPartialBVCLICQ`, `HasGCQ`, strong stationarity (with unique multipliers), and classical KKT
stationarity all hold, while standard NLP `toNonlinearProgram.HasLICQ` fails. -/
theorem exists_biactive_hasBVCLICQ_hasGCQ_and_isStronglyStationary_fin2 :
    ∃ (P : BlockVanishingProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2))
      (μEq : Fin 0 → ℝ) (μIneq : Fin 0 → ℝ) (μG : Fin 1 → Fin 2 → ℝ) (μH : Fin 1 → ℝ),
      P.IsFeasible x ∧ (0, (0 : Fin 2)) ∈ P.indexSet00 x ∧
        (0 : Fin 1) ∈ P.nonsingularBiActiveH x ∧ IsMinOn P.obj P.feasibleSet x ∧
        P.HasBVCLICQ x ∧ P.HasBVCMFCQ x ∧ P.HasBVCACQ x ∧ P.HasBVCGCQ x ∧
        P.HasPartialBVCLICQ x ∧ P.HasGCQ x ∧ ¬ P.toNonlinearProgram.HasLICQ x ∧
        P.IsStronglyStationary x μEq μIneq μG μH ∧
        ∃ μ lam, P.toNonlinearProgram.IsKKTPoint x μ lam := by
  classical
  let P : BlockVanishingProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 0) (Fin 1) (Fin 2) :=
    { obj := fun z ↦ z 0
      eqCon := Fin.elim0
      ineqCon := Fin.elim0
      controlCon := fun _ z ↦ z 0
      vanishCon := fun _ j z ↦ if j = 0 then z 1 else z 1 + 1 }
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hx : P.IsFeasible x := by
    rw [P.isFeasible_iff]
    refine ⟨fun k ↦ Fin.elim0 k, fun l ↦ Fin.elim0 l, fun _ ↦ by simp [P, x],
      fun _ j ↦ by simp [P, x]⟩
  have hbi : (0, (0 : Fin 2)) ∈ P.indexSet00 x := by simp [P, x]
  have hi0 : (0 : Fin 1) ∈ P.indexSet0H x := (P.mem_indexSet0H_iff).2 ⟨0, by simp [P, x]⟩
  have hObj_diff : DifferentiableAt ℝ P.obj x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hH_strict : ∀ i, HasStrictFDerivAt (P.controlCon i) (fderiv ℝ (P.controlCon i) x) x :=
    fun _ ↦ by
      have hp : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasStrictFDerivAt
      rw [hp.hasFDerivAt.fderiv]
      exact hp
  have hG_diff : ∀ i j, DifferentiableAt ℝ (P.vanishCon i j) x := fun _ j ↦ by
    fin_cases j
    · simpa [P] using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    · simpa [P] using ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).add_const 1
  have hlin_H : fderiv ℝ (P.controlCon 0) x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
  have hlin_G0 : fderiv ℝ (P.vanishCon 0 0) x = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) x = _
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv
  have hnsg : (0 : Fin 1) ∈ P.nonsingularBiActiveH x := by
    rw [P.mem_nonsingularBiActiveH_iff, P.mem_indexSet00H_iff]
    refine ⟨⟨0, by simp [P, x]⟩, EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · rw [P.mem_mpbvcLinearizedCone_iff]
      refine ⟨fun k ↦ Fin.elim0 k, fun l _ ↦ Fin.elim0 l,
        fun i hi ↦ by
          rw [P.mem_indexSet0NegH_iff] at hi
          rcases hi with ⟨j, _, hj⟩
          fin_cases j <;> simp [P, x] at hj; norm_num at hj,
        fun i _ ↦ ?_,
        fun p hp ↦ by
          rw [P.mem_indexSetPos0_iff] at hp
          simp [P, x] at hp⟩
      fin_cases i
      rw [hlin_H]
      simp [EuclideanSpace.proj]
    · rw [hlin_H]
      simp [EuclideanSpace.proj]
  have hmin : IsMinOn P.obj P.feasibleSet x := fun z hz ↦ by
    have h0 : 0 ≤ P.controlCon 0 z :=
      ((P.isFeasible_iff z).1 ((P.mem_feasibleSet_iff).1 hz)).2.2.1 0
    simpa [P, x] using h0
  have hlicq : P.HasBVCLICQ x := by
    rw [P.hasBVCLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc s
    have h_no_Pos0 : ∀ i j, (i, j) ∉ P.indexSetPos0 x := fun i j hp ↦ by
      have hp' := (P.mem_indexSetPos0_iff.1 hp).1
      simp [P, x] at hp'
    have h_active00 : ∀ p ∈ P.indexSet00 x ∪ P.indexSetPos0 x, p = (0, (0 : Fin 2)) := by
      rintro ⟨i, j⟩ (h00 | hp0)
      · fin_cases i; fin_cases j
        · rfl
        · have h0 := (P.mem_indexSet00_iff.1 h00).2
          simp [P, x] at h0
      · exact (h_no_Pos0 i j hp0).elim
    have hsum_eq :
        c (Sum.inr (Sum.inr (Sum.inl ⟨0, hi0⟩))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          c (Sum.inr (Sum.inr (Sum.inr ⟨(0, 0), Or.inl hbi⟩))) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) = 0 := by
      have htermH : (∑ i : {i : Fin 1 // i ∈ P.indexSet0H x},
          c (Sum.inr (Sum.inr (Sum.inl i))) • fderiv ℝ (P.controlCon i.1) x) =
          c (Sum.inr (Sum.inr (Sum.inl ⟨0, hi0⟩))) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
        rw [Finset.sum_eq_single ⟨0, hi0⟩]
        · rw [hlin_H]
        · rintro ⟨i, hi⟩ _ hne
          fin_cases i
          exact (hne rfl).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have htermG : (∑ p : {p : Fin 1 × Fin 2 // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x},
          c (Sum.inr (Sum.inr (Sum.inr p))) • fderiv ℝ (P.vanishCon p.1.1 p.1.2) x) =
          c (Sum.inr (Sum.inr (Sum.inr ⟨(0, 0), Or.inl hbi⟩))) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
        rw [Finset.sum_eq_single ⟨(0, 0), Or.inl hbi⟩]
        · rw [hlin_G0]
        · rintro ⟨p, hp⟩ _ hne
          exfalso; apply hne; exact Subtype.ext (h_active00 p hp)
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
      simp only [Sum.elim_inl, Sum.elim_inr] at hc
      have h0_eq : (∑ k : Fin 0, c (Sum.inl k) • fderiv ℝ (P.eqCon k) x) = 0 :=
        Fintype.sum_empty _
      have h0_in : (∑ l : {l : Fin 0 // l ∈ P.activeIneqSet x},
          c (Sum.inr (Sum.inl l)) • fderiv ℝ (P.ineqCon l.1) x) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Fin.elim0 l.1
      rw [h0_eq, h0_in, htermH, htermG, zero_add, zero_add] at hc
      exact hc
    have hcH : c (Sum.inr (Sum.inr (Sum.inl ⟨0, hi0⟩))) = 0 := by
      have he := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L (EuclideanSpace.single 0 (1 : ℝ))) hsum_eq
      simpa [EuclideanSpace.proj] using he
    have hcG : c (Sum.inr (Sum.inr (Sum.inr ⟨(0, 0), Or.inl hbi⟩))) = 0 := by
      have he := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L (EuclideanSpace.single 1 (1 : ℝ))) hsum_eq
      simpa [EuclideanSpace.proj] using he
    rcases s with k | ⟨l, _⟩ | ⟨i, hi⟩ | ⟨p, hp⟩
    · exact Fin.elim0 k
    · exact Fin.elim0 l
    · fin_cases i; exact hcH
    · have heq : (⟨p, hp⟩ : {p : Fin 1 × Fin 2 // p ∈ P.indexSet00 x ∪ P.indexSetPos0 x}) =
          ⟨(0, 0), Or.inl hbi⟩ := Subtype.ext (h_active00 p hp)
      rw [heq]; exact hcG
  have h5 := hlicq.hasBVCACQ_hasBVCGCQ_and_unique_multipliers hx
    (fun k ↦ Fin.elim0 k) hH_strict (fun l ↦ Fin.elim0 l) hG_diff
  have hno_nlp_licq : ¬ P.toNonlinearProgram.HasLICQ x := by
    intro hnlp
    rw [Optimization.NonlinearProgram.hasLICQ_iff, Fintype.linearIndependent_iff] at hnlp
    let idx0 : {j // P.toNonlinearProgram.ineqCon j x = 0} :=
      ⟨Sum.inr (Sum.inr (0, 0)), by simp [P, x]⟩
    have hprod0 : fderiv ℝ (P.toNonlinearProgram.ineqCon idx0.1) x = 0 := by
      have hp := ((hG_diff 0 0).hasFDerivAt.fun_mul
        ((hH_strict 0).differentiableAt).hasFDerivAt).fderiv
      dsimp only [idx0]
      rw [P.toNonlinearProgram_ineqCon_inr_inr, hp]
      simp [P, x]
    let d : (Fin 0 ⊕ {j // P.toNonlinearProgram.ineqCon j x = 0}) → ℝ :=
      Sum.elim Fin.elim0 fun j ↦ if j = idx0 then 1 else 0
    have hd0 := hnlp d (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, d]
      rw [Fintype.sum_empty, zero_add, Finset.sum_eq_single idx0]
      · simp [hprod0]
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim) (Sum.inr idx0)
    simp [d] at hd0
  obtain ⟨hgcq, ⟨μEq, μIneq, μG, μH, hss, _⟩, hkkt⟩ :=
    P.existsUnique_isStronglyStationary_and_isKKTPoint_of_isLocalMinOn_hasBVCLICQ
      hlicq hx hmin.isLocalMinOn hObj_diff (fun k ↦ Fin.elim0 k) hH_strict
      (fun l ↦ Fin.elim0 l) hG_diff
  exact ⟨P, x, μEq, μIneq, μG, μH, hx, hbi, hnsg, hmin, hlicq, hlicq.hasBVCMFCQ,
    h5.1, h5.2.1, hlicq.hasPartialBVCLICQ, hgcq, hno_nlp_licq, hss, hkkt⟩

end NonVacuityWitness

end BlockVanishingProgram

end Papers.arxiv_2609_20368
