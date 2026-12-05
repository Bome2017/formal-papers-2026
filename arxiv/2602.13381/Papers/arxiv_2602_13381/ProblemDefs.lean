/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13381.Defs
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Section 4 Problem Predicates and Operator Pencils (`arXiv:2602.13381`)

Defines the operator pencils, `C`-resolvents, strong solution predicates, operator discrete
convolutions, and uniqueness spaces for Section 4 (`subs2`, `subs1`, `ljeb`) inside
`namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section OperatorProblems

/-- Evaluation of an unbounded linear operator `T : X →ₗ.[ℂ] X`, totalized to `0` off
`T.domain` (used only alongside explicit `x ∈ T.domain` guards). -/
def applyLinearPMap {X : Type*} [AddCommGroup X] [Module ℂ X] (T : X →ₗ.[ℂ] X) (x : X) : X :=
  @dite X (x ∈ T.domain) (Classical.propDecidable _) (fun hx ↦ T ⟨x, hx⟩) (fun _ ↦ 0)

@[simp]
theorem applyLinearPMap_of_mem {X : Type*} [AddCommGroup X] [Module ℂ X] {T : X →ₗ.[ℂ] X}
    {x : X} (hx : x ∈ T.domain) : applyLinearPMap T x = T ⟨x, hx⟩ := by
  rw [applyLinearPMap]
  split_ifs
  rfl

@[simp]
theorem applyLinearPMap_of_not_mem {X : Type*} [AddCommGroup X] [Module ℂ X] {T : X →ₗ.[ℂ] X}
    {x : X} (hx : x ∉ T.domain) : applyLinearPMap T x = 0 := by
  rw [applyLinearPMap]
  split_ifs
  rfl

/-- Common domain `⋂_{j ∈ D} D(A_j)` of the operator pencil `∑_{j ∈ D} z^j A_j`. -/
def pencilDomain {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) : Submodule ℂ X :=
  ⨅ j ∈ D, (A j).domain

theorem mem_pencilDomain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {x : X} :
    x ∈ pencilDomain D A ↔ ∀ j ∈ D, x ∈ (A j).domain := by
  simp [pencilDomain, Submodule.mem_iInf]

/-- Operator pencil `∑_{j ∈ D} z^j A_j` on `⋂_{j ∈ D} D(A_j)`. -/
def pencilOp {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ} (D : Finset (Fin n → ℤ))
    (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) (z : Fin n → ℂ) : X →ₗ.[ℂ] X where
  domain := pencilDomain D A
  toFun :=
    { toFun := fun x ↦
        ∑ j ∈ D.attach, mvZPow z j.1 • A j.1 ⟨x.1, mem_pencilDomain_iff.1 x.2 j.1 j.2⟩
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hx : x.1 ∈ (A j.1).domain := mem_pencilDomain_iff.1 x.2 j.1 j.2
        have hy : y.1 ∈ (A j.1).domain := mem_pencilDomain_iff.1 y.2 j.1 j.2
        have hadd : (A j.1) ⟨(x + y).1, mem_pencilDomain_iff.1 (x + y).2 j.1 j.2⟩ =
            A j.1 ⟨x.1, hx⟩ + A j.1 ⟨y.1, hy⟩ :=
          (A j.1).map_add ⟨x.1, hx⟩ ⟨y.1, hy⟩
        rw [hadd, smul_add]
      map_smul' := fun c x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hx : x.1 ∈ (A j.1).domain := mem_pencilDomain_iff.1 x.2 j.1 j.2
        have hsmul : (A j.1) ⟨(c • x).1, mem_pencilDomain_iff.1 (c • x).2 j.1 j.2⟩ =
            c • A j.1 ⟨x.1, hx⟩ :=
          (A j.1).map_smul c ⟨x.1, hx⟩
        rw [hsmul, smul_comm, RingHom.id_apply] }

theorem mem_pencilOp_domain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {z : Fin n → ℂ} {x : X} :
    x ∈ (pencilOp D A z).domain ↔ ∀ j ∈ D, x ∈ (A j).domain := by
  exact mem_pencilDomain_iff

theorem pencilOp_apply {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ}
    {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)} {z : Fin n → ℂ} {x : X}
    (hx : x ∈ (pencilOp D A z).domain) :
    pencilOp D A z ⟨x, hx⟩ =
      ∑ j ∈ D.attach,
        mvZPow z j.1 • A j.1 ⟨x, mem_pencilOp_domain_iff.1 hx j.1 j.2⟩ := by
  rfl

/-- Exact `C`-resolvent specification for `R = [P]⁻¹ C ∈ L(X)` on an operator `P : X →ₗ.[ℂ] X`. -/
def IsCResolvent {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (P : X →ₗ.[ℂ] X) (C : X →L[ℂ] X) (R : X →L[ℂ] X) : Prop :=
  P.ker = ⊥ ∧ ∀ x : X, ∃ hx : R x ∈ P.domain, P ⟨R x, hx⟩ = C x

theorem isCResolvent_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (P : X →ₗ.[ℂ] X) (C : X →L[ℂ] X) (R : X →L[ℂ] X) :
    IsCResolvent P C R ↔
      P.ker = ⊥ ∧ ∀ x : X, ∃ hx : R x ∈ P.domain, P ⟨R x, hx⟩ = C x := by
  rfl

/-- Solution predicate for `\eqref{afro}` on `ℤⁿ`. -/
def IsDiffEqSol {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (f u : (Fin n → ℤ) → X) : Prop :=
  ∀ k : Fin n → ℤ, ∃ h : ∀ j ∈ D, u (k + j) ∈ (A j).domain,
    (∑ j ∈ D.attach, A j.1 ⟨u (k + j.1), h j.1 j.2⟩) = C (f k)

theorem isDiffEqSol_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (f u : (Fin n → ℤ) → X) :
    IsDiffEqSol D A C f u ↔
      ∀ k : Fin n → ℤ, ∃ h : ∀ j ∈ D, u (k + j) ∈ (A j).domain,
        (∑ j ∈ D.attach, A j.1 ⟨u (k + j.1), h j.1 j.2⟩) = C (f k) := by
  rfl

/-- Solution predicate for `\eqref{afro1}`–`\eqref{afro2}` on `ℕ₀ⁿ`. -/
def IsDiffEqInitSol {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (f u : (Fin n → ℤ) → X) : Prop :=
  (∀ k ∈ natOrthant n, ∃ h : ∀ j ∈ D, u (k + j) ∈ (A j).domain,
    (∑ j ∈ D.attach, A j.1 ⟨u (k + j.1), h j.1 j.2⟩) = C (f k)) ∧
    ∀ k ∈ natOrthant n, (∃ j ∈ D, k ∉ (fun x ↦ j + x) '' natOrthant n) → f k = 0

theorem isDiffEqInitSol_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (f u : (Fin n → ℤ) → X) :
    IsDiffEqInitSol D A C f u ↔
      (∀ k ∈ natOrthant n, ∃ h : ∀ j ∈ D, u (k + j) ∈ (A j).domain,
        (∑ j ∈ D.attach, A j.1 ⟨u (k + j.1), h j.1 j.2⟩) = C (f k)) ∧
        ∀ k ∈ natOrthant n, (∃ j ∈ D, k ∉ (fun x ↦ j + x) '' natOrthant n) → f k = 0 := by
  rfl

/-- Paper's uniqueness space `uniq(X; \eqref{afro})` (L714–L715). -/
def uniqDiffEq {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)) :
    Set ((Fin n → ℤ) → X) :=
  {u | ∃ Ω : Set (Fin n → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧
    HasZTransformOn Set.univ Ω u ∧
    ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
      HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A j) (u k))}

@[simp]
theorem mem_uniqDiffEq_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    {u : (Fin n → ℤ) → X} :
    u ∈ uniqDiffEq D A ↔
      ∃ Ω : Set (Fin n → ℂ), IsOpen Ω ∧ Ω.Nonempty ∧
        HasZTransformOn Set.univ Ω u ∧
        ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
          HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A j) (u k)) := by
  rfl

/-- Fixed-`Ω` uniqueness space `uniq_Ω(X; \eqref{afro})` (sharp repair of L715). -/
def uniqDiffEqOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (Ω : Set (Fin n → ℂ)) : Set ((Fin n → ℤ) → X) :=
  {u | HasZTransformOn Set.univ Ω u ∧
    ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
      HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A j) (u k))}

@[simp]
theorem mem_uniqDiffEqOn_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℤ) → X} :
    u ∈ uniqDiffEqOn D A Ω ↔
      HasZTransformOn Set.univ Ω u ∧
        ∀ j ∈ D, (∀ k, u k ∈ (A j).domain) ∧
          HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A j) (u k)) := by
  rfl

/-- Abstract Volterra pencil `B + ∑_{i,j} z^{k_{i,j}} F_{a_{i,j}}(z) A_{i,j}` on
`D(B) ∩ ⋂_{i,j} D(A_{i,j})` (`Subs. 4.2`). -/
def volterraPencilDomain {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ} (l : Fin s → ℕ)
    (B : X →ₗ.[ℂ] X) (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)) : Submodule ℂ X :=
  B.domain ⊓ ⨅ i : Fin s, ⨅ j : Fin (l i + 1), (A i j).domain

theorem mem_volterraPencilDomain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    {l : Fin s → ℕ} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)} {x : X} :
    x ∈ volterraPencilDomain l B A ↔ x ∈ B.domain ∧ ∀ i j, x ∈ (A i j).domain := by
  simp [volterraPencilDomain, Submodule.mem_inf, Submodule.mem_iInf]

/-- Operator pencil for the multidimensional Volterra problem `\eqref{problem}`. -/
def volterraPencilOp {X : Type*} [AddCommGroup X] [Module ℂ X] {n s : ℕ} (l : Fin s → ℕ)
    (Dker : Fin s → Set (Fin n → ℤ)) (B : X →ₗ.[ℂ] X)
    (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X))
    (a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ)
    (kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ) (z : Fin n → ℂ) : X →ₗ.[ℂ] X where
  domain := volterraPencilDomain l B A
  toFun :=
    { toFun := fun x ↦
        B ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).1⟩ +
          ∑ i : Fin s, ∑ j : Fin (l i + 1),
            (mvZPow z (kshift i j) * scalarZTransform (Dker i) (a i j) z) •
              A i j ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).2 i j⟩
      map_add' := fun x y ↦ by
        have hxB := (mem_volterraPencilDomain_iff.1 x.2).1
        have hyB := (mem_volterraPencilDomain_iff.1 y.2).1
        have hxyB := (mem_volterraPencilDomain_iff.1 (x + y).2).1
        have hB : B ⟨(x + y).1, hxyB⟩ = B ⟨x.1, hxB⟩ + B ⟨y.1, hyB⟩ :=
          B.map_add ⟨x.1, hxB⟩ ⟨y.1, hyB⟩
        rw [hB]
        have hsum :
            (∑ i : Fin s, ∑ j : Fin (l i + 1),
              (mvZPow z (kshift i j) * scalarZTransform (Dker i) (a i j) z) •
                A i j ⟨(x + y).1, (mem_volterraPencilDomain_iff.1 (x + y).2).2 i j⟩) =
            (∑ i : Fin s, ∑ j : Fin (l i + 1),
              ((mvZPow z (kshift i j) * scalarZTransform (Dker i) (a i j) z) •
                A i j ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).2 i j⟩ +
               (mvZPow z (kshift i j) * scalarZTransform (Dker i) (a i j) z) •
                A i j ⟨y.1, (mem_volterraPencilDomain_iff.1 y.2).2 i j⟩)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← smul_add]
          congr 1
          exact (A i j).map_add ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).2 i j⟩
            ⟨y.1, (mem_volterraPencilDomain_iff.1 y.2).2 i j⟩
        rw [hsum]
        simp_rw [Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        have hxB := (mem_volterraPencilDomain_iff.1 x.2).1
        have hcxB := (mem_volterraPencilDomain_iff.1 (c • x).2).1
        have hB : B ⟨(c • x).1, hcxB⟩ = c • B ⟨x.1, hxB⟩ :=
          B.map_smul c ⟨x.1, hxB⟩
        rw [hB, RingHom.id_apply, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hA : A i j ⟨(c • x).1, (mem_volterraPencilDomain_iff.1 (c • x).2).2 i j⟩ =
            c • A i j ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).2 i j⟩ :=
          (A i j).map_smul c ⟨x.1, (mem_volterraPencilDomain_iff.1 x.2).2 i j⟩
        rw [hA, smul_comm] }

theorem mem_volterraPencilOp_domain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {n s : ℕ}
    {l : Fin s → ℕ} {Dker : Fin s → Set (Fin n → ℤ)} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)}
    {a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ}
    {kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ} {z : Fin n → ℂ} {x : X} :
    x ∈ (volterraPencilOp l Dker B A a kshift z).domain ↔
      x ∈ B.domain ∧ ∀ i j, x ∈ (A i j).domain := by
  exact mem_volterraPencilDomain_iff

theorem volterraPencilOp_apply {X : Type*} [AddCommGroup X] [Module ℂ X] {n s : ℕ}
    {l : Fin s → ℕ} {Dker : Fin s → Set (Fin n → ℤ)} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)}
    {a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ}
    {kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ} {z : Fin n → ℂ} {x : X}
    (hx : x ∈ (volterraPencilOp l Dker B A a kshift z).domain) :
    volterraPencilOp l Dker B A a kshift z ⟨x, hx⟩ =
      B ⟨x, (mem_volterraPencilOp_domain_iff.1 hx).1⟩ +
        ∑ i : Fin s, ∑ j : Fin (l i + 1),
          (mvZPow z (kshift i j) * scalarZTransform (Dker i) (a i j) z) •
            A i j ⟨x, (mem_volterraPencilOp_domain_iff.1 hx).2 i j⟩ := by
  rfl

/-- Strong solution of Volterra difference problem `\eqref{problem}` (`Def. diuke`, L757–L761). -/
def IsVolterraSol {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n s : ℕ} (l : Fin s → ℕ) (Dker : Fin s → Set (Fin n → ℤ))
    (B : X →ₗ.[ℂ] X) (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X))
    (a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ)
    (kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ)
    (f u : (Fin n → ℤ) → X) : Prop :=
  (∀ k, u k ∈ B.domain ∧ ∀ i j, u k ∈ (A i j).domain) ∧
  (∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j) u (k + kshift i j)) ∧
  (∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j)
    (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) ∧
  ∀ k : Fin n → ℤ, ∃ hconv : ∀ i j,
      discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j) ∈ (A i j).domain,
    applyLinearPMap B (u k) +
      ∑ i : Fin s, ∑ j : Fin (l i + 1),
        (A i j) ⟨discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j), hconv i j⟩ = f k

theorem isVolterraSol_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n s : ℕ} (l : Fin s → ℕ) (Dker : Fin s → Set (Fin n → ℤ))
    (B : X →ₗ.[ℂ] X) (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X))
    (a : (i : Fin s) → Fin (l i + 1) → (Fin n → ℤ) → ℂ)
    (kshift : (i : Fin s) → Fin (l i + 1) → Fin n → ℤ)
    (f u : (Fin n → ℤ) → X) :
    IsVolterraSol l Dker B A a kshift f u ↔
      (∀ k, u k ∈ B.domain ∧ ∀ i j, u k ∈ (A i j).domain) ∧
      (∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j) u (k + kshift i j)) ∧
      (∀ k i j, HasDiscreteConvAt (Dker i) Set.univ (a i j)
        (fun m ↦ applyLinearPMap (A i j) (u m)) (k + kshift i j)) ∧
      ∀ k : Fin n → ℤ, ∃ hconv : ∀ i j,
          discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j) ∈ (A i j).domain,
        applyLinearPMap B (u k) +
          ∑ i : Fin s, ∑ j : Fin (l i + 1),
            (A i j) ⟨discreteConv (Dker i) Set.univ (a i j) u (k + kshift i j), hconv i j⟩ =
          f k := by
  rfl

/-- Uniqueness space `uniq_Ω(X; \eqref{problem})` (L825). -/
def uniqVolterraOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n s : ℕ} (l : Fin s → ℕ) (B : X →ₗ.[ℂ] X)
    (A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)) (Ω : Set (Fin n → ℂ)) :
    Set ((Fin n → ℤ) → X) :=
  {u | HasZTransformOn Set.univ Ω u ∧
    (∀ k, u k ∈ B.domain) ∧
    HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap B (u k)) ∧
    ∀ i j, (∀ k, u k ∈ (A i j).domain) ∧
      HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A i j) (u k))}

@[simp]
theorem mem_uniqVolterraOn_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n s : ℕ} {l : Fin s → ℕ} {B : X →ₗ.[ℂ] X}
    {A : (i : Fin s) → Fin (l i + 1) → (X →ₗ.[ℂ] X)} {Ω : Set (Fin n → ℂ)}
    {u : (Fin n → ℤ) → X} :
    u ∈ uniqVolterraOn l B A Ω ↔
      HasZTransformOn Set.univ Ω u ∧
        (∀ k, u k ∈ B.domain) ∧
        HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap B (u k)) ∧
        ∀ i j, (∀ k, u k ∈ (A i j).domain) ∧
          HasZTransformOn Set.univ Ω (fun k ↦ applyLinearPMap (A i j) (u k)) := by
  rfl

/-- Operator pencil domain for generalized Weyl fractional equation `\eqref{qad}` (`Subs. 4.3`). -/
def weylVolterraDomain {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X)) : Submodule ℂ X :=
  A0.domain ⊓ ⨅ w : Fin s, (A w).domain

theorem mem_weylVolterraDomain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} {x : X} :
    x ∈ weylVolterraDomain A0 A ↔ x ∈ A0.domain ∧ ∀ w, x ∈ (A w).domain := by
  simp [weylVolterraDomain, Submodule.mem_inf, Submodule.mem_iInf]

/-- Operator pencil for `\eqref{qad}` (`Subs. 4.3`, L860). -/
def weylVolterraPencilOp {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X)) (a : Fin s → ℕ → ℂ) (m : Fin s → ℕ)
    (k0 : ℤ) (kshift : Fin s → ℤ) (z : ℂ) : X →ₗ.[ℂ] X where
  domain := weylVolterraDomain A0 A
  toFun :=
    { toFun := fun x ↦
        (z ^ k0) • A0 ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).1⟩ +
          ∑ w : Fin s,
            ((∑ j ∈ Finset.range (m w + 1),
                ((-1 : ℂ) ^ (m w - j) * ((m w).choose j : ℂ)) * z ^ (kshift w + j)) *
              scalarZTransform1D (Set.Ici 0) (fun k ↦ a w k.toNat) z) •
              A w ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).2 w⟩
      map_add' := fun x y ↦ by
        have hx0 := (mem_weylVolterraDomain_iff.1 x.2).1
        have hy0 := (mem_weylVolterraDomain_iff.1 y.2).1
        have hxy0 := (mem_weylVolterraDomain_iff.1 (x + y).2).1
        have h0 : A0 ⟨(x + y).1, hxy0⟩ = A0 ⟨x.1, hx0⟩ + A0 ⟨y.1, hy0⟩ :=
          A0.map_add ⟨x.1, hx0⟩ ⟨y.1, hy0⟩
        rw [h0, smul_add]
        have hsum :
            (∑ w : Fin s,
              ((∑ j ∈ Finset.range (m w + 1),
                  ((-1 : ℂ) ^ (m w - j) * ((m w).choose j : ℂ)) * z ^ (kshift w + j)) *
                scalarZTransform1D (Set.Ici 0) (fun k ↦ a w k.toNat) z) •
                A w ⟨(x + y).1, (mem_weylVolterraDomain_iff.1 (x + y).2).2 w⟩) =
            ∑ w : Fin s,
              (((∑ j ∈ Finset.range (m w + 1),
                  ((-1 : ℂ) ^ (m w - j) * ((m w).choose j : ℂ)) * z ^ (kshift w + j)) *
                scalarZTransform1D (Set.Ici 0) (fun k ↦ a w k.toNat) z) •
                A w ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).2 w⟩ +
              ((∑ j ∈ Finset.range (m w + 1),
                  ((-1 : ℂ) ^ (m w - j) * ((m w).choose j : ℂ)) * z ^ (kshift w + j)) *
                scalarZTransform1D (Set.Ici 0) (fun k ↦ a w k.toNat) z) •
                A w ⟨y.1, (mem_weylVolterraDomain_iff.1 y.2).2 w⟩) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← smul_add]
          congr 1
          exact (A w).map_add ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).2 w⟩
            ⟨y.1, (mem_weylVolterraDomain_iff.1 y.2).2 w⟩
        rw [hsum, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        have hx0 := (mem_weylVolterraDomain_iff.1 x.2).1
        have hcx0 := (mem_weylVolterraDomain_iff.1 (c • x).2).1
        have h0 : A0 ⟨(c • x).1, hcx0⟩ = c • A0 ⟨x.1, hx0⟩ :=
          A0.map_smul c ⟨x.1, hx0⟩
        rw [h0, RingHom.id_apply, smul_add, smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hw : A w ⟨(c • x).1, (mem_weylVolterraDomain_iff.1 (c • x).2).2 w⟩ =
            c • A w ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).2 w⟩ :=
          (A w).map_smul c ⟨x.1, (mem_weylVolterraDomain_iff.1 x.2).2 w⟩
        rw [hw, smul_comm] }

theorem mem_weylVolterraPencilOp_domain_iff {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} {a : Fin s → ℕ → ℂ} {m : Fin s → ℕ}
    {k0 : ℤ} {kshift : Fin s → ℤ} {z : ℂ} {x : X} :
    x ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).domain ↔
      x ∈ A0.domain ∧ ∀ w, x ∈ (A w).domain := by
  exact mem_weylVolterraDomain_iff

theorem weylVolterraPencilOp_apply {X : Type*} [AddCommGroup X] [Module ℂ X] {s : ℕ}
    {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} {a : Fin s → ℕ → ℂ} {m : Fin s → ℕ}
    {k0 : ℤ} {kshift : Fin s → ℤ} {z : ℂ} {x : X}
    (hx : x ∈ (weylVolterraPencilOp A0 A a m k0 kshift z).domain) :
    weylVolterraPencilOp A0 A a m k0 kshift z ⟨x, hx⟩ =
      (z ^ k0) • A0 ⟨x, (mem_weylVolterraPencilOp_domain_iff.1 hx).1⟩ +
        ∑ w : Fin s,
          ((∑ j ∈ Finset.range (m w + 1),
              ((-1 : ℂ) ^ (m w - j) * ((m w).choose j : ℂ)) * z ^ (kshift w + j)) *
            scalarZTransform1D (Set.Ici 0) (fun k ↦ a w k.toNat) z) •
            A w ⟨x, (mem_weylVolterraPencilOp_domain_iff.1 hx).2 w⟩ := by
  rfl

/-- Strong solution of generalized Weyl fractional difference equation `\eqref{qad}` (`Def.
evroliga`, L874–L876). -/
def IsWeylVolterraSol {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {s : ℕ} (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (a : Fin s → ℕ → ℂ) (m : Fin s → ℕ) (k0 : ℤ) (kshift : Fin s → ℤ)
    (f u : ℤ → X) : Prop :=
  (∀ k, u k ∈ A0.domain ∧ ∀ w, u k ∈ (A w).domain) ∧
  (∀ w, HasWeylDeriv (a w) u) ∧
  (∀ w, HasWeylDeriv (a w) (fun k ↦ applyLinearPMap (A w) (u k))) ∧
  ∀ k : ℤ, ∃ hdom : ∀ w, weylFracDeriv (a w) (m w) u (k + kshift w) ∈ (A w).domain,
    ∃ h0 : u (k + k0) ∈ A0.domain,
      (∑ w : Fin s, A w ⟨weylFracDeriv (a w) (m w) u (k + kshift w), hdom w⟩) +
        A0 ⟨u (k + k0), h0⟩ = C (f k)

theorem isWeylVolterraSol_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {s : ℕ} (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X))
    (C : X →L[ℂ] X) (a : Fin s → ℕ → ℂ) (m : Fin s → ℕ) (k0 : ℤ) (kshift : Fin s → ℤ)
    (f u : ℤ → X) :
    IsWeylVolterraSol A0 A C a m k0 kshift f u ↔
      (∀ k, u k ∈ A0.domain ∧ ∀ w, u k ∈ (A w).domain) ∧
      (∀ w, HasWeylDeriv (a w) u) ∧
      (∀ w, HasWeylDeriv (a w) (fun k ↦ applyLinearPMap (A w) (u k))) ∧
      ∀ k : ℤ, ∃ hdom : ∀ w, weylFracDeriv (a w) (m w) u (k + kshift w) ∈ (A w).domain,
        ∃ h0 : u (k + k0) ∈ A0.domain,
          (∑ w : Fin s, A w ⟨weylFracDeriv (a w) (m w) u (k + kshift w), hdom w⟩) +
            A0 ⟨u (k + k0), h0⟩ = C (f k) := by
  rfl

/-- Uniqueness space `uniq_Ω(X; \eqref{qad})` (L911). -/
def uniqWeylVolterraOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {s : ℕ} (A0 : X →ₗ.[ℂ] X) (A : Fin s → (X →ₗ.[ℂ] X)) (Ω : Set ℂ) : Set (ℤ → X) :=
  {u | HasZTransform1DOn Set.univ Ω u ∧
    (∀ k, u k ∈ A0.domain) ∧
    HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap A0 (u k)) ∧
    ∀ w, (∀ k, u k ∈ (A w).domain) ∧
      HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap (A w) (u k))}

/-- Membership characterization for the generalized Weyl uniqueness space
`uniqWeylVolterraOn A0 A Ω`. -/
@[simp]
theorem mem_uniqWeylVolterraOn_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {s : ℕ} {A0 : X →ₗ.[ℂ] X} {A : Fin s → (X →ₗ.[ℂ] X)} {Ω : Set ℂ} {u : ℤ → X} :
    u ∈ uniqWeylVolterraOn A0 A Ω ↔
      HasZTransform1DOn Set.univ Ω u ∧
        (∀ k, u k ∈ A0.domain) ∧
        HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap A0 (u k)) ∧
        ∀ w, (∀ k, u k ∈ (A w).domain) ∧
          HasZTransform1DOn Set.univ Ω (fun k ↦ applyLinearPMap (A w) (u k)) := by
  rfl

/-- Operator-valued multidimensional discrete convolution `(G *_{(D', D'')} f)(k)` (`\eqref{ge}`,
`L642`, `L781`). -/
def opDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {n : ℕ}
    (D' D'' : Set (Fin n → ℤ)) (G : (Fin n → ℤ) → (X →L[ℂ] X))
    (f : (Fin n → ℤ) → X) (k : Fin n → ℤ) : X :=
  ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'}, G (k - l.1) (f l.1)

@[simp]
theorem opDiscreteConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (G : (Fin n → ℤ) → (X →L[ℂ] X))
    (f : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    opDiscreteConv D' D'' G f k =
      ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'}, G (k - l.1) (f l.1) := by
  rfl

/-- Operator-valued 1D discrete convolution `(S *_{(D', D'')} f)(k)` (`movesvoltw`, `L906`). -/
def opDiscreteConv1D {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D' D'' : Set ℤ) (G : ℤ → (X →L[ℂ] X)) (f : ℤ → X) (k : ℤ) : X :=
  ∑' l : {l : ℤ // l ∈ D'' ∧ k - l ∈ D'}, G (k - l.1) (f l.1)

@[simp]
theorem opDiscreteConv1D_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D' D'' : Set ℤ) (G : ℤ → (X →L[ℂ] X)) (f : ℤ → X) (k : ℤ) :
    opDiscreteConv1D D' D'' G f k =
      ∑' l : {l : ℤ // l ∈ D'' ∧ k - l ∈ D'}, G (k - l.1) (f l.1) := by
  rfl

/-- Fixed-`Ω` uniqueness space on `ℕ₀ⁿ` for `\eqref{afro1}`–`\eqref{afro2}` (`L730`). -/
def uniqDiffEqInitOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Finset (Fin n → ℤ)) (A : (Fin n → ℤ) → (X →ₗ.[ℂ] X))
    (Ω : Set (Fin n → ℂ)) : Set ((Fin n → ℤ) → X) :=
  {u | HasZTransformOn (natOrthant n) Ω u ∧
    ∀ j ∈ D, (∀ k ∈ natOrthant n, u k ∈ (A j).domain) ∧
      HasZTransformOn (natOrthant n) Ω (fun k ↦ applyLinearPMap (A j) (u k))}

@[simp]
theorem mem_uniqDiffEqInitOn_iff {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Finset (Fin n → ℤ)} {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    {Ω : Set (Fin n → ℂ)} {u : (Fin n → ℤ) → X} :
    u ∈ uniqDiffEqInitOn D A Ω ↔
      HasZTransformOn (natOrthant n) Ω u ∧
        ∀ j ∈ D, (∀ k ∈ natOrthant n, u k ∈ (A j).domain) ∧
          HasZTransformOn (natOrthant n) Ω (fun k ↦ applyLinearPMap (A j) (u k)) := by
  rfl

end OperatorProblems

end Papers.arxiv_2602_13381
