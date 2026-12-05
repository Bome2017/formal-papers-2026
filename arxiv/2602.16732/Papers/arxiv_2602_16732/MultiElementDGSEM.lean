module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16732.SingleElementDGSEM
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Element Curvilinear ES-DGSEM, Global $V_h$, and SSP-RK3 Time Integration

Formalization of Section 3.2 (multi-element curved mesh analysis, semidiscrete system
`\eqref{eq_semi_dis}`, and SSP-RK3 time integration `\eqref{eq_RK3}`) of Jielin Yang and
Guosheng Fu (`arXiv:2602.16732v1`), proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_16732

open NumericalAnalysis.SummationByParts
open scoped Matrix Polynomial

/-! ### 1. Multi-Element Curved Mesh and Periodic Face Partition -/

/-- Trace of a 2D nodal array `A` along reference face `f : Fin 4` at node `q : Fin (N + 1)`. -/
def faceTrace {N : ℕ} {α : Type*} (A : Fin (N + 1) → Fin (N + 1) → α)
    (f : Fin 4) (q : Fin (N + 1)) : α :=
  match f with | 0 => A 0 q | 1 => A (Fin.last N) q | 2 => A q 0 | 3 => A q (Fin.last N)
theorem faceTrace_def {N : ℕ} {α : Type*} (A : Fin (N + 1) → Fin (N + 1) → α) :
    faceTrace A = fun f q ↦ match f with
      | 0 => A 0 q | 1 => A (Fin.last N) q | 2 => A q 0 | 3 => A q (Fin.last N) := by rfl
section FaceTraceSimp
variable {N : ℕ} {α : Type*} (A : Fin (N + 1) → Fin (N + 1) → α) (q : Fin (N + 1))
@[simp, grind =] theorem faceTrace_zero : faceTrace A 0 q = A 0 q := by rfl
@[simp, grind =] theorem faceTrace_one : faceTrace A 1 q = A (Fin.last N) q := by rfl
@[simp, grind =] theorem faceTrace_two : faceTrace A 2 q = A q 0 := by rfl
@[simp, grind =] theorem faceTrace_three : faceTrace A 3 q = A q (Fin.last N) := by rfl
end FaceTraceSimp

/-- Outward Nanson normal weight `w_q * J (DΦ)^{-T} n̂` on face `f` at node `q`. -/
def faceNansonWeight {N : ℕ} (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
    (f : Fin 4) (q : Fin (N + 1)) : Fin 2 → ℝ :=
  gllWeights N q • nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q)
    (gridBdryTrace N yξ f q) (gridBdryTrace N yη f q) (refFaceNormal f)
theorem faceNansonWeight_def {N : ℕ} (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) :
    faceNansonWeight xξ xη yξ yη = fun f q ↦ gllWeights N q • nansonNormal2D
      (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q) (gridBdryTrace N yξ f q)
      (gridBdryTrace N yη f q) (refFaceNormal f) := by rfl
@[simp, grind =] theorem faceNansonWeight_apply {N : ℕ}
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ) (f : Fin 4) (q : Fin (N + 1)) :
    faceNansonWeight xξ xη yξ yη f q = gllWeights N q • nansonNormal2D
      (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q) (gridBdryTrace N yξ f q)
      (gridBdryTrace N yη f q) (refFaceNormal f) := by rfl

/-- Oriented interior interface between curved elements `(eL, fL)` and `(eR, fR)` carrying
edge quadrature weights `wEdge` and unit normal `(nx, ny)` directed from left to right. -/
@[ext]
structure CurvedInteriorInterface (ι : Type*) (N : ℕ) where
  /-- Left element index sharing this interior interface. -/
  eL : ι
  /-- Reference face index (`0..3`) on the left element `eL`. -/
  fL : Fin 4
  /-- Right element index sharing this interior interface. -/
  eR : ι
  /-- Reference face index (`0..3`) on the right element `eR`. -/
  fR : Fin 4
  /-- Mapped 1D Gauss–Lobatto–Legendre edge quadrature weights along the interface. -/
  wEdge : Fin (N + 1) → ℝ
  /-- First component of the unit interface normal directed from `eL` to `eR`. -/
  nx : Fin (N + 1) → ℝ
  /-- Second component of the unit interface normal directed from `eL` to `eR`. -/
  ny : Fin (N + 1) → ℝ

section PeriodicMesh
variable {ι : Type*} (N : ℕ) (xξ xη yξ yη : ι → Fin (N + 1) → Fin (N + 1) → ℝ)

/-- Periodic curved 2D quadrilateral mesh predicate partitioning all element-faces into oriented
interior interfaces with matching opposite Nanson outward normal weights. -/
def IsPeriodicCurvedMesh2D (ifaces : Finset (CurvedInteriorInterface ι N)) : Prop :=
  (∀ e : ι, ∀ f : Fin 4,
    ∃! iface ∈ ifaces, (iface.eL = e ∧ iface.fL = f) ∨ (iface.eR = e ∧ iface.fR = f)) ∧
  (∀ iface ∈ ifaces, (iface.eL, iface.fL) ≠ (iface.eR, iface.fR)) ∧
  (∀ iface ∈ ifaces, ∀ q : Fin (N + 1), 0 ≤ iface.wEdge q ∧ iface.nx q ^ 2 + iface.ny q ^ 2 = 1 ∧
    faceNansonWeight (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL) iface.fL q =
      ![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q] ∧
    faceNansonWeight (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR) iface.fR q =
      -![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q])
theorem isPeriodicCurvedMesh2D_def : IsPeriodicCurvedMesh2D N xξ xη yξ yη = fun ifaces ↦
    (∀ e : ι, ∀ f : Fin 4,
      ∃! iface ∈ ifaces, (iface.eL = e ∧ iface.fL = f) ∨ (iface.eR = e ∧ iface.fR = f)) ∧
    (∀ iface ∈ ifaces, (iface.eL, iface.fL) ≠ (iface.eR, iface.fR)) ∧
    (∀ iface ∈ ifaces, ∀ q : Fin (N + 1), 0 ≤ iface.wEdge q ∧ iface.nx q ^ 2 + iface.ny q ^ 2 = 1 ∧
      faceNansonWeight (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL) iface.fL q =
        ![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q] ∧
      faceNansonWeight (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR) iface.fR q =
        -![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q]) := by rfl
@[simp, grind =] theorem isPeriodicCurvedMesh2D_iff
    (ifaces : Finset (CurvedInteriorInterface ι N)) :
    IsPeriodicCurvedMesh2D N xξ xη yξ yη ifaces ↔
      (∀ e : ι, ∀ f : Fin 4,
        ∃! iface ∈ ifaces, (iface.eL = e ∧ iface.fL = f) ∨ (iface.eR = e ∧ iface.fR = f)) ∧
      (∀ iface ∈ ifaces, (iface.eL, iface.fL) ≠ (iface.eR, iface.fR)) ∧
      (∀ iface ∈ ifaces, ∀ q : Fin (N + 1),
        0 ≤ iface.wEdge q ∧ iface.nx q ^ 2 + iface.ny q ^ 2 = 1 ∧
        faceNansonWeight (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL) iface.fL q =
          ![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q] ∧
        faceNansonWeight (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR) iface.fR q =
          -![iface.wEdge q * iface.nx q, iface.wEdge q * iface.ny q]) := Iff.rfl
end PeriodicMesh

/-- Partition identity rewriting a sum over all element-faces `(e, f)` into a sum over oriented
interior interfaces `iface ∈ ifaces`. -/
theorem sum_elem_face_eq_sum_ifaces {ι : Type*} [Fintype ι] {N : ℕ}
    {xξ xη yξ yη : ι → Fin (N + 1) → Fin (N + 1) → ℝ}
    {ifaces : Finset (CurvedInteriorInterface ι N)}
    (hMesh : IsPeriodicCurvedMesh2D N xξ xη yξ yη ifaces) (T : ι → Fin 4 → ℝ) :
    ∑ e : ι, ∑ f : Fin 4, T e f =
      ∑ iface ∈ ifaces, (T iface.eL iface.fL + T iface.eR iface.fR) := by
  classical
  have hlhs : ∑ e : ι, ∑ f : Fin 4, T e f = ∑ ef : ι × Fin 4, T ef.1 ef.2 :=
    (Fintype.sum_prod_type fun ef : ι × Fin 4 ↦ T ef.1 ef.2).symm
  have hrhs : ∑ iface ∈ ifaces, (T iface.eL iface.fL + T iface.eR iface.fR) =
      ∑ p ∈ ifaces ×ˢ (Finset.univ : Finset (Fin 2)),
        T (if p.2 = 0 then p.1.eL else p.1.eR) (if p.2 = 0 then p.1.fL else p.1.fR) := by
    rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_two]; simp
  rw [hlhs, hrhs]
  refine (Finset.sum_bij (fun p _ ↦ if p.2 = 0 then (p.1.eL, p.1.fL) else (p.1.eR, p.1.fR))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
  · rintro ⟨i₁, s₁⟩ hp₁ ⟨i₂, s₂⟩ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have hside : ∀ (i : CurvedInteriorInterface ι N) (s : Fin 2),
        let ef := if s = 0 then (i.eL, i.fL) else (i.eR, i.fR)
        (i.eL = ef.1 ∧ i.fL = ef.2) ∨ (i.eR = ef.1 ∧ i.fR = ef.2) := fun i s ↦ by
      fin_cases s <;> simp
    have hi : i₁ = i₂ := (hMesh.1 _ _).unique ⟨hp₁.1, heq ▸ hside i₁ s₁⟩ ⟨hp₂.1, hside i₂ s₂⟩
    subst hi; have hne := hMesh.2.1 i₁ hp₁.1
    fin_cases s₁ <;> fin_cases s₂ <;> first | rfl | exact absurd heq hne | exact absurd heq.symm hne
  · rintro ⟨e, f⟩ _; rcases hMesh.1 e f with ⟨iface, ⟨hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, _⟩
    · exact ⟨(iface, 0), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, rfl⟩
    · exact ⟨(iface, 1), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, by simp⟩
  · rintro ⟨_, s⟩ _; fin_cases s <;> rfl

/-! ### 2. Entropy-Stable Interface Flux `\eqref{eq:esf}` and Theorem 3.2 (`\eqref{eq_ssg}`) -/

section ESFDef
variable (γ : ℝ) (fStarNorm : Fin 4 → ℝ) (nx ny : ℝ) (UL UR : Fin 4 → ℝ)

/-- Entropy-stable interface numerical flux condition `\eqref{eq:esf}` for normal flux `fStarNorm`
along unit normal `(nx, ny)` pointing from `UL` to `UR`. -/
def IsEntropyStableInterfaceFlux2D : Prop :=
  (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ fStarNorm -
    ((eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) * nx +
      (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) * ny) ≤ 0
theorem isEntropyStableInterfaceFlux2D_def :
    IsEntropyStableInterfaceFlux2D γ fStarNorm nx ny UL UR =
      ((eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ fStarNorm -
        ((eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) * nx +
          (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) * ny) ≤ 0) := by rfl
@[simp, grind =] theorem isEntropyStableInterfaceFlux2D_iff :
    IsEntropyStableInterfaceFlux2D γ fStarNorm nx ny UL UR ↔
      (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ fStarNorm -
        ((eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) * nx +
          (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) * ny) ≤ 0 := Iff.rfl
end ESFDef

/-- The Chandrashekar normal flux `nx • f# + ny • g#` satisfies Tadmor's jump identity `= 0`. -/
theorem chandrashekarNormalFlux_entropy_conservative {γ : ℝ} (hγ : 1 < γ) (nx ny : ℝ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL) ⬝ᵥ
        (nx • chandrashekarFlux2DX γ UL UR + ny • chandrashekarFlux2DY γ UL UR) -
      ((eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) * nx +
        (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) * ny) = 0 := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_sub_entropyVar_chandrashekarFlux2DX hγ hUL hUR,
    dotProduct_sub_entropyVar_chandrashekarFlux2DY hγ hUL hUR]; ring

/-- The Chandrashekar normal flux satisfies `IsEntropyStableInterfaceFlux2D`. -/
theorem isEntropyStableInterfaceFlux2D_chandrashekar {γ : ℝ} (hγ : 1 < γ) (nx ny : ℝ)
    {UL UR : Fin 4 → ℝ} (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    IsEntropyStableInterfaceFlux2D γ
      (nx • chandrashekarFlux2DX γ UL UR + ny • chandrashekarFlux2DY γ UL UR) nx ny UL UR := by
  rw [isEntropyStableInterfaceFlux2D_iff,
    chandrashekarNormalFlux_entropy_conservative hγ nx ny hUL hUR]

/-- Adding nonnegative entropy-variable dissipation `- ((1 / 2) * α) • (V_R - V_L)` preserves
`IsEntropyStableInterfaceFlux2D`. -/
theorem isEntropyStableInterfaceFlux2D_add_dissipation {γ : ℝ}
    {fStarNorm : Fin 4 → ℝ} {nx ny α : ℝ} {UL UR : Fin 4 → ℝ}
    (hESF : IsEntropyStableInterfaceFlux2D γ fStarNorm nx ny UL UR) (hα : 0 ≤ α) :
    IsEntropyStableInterfaceFlux2D γ
      (fStarNorm - ((1 / 2) * α) • (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL))
      nx ny UL UR := by
  rw [isEntropyStableInterfaceFlux2D_iff] at hESF ⊢
  let dV := eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL
  have hdiss : 0 ≤ ((1 / 2) * α) * (dV ⬝ᵥ dV) :=
    mul_nonneg (mul_nonneg (by norm_num) hα) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (dV k))
  change dV ⬝ᵥ (fStarNorm - ((1 / 2) * α) • dV) -
    ((eulerEntropyPotential2DX UR - eulerEntropyPotential2DX UL) * nx +
      (eulerEntropyPotential2DY UR - eulerEntropyPotential2DY UL) * ny) ≤ 0
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith

/-- Chandrashekar normal flux augmented with entropy-variable dissipation (`0 ≤ α`) is entropy
stable in the sense of `\eqref{eq:esf}` (Remark "Entropy stability of Lax--Friedrichs flux"). -/
theorem isEntropyStableInterfaceFlux2D_chandrashekar_dissipative {γ : ℝ} (hγ : 1 < γ)
    (nx ny : ℝ) {α : ℝ} (hα : 0 ≤ α) {UL UR : Fin 4 → ℝ}
    (hUL : UL ∈ eulerAdmissible2D) (hUR : UR ∈ eulerAdmissible2D) :
    IsEntropyStableInterfaceFlux2D γ
      ((nx • chandrashekarFlux2DX γ UL UR + ny • chandrashekarFlux2DY γ UL UR) -
        ((1 / 2) * α) • (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL))
      nx ny UL UR :=
  isEntropyStableInterfaceFlux2D_add_dissipation
    (isEntropyStableInterfaceFlux2D_chandrashekar hγ nx ny hUL hUR) hα

section MatchesDef
variable (N : ℕ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Contravariant boundary numerical fluxes `(fStar, gStar)` on face `f` at node `q` match
normal numerical flux `fStarNorm` along `(nx, ny)` via `contravariantNumFluxX`/`Y`. -/
def MatchesInterfaceNormalFlux (f : Fin 4) (q : Fin (N + 1)) (nx ny : ℝ)
    (fStarNorm : Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 4, match f with
    | 0 => fStar 0 q k =
        contravariantNumFluxX (nx * fStarNorm k) (ny * fStarNorm k) (yη 0 q) (xη 0 q)
    | 1 => fStar (Fin.last N) q k = contravariantNumFluxX
        (nx * fStarNorm k) (ny * fStarNorm k) (yη (Fin.last N) q) (xη (Fin.last N) q)
    | 2 => gStar q 0 k =
        contravariantNumFluxY (nx * fStarNorm k) (ny * fStarNorm k) (yξ q 0) (xξ q 0)
    | 3 => gStar q (Fin.last N) k = contravariantNumFluxY
        (nx * fStarNorm k) (ny * fStarNorm k) (yξ q (Fin.last N)) (xξ q (Fin.last N))
theorem matchesInterfaceNormalFlux_def :
    MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar = fun f q nx ny fStarNorm ↦
      ∀ k : Fin 4, match f with
        | 0 => fStar 0 q k =
            contravariantNumFluxX (nx * fStarNorm k) (ny * fStarNorm k) (yη 0 q) (xη 0 q)
        | 1 => fStar (Fin.last N) q k = contravariantNumFluxX
            (nx * fStarNorm k) (ny * fStarNorm k) (yη (Fin.last N) q) (xη (Fin.last N) q)
        | 2 => gStar q 0 k =
            contravariantNumFluxY (nx * fStarNorm k) (ny * fStarNorm k) (yξ q 0) (xξ q 0)
        | 3 => gStar q (Fin.last N) k = contravariantNumFluxY
            (nx * fStarNorm k) (ny * fStarNorm k) (yξ q (Fin.last N)) (xξ q (Fin.last N)) := by
  rfl
variable (q : Fin (N + 1)) (nx ny : ℝ) (fStarNorm : Fin 4 → ℝ)
@[simp, grind =] theorem matchesInterfaceNormalFlux_zero :
    MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar 0 q nx ny fStarNorm ↔ ∀ k : Fin 4,
      fStar 0 q k = contravariantNumFluxX (nx * fStarNorm k) (ny * fStarNorm k) (yη 0 q) (xη 0 q) :=
  Iff.rfl
@[simp, grind =] theorem matchesInterfaceNormalFlux_one :
    MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar 1 q nx ny fStarNorm ↔ ∀ k : Fin 4,
      fStar (Fin.last N) q k = contravariantNumFluxX
        (nx * fStarNorm k) (ny * fStarNorm k) (yη (Fin.last N) q) (xη (Fin.last N) q) := Iff.rfl
@[simp, grind =] theorem matchesInterfaceNormalFlux_two :
    MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar 2 q nx ny fStarNorm ↔ ∀ k : Fin 4,
      gStar q 0 k = contravariantNumFluxY (nx * fStarNorm k) (ny * fStarNorm k) (yξ q 0) (xξ q 0) :=
  Iff.rfl
@[simp, grind =] theorem matchesInterfaceNormalFlux_three :
    MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar 3 q nx ny fStarNorm ↔ ∀ k : Fin 4,
      gStar q (Fin.last N) k = contravariantNumFluxY
        (nx * fStarNorm k) (ny * fStarNorm k) (yξ q (Fin.last N)) (xξ q (Fin.last N)) := Iff.rfl
end MatchesDef

private noncomputable def elemFaceEntropyFlux (N : ℕ) (γ : ℝ)
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
    (fStar gStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) (f : Fin 4) : ℝ :=
  ∑ q : Fin (N + 1), gllWeights N q *
    (![contraEntropyPotentialX (gridBdryTrace N yη f q) (gridBdryTrace N xη f q)
         (faceTrace U f q),
       contraEntropyPotentialY (gridBdryTrace N yξ f q) (gridBdryTrace N xξ f q)
         (faceTrace U f q)] ⬝ᵥ refFaceNormal f -
     ∑ k : Fin 4, contraNormalTrace N (fun i j ↦ fStar i j k) (fun i j ↦ gStar i j k) f q *
       eulerEntropyVar2D γ (faceTrace U f q) k)

private lemma trueEqSSRHS_eq_sum_elemFaceEntropyFlux (N : ℕ) (γ : ℝ)
    (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
    (fStar gStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) :
    trueEqSSRHS N γ xξ xη yξ yη fStar gStar U =
      ∑ f : Fin 4, elemFaceEntropyFlux N γ xξ xη yξ yη fStar gStar U f := by
  rw [trueEqSSRHS_eq_explicit, Fin.sum_univ_four]
  simp only [elemFaceEntropyFlux, refFaceNormal_zero, refFaceNormal_one, refFaceNormal_two,
    refFaceNormal_three, gridBdryTrace_zero, gridBdryTrace_one, gridBdryTrace_two,
    gridBdryTrace_three, faceTrace_zero, faceTrace_one, faceTrace_two, faceTrace_three,
    contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two, contraNormalTrace_three,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
    Finset.sum_neg_distrib, mul_neg, mul_one, mul_zero, add_zero, zero_add, sub_neg_eq_add,
    mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

private lemma elemFaceEntropyFlux_eq_signed (N : ℕ) (γ : ℝ)
    {xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {f : Fin 4} {wEdge nx ny : Fin (N + 1) → ℝ} {fStarNorm : Fin (N + 1) → Fin 4 → ℝ}
    {s : ℝ} (hs : ∀ q, faceNansonWeight xξ xη yξ yη f q = s • ![wEdge q * nx q, wEdge q * ny q])
    (hunit : ∀ q, nx q ^ 2 + ny q ^ 2 = 1)
    (hmatch : ∀ q, MatchesInterfaceNormalFlux N xξ xη yξ yη fStar gStar f q (nx q) (ny q)
      (fStarNorm q)) :
    elemFaceEntropyFlux N γ xξ xη yξ yη fStar gStar U f =
      ∑ q : Fin (N + 1), s * wEdge q *
        ((eulerEntropyPotential2DX (faceTrace U f q) * nx q +
          eulerEntropyPotential2DY (faceTrace U f q) * ny q) -
         (eulerEntropyVar2D γ (faceTrace U f q) ⬝ᵥ fStarNorm q)) := by
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hW0 : gllWeights N q * nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q)
      (gridBdryTrace N yξ f q) (gridBdryTrace N yη f q) (refFaceNormal f) 0 =
      s * (wEdge q * nx q) := congr_fun (hs q) 0
  have hW1 : gllWeights N q * nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q)
      (gridBdryTrace N yξ f q) (gridBdryTrace N yη f q) (refFaceNormal f) 1 =
      s * (wEdge q * ny q) := congr_fun (hs q) 1
  have hpot : gllWeights N q * (![contraEntropyPotentialX (gridBdryTrace N yη f q)
      (gridBdryTrace N xη f q) (faceTrace U f q), contraEntropyPotentialY
      (gridBdryTrace N yξ f q) (gridBdryTrace N xξ f q) (faceTrace U f q)] ⬝ᵥ
      refFaceNormal f) = s * wEdge q * (eulerEntropyPotential2DX (faceTrace U f q) * nx q +
      eulerEntropyPotential2DY (faceTrace U f q) * ny q) := by
    rw [contraEntropyPotentialX_eq_numFlux, contraEntropyPotentialY_eq_numFlux,
      ← pushforward_nanson_eq]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination eulerEntropyPotential2DX (faceTrace U f q) * hW0 +
      eulerEntropyPotential2DY (faceTrace U f q) * hW1
  have hk : ∀ k : Fin 4, gllWeights N q *
      contraNormalTrace N (fun i j ↦ fStar i j k) (fun i j ↦ gStar i j k) f q =
      s * wEdge q * fStarNorm q k := fun k ↦ by
    have hmk := hmatch q k
    have htr : contraNormalTrace N (fun i j ↦ fStar i j k) (fun i j ↦ gStar i j k) f q =
        ![contravariantNumFluxX (nx q * fStarNorm q k) (ny q * fStarNorm q k)
            (gridBdryTrace N yη f q) (gridBdryTrace N xη f q),
          contravariantNumFluxY (nx q * fStarNorm q k) (ny q * fStarNorm q k)
            (gridBdryTrace N yξ f q) (gridBdryTrace N xξ f q)] ⬝ᵥ refFaceNormal f := by
      fin_cases f <;> dsimp at hmk ⊢ <;>
        simp [contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two,
          contraNormalTrace_three, gridBdryTrace_zero, gridBdryTrace_one, gridBdryTrace_two,
          gridBdryTrace_three, refFaceNormal_zero, refFaceNormal_one, refFaceNormal_two,
          refFaceNormal_three, dotProduct, Fin.sum_univ_two, hmk]
    rw [htr, ← pushforward_nanson_eq]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomb : gllWeights N q * (nx q * fStarNorm q k * nansonNormal2D
        (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q) (gridBdryTrace N yξ f q)
        (gridBdryTrace N yη f q) (refFaceNormal f) 0 + ny q * fStarNorm q k *
        nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q)
        (gridBdryTrace N yξ f q) (gridBdryTrace N yη f q) (refFaceNormal f) 1) =
        s * wEdge q * (nx q ^ 2 + ny q ^ 2) * fStarNorm q k := by
      linear_combination nx q * fStarNorm q k * hW0 + ny q * fStarNorm q k * hW1
    rw [hcomb, hunit q, mul_one]
  have hflux : gllWeights N q * (∑ k : Fin 4, contraNormalTrace N (fun i j ↦ fStar i j k)
      (fun i j ↦ gStar i j k) f q * eulerEntropyVar2D γ (faceTrace U f q) k) =
      s * wEdge q * (eulerEntropyVar2D γ (faceTrace U f q) ⬝ᵥ fStarNorm q) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination eulerEntropyVar2D γ (faceTrace U f q) k * hk k
  change gllWeights N q * (_ - _) = _; rw [mul_sub, hpot, hflux]; ring

/-- Exact multi-element discrete entropy balance identity summing interface entropy jumps over
`ifaces`. -/
theorem multi_element_entropy_balance_eq {ι : Type*} [Fintype ι] {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : ι → Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {ifaces : Finset (CurvedInteriorInterface ι N)}
    {fStarNorm : CurvedInteriorInterface ι N → Fin (N + 1) → Fin 4 → ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMesh : IsPeriodicCurvedMesh2D N xξ xη yξ yη ifaces)
    (hMetric : ∀ e, SatisfiesDiscreteMetric2D N (xξ e) (xη e) (yξ e) (yη e))
    (hU : ∀ e p1 p2, U e p1 p2 ∈ eulerAdmissible2D)
    (hES : ∀ e, IsESDGSEMElement N γ (xξ e) (xη e) (yξ e) (yη e) (J e) (fStar e) (gStar e)
      (U e) (Ut e))
    (hMatch : ∀ iface ∈ ifaces, ∀ q,
      MatchesInterfaceNormalFlux N (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL)
        (fStar iface.eL) (gStar iface.eL) iface.fL q (iface.nx q) (iface.ny q)
        (fStarNorm iface q) ∧
      MatchesInterfaceNormalFlux N (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR)
        (fStar iface.eR) (gStar iface.eR) iface.fR q (iface.nx q) (iface.ny q)
        (fStarNorm iface q)) :
    (∑ e : ι, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J e p1 p2 *
        (eulerEntropyVar2D γ (U e p1 p2) ⬝ᵥ Ut e p1 p2)) =
      ∑ iface ∈ ifaces, ∑ q : Fin (N + 1), iface.wEdge q *
        ((eulerEntropyVar2D γ (faceTrace (U iface.eR) iface.fR q) -
          eulerEntropyVar2D γ (faceTrace (U iface.eL) iface.fL q)) ⬝ᵥ fStarNorm iface q -
         ((eulerEntropyPotential2DX (faceTrace (U iface.eR) iface.fR q) -
           eulerEntropyPotential2DX (faceTrace (U iface.eL) iface.fL q)) * iface.nx q +
          (eulerEntropyPotential2DY (faceTrace (U iface.eR) iface.fR q) -
           eulerEntropyPotential2DY (faceTrace (U iface.eL) iface.fL q)) * iface.ny q)) := by
  have helem : ∀ e : ι, (∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J e p1 p2 *
      (eulerEntropyVar2D γ (U e p1 p2) ⬝ᵥ Ut e p1 p2)) =
      ∑ f : Fin 4, elemFaceEntropyFlux N γ (xξ e) (xη e) (yξ e) (yη e)
        (fStar e) (gStar e) (U e) f := fun e ↦
    (lemma1_entropy_balance hN hγ (hMetric e) (hU e) (hES e)).trans
      (trueEqSSRHS_eq_sum_elemFaceEntropyFlux N γ _ _ _ _ _ _ _)
  simp_rw [helem]
  rw [sum_elem_face_eq_sum_ifaces hMesh
    (fun e f ↦ elemFaceEntropyFlux N γ (xξ e) (xη e) (yξ e) (yη e) (fStar e) (gStar e) (U e) f)]
  refine Finset.sum_congr rfl fun iface hmem ↦ ?_
  have hL := elemFaceEntropyFlux_eq_signed (s := 1) N γ (U := U iface.eL)
    (fun q ↦ (hMesh.2.2 iface hmem q).2.2.1.trans (one_smul ℝ _).symm)
    (fun q ↦ (hMesh.2.2 iface hmem q).2.1) (fun q ↦ (hMatch iface hmem q).1)
  have hR := elemFaceEntropyFlux_eq_signed (s := -1) N γ (U := U iface.eR)
    (fun q ↦ (hMesh.2.2 iface hmem q).2.2.2.trans (neg_one_smul ℝ _).symm)
    (fun q ↦ (hMesh.2.2 iface hmem q).2.1) (fun q ↦ (hMatch iface hmem q).2)
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [sub_dotProduct]; ring

/-- **Theorem 3.2 (`\eqref{eq_ssg}`)**: Global multi-element discrete entropy stability of the
curvilinear ES-DGSEM on periodic meshes with entropy-stable interface fluxes `\eqref{eq:esf}`. -/
theorem theorem3_2_multi_element_entropy_stability {ι : Type*} [Fintype ι] {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : ι → Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {ifaces : Finset (CurvedInteriorInterface ι N)}
    {fStarNorm : CurvedInteriorInterface ι N → Fin (N + 1) → Fin 4 → ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMesh : IsPeriodicCurvedMesh2D N xξ xη yξ yη ifaces)
    (hMetric : ∀ e, SatisfiesDiscreteMetric2D N (xξ e) (xη e) (yξ e) (yη e))
    (hU : ∀ e p1 p2, U e p1 p2 ∈ eulerAdmissible2D)
    (hES : ∀ e, IsESDGSEMElement N γ (xξ e) (xη e) (yξ e) (yη e) (J e) (fStar e) (gStar e)
      (U e) (Ut e))
    (hMatch : ∀ iface ∈ ifaces, ∀ q,
      MatchesInterfaceNormalFlux N (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL)
        (fStar iface.eL) (gStar iface.eL) iface.fL q (iface.nx q) (iface.ny q)
        (fStarNorm iface q) ∧
      MatchesInterfaceNormalFlux N (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR)
        (fStar iface.eR) (gStar iface.eR) iface.fR q (iface.nx q) (iface.ny q)
        (fStarNorm iface q))
    (hESF : ∀ iface ∈ ifaces, ∀ q,
      IsEntropyStableInterfaceFlux2D γ (fStarNorm iface q) (iface.nx q) (iface.ny q)
        (faceTrace (U iface.eL) iface.fL q) (faceTrace (U iface.eR) iface.fR q)) :
    ∑ e : ι, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J e p1 p2 *
        (eulerEntropyVar2D γ (U e p1 p2) ⬝ᵥ Ut e p1 p2) ≤ 0 := by
  rw [multi_element_entropy_balance_eq hN hγ hMesh hMetric hU hES hMatch]
  exact Finset.sum_nonpos fun iface hmem ↦ Finset.sum_nonpos fun q _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hMesh.2.2 iface hmem q).1
      ((isEntropyStableInterfaceFlux2D_iff _ _ _ _ _ _).mp (hESF iface hmem q))

/-- **Theorem 3.2 (`\eqref{eq_ssg}`) — Time-Derivative Form**: Global discrete entropy time
derivative `∑ e, ∑ p1, ∑ p2, w_{p1} w_{p2} J^e_{p1,p2} ∂_t η(U^e_{p1,p2}) ≤ 0` via
`hasDerivAt_eulerEntropy2D_comp`. -/
theorem theorem3_2_multi_element_entropy_deriv_nonpos {ι : Type*} [Fintype ι] {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : ι → Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ucurve : ℝ → ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ut : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {ifaces : Finset (CurvedInteriorInterface ι N)}
    {fStarNorm : CurvedInteriorInterface ι N → Fin (N + 1) → Fin 4 → ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMesh : IsPeriodicCurvedMesh2D N xξ xη yξ yη ifaces)
    (hMetric : ∀ e, SatisfiesDiscreteMetric2D N (xξ e) (xη e) (yξ e) (yη e))
    (hU0 : ∀ e p1 p2, Ucurve 0 e p1 p2 ∈ eulerAdmissible2D)
    (hd : ∀ e p1 p2, HasDerivAt (fun τ ↦ Ucurve τ e p1 p2) (Ut e p1 p2) 0)
    (hES : ∀ e, IsESDGSEMElement N γ (xξ e) (xη e) (yξ e) (yη e) (J e) (fStar e) (gStar e)
      (Ucurve 0 e) (Ut e))
    (hMatch : ∀ iface ∈ ifaces, ∀ q,
      MatchesInterfaceNormalFlux N (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL)
        (fStar iface.eL) (gStar iface.eL) iface.fL q (iface.nx q) (iface.ny q)
        (fStarNorm iface q) ∧
      MatchesInterfaceNormalFlux N (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR)
        (fStar iface.eR) (gStar iface.eR) iface.fR q (iface.nx q) (iface.ny q)
        (fStarNorm iface q))
    (hESF : ∀ iface ∈ ifaces, ∀ q,
      IsEntropyStableInterfaceFlux2D γ (fStarNorm iface q) (iface.nx q) (iface.ny q)
        (faceTrace (Ucurve 0 iface.eL) iface.fL q)
        (faceTrace (Ucurve 0 iface.eR) iface.fR q)) :
    ∑ e : ι, ∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J e p1 p2 *
        deriv (fun τ ↦ eulerEntropy2D γ (Ucurve τ e p1 p2)) 0 ≤ 0 := by
  have hderiv : ∀ e p1 p2, deriv (fun τ ↦ eulerEntropy2D γ (Ucurve τ e p1 p2)) 0 =
      eulerEntropyVar2D γ (Ucurve 0 e p1 p2) ⬝ᵥ Ut e p1 p2 := fun e p1 p2 ↦
    (hasDerivAt_eulerEntropy2D_comp hγ (hd e p1 p2) (hU0 e p1 p2)).deriv
  simp_rw [hderiv]
  exact theorem3_2_multi_element_entropy_stability hN hγ hMesh hMetric hU0 hES hMatch hESF

/-! ### 3. Global DG Space $V_h$, Semidiscrete System, and SSP-RK3 Time Integration -/

section GlobalDG
variable {ι : Type*} (N : ℕ) (Ω : Set (Fin 2 → ℝ)) (Φ : ι → ℝ → ℝ → Fin 2 → ℝ)

/-- Global discontinuous finite element space
`V_h = { v ∈ L^2(Ω) : ∃ p_e ∈ Q_N(Ω_ref), v ∘ Φ^e = p_e on (-1, 1)^2 ∀ e }` (`\eqref{eq_semi_dis}`).
-/
def globalDGSubmodule : Submodule ℝ ((Fin 2 → ℝ) → ℝ) where
  carrier := {v | MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) ∧
    ∀ e : ι, ∃ p ∈ qnRefSubmodule N,
      ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, v (Φ e ξ η) = p ξ η}
  zero_mem' := ⟨MeasureTheory.MemLp.zero,
    fun _ ↦ ⟨0, (qnRefSubmodule N).zero_mem, fun _ _ _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro u v ⟨huL2, huP⟩ ⟨hvL2, hvP⟩; refine ⟨huL2.add hvL2, fun e ↦ ?_⟩
    obtain ⟨pu, hpu, hpu_eq⟩ := huP e; obtain ⟨pv, hpv, hpv_eq⟩ := hvP e
    exact ⟨pu + pv, (qnRefSubmodule N).add_mem hpu hpv,
      fun ξ hξ η hη ↦ by simp [hpu_eq ξ hξ η hη, hpv_eq ξ hξ η hη]⟩
  smul_mem' := by
    rintro c u ⟨huL2, huP⟩; refine ⟨huL2.const_smul c, fun e ↦ ?_⟩
    obtain ⟨pu, hpu, hpu_eq⟩ := huP e
    exact ⟨c • pu, (qnRefSubmodule N).smul_mem c hpu, fun ξ hξ η hη ↦ by simp [hpu_eq ξ hξ η hη]⟩
theorem globalDGSubmodule_def :
    (globalDGSubmodule N Ω Φ : Set ((Fin 2 → ℝ) → ℝ)) =
      {v | MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) ∧
        ∀ e : ι, ∃ p ∈ qnRefSubmodule N,
          ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, v (Φ e ξ η) = p ξ η} := by
  ext v; rfl
@[simp, grind =] theorem mem_globalDGSubmodule_iff (v : (Fin 2 → ℝ) → ℝ) :
    v ∈ globalDGSubmodule N Ω Φ ↔
      MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) ∧
        ∀ e : ι, ∃ p ∈ qnRefSubmodule N,
          ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1, ∀ η ∈ Set.Ioo (-1 : ℝ) 1, v (Φ e ξ η) = p ξ η := Iff.rfl
end GlobalDG

section SemidiscreteRHS
variable {ι : Type*} (N : ℕ) (γ : ℝ) (xξ xη yξ yη J : ι → Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar : (ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) →
    ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Semidiscrete ES-DGSEM right-hand side operator `L_h(U)` (`\eqref{eq_semi_dis}`). -/
def semidiscreteESDGSEMRHS (U : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (e : ι) (p1 p2 : Fin (N + 1)) (k : Fin 4) : ℝ :=
  -(esDgsemVolumeTerm N γ (xξ e) (xη e) (yξ e) (yη e) (U e) p1 p2 k +
    dgsemBdryPenalty N
      (fun i j ↦ eulerContraFluxX γ (yη e i j) (xη e i j) (U e i j) k - fStar U e i j k)
      (fun i j ↦ eulerContraFluxY γ (yξ e i j) (xξ e i j) (U e i j) k - gStar U e i j k)
      p1 p2 / (gllWeights N p1 * gllWeights N p2)) / J e p1 p2
theorem semidiscreteESDGSEMRHS_def :
    semidiscreteESDGSEMRHS N γ xξ xη yξ yη J fStar gStar = fun U e p1 p2 k ↦
      -(esDgsemVolumeTerm N γ (xξ e) (xη e) (yξ e) (yη e) (U e) p1 p2 k +
        dgsemBdryPenalty N
          (fun i j ↦ eulerContraFluxX γ (yη e i j) (xη e i j) (U e i j) k - fStar U e i j k)
          (fun i j ↦ eulerContraFluxY γ (yξ e i j) (xξ e i j) (U e i j) k - gStar U e i j k)
          p1 p2 / (gllWeights N p1 * gllWeights N p2)) / J e p1 p2 := by rfl
@[simp, grind =] theorem semidiscreteESDGSEMRHS_apply
    (U : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (e : ι) (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    semidiscreteESDGSEMRHS N γ xξ xη yξ yη J fStar gStar U e p1 p2 k =
      -(esDgsemVolumeTerm N γ (xξ e) (xη e) (yξ e) (yη e) (U e) p1 p2 k +
        dgsemBdryPenalty N
          (fun i j ↦ eulerContraFluxX γ (yη e i j) (xη e i j) (U e i j) k - fStar U e i j k)
          (fun i j ↦ eulerContraFluxY γ (yξ e i j) (xξ e i j) (U e i j) k - gStar U e i j k)
          p1 p2 / (gllWeights N p1 * gllWeights N p2)) / J e p1 p2 := by rfl
end SemidiscreteRHS

/-- Equivalence between `IsESDGSEMElement` and `Ut = semidiscreteESDGSEMRHS ... U` for `1 ≤ N`
and nonvanishing Jacobians `J e p1 p2 ≠ 0`. -/
theorem isESDGSEMElement_iff_eq_semidiscreteESDGSEMRHS {ι : Type*} {N : ℕ} (γ : ℝ)
    (xξ xη yξ yη J : ι → Fin (N + 1) → Fin (N + 1) → ℝ)
    (fStar gStar : (ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) →
      ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (U Ut : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (hN : 1 ≤ N) (hJ : ∀ e p1 p2, J e p1 p2 ≠ 0) :
    (∀ e, IsESDGSEMElement N γ (xξ e) (xη e) (yξ e) (yη e) (J e)
        (fStar U e) (gStar U e) (U e) (Ut e)) ↔
      Ut = semidiscreteESDGSEMRHS N γ xξ xη yξ yη J fStar gStar U := by
  have hw : ∀ p : Fin (N + 1), gllWeights N p ≠ 0 := fun p ↦ (gllWeights_pos hN p).ne'
  simp only [isESDGSEMElement_iff, esDgsemSemidiscrete_apply, funext_iff,
    semidiscreteESDGSEMRHS_apply]
  refine ⟨fun h e p1 p2 k ↦ ?_, fun h e p1 p2 k ↦ ?_⟩
  · have he := h e p1 p2 k
    have hw12 : gllWeights N p1 * gllWeights N p2 ≠ 0 := mul_ne_zero (hw p1) (hw p2)
    rw [eq_div_iff (hJ e p1 p2), eq_neg_iff_add_eq_zero, ← mul_left_inj' hw12, zero_mul]
    calc (Ut e p1 p2 k * J e p1 p2 + (esDgsemVolumeTerm N γ (xξ e) (xη e) (yξ e) (yη e) (U e) p1
          p2 k + dgsemBdryPenalty N (fun i j ↦ eulerContraFluxX γ (yη e i j) (xη e i j) (U e i j)
          k - fStar U e i j k) (fun i j ↦ eulerContraFluxY γ (yξ e i j) (xξ e i j) (U e i j) k -
          gStar U e i j k) p1 p2 / (gllWeights N p1 * gllWeights N p2))) *
          (gllWeights N p1 * gllWeights N p2)
      _ = gllWeights N p1 * gllWeights N p2 * (J e p1 p2 * Ut e p1 p2 k + esDgsemVolumeTerm N γ
          (xξ e) (xη e) (yξ e) (yη e) (U e) p1 p2 k) + dgsemBdryPenalty N (fun i j ↦
          eulerContraFluxX γ (yη e i j) (xη e i j) (U e i j) k - fStar U e i j k) (fun i j ↦
          eulerContraFluxY γ (yξ e i j) (xξ e i j) (U e i j) k - gStar U e i j k) p1 p2 := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hw12]; ring
      _ = 0 := he
  · rw [h e p1 p2 k]
    have hw12 : gllWeights N p1 * gllWeights N p2 ≠ 0 := mul_ne_zero (hw p1) (hw p2)
    rw [mul_div_cancel₀ _ (hJ e p1 p2), neg_add_eq_sub, sub_add_cancel_left,
      mul_neg, mul_div_cancel₀ _ hw12, neg_add_cancel]

section SSPRK3Defs
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V → V) (Δt : ℝ)

/-- Stage sequence `U^{(0)}, U^{(1)}, U^{(2)}, U^{(3)}` of the 3-stage SSP-RK3 method
`\eqref{eq_RK3}`. -/
def sspRK3Stages (u₀ : V) : ℕ → V
  | 0 => u₀
  | 1 => u₀ + Δt • L u₀
  | 2 => let u₁ := u₀ + Δt • L u₀; (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
  | 3 => let u₁ := u₀ + Δt • L u₀
    let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
    (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₂ + (2 * Δt / 3) • L u₂
  | n + 4 => shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ (n + 4)
theorem sspRK3Stages_def : sspRK3Stages L Δt = fun u₀ n ↦ match n with
    | 0 => u₀
    | 1 => u₀ + Δt • L u₀
    | 2 => let u₁ := u₀ + Δt • L u₀; (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
    | 3 => let u₁ := u₀ + Δt • L u₀
      let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₂ + (2 * Δt / 3) • L u₂
    | k + 4 => shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ (k + 4) := by rfl
@[simp, grind =] theorem sspRK3Stages_zero (u₀ : V) : sspRK3Stages L Δt u₀ 0 = u₀ := by rfl
@[simp, grind =] theorem sspRK3Stages_one (u₀ : V) :
    sspRK3Stages L Δt u₀ 1 = u₀ + Δt • L u₀ := by rfl
@[simp, grind =] theorem sspRK3Stages_two (u₀ : V) : sspRK3Stages L Δt u₀ 2 =
    (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₀ + Δt • L u₀) +
      (Δt / 4) • L (u₀ + Δt • L u₀) := by rfl
@[simp, grind =] theorem sspRK3Stages_three (u₀ : V) : sspRK3Stages L Δt u₀ 3 =
    let u₁ := u₀ + Δt • L u₀
    let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
    (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₂ + (2 * Δt / 3) • L u₂ := by rfl
@[simp, grind =] theorem sspRK3Stages_add_four (u₀ : V) (n : ℕ) : sspRK3Stages L Δt u₀ (n + 4) =
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ (n + 4) := by rfl

/-- One full time step `U^{n+1} = U^{(3)}` of the 3-stage SSP-RK3 method `\eqref{eq_RK3}`. -/
def sspRK3Step (u₀ : V) : V := sspRK3Stages L Δt u₀ 3
theorem sspRK3Step_def : sspRK3Step L Δt = fun u₀ ↦ sspRK3Stages L Δt u₀ 3 := by rfl
@[simp, grind =] theorem sspRK3Step_apply (u₀ : V) : sspRK3Step L Δt u₀ =
    let u₁ := u₀ + Δt • L u₀
    let u₂ := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₁ + (Δt / 4) • L u₁
    (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₂ + (2 * Δt / 3) • L u₂ := by rfl
end SSPRK3Defs

/-- Exact identification of `sspRK3Stages` with `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`.
-/
theorem sspRK3Stages_eq_shuOsherStages {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    sspRK3Stages L Δt u₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ := by
  have ha10 : shuOsherRK3Alpha 1 0 = 1 := rfl
  have hb10 : shuOsherRK3Beta 1 0 = 1 := rfl
  have ha20 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
  have hb20 : shuOsherRK3Beta 2 0 = 0 := rfl
  have ha21 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
  have hb21 : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
  have ha30 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have hb30 : shuOsherRK3Beta 3 0 = 0 := rfl
  have ha31 : shuOsherRK3Alpha 3 1 = 0 := rfl
  have hb31 : shuOsherRK3Beta 3 1 = 0 := rfl
  have ha32 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  have hb32 : shuOsherRK3Beta 3 2 = 2 / 3 := rfl
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 = u₀ + Δt • L u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, shuOsherStages_zero, ha10, hb10]; module
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₀ + Δt • L u₀) +
        (Δt / 4) • L (u₀ + Δt • L u₀) := by
    rw [shuOsherStages_succ, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, shuOsherStages_zero, hs1, ha20, hb20, ha21, hb21]; module
  ext n; rcases n with _ | _ | _ | _ | k
  · rw [sspRK3Stages_zero, shuOsherStages_zero]
  · rw [sspRK3Stages_one, hs1]
  · rw [sspRK3Stages_two, hs2]
  · rw [sspRK3Stages_three, shuOsherStages_succ, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero, hs2,
      ha30, hb30, ha31, hb31, ha32, hb32]; module
  · rfl

/-- Exact identification of `sspRK3Step` with stage 3 of `shuOsherStages`. -/
theorem sspRK3Step_eq_shuOsherStages_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u₀ : V) :
    sspRK3Step L Δt u₀ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 := by
  change sspRK3Stages L Δt u₀ 3 = _; rw [sspRK3Stages_eq_shuOsherStages]

/-- **SSP-RK3 Convex Stability (`\eqref{eq_RK3}`)**: if `J : V → ℝ` is convex on `V` and forward
Euler `u + τ • L u` satisfies `J (u + τ • L u) ≤ J u` for all `0 ≤ τ ≤ τ_FE`, then for
`0 ≤ Δt ≤ τ_FE`, every SSP-RK3 stage `0 ≤ i ≤ 3` and `sspRK3Step L Δt u₀` satisfy `J ≤ J u₀`. -/
theorem sspRK3Step_convex_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 3, J (sspRK3Stages L Δt u₀ i) ≤ J u₀) ∧ J (sspRK3Step L Δt u₀) ≤ J u₀ := by
  change (∀ i ≤ 3, J (sspRK3Stages L Δt u₀ i) ≤ J u₀) ∧ J (sspRK3Stages L Δt u₀ 3) ≤ J u₀
  simp_rw [sspRK3Stages_eq_shuOsherStages]
  exact shuOsherRK3_strong_stability u₀ hJ hFE hΔt_nonneg hΔt_le

section ElemCellAvgDef
variable (N : ℕ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)

/-- Weighted LGL cell average of conservative state `U` on an element (`Fin 4 → ℝ`). -/
def elemCellAvg (U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
    gllWeights N p1 * gllWeights N p2 * J p1 p2 * U p1 p2 k) /
    (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1), gllWeights N p1 * gllWeights N p2 * J p1 p2)
theorem elemCellAvg_def : elemCellAvg N J = fun U k ↦
    (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
      gllWeights N p1 * gllWeights N p2 * J p1 p2 * U p1 p2 k) /
      (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1), gllWeights N p1 * gllWeights N p2 * J p1 p2) := by
  rfl
@[simp, grind =] theorem elemCellAvg_apply
    (U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) (k : Fin 4) :
    elemCellAvg N J U k =
      (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
        gllWeights N p1 * gllWeights N p2 * J p1 p2 * U p1 p2 k) /
        (∑ p1 : Fin (N + 1), ∑ p2 : Fin (N + 1),
          gllWeights N p1 * gllWeights N p2 * J p1 p2) := by rfl
end ElemCellAvgDef

private def elemCellAvgLinear {ι : Type*} (N : ℕ)
    (J : ι → Fin (N + 1) → Fin (N + 1) → ℝ) (e : ι) :
    (ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun U := elemCellAvg N (J e) (U e)
  map_add' U V := by
    ext k; simp only [elemCellAvg_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c U := by
    ext k; simp only [elemCellAvg_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

private lemma convex_cellAvgAdmissibleSet {ι : Type*} (N : ℕ)
    (J : ι → Fin (N + 1) → Fin (N + 1) → ℝ) :
    Convex ℝ {U : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ |
      ∀ e, elemCellAvg N (J e) (U e) ∈ eulerAdmissible2D} := by
  have heq : {U : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ |
      ∀ e, elemCellAvg N (J e) (U e) ∈ eulerAdmissible2D} =
      ⋂ e : ι, (elemCellAvgLinear N J e) ⁻¹' eulerAdmissible2D := by
    ext U; simp [elemCellAvgLinear]
  rw [heq]
  exact convex_iInter fun e ↦ convex_eulerAdmissible2D.linear_preimage (elemCellAvgLinear N J e)

/-- **SSP-RK3 Cell-Average Positivity / Admissibility Preservation** (Remark "Positivity
preservation", `main_V2.tex` L1322–1324): using `convex_eulerAdmissible2D`, if forward Euler
preserves cell-average admissibility for `0 ≤ τ ≤ τ_FE` and `0 ≤ Δt ≤ τ_FE`, then every SSP-RK3
stage `0 ≤ i ≤ 3` (and `sspRK3Step`) preserves cell-average admissibility. -/
theorem sspRK3Step_preserves_cellAvg_admissible {ι : Type*} (N : ℕ)
    (J : ι → Fin (N + 1) → Fin (N + 1) → ℝ)
    (L : (ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) →
      (ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ))
    {τ_FE Δt : ℝ} (U₀ : ι → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (hU₀ : ∀ e, elemCellAvg N (J e) (U₀ e) ∈ eulerAdmissible2D)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ U,
      (∀ e, elemCellAvg N (J e) (U e) ∈ eulerAdmissible2D) →
      ∀ e, elemCellAvg N (J e) (forwardEulerStep L τ U e) ∈ eulerAdmissible2D)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 3, ∀ e, elemCellAvg N (J e) (sspRK3Stages L Δt U₀ i e) ∈ eulerAdmissible2D) ∧
      (∀ e, elemCellAvg N (J e) (sspRK3Step L Δt U₀ e) ∈ eulerAdmissible2D) := by
  have hConv := convex_cellAvgAdmissibleSet N J
  have hΔt_mem : Δt ∈ Set.Icc 0 τ_FE := ⟨hΔt_nonneg, hΔt_le⟩
  have hs1 : ∀ e, elemCellAvg N (J e) (sspRK3Stages L Δt U₀ 1 e) ∈ eulerAdmissible2D := by
    rw [sspRK3Stages_one]; exact hFE Δt hΔt_mem U₀ hU₀
  have hs2 : ∀ e, elemCellAvg N (J e) (sspRK3Stages L Δt U₀ 2 e) ∈ eulerAdmissible2D := by
    have hstep : sspRK3Stages L Δt U₀ 2 =
        (3 / 4 : ℝ) • U₀ + (1 / 4 : ℝ) • forwardEulerStep L Δt (sspRK3Stages L Δt U₀ 1) := by
      rw [sspRK3Stages_two, sspRK3Stages_one, forwardEulerStep_apply]; module
    rw [hstep]
    exact hConv hU₀ (hFE Δt hΔt_mem _ hs1) (by norm_num) (by norm_num) (by norm_num)
  have hs3 : ∀ e, elemCellAvg N (J e) (sspRK3Stages L Δt U₀ 3 e) ∈ eulerAdmissible2D := by
    have hstep : sspRK3Stages L Δt U₀ 3 =
        (1 / 3 : ℝ) • U₀ + (2 / 3 : ℝ) • forwardEulerStep L Δt (sspRK3Stages L Δt U₀ 2) := by
      rw [sspRK3Stages_three, sspRK3Stages_two, forwardEulerStep_apply]; module
    rw [hstep]
    exact hConv hU₀ (hFE Δt hΔt_mem _ hs2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun i hi ↦ ?_, hs3⟩
  interval_cases i <;> [exact hU₀; exact hs1; exact hs2; exact hs3]

/-! ### 4. Unconditional Curved $2 \times 2$ Periodic Mesh Non-Vacuity Witness -/

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> decide

private lemma gllNodes_one_val (k : Fin 2) : gllNodes 1 k = if k = 0 then -1 else 1 := by
  rw [gllNodes_apply, gllRefNodes_one_eq]; fin_cases k <;> rfl

private lemma gllWeights_one_val (q : Fin 2) : gllWeights 1 q = 1 := by
  rw [gllWeights_apply, gllRefWeights_one_eq]; fin_cases q <;> rfl

private lemma nodalPartialXi_one_eq (u : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    nodalPartialXi 1 u i j = (u 1 j - u 0 j) / 2 := by
  let p : ℝ[X] := Polynomial.C ((u 0 j + u 1 j) / 2) +
    Polynomial.C ((u 1 j - u 0 j) / 2) * Polynomial.X
  have hp : p.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <| by
    rw [Polynomial.natDegree_C]
    exact max_le (Nat.zero_le 1)
      ((Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le)
  have hev : ∀ k : Fin 2, p.eval (gllNodes 1 k) = u k j := fun k ↦ by
    rw [gllNodes_one_val]; fin_cases k <;> simp [p] <;> ring
  have hsum : ∑ m : Fin 2, gllDiff 1 i m * u m j = p.derivative.eval (gllNodes 1 i) := by
    simp_rw [← hev]; exact gllDiff_eval_poly hp i
  rw [nodalPartialXi_apply, hsum]; simp [p]

private lemma nodalPartialEta_one_eq (u : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    nodalPartialEta 1 u i j = (u i 1 - u i 0) / 2 := by
  let p : ℝ[X] := Polynomial.C ((u i 0 + u i 1) / 2) +
    Polynomial.C ((u i 1 - u i 0) / 2) * Polynomial.X
  have hp : p.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <| by
    rw [Polynomial.natDegree_C]
    exact max_le (Nat.zero_le 1)
      ((Polynomial.natDegree_C_mul_le _ Polynomial.X).trans Polynomial.natDegree_X_le)
  have hev : ∀ k : Fin 2, p.eval (gllNodes 1 k) = u i k := fun k ↦ by
    rw [gllNodes_one_val]; fin_cases k <;> simp [p] <;> ring
  have hsum : ∑ m : Fin 2, gllDiff 1 j m * u i m = p.derivative.eval (gllNodes 1 j) := by
    simp_rw [← hev]; exact gllDiff_eval_poly hp j
  rw [nodalPartialEta_apply, hsum]; simp [p]

private lemma faceNansonWeight_one_apply (xξ xη yξ yη : Fin 2 → Fin 2 → ℝ)
    (f : Fin 4) (q : Fin 2) :
    faceNansonWeight xξ xη yξ yη f q = match f with
      | 0 => ![-(yη 0 q), xη 0 q]
      | 1 => ![yη 1 q, -(xη 1 q)]
      | 2 => ![yξ q 0, -(xξ q 0)]
      | 3 => ![-(yξ q 1), xξ q 1] := by
  rw [faceNansonWeight_apply, gllWeights_one_val, one_smul]
  fin_cases f <;> ext k <;> fin_cases k <;>
    simp [nansonNormal2D_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def mkWitnessIface (eL : Fin 2 × Fin 2) (fL : Fin 4)
    (eR : Fin 2 × Fin 2) (fR : Fin 4) (Wx Wy : Fin 2 → ℝ) :
    CurvedInteriorInterface (Fin 2 × Fin 2) 1 where
  eL := eL
  fL := fL
  eR := eR
  fR := fR
  wEdge q := Real.sqrt (Wx q ^ 2 + Wy q ^ 2)
  nx q := Wx q / Real.sqrt (Wx q ^ 2 + Wy q ^ 2)
  ny q := Wy q / Real.sqrt (Wx q ^ 2 + Wy q ^ 2)

private noncomputable def mkWitnessIfaceAt
    (xξ xη yξ yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ)
    (idx : Fin 2 × Fin 2 × Fin 2) : CurvedInteriorInterface (Fin 2 × Fin 2) 1 :=
  let e := (idx.1, idx.2.1)
  if idx.2.2 = 0 then
    mkWitnessIface e 1 (idx.1 + 1, idx.2.1) 0
      (fun q ↦ faceNansonWeight (xξ e) (xη e) (yξ e) (yη e) 1 q 0)
      (fun q ↦ faceNansonWeight (xξ e) (xη e) (yξ e) (yη e) 1 q 1)
  else
    mkWitnessIface e 3 (idx.1, idx.2.1 + 1) 2
      (fun q ↦ faceNansonWeight (xξ e) (xη e) (yξ e) (yη e) 3 q 0)
      (fun q ↦ faceNansonWeight (xξ e) (xη e) (yξ e) (yη e) 3 q 1)

private lemma mkWitnessIfaceAt_injective (xξ xη yξ yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ) :
    Function.Injective (mkWitnessIfaceAt xξ xη yξ yη) := by
  rintro ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ h
  have heL := congrArg CurvedInteriorInterface.eL h
  have hfL := congrArg CurvedInteriorInterface.fL h
  rcases fin2_cases d₁ with rfl | rfl <;> rcases fin2_cases d₂ with rfl | rfl <;>
    dsimp [mkWitnessIfaceAt, mkWitnessIface] at heL hfL
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heL; rfl
  · exact absurd hfL (by decide)
  · exact absurd hfL (by decide)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heL; rfl

private def witnessFaceInv (e : Fin 2 × Fin 2) (f : Fin 4) : Fin 2 × Fin 2 × Fin 2 :=
  match f with
  | 0 => (e.1 + 1, e.2, 0) | 1 => (e.1, e.2, 0) | 2 => (e.1, e.2 + 1, 1) | 3 => (e.1, e.2, 1)

private lemma witnessMesh_isPeriodic
    (xξ xη yξ yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ)
    (hnanson : ∀ idx : Fin 2 × Fin 2 × Fin 2, ∀ q : Fin 2,
      let ic := mkWitnessIfaceAt xξ xη yξ yη idx
      faceNansonWeight (xξ ic.eR) (xη ic.eR) (yξ ic.eR) (yη ic.eR) ic.fR q =
        -faceNansonWeight (xξ ic.eL) (xη ic.eL) (yξ ic.eL) (yη ic.eL) ic.fL q ∧
      0 < faceNansonWeight (xξ ic.eL) (xη ic.eL) (yξ ic.eL) (yη ic.eL) ic.fL q 0 ^ 2 +
        faceNansonWeight (xξ ic.eL) (xη ic.eL) (yξ ic.eL) (yη ic.eL) ic.fL q 1 ^ 2) :
    IsPeriodicCurvedMesh2D 1 xξ xη yξ yη
      (Finset.univ.map ⟨mkWitnessIfaceAt xξ xη yξ yη, mkWitnessIfaceAt_injective xξ xη yξ yη⟩) := by
  have hside : ∀ (idx : Fin 2 × Fin 2 × Fin 2) (e : Fin 2 × Fin 2) (f : Fin 4),
      ((mkWitnessIfaceAt xξ xη yξ yη idx).eL = e ∧ (mkWitnessIfaceAt xξ xη yξ yη idx).fL = f) ∨
      ((mkWitnessIfaceAt xξ xη yξ yη idx).eR = e ∧ (mkWitnessIfaceAt xξ xη yξ yη idx).fR = f) ↔
      idx = witnessFaceInv e f := by
    rintro ⟨a, b, d⟩ ⟨x, y⟩ f
    rcases fin2_cases d with rfl | rfl <;> fin_cases f <;>
      rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;>
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      dsimp [mkWitnessIfaceAt, mkWitnessIface, witnessFaceInv] <;> decide
  refine ⟨fun e f ↦ ?_, fun iface hmem ↦ ?_, fun iface hmem q ↦ ?_⟩
  · refine ⟨_, ⟨Finset.mem_map_of_mem _ (Finset.mem_univ (witnessFaceInv e f)),
      (hside (witnessFaceInv e f) e f).mpr rfl⟩, ?_⟩
    rintro iface' ⟨hmem', hor'⟩
    rcases Finset.mem_map.mp hmem' with ⟨idx', _, rfl⟩
    exact congrArg _ ((hside idx' e f).mp hor')
  · rcases Finset.mem_map.mp hmem with ⟨⟨a, b, d⟩, _, rfl⟩
    rcases fin2_cases d with rfl | rfl <;> exact fun h ↦ by
      have hf := (Prod.mk.inj h).2
      dsimp [mkWitnessIfaceAt, mkWitnessIface] at hf
      exact absurd hf (by decide)
  · rcases Finset.mem_map.mp hmem with ⟨idx, _, rfl⟩
    obtain ⟨hneg, hsq⟩ := hnanson idx q
    set ic := mkWitnessIfaceAt xξ xη yξ yη idx
    set W := faceNansonWeight (xξ ic.eL) (xη ic.eL) (yξ ic.eL) (yη ic.eL) ic.fL q
    have hr : Real.sqrt (W 0 ^ 2 + W 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
    have hvec : W = ![ic.wEdge q * ic.nx q, ic.wEdge q * ic.ny q] := by
      rcases idx with ⟨a, b, d⟩
      rcases fin2_cases d with rfl | rfl <;> ext k <;> fin_cases k <;>
        simpa [ic, W, mkWitnessIfaceAt, mkWitnessIface] using (mul_div_cancel₀ _ hr).symm
    have hunit : ic.nx q ^ 2 + ic.ny q ^ 2 = 1 := by
      have hxy : ic.nx q = W 0 / Real.sqrt (W 0 ^ 2 + W 1 ^ 2) ∧
          ic.ny q = W 1 / Real.sqrt (W 0 ^ 2 + W 1 ^ 2) := by
        rcases idx with ⟨a, b, d⟩; rcases fin2_cases d with rfl | rfl <;> exact ⟨rfl, rfl⟩
      rw [hxy.1, hxy.2, div_pow, div_pow, ← add_div, Real.sq_sqrt hsq.le, div_self hsq.ne']
    refine ⟨?_, hunit, hvec, hneg.trans (congrArg Neg.neg hvec)⟩
    rcases idx with ⟨a, b, d⟩; rcases fin2_cases d with rfl | rfl <;> exact Real.sqrt_nonneg _

private noncomputable def witnessMeshContraFlux
    (xξ xη yξ yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ)
    (ifaces : Finset (CurvedInteriorInterface (Fin 2 × Fin 2) 1))
    (hMesh : IsPeriodicCurvedMesh2D 1 xξ xη yξ yη ifaces)
    (fStarNorm : CurvedInteriorInterface (Fin 2 × Fin 2) 1 → Fin 2 → Fin 4 → ℝ) :
    ((Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 4 → ℝ) ×
    ((Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 4 → ℝ) :=
  let icOf (e : Fin 2 × Fin 2) (f : Fin 4) := Classical.choose (hMesh.1 e f).exists
  (fun e i j k ↦ let ic := icOf e (if i = 0 then 0 else 1)
    contravariantNumFluxX (ic.nx j * fStarNorm ic j k) (ic.ny j * fStarNorm ic j k)
      (yη e i j) (xη e i j),
   fun e i j k ↦ let ic := icOf e (if j = 0 then 2 else 3)
    contravariantNumFluxY (ic.nx i * fStarNorm ic i k) (ic.ny i * fStarNorm ic i k)
      (yξ e i j) (xξ e i j))

private lemma witnessMeshContraFlux_matches
    (xξ xη yξ yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ)
    (ifaces : Finset (CurvedInteriorInterface (Fin 2 × Fin 2) 1))
    (hMesh : IsPeriodicCurvedMesh2D 1 xξ xη yξ yη ifaces)
    (fStarNorm : CurvedInteriorInterface (Fin 2 × Fin 2) 1 → Fin 2 → Fin 4 → ℝ) :
    ∀ iface ∈ ifaces, ∀ q,
      MatchesInterfaceNormalFlux 1 (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).1 iface.eL)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).2 iface.eL)
        iface.fL q (iface.nx q) (iface.ny q) (fStarNorm iface q) ∧
      MatchesInterfaceNormalFlux 1 (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).1 iface.eR)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).2 iface.eR)
        iface.fR q (iface.nx q) (iface.ny q) (fStarNorm iface q) := by
  have hside : ∀ (e : Fin 2 × Fin 2) (f : Fin 4)
      (iface : CurvedInteriorInterface (Fin 2 × Fin 2) 1), iface ∈ ifaces →
      ((iface.eL = e ∧ iface.fL = f) ∨ (iface.eR = e ∧ iface.fR = f)) →
      ∀ q, MatchesInterfaceNormalFlux 1 (xξ e) (xη e) (yξ e) (yη e)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).1 e)
        ((witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm).2 e)
        f q (iface.nx q) (iface.ny q) (fStarNorm iface q) := by
    intro e f iface hmem hor q
    have heq : Classical.choose (hMesh.1 e f).exists = iface :=
      (hMesh.1 e f).unique (Classical.choose_spec (hMesh.1 e f).exists) ⟨hmem, hor⟩
    fin_cases f <;> simp [witnessMeshContraFlux, heq]
  intro iface hmem q
  exact ⟨hside iface.eL iface.fL iface hmem (Or.inl ⟨rfl, rfl⟩) q,
    hside iface.eR iface.fR iface hmem (Or.inr ⟨rfl, rfl⟩) q⟩

/-- **Unconditional Non-Vacuity Witness for Theorem 3.2**: an explicit curved bilinear
$2 \times 2$ periodic mesh (`N = 1`, `γ = 7 / 5`) with non-constant states across elements and
dissipative Chandrashekar interface fluxes satisfying every hypothesis of
`theorem3_2_multi_element_entropy_stability`. -/
theorem multi_element_periodic_curved_witness :
    let γ : ℝ := 7 / 5
    let xNode : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e i j ↦
      let ξ := gllNodes 1 i; let η := gllNodes 1 j
      (if e.1 = 0 then (ξ - 1) / 2 else (ξ + 1) / 2) +
        (1 / 20 : ℝ) * (if e.1 = 0 then ξ + 1 else 1 - ξ) * (if e.2 = 0 then η + 1 else 1 - η)
    let yNode : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e i j ↦
      let ξ := gllNodes 1 i; let η := gllNodes 1 j
      (if e.2 = 0 then (η - 1) / 2 else (η + 1) / 2) +
        (1 / 40 : ℝ) * (if e.1 = 0 then ξ + 1 else 1 - ξ) * (if e.2 = 0 then η + 1 else 1 - η)
    let xξ : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e ↦ nodalPartialXi 1 (xNode e)
    let xη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e ↦ nodalPartialEta 1 (xNode e)
    let yξ : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e ↦ nodalPartialXi 1 (yNode e)
    let yη : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ := fun e ↦ nodalPartialEta 1 (yNode e)
    let J : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℝ :=
      fun e p1 p2 ↦ xξ e p1 p2 * yη e p1 p2 - xη e p1 p2 * yξ e p1 p2
    let U : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 4 → ℝ :=
      fun e _ _ ↦ if e.1 = 0 then ![1, 1, 0, 3] else ![1, 2, 0, 10]
    ∃ (ifaces : Finset (CurvedInteriorInterface (Fin 2 × Fin 2) 1))
      (fStarNorm : CurvedInteriorInterface (Fin 2 × Fin 2) 1 → Fin 2 → Fin 4 → ℝ)
      (fStar gStar Ut : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → Fin 4 → ℝ),
      (∀ e p1 p2, 0 < J e p1 p2) ∧ IsPeriodicCurvedMesh2D 1 xξ xη yξ yη ifaces ∧
      (∀ e, SatisfiesDiscreteMetric2D 1 (xξ e) (xη e) (yξ e) (yη e)) ∧
      (∀ e p1 p2, U e p1 p2 ∈ eulerAdmissible2D) ∧
      (∀ e, IsESDGSEMElement 1 γ (xξ e) (xη e) (yξ e) (yη e) (J e)
        (fStar e) (gStar e) (U e) (Ut e)) ∧
      (∀ iface ∈ ifaces, ∀ q,
        MatchesInterfaceNormalFlux 1 (xξ iface.eL) (xη iface.eL) (yξ iface.eL) (yη iface.eL)
          (fStar iface.eL) (gStar iface.eL) iface.fL q (iface.nx q) (iface.ny q)
          (fStarNorm iface q) ∧
        MatchesInterfaceNormalFlux 1 (xξ iface.eR) (xη iface.eR) (yξ iface.eR) (yη iface.eR)
          (fStar iface.eR) (gStar iface.eR) iface.fR q (iface.nx q) (iface.ny q)
          (fStarNorm iface q)) ∧
      (∀ iface ∈ ifaces, ∀ q,
        IsEntropyStableInterfaceFlux2D γ (fStarNorm iface q) (iface.nx q) (iface.ny q)
          (faceTrace (U iface.eL) iface.fL q) (faceTrace (U iface.eR) iface.fR q)) ∧
      U (0, 0) 0 0 ≠ U (1, 0) 0 0 ∧
      (∑ e : Fin 2 × Fin 2, ∑ p1 : Fin 2, ∑ p2 : Fin 2,
        gllWeights 1 p1 * gllWeights 1 p2 * J e p1 p2 *
          (eulerEntropyVar2D γ (U e p1 p2) ⬝ᵥ Ut e p1 p2) ≤ 0) := by
  intro γ xNode yNode xξ xη yξ yη J U
  have hJ : ∀ e p1 p2, 0 < J e p1 p2 := fun ⟨a, b⟩ p1 p2 ↦ by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases p1 with rfl | rfl <;> rcases fin2_cases p2 with rfl | rfl <;>
      simp only [J, xξ, xη, yξ, yη, nodalPartialXi_one_eq, nodalPartialEta_one_eq,
        xNode, yNode, gllNodes_one_val] <;> norm_num
  let ifaces := Finset.univ.map
    ⟨mkWitnessIfaceAt xξ xη yξ yη, mkWitnessIfaceAt_injective xξ xη yξ yη⟩
  have hMesh : IsPeriodicCurvedMesh2D 1 xξ xη yξ yη ifaces := by
    refine witnessMesh_isPeriodic xξ xη yξ yη fun ⟨a, b, d⟩ q ↦ ?_
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases d with rfl | rfl <;> rcases fin2_cases q with rfl | rfl <;>
      simp only [mkWitnessIfaceAt, mkWitnessIface, ↓reduceIte, Fin.isValue, one_ne_zero,
        faceNansonWeight_one_apply, xξ, xη, yξ, yη, nodalPartialXi_one_eq,
        nodalPartialEta_one_eq, xNode, yNode, gllNodes_one_val] <;>
      refine ⟨?_, by norm_num⟩ <;>
      (ext k; rcases fin2_cases k with rfl | rfl <;> simp only [Pi.neg_apply, Fin.isValue] <;>
        norm_num)
  have hMetric : ∀ e, SatisfiesDiscreteMetric2D 1 (xξ e) (xη e) (yξ e) (yη e) :=
    fun e ↦ satisfiesDiscreteMetric2D_of_nodalCoords 1 (xNode e) (yNode e)
  have hU : ∀ e p1 p2, U e p1 p2 ∈ eulerAdmissible2D := fun ⟨a, _⟩ _ _ ↦ by
    rcases fin2_cases a with rfl | rfl <;> rw [mem_eulerAdmissible2D_iff] <;> norm_num [U]
  have hUface : ∀ (e : Fin 2 × Fin 2) (f : Fin 4) (q : Fin 2),
      faceTrace (U e) f q ∈ eulerAdmissible2D := fun e f _ ↦ by
    fin_cases f <;> exact hU e 0 0
  let fStarNorm : CurvedInteriorInterface (Fin 2 × Fin 2) 1 → Fin 2 → Fin 4 → ℝ :=
    fun iface q ↦
      let UL := faceTrace (U iface.eL) iface.fL q
      let UR := faceTrace (U iface.eR) iface.fR q
      (iface.nx q • chandrashekarFlux2DX γ UL UR + iface.ny q • chandrashekarFlux2DY γ UL UR) -
        ((1 / 2) * (1 : ℝ)) • (eulerEntropyVar2D γ UR - eulerEntropyVar2D γ UL)
  have hESF : ∀ iface ∈ ifaces, ∀ q,
      IsEntropyStableInterfaceFlux2D γ (fStarNorm iface q) (iface.nx q) (iface.ny q)
        (faceTrace (U iface.eL) iface.fL q) (faceTrace (U iface.eR) iface.fR q) :=
    fun iface _ q ↦ isEntropyStableInterfaceFlux2D_chandrashekar_dissipative
      (by norm_num : (1 : ℝ) < γ) (iface.nx q) (iface.ny q) zero_le_one
      (hUface _ _ _) (hUface _ _ _)
  let fg := witnessMeshContraFlux xξ xη yξ yη ifaces hMesh fStarNorm
  let Ut := semidiscreteESDGSEMRHS 1 γ xξ xη yξ yη J (fun _ ↦ fg.1) (fun _ ↦ fg.2) U
  have hES : ∀ e, IsESDGSEMElement 1 γ (xξ e) (xη e) (yξ e) (yη e) (J e)
      (fg.1 e) (fg.2 e) (U e) (Ut e) :=
    (isESDGSEMElement_iff_eq_semidiscreteESDGSEMRHS γ xξ xη yξ yη J
      (fun _ ↦ fg.1) (fun _ ↦ fg.2) U Ut le_rfl (fun e p1 p2 ↦ (hJ e p1 p2).ne')).mpr rfl
  have hMatch := witnessMeshContraFlux_matches xξ xη yξ yη ifaces hMesh fStarNorm
  have hNe : U (0, 0) 0 0 ≠ U (1, 0) 0 0 := by
    intro h; have h1 := congr_fun h 1; norm_num [U] at h1
  exact ⟨ifaces, fStarNorm, fg.1, fg.2, Ut, hJ, hMesh, hMetric, hU, hES, hMatch, hESF, hNe,
    theorem3_2_multi_element_entropy_stability le_rfl (by norm_num : (1 : ℝ) < γ)
      hMesh hMetric hU hES hMatch hESF⟩

end Papers.arxiv_2602_16732
