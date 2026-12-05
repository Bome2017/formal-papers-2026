module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real

/-!
# Foundational Definitions of Analytic Patch Trees and Branch Interfaces

Formalization of the foundational definitions of Section 2 and Section 3 of Henk Mulder,
*Analytic patch trees: branch interface inheritance and
fractal dimension fields* (`arXiv:2606.06400v1`), together with a concrete non-degenerate binary
analytic patch tree witness in $\mathbb{R}^2$, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `patchDomain`, `patchDomain_def`, `mem_patchDomain_iff`, `isCompact_patchDomain`,
  `convex_patchDomain`, `nonempty_patchDomain`: rectangular generator domain
  $D = [0, W] \times [0, L]$ and its compactness, convexity, and nonemptiness.
- `PatchGeneratorSystem`, `IsPatchGeneratorSolOn`, `isPatchGeneratorSolOn_def`,
  `isPatchGeneratorSolOn_iff`, `IsFrobeniusCompatible2DOn`, `isFrobeniusCompatible2DOn_def`,
  `isFrobeniusCompatible2DOn_iff`: generator vector fields $(V_1, V_2)$, first-order generator
  PDE system (`\eqref{eq:generator}`), and Frobenius commutator integrability condition
  (`\eqref{eq:integrability}`).
- `realisedPatch`, `baseInterface`, `branchInterface`, `transparentTransport`,
  `IsInheritedBoundaryData`, `interfaceEvolutionOp`, `interfaceEvolutionOp_eq_branchInterface`:
  geometric realisation $\gamma(s_1, s_2) = \Pi(X(s_1, s_2))$ (`\eqref{eq:realization}`), base and
  tip branch interfaces $\Gamma_0$ and $\Gamma_1$, transparent transport $T^{(k)} = \mathrm{id}$,
  boundary state inheritance (`\eqref{eq:interface_def}`), and the interface evolution operator
  $E : \Gamma_0 \mapsto \Gamma_1$ (`\eqref{eq:evolution}`).
- `SurfacePatchTree`, `SurfacePatchTree.realised`, `SurfacePatchTree.patchUnion`,
  `AnalyticPatchTree`, `AnalyticPatchTree.analytic_realised`,
  `AnalyticPatchTree.analytic_baseInterface`, `AnalyticPatchTree.analytic_branchInterface`,
  `AnalyticPatchTree.transparent_inheritance`: recursive surface patch trees
  (`\eqref{eq:patch_union}`), analytic patch trees (Definition 2.2), preservation of
  real-analyticity across patches and interfaces, and transparent branch inheritance.
- `exampleGeneratorSystem`, `exampleBranchTransport`, `exampleWordOffset`, `exampleState`,
  `exampleAnalyticPatchTree`, `exampleAnalyticPatchTree_branches_distinct`: concrete binary
  analytic patch tree witness in $\mathbb{R}^2$ with state-dependent longitudinal generator field
  $V_2(s, x) = x_1 e_1$, distinct affine branch transports $T^{(0)}(x) = x + e_0$ and
  $T^{(1)}(x) = x - e_0$, and separated child branches.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 2, `\eqref{eq:generator}`: `patchDomain`,
    `PatchGeneratorSystem`, `IsPatchGeneratorSolOn`.
  - Section 2, `\eqref{eq:integrability}`: `IsFrobeniusCompatible2DOn`.
  - Section 2, `\eqref{eq:realization}`: `realisedPatch`,
    `baseInterface`.
  - Section 2, `\eqref{eq:patch_union}`: `SurfacePatchTree`,
    `SurfacePatchTree.realised`, `SurfacePatchTree.patchUnion`.
  - Section 2, Definition 2.2 ("Analytic patch tree"):
    `AnalyticPatchTree`, `AnalyticPatchTree.analytic_realised`,
    `AnalyticPatchTree.analytic_baseInterface`, `AnalyticPatchTree.analytic_branchInterface`.
  - Section 3, Definition 3.1 ("Branch interface and inheritance") and
    `\eqref{eq:interface_def}`: `branchInterface`, `transparentTransport`,
    `IsInheritedBoundaryData`, `AnalyticPatchTree.transparent_inheritance`.
  - Section 3, Definition 3.2 ("Interface evolution operator") and
    `\eqref{eq:evolution}`: `interfaceEvolutionOp`, `interfaceEvolutionOp_eq_branchInterface`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_06400

@[expose] public section

noncomputable section

open Set Filter Topology

/-! ### Section 1: Generator Domain, Generator System, and Frobenius Compatibility -/

section GeneratorSystem

/-- Rectangular generator domain $D = [0, W] \times [0, L] \subseteq \mathbb{R} \times \mathbb{R}$
with transverse coordinate $s_1 \in [0, W]$ and longitudinal coordinate $s_2 \in [0, L]$. -/
def patchDomain (W L : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 W ×ˢ Set.Icc 0 L

/-- Definitional unfolding of `patchDomain`. -/
lemma patchDomain_def (W L : ℝ) :
    patchDomain W L = Set.Icc 0 W ×ˢ Set.Icc 0 L :=
  rfl

/-- Membership characterization for `patchDomain W L`. -/
@[simp, grind =]
lemma mem_patchDomain_iff {W L : ℝ} {s : ℝ × ℝ} :
    s ∈ patchDomain W L ↔ (0 ≤ s.1 ∧ s.1 ≤ W) ∧ (0 ≤ s.2 ∧ s.2 ≤ L) :=
  Set.mem_prod.trans (and_congr Set.mem_Icc Set.mem_Icc)

/-- The rectangular generator domain `patchDomain W L` is compact. -/
theorem isCompact_patchDomain (W L : ℝ) : IsCompact (patchDomain W L) :=
  isCompact_Icc.prod isCompact_Icc

/-- The rectangular generator domain `patchDomain W L` is convex over `ℝ`. -/
theorem convex_patchDomain (W L : ℝ) : Convex ℝ (patchDomain W L) :=
  (convex_Icc 0 W).prod (convex_Icc 0 L)

/-- The rectangular generator domain `patchDomain W L` is nonempty whenever `0 ≤ W` and `0 ≤ L`. -/
theorem nonempty_patchDomain {W L : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L) :
    (patchDomain W L).Nonempty :=
  (Set.nonempty_Icc.mpr hW).prod (Set.nonempty_Icc.mpr hL)

/-- Pair of generator vector fields $V = (V_1, V_2)$ on the extended space
$(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}^n$ governing the evolution of a patch state
$X : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$. -/
@[ext]
structure PatchGeneratorSystem (n : ℕ) where
  /-- Transverse generator field $V_1(s_1, s_2, X)$ along the interface coordinate $s_1$. -/
  V₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Longitudinal generator field $V_2(s_1, s_2, X)$ along the patch depth coordinate $s_2$. -/
  V₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)

/-- Predicate stating that $X : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$ solves the
first-order generator system $\partial_{s_1} X = V_1(s_1, s_2, X)$,
$\partial_{s_2} X = V_2(s_1, s_2, X)$ on a subset $U \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsPatchGeneratorSolOn {n : ℕ} (sys : PatchGeneratorSystem n)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ s ∈ U,
    HasDerivAt (fun t ↦ X (t, s.2)) (sys.V₁ s (X s)) s.1 ∧
    HasDerivAt (fun t ↦ X (s.1, t)) (sys.V₂ s (X s)) s.2

/-- Definitional unfolding of `IsPatchGeneratorSolOn`. -/
lemma isPatchGeneratorSolOn_def {n : ℕ} (sys : PatchGeneratorSystem n)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (U : Set (ℝ × ℝ)) :
    IsPatchGeneratorSolOn sys X U ↔
      ∀ s ∈ U,
        HasDerivAt (fun t ↦ X (t, s.2)) (sys.V₁ s (X s)) s.1 ∧
        HasDerivAt (fun t ↦ X (s.1, t)) (sys.V₂ s (X s)) s.2 :=
  Iff.rfl

/-- Pointwise derivative characterization of `IsPatchGeneratorSolOn`. -/
@[simp, grind =]
lemma isPatchGeneratorSolOn_iff {n : ℕ} (sys : PatchGeneratorSystem n)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (U : Set (ℝ × ℝ)) :
    IsPatchGeneratorSolOn sys X U ↔
      ∀ s ∈ U,
        HasDerivAt (fun t ↦ X (t, s.2)) (sys.V₁ s (X s)) s.1 ∧
        HasDerivAt (fun t ↦ X (s.1, t)) (sys.V₂ s (X s)) s.2 :=
  Iff.rfl

/-- Transverse partial derivative along $s_1$ for a solution of `PatchGeneratorSystem`. -/
lemma IsPatchGeneratorSolOn.hasDerivAt_fst {n : ℕ} {sys : PatchGeneratorSystem n}
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hX : IsPatchGeneratorSolOn sys X U) {s : ℝ × ℝ} (hs : s ∈ U) :
    HasDerivAt (fun t ↦ X (t, s.2)) (sys.V₁ s (X s)) s.1 :=
  (hX s hs).1

/-- Longitudinal partial derivative along $s_2$ for a solution of `PatchGeneratorSystem`. -/
lemma IsPatchGeneratorSolOn.hasDerivAt_snd {n : ℕ} {sys : PatchGeneratorSystem n}
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U : Set (ℝ × ℝ)}
    (hX : IsPatchGeneratorSolOn sys X U) {s : ℝ × ℝ} (hs : s ∈ U) :
    HasDerivAt (fun t ↦ X (s.1, t)) (sys.V₂ s (X s)) s.2 :=
  (hX s hs).2

/-- Monotonicity of `IsPatchGeneratorSolOn` with respect to domain inclusion. -/
lemma IsPatchGeneratorSolOn.mono {n : ℕ} {sys : PatchGeneratorSystem n}
    {X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {U V : Set (ℝ × ℝ)}
    (hX : IsPatchGeneratorSolOn sys X V) (hUV : U ⊆ V) :
    IsPatchGeneratorSolOn sys X U :=
  fun s hs ↦ hX s (hUV hs)

/-- Frobenius commutator compatibility condition on
$\Omega \subseteq (\mathbb{R} \times \mathbb{R}) \times \mathbb{R}^n$:
$\partial_{s_2} V_1 + (V_2 \cdot \nabla_X) V_1 = \partial_{s_1} V_2 + (V_1 \cdot \nabla_X) V_2$
at every point $p = ((s_1, s_2), X) \in \Omega$. -/
def IsFrobeniusCompatible2DOn {n : ℕ} (sys : PatchGeneratorSystem n)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ Ω,
    fderiv ℝ (fun t ↦ sys.V₁ (p.1.1, t) p.2) p.1.2 1 +
      fderiv ℝ (fun y ↦ sys.V₁ p.1 y) p.2 (sys.V₂ p.1 p.2) =
    fderiv ℝ (fun t ↦ sys.V₂ (t, p.1.2) p.2) p.1.1 1 +
      fderiv ℝ (fun y ↦ sys.V₂ p.1 y) p.2 (sys.V₁ p.1 p.2)

/-- Definitional unfolding of `IsFrobeniusCompatible2DOn`. -/
lemma isFrobeniusCompatible2DOn_def {n : ℕ} (sys : PatchGeneratorSystem n)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))) :
    IsFrobeniusCompatible2DOn sys Ω ↔
      ∀ p ∈ Ω,
        fderiv ℝ (fun t ↦ sys.V₁ (p.1.1, t) p.2) p.1.2 1 +
          fderiv ℝ (fun y ↦ sys.V₁ p.1 y) p.2 (sys.V₂ p.1 p.2) =
        fderiv ℝ (fun t ↦ sys.V₂ (t, p.1.2) p.2) p.1.1 1 +
          fderiv ℝ (fun y ↦ sys.V₂ p.1 y) p.2 (sys.V₁ p.1 p.2) :=
  Iff.rfl

/-- Pointwise commutator characterization of `IsFrobeniusCompatible2DOn`. -/
@[simp, grind =]
lemma isFrobeniusCompatible2DOn_iff {n : ℕ} (sys : PatchGeneratorSystem n)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))) :
    IsFrobeniusCompatible2DOn sys Ω ↔
      ∀ p ∈ Ω,
        fderiv ℝ (fun t ↦ sys.V₁ (p.1.1, t) p.2) p.1.2 1 +
          fderiv ℝ (fun y ↦ sys.V₁ p.1 y) p.2 (sys.V₂ p.1 p.2) =
        fderiv ℝ (fun t ↦ sys.V₂ (t, p.1.2) p.2) p.1.1 1 +
          fderiv ℝ (fun y ↦ sys.V₂ p.1 y) p.2 (sys.V₁ p.1 p.2) :=
  Iff.rfl

/-- Monotonicity of `IsFrobeniusCompatible2DOn` with respect to subset inclusion. -/
lemma IsFrobeniusCompatible2DOn.mono {n : ℕ} {sys : PatchGeneratorSystem n}
    {Ω₁ Ω₂ : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin n))}
    (h : IsFrobeniusCompatible2DOn sys Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsFrobeniusCompatible2DOn sys Ω₁ :=
  fun p hp ↦ h p (hsub hp)

end GeneratorSystem

/-! ### Section 2: Geometric Realisation and Branch Interfaces -/

section BranchInterfaces

/-- Geometric realisation $\gamma(s_1, s_2) = \Pi(X(s_1, s_2))$ projecting a patch generator state
$X : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$ into the embedding space $\mathbb{R}^e$ via
$\Pi : \mathbb{R}^n \to \mathbb{R}^e$. -/
def realisedPatch {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e))
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin e) :=
  π (X s)

/-- Definitional unfolding of `realisedPatch`. -/
lemma realisedPatch_def {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e))
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ × ℝ) :
    realisedPatch π X s = π (X s) :=
  rfl

/-- Pointwise evaluation of `realisedPatch`. -/
@[simp, grind =]
lemma realisedPatch_apply {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e))
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s : ℝ × ℝ) :
    realisedPatch π X s = π (X s) :=
  rfl

/-- Base interface curve $\Gamma_0(s_1) = \gamma(s_1, 0)$ at $s_2 = 0$ for a realised patch map
$\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^e$. -/
def baseInterface {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (s₁ : ℝ) :
    EuclideanSpace ℝ (Fin e) :=
  γ (s₁, 0)

/-- Definitional unfolding of `baseInterface`. -/
lemma baseInterface_def {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (s₁ : ℝ) :
    baseInterface γ s₁ = γ (s₁, 0) :=
  rfl

/-- Pointwise evaluation of `baseInterface`. -/
@[simp, grind =]
lemma baseInterface_apply {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (s₁ : ℝ) :
    baseInterface γ s₁ = γ (s₁, 0) :=
  rfl

/-- Tip branch interface curve $\Gamma(s_1) = \gamma(s_1, L)$ at patch depth $s_2 = L$ for a
realised patch map $\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^e$. -/
def branchInterface {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (L s₁ : ℝ) :
    EuclideanSpace ℝ (Fin e) :=
  γ (s₁, L)

/-- Definitional unfolding of `branchInterface`. -/
lemma branchInterface_def {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (L s₁ : ℝ) :
    branchInterface γ L s₁ = γ (s₁, L) :=
  rfl

/-- Pointwise evaluation of `branchInterface`. -/
@[simp, grind =]
lemma branchInterface_apply {e : ℕ} (γ : ℝ × ℝ → EuclideanSpace ℝ (Fin e)) (L s₁ : ℝ) :
    branchInterface γ L s₁ = γ (s₁, L) :=
  rfl

/-- Transparent interface transport map $T = \mathrm{id} : \mathbb{R}^n \to \mathbb{R}^n$ passing
parent tip states directly to child base interfaces without modification. -/
def transparentTransport (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  id

/-- Definitional unfolding of `transparentTransport`. -/
lemma transparentTransport_def (n : ℕ) :
    transparentTransport n = id :=
  rfl

/-- Pointwise evaluation of `transparentTransport`. -/
@[simp, grind =]
lemma transparentTransport_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    transparentTransport n x = x :=
  rfl

/-- Inherited boundary-data condition $X_c(s_1, 0) = T(X_p(s_1, L))$ for all $s_1 \in [0, W]$
relating a parent state $X_p$ at $s_2 = L$ to a child state $X_c$ at $s_2 = 0$ via a transport map
$T : \mathbb{R}^n \to \mathbb{R}^n$. -/
def IsInheritedBoundaryData {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L W : ℝ)
    (Xp Xc : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s₁ ∈ Set.Icc 0 W, Xc (s₁, 0) = T (Xp (s₁, L))

/-- Definitional unfolding of `IsInheritedBoundaryData`. -/
lemma isInheritedBoundaryData_def {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L W : ℝ)
    (Xp Xc : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) :
    IsInheritedBoundaryData T L W Xp Xc ↔
      ∀ s₁ ∈ Set.Icc 0 W, Xc (s₁, 0) = T (Xp (s₁, L)) :=
  Iff.rfl

/-- Pointwise boundary matching characterization of `IsInheritedBoundaryData`. -/
@[simp, grind =]
lemma isInheritedBoundaryData_iff {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (L W : ℝ)
    (Xp Xc : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) :
    IsInheritedBoundaryData T L W Xp Xc ↔
      ∀ s₁ ∈ Set.Icc 0 W, Xc (s₁, 0) = T (Xp (s₁, L)) :=
  Iff.rfl

/-- Transparent boundary inheritance simplifies to direct state continuity
$X_c(s_1, 0) = X_p(s_1, L)$ along $s_1 \in [0, W]$. -/
lemma isInheritedBoundaryData_transparentTransport_iff {n : ℕ} (L W : ℝ)
    (Xp Xc : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) :
    IsInheritedBoundaryData (transparentTransport n) L W Xp Xc ↔
      ∀ s₁ ∈ Set.Icc 0 W, Xc (s₁, 0) = Xp (s₁, L) :=
  Iff.rfl

/-- Interface evolution operator $E : \Gamma_0 \mapsto \Gamma_1$ mapping a patch state $X$ and
projection $\Pi$ to the evolved tip interface curve $s_1 \mapsto \Pi(X(s_1, L))$. -/
def interfaceEvolutionOp {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : ℝ) :
    EuclideanSpace ℝ (Fin e) :=
  π (X (s₁, L))

/-- Definitional unfolding of `interfaceEvolutionOp`. -/
lemma interfaceEvolutionOp_def {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : ℝ) :
    interfaceEvolutionOp π L X s₁ = π (X (s₁, L)) :=
  rfl

/-- Pointwise evaluation of `interfaceEvolutionOp`. -/
@[simp, grind =]
lemma interfaceEvolutionOp_apply {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : ℝ) :
    interfaceEvolutionOp π L X s₁ = π (X (s₁, L)) :=
  rfl

/-- The interface evolution operator agrees with the tip branch interface of `realisedPatch π X`. -/
theorem interfaceEvolutionOp_eq_branchInterface {n e : ℕ}
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) :
    interfaceEvolutionOp π L X = branchInterface (realisedPatch π X) L :=
  rfl

end BranchInterfaces

/-! ### Section 3: Surface Patch Trees and Analytic Patch Trees -/

section PatchTrees

/-- Recursive $N$-branching surface patch tree with state dimension $n$, embedding dimension $e$,
and generator domain $D = [0, W] \times [0, L]$, indexed by finite branch words
$w \in \mathrm{Dynamics.Word}(\mathrm{Fin}\,N)$. -/
@[ext]
structure SurfacePatchTree (N n e : ℕ) where
  /-- Transverse width $W \ge 0$ of the generator domain $[0, W] \times [0, L]$. -/
  W : ℝ
  /-- Longitudinal depth $L \ge 0$ of the generator domain $[0, W] \times [0, L]$. -/
  L : ℝ
  /-- Nonnegativity of the transverse width $W$. -/
  hW : 0 ≤ W
  /-- Nonnegativity of the longitudinal depth $L$. -/
  hL : 0 ≤ L
  /-- Generator vector field system $(V_1^{(w)}, V_2^{(w)})$ attached to patch word $w$. -/
  sys : Dynamics.Word (Fin N) → PatchGeneratorSystem n
  /-- Interface transport map $T^{(w, k)} : \mathbb{R}^n \to \mathbb{R}^n$ from parent $w$ to
  child $w ++ [k]$. -/
  transport : Dynamics.Word (Fin N) → Fin N →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Realisation projection $\Pi : \mathbb{R}^n \to \mathbb{R}^e$ from state space to embedding
  space. -/
  proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin e)
  /-- Generator state field $X_w : \mathbb{R} \times \mathbb{R} \to \mathbb{R}^n$ at patch word
  $w$. -/
  state : Dynamics.Word (Fin N) → ℝ × ℝ → EuclideanSpace ℝ (Fin n)
  /-- Each patch state $X_w$ solves its generator system on $D = [0, W] \times [0, L]$. -/
  sol_state : ∀ w, IsPatchGeneratorSolOn (sys w) (state w) (patchDomain W L)
  /-- Each child patch $w ++ [k]$ inherits boundary data at $s_2 = 0$ from parent $w$ at $s_2 = L$
  via `transport w k`. -/
  inherited_state : ∀ w k,
    IsInheritedBoundaryData (transport w k) L W (state w) (state (w ++ [k]))

/-- Realised patch map $\gamma_w(s_1, s_2) = \Pi(X_w(s_1, s_2))$ at branch word $w$. -/
def SurfacePatchTree.realised {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) : ℝ × ℝ → EuclideanSpace ℝ (Fin e) :=
  realisedPatch T.proj (T.state w)

/-- Definitional unfolding of `SurfacePatchTree.realised`. -/
lemma SurfacePatchTree.realised_def {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    T.realised w = realisedPatch T.proj (T.state w) :=
  rfl

/-- Pointwise evaluation of `SurfacePatchTree.realised`. -/
@[simp, grind =]
lemma SurfacePatchTree.realised_apply {N n e : ℕ} (T : SurfacePatchTree N n e)
    (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    T.realised w s = T.proj (T.state w s) :=
  rfl

/-- Embedded geometric patch union $\mathcal{T} = \bigcup_{w} \gamma_w(D) \subseteq \mathbb{R}^e$
over all finite branch words $w$. -/
def SurfacePatchTree.patchUnion {N n e : ℕ} (T : SurfacePatchTree N n e) :
    Set (EuclideanSpace ℝ (Fin e)) :=
  ⋃ w : Dynamics.Word (Fin N), T.realised w '' patchDomain T.W T.L

/-- Definitional unfolding of `SurfacePatchTree.patchUnion`. -/
lemma SurfacePatchTree.patchUnion_def {N n e : ℕ} (T : SurfacePatchTree N n e) :
    T.patchUnion = ⋃ w : Dynamics.Word (Fin N), T.realised w '' patchDomain T.W T.L :=
  rfl

/-- Membership characterization for `SurfacePatchTree.patchUnion`. -/
@[simp, grind =]
lemma SurfacePatchTree.mem_patchUnion_iff {N n e : ℕ} (T : SurfacePatchTree N n e)
    {x : EuclideanSpace ℝ (Fin e)} :
    x ∈ T.patchUnion ↔
      ∃ w : Dynamics.Word (Fin N), ∃ s ∈ patchDomain T.W T.L, T.realised w s = x := by
  simp [SurfacePatchTree.patchUnion]

/-- Analytic patch tree: a `SurfacePatchTree` whose generator vector fields, interface transport
maps, realisation projection, and patch states are real-analytic on open neighborhoods of each
patch domain and satisfy the Frobenius compatibility condition. -/
structure AnalyticPatchTree (N n e : ℕ) extends SurfacePatchTree N n e where
  /-- Open neighborhood of $D = [0, W] \times [0, L]$ in $\mathbb{R} \times \mathbb{R}$ for patch
  word $w$. -/
  domNbhd : Dynamics.Word (Fin N) → Set (ℝ × ℝ)
  /-- Open state-space neighborhood in $\mathbb{R}^n$ for patch word $w$. -/
  stateNbhd : Dynamics.Word (Fin N) → Set (EuclideanSpace ℝ (Fin n))
  /-- Openness of `domNbhd w`. -/
  isOpen_domNbhd : ∀ w, IsOpen (domNbhd w)
  /-- Containment of the rectangular domain $D = [0, W] \times [0, L]$ inside `domNbhd w`. -/
  patchDomain_subset : ∀ w, patchDomain W L ⊆ domNbhd w
  /-- Openness of `stateNbhd w`. -/
  isOpen_stateNbhd : ∀ w, IsOpen (stateNbhd w)
  /-- Joint real-analyticity of $V_1^{(w)}$ on `domNbhd w ×ˢ stateNbhd w`. -/
  analytic_V₁ : ∀ w,
    AnalyticOnNhd ℝ (Function.uncurry (sys w).V₁) (domNbhd w ×ˢ stateNbhd w)
  /-- Joint real-analyticity of $V_2^{(w)}$ on `domNbhd w ×ˢ stateNbhd w`. -/
  analytic_V₂ : ∀ w,
    AnalyticOnNhd ℝ (Function.uncurry (sys w).V₂) (domNbhd w ×ˢ stateNbhd w)
  /-- Frobenius commutator compatibility of `(sys w)` on `domNbhd w ×ˢ stateNbhd w`. -/
  compatible : ∀ w, IsFrobeniusCompatible2DOn (sys w) (domNbhd w ×ˢ stateNbhd w)
  /-- Global real-analyticity of every branch interface transport map $T^{(w, k)}$. -/
  analytic_transport : ∀ w k, AnalyticOnNhd ℝ (transport w k) Set.univ
  /-- Real-analyticity of the patch state $X_w$ on `domNbhd w`. -/
  analytic_state : ∀ w, AnalyticOnNhd ℝ (state w) (domNbhd w)
  /-- Extension of the generator PDE solution property of $X_w$ to `domNbhd w`. -/
  sol_state_nbhd : ∀ w, IsPatchGeneratorSolOn (sys w) (state w) (domNbhd w)
  /-- Global real-analyticity of the realisation projection $\Pi$. -/
  analytic_proj : AnalyticOnNhd ℝ proj Set.univ

/-- Every realised patch $\gamma_w = \Pi \circ X_w$ of an `AnalyticPatchTree` is real-analytic on
the open neighborhood `T.domNbhd w`. -/
theorem AnalyticPatchTree.analytic_realised {N n e : ℕ} (T : AnalyticPatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (T.realised w) (T.domNbhd w) :=
  T.analytic_proj.comp (T.analytic_state w) (Set.mapsTo_univ _ _)

/-- Every realised patch $\gamma_w$ of an `AnalyticPatchTree` is real-analytic on the closed
rectangular generator domain `patchDomain T.W T.L`. -/
theorem AnalyticPatchTree.analytic_realised_on_patchDomain {N n e : ℕ}
    (T : AnalyticPatchTree N n e) (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (T.realised w) (patchDomain T.W T.L) :=
  (T.analytic_realised w).mono (T.patchDomain_subset w)

/-- Every base interface curve $\Gamma_{w, 0}(s_1) = \gamma_w(s_1, 0)$ of an `AnalyticPatchTree`
is real-analytic on $[0, W]$. -/
theorem AnalyticPatchTree.analytic_baseInterface {N n e : ℕ} (T : AnalyticPatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (baseInterface (T.realised w)) (Set.Icc 0 T.W) := by
  have hnbhd : AnalyticOnNhd ℝ (fun s₁ : ℝ ↦ T.realised w (s₁, 0))
      {s₁ : ℝ | (s₁, 0) ∈ T.domNbhd w} :=
    (T.analytic_realised w).curry_left
  refine hnbhd.mono fun s₁ hs₁ ↦ T.patchDomain_subset w ?_
  exact ⟨hs₁, Set.left_mem_Icc.mpr T.hL⟩

/-- Every tip branch interface curve $\Gamma_{w, L}(s_1) = \gamma_w(s_1, L)$ of an
`AnalyticPatchTree` is real-analytic on $[0, W]$. -/
theorem AnalyticPatchTree.analytic_branchInterface {N n e : ℕ} (T : AnalyticPatchTree N n e)
    (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (branchInterface (T.realised w) T.L) (Set.Icc 0 T.W) := by
  have hnbhd : AnalyticOnNhd ℝ (fun s₁ : ℝ ↦ T.realised w (s₁, T.L))
      {s₁ : ℝ | (s₁, T.L) ∈ T.domNbhd w} :=
    (T.analytic_realised w).curry_left
  refine hnbhd.mono fun s₁ hs₁ ↦ T.patchDomain_subset w ?_
  exact ⟨hs₁, Set.right_mem_Icc.mpr T.hL⟩

/-- Under transparent interface transport $T^{(w, k)} = \mathrm{id}$, both the generator state and
the realised base interface of child $w ++ [k]$ agree identically along $s_1 \in [0, W]$ with the
parent tip state and branch interface of $w$. -/
theorem AnalyticPatchTree.transparent_inheritance {N n e : ℕ} (T : AnalyticPatchTree N n e)
    {w : Dynamics.Word (Fin N)} {k : Fin N}
    (htrans : T.transport w k = transparentTransport n) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc 0 T.W) :
    T.state (w ++ [k]) (s₁, 0) = T.state w (s₁, T.L) ∧
      baseInterface (T.realised (w ++ [k])) s₁ =
        branchInterface (T.realised w) T.L s₁ := by
  have hstate : T.state (w ++ [k]) (s₁, 0) = T.state w (s₁, T.L) := by
    have h := T.inherited_state w k s₁ hs₁
    rwa [htrans, transparentTransport_apply] at h
  refine ⟨hstate, ?_⟩
  simp only [baseInterface_apply, branchInterface_apply, SurfacePatchTree.realised_apply, hstate]

/-- When two child branches $k_1, k_2$ of $w$ both use transparent transport $T^{(w, k_i)} =
\mathrm{id}$, their inherited base states and realised base interfaces coincide along $[0, W]$. -/
theorem AnalyticPatchTree.baseInterface_eq_of_transparentTransport {N n e : ℕ}
    (T : AnalyticPatchTree N n e) {w : Dynamics.Word (Fin N)} {k₁ k₂ : Fin N}
    (h₁ : T.transport w k₁ = transparentTransport n)
    (h₂ : T.transport w k₂ = transparentTransport n) {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Icc 0 T.W) :
    T.state (w ++ [k₁]) (s₁, 0) = T.state (w ++ [k₂]) (s₁, 0) ∧
      baseInterface (T.realised (w ++ [k₁])) s₁ =
        baseInterface (T.realised (w ++ [k₂])) s₁ := by
  rcases T.transparent_inheritance h₁ hs₁ with ⟨hs_eq₁, hi_eq₁⟩
  rcases T.transparent_inheritance h₂ hs₁ with ⟨hs_eq₂, hi_eq₂⟩
  exact ⟨hs_eq₁.trans hs_eq₂.symm, hi_eq₁.trans hi_eq₂.symm⟩

end PatchTrees

/-! ### Section 4: Concrete Non-Degenerate Binary Analytic Patch Tree Witness -/

section ConcreteWitness

/-- Concrete two-dimensional generator system with $V_1(s, x) = e_0$ and state-dependent
longitudinal field $V_2(s, x) = x_1 e_1$. -/
def exampleGeneratorSystem : PatchGeneratorSystem 2 where
  V₁ := fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  V₂ := fun _ x ↦ x 1 • EuclideanSpace.single 1 (1 : ℝ)

/-- Distinct affine branch transport maps $T^{(0)}(x) = x + e_0$ and $T^{(1)}(x) = x - e_0$ in
$\mathbb{R}^2$. -/
def exampleBranchTransport (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then x + EuclideanSpace.single 0 (1 : ℝ) else x - EuclideanSpace.single 0 (1 : ℝ)

/-- Signed transverse displacement accumulated along a binary branch word $w$. -/
def exampleWordOffset : Dynamics.Word (Fin 2) → ℝ
  | [] => 0
  | k :: w => (if k = 0 then 1 else -1) + exampleWordOffset w

@[simp, grind =]
lemma exampleWordOffset_nil : exampleWordOffset [] = 0 := rfl

@[simp, grind =]
lemma exampleWordOffset_cons (k : Fin 2) (w : Dynamics.Word (Fin 2)) :
    exampleWordOffset (k :: w) = (if k = 0 then 1 else -1) + exampleWordOffset w := rfl

/-- Explicit analytic patch state $X_w(s_1, s_2) = (s_1 + \mathrm{offset}(w)) e_0 +
e^{s_2 + |w|} e_1$ solving `exampleGeneratorSystem` across all binary branch words $w$. -/
def exampleState (w : Dynamics.Word (Fin 2)) (s : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (s.1 + exampleWordOffset w) • EuclideanSpace.single 0 (1 : ℝ) +
    Real.exp (s.2 + (w.length : ℝ)) • EuclideanSpace.single 1 (1 : ℝ)

private lemma exampleWordOffset_append_singleton (w : Dynamics.Word (Fin 2)) (k : Fin 2) :
    exampleWordOffset (w ++ [k]) = exampleWordOffset w + (if k = 0 then 1 else -1) := by
  induction w with
  | nil => simp [exampleWordOffset]
  | cons a u ih =>
    simp only [List.cons_append, exampleWordOffset, ih]
    ring

private lemma exampleState_apply_zero (w : Dynamics.Word (Fin 2)) (s : ℝ × ℝ) :
    exampleState w s 0 = s.1 + exampleWordOffset w := by
  simp [exampleState]

private lemma exampleState_apply_one (w : Dynamics.Word (Fin 2)) (s : ℝ × ℝ) :
    exampleState w s 1 = Real.exp (s.2 + (w.length : ℝ)) := by
  simp [exampleState]

/-- Real-analyticity of the transverse generator field `exampleGeneratorSystem.V₁`. -/
theorem analytic_exampleGeneratorSystem_V₁ :
    AnalyticOnNhd ℝ (Function.uncurry exampleGeneratorSystem.V₁) (Set.univ ×ˢ Set.univ) :=
  fun _ _ ↦ analyticAt_const

/-- Real-analyticity of the longitudinal generator field `exampleGeneratorSystem.V₂`. -/
theorem analytic_exampleGeneratorSystem_V₂ :
    AnalyticOnNhd ℝ (Function.uncurry exampleGeneratorSystem.V₂) (Set.univ ×ˢ Set.univ) := by
  let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let L : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (coord1.comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)))).smulRight
      (EuclideanSpace.single 1 (1 : ℝ))
  have hEq : Function.uncurry exampleGeneratorSystem.V₂ = L := by
    funext p
    rfl
  rw [hEq]
  exact L.analyticOnNhd _

/-- Frobenius commutator compatibility of `exampleGeneratorSystem` on all of
$(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}^2$. -/
theorem compatible_exampleGeneratorSystem :
    IsFrobeniusCompatible2DOn exampleGeneratorSystem (Set.univ ×ˢ Set.univ) := by
  intro p _
  dsimp only [exampleGeneratorSystem]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hV₁_s₂ : fderiv ℝ (fun _ : ℝ ↦ e₀) p.1.2 1 = 0 := by simp
  have hV₁_y : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ e₀) p.2 (p.2 1 • e₁) = 0 := by simp
  have hV₂_s₁ : fderiv ℝ (fun _ : ℝ ↦ p.2 1 • e₁) p.1.1 1 = 0 := by simp
  have hV₂_y : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 • e₁) p.2 e₀ = 0 := by
    let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := coord1.smulRight e₁
    change fderiv ℝ L p.2 e₀ = 0
    rw [L.fderiv]
    change coord1 e₀ • e₁ = 0
    simp [coord1, e₀]
  exact congrArg₂ (· + ·) (hV₁_s₂.trans hV₂_s₁.symm) (hV₁_y.trans hV₂_y.symm)

/-- Global real-analyticity of the branch transport maps `exampleBranchTransport k`. -/
theorem analytic_exampleBranchTransport (k : Fin 2) :
    AnalyticOnNhd ℝ (exampleBranchTransport k) Set.univ := by
  unfold exampleBranchTransport
  split_ifs
  · exact analyticOnNhd_id.add analyticOnNhd_const
  · exact analyticOnNhd_id.sub analyticOnNhd_const

/-- Global real-analyticity of the explicit patch state `exampleState w`. -/
theorem analytic_exampleState (w : Dynamics.Word (Fin 2)) :
    AnalyticOnNhd ℝ (exampleState w) Set.univ := by
  intro s _
  have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ q.1 + exampleWordOffset w) s :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt s).add analyticAt_const
  have hsnd : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ q.2 + (w.length : ℝ)) s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt s).add analyticAt_const
  have hexp : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ Real.exp (q.2 + (w.length : ℝ))) s :=
    hsnd.rexp'
  exact (hfst.smul analyticAt_const).add (hexp.smul analyticAt_const)

/-- `exampleState w` solves `exampleGeneratorSystem` across all of
$\mathbb{R} \times \mathbb{R}$. -/
theorem sol_exampleState (w : Dynamics.Word (Fin 2)) :
    IsPatchGeneratorSolOn exampleGeneratorSystem (exampleState w) Set.univ := by
  intro s _
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  refine ⟨?_, ?_⟩
  · have h₁ : HasDerivAt (fun t ↦ (t + exampleWordOffset w) • e₀) ((1 : ℝ) • e₀) s.1 :=
      ((hasDerivAt_id s.1).add_const (exampleWordOffset w)).smul_const e₀
    have h₂ : HasDerivAt (fun _ : ℝ ↦ Real.exp (s.2 + (w.length : ℝ)) • e₁) 0 s.1 :=
      hasDerivAt_const s.1 _
    have hsum := h₁.add h₂
    rw [one_smul, add_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  · have h₁ : HasDerivAt (fun _ : ℝ ↦ (s.1 + exampleWordOffset w) • e₀) 0 s.2 :=
      hasDerivAt_const s.2 _
    have hexp : HasDerivAt (fun t ↦ Real.exp (t + (w.length : ℝ)))
        (Real.exp (s.2 + (w.length : ℝ))) s.2 := by
      have hid : HasDerivAt (fun t : ℝ ↦ t + (w.length : ℝ)) 1 s.2 := by
        simpa using (hasDerivAt_id (𝕜 := ℝ) s.2).add_const (w.length : ℝ)
      have hcomp := (Real.hasDerivAt_exp (s.2 + (w.length : ℝ))).comp s.2 hid
      simpa [Function.comp_def] using hcomp
    have h₂ : HasDerivAt (fun t ↦ Real.exp (t + (w.length : ℝ)) • e₁)
        (Real.exp (s.2 + (w.length : ℝ)) • e₁) s.2 :=
      hexp.smul_const e₁
    have hsum := h₁.add h₂
    rw [zero_add] at hsum
    have hv₂ : exampleGeneratorSystem.V₂ s (exampleState w s) =
        Real.exp (s.2 + (w.length : ℝ)) • e₁ := by
      dsimp only [exampleGeneratorSystem]
      rw [exampleState_apply_one]
    rw [hv₂]
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- `exampleState` satisfies the branch boundary inheritance relation along $s_1 \in [0, 1]$
under `exampleBranchTransport k`. -/
theorem inherited_exampleState (w : Dynamics.Word (Fin 2)) (k : Fin 2) :
    IsInheritedBoundaryData (exampleBranchTransport k) 1 1
      (exampleState w) (exampleState (w ++ [k])) := by
  intro s₁ _
  simp only [exampleState, exampleWordOffset_append_singleton, List.length_append,
    List.length_singleton, Nat.cast_add, Nat.cast_one, zero_add, exampleBranchTransport]
  split_ifs with hk
  · simp only [add_smul, one_smul]
    abel_nf
  · simp only [add_smul, neg_smul, one_smul, sub_eq_add_neg]
    abel_nf

/-- Concrete non-degenerate binary `AnalyticPatchTree 2 2 2` on $[0, 1] \times [0, 1]$ with
state-dependent longitudinal generator field $V_2(s, x) = x_1 e_1$ and distinct affine branch
transports $T^{(0)}(x) = x + e_0$, $T^{(1)}(x) = x - e_0$. -/
def exampleAnalyticPatchTree : AnalyticPatchTree 2 2 2 where
  W := 1
  L := 1
  hW := zero_le_one
  hL := zero_le_one
  sys := fun _ ↦ exampleGeneratorSystem
  transport := fun _ k ↦ exampleBranchTransport k
  proj := id
  state := exampleState
  sol_state := fun w ↦ (sol_exampleState w).mono (Set.subset_univ _)
  inherited_state := inherited_exampleState
  domNbhd := fun _ ↦ Set.univ
  stateNbhd := fun _ ↦ Set.univ
  isOpen_domNbhd := fun _ ↦ isOpen_univ
  patchDomain_subset := fun _ ↦ Set.subset_univ _
  isOpen_stateNbhd := fun _ ↦ isOpen_univ
  analytic_V₁ := fun _ ↦ analytic_exampleGeneratorSystem_V₁
  analytic_V₂ := fun _ ↦ analytic_exampleGeneratorSystem_V₂
  compatible := fun _ ↦ compatible_exampleGeneratorSystem
  analytic_transport := fun _ k ↦ analytic_exampleBranchTransport k
  analytic_state := analytic_exampleState
  sol_state_nbhd := sol_exampleState
  analytic_proj := analyticOnNhd_id

/-- Pointwise evaluation of `exampleAnalyticPatchTree.realised` in terms of `exampleState`. -/
lemma exampleAnalyticPatchTree_realised (w : Dynamics.Word (Fin 2)) (s : ℝ × ℝ) :
    exampleAnalyticPatchTree.realised w s = exampleState w s :=
  rfl

/-- The two first-generation child branches `[0]` and `[1]` of `exampleAnalyticPatchTree` are
distinct at `(0, 0)` due to the distinct branch transport maps $T^{(0)}$ and $T^{(1)}$. -/
theorem exampleAnalyticPatchTree_branches_distinct :
    exampleAnalyticPatchTree.realised [0] (0, 0) ≠
      exampleAnalyticPatchTree.realised [1] (0, 0) := by
  intro h
  have h₀ : exampleAnalyticPatchTree.realised [0] (0, 0) 0 = 1 := by
    rw [exampleAnalyticPatchTree_realised, exampleState_apply_zero]
    simp [exampleWordOffset]
  have h₁ : exampleAnalyticPatchTree.realised [1] (0, 0) 0 = -1 := by
    rw [exampleAnalyticPatchTree_realised, exampleState_apply_zero]
    simp [exampleWordOffset]
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [h₀, h₁] at hc
  norm_num at hc

end ConcreteWitness

end

end

end Papers.arxiv_2606_06400
