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

public import PaperLib.Analysis.PDE.FrobeniusSystem.Integrability
public import Papers.arxiv_2606_06400.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real

/-!
# Higher-Dimensional Patch Realisation and Frobenius Integrability

Formalization of the generator-system, Frobenius-integrability, $(n - 1)$-dimensional interface,
and recursive patch-tree realisation framework of Section 5.1 (`\label{sec:agn_realization}`,
`\eqref{eq:agn_generator}`–`\eqref{eq:agn_frobenius}`) of Henk Mulder, *Analytic patch trees:
branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hyperrectDomain`, `splitLastCLE`, `finTwoCLE`, `preimage_finTwoCLE_patchDomain`,
  `dimH_hyperrectDomain`: $n$-dimensional hyperrectangular generator domain
  $D = \prod_{i} [0, W_i]$, transverse/longitudinal coordinate splitting on $\mathbb{R}^{n+1}$,
  identification with `patchDomain` when $n = 2$, and Hausdorff dimension $\dim_{\mathrm{H}}(D) = n$
  for positive side lengths.
- `HigherDimGeneratorSystem`, `IsHigherDimGeneratorSolOn`, `IsHigherDimFrobeniusCompatibleOn`,
  `isHigherDimFrobeniusCompatibleOn_graph_of_contDiffOn`,
  `isHigherDimFrobeniusCompatibleOn_graph_of_analyticOnNhd`: arbitrary-dimensional generator PDE
  system $\partial X / \partial s_i = V_i(s, X)$ (`\eqref{eq:agn_generator}`), Frobenius
  commutator compatibility $[V_i, V_j] = 0$ (`\eqref{eq:agn_frobenius}`), and $C^2$/real-analytic
  necessity along solution graphs.
- `isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn`,
  `isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn`,
  `higherDim_frobenius_local_integrability_iff`, `eqOn_higherDimGeneratorSolOn_of_connected`:
  equivalence with `PDE.IsFrobeniusCompatibleOn` and `PDE.IsFrobeniusSystemSolOn`, full two-way
  local real-analytic Frobenius integrability (existence and compatibility necessity), and
  connected-domain solution uniqueness.
- `higherDimRealisedPatch`, `higherDimBaseInterface`, `higherDimTipInterface`,
  `IsHigherDimInheritedBoundaryData`, `higherDimEvolutionOp`, `HigherDimPatchTree`,
  `HigherDimAnalyticPatchTree` (and `.analytic_realised`, `.analytic_realised_on_domain`,
  `.analytic_baseInterface`, `.analytic_tipInterface`, `.transparent_inheritance`):
  $(n - 1)$-dimensional base and tip interfaces, interface evolution operator, recursive
  higher-dimensional patch trees, preservation of real-analyticity across patches and interfaces,
  and transparent boundary inheritance.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 5.1, `\eqref{eq:agn_generator}`: `hyperrectDomain`,
    `HigherDimGeneratorSystem`, `IsHigherDimGeneratorSolOn`,
    `isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn`.
  - Section 5.1, `\eqref{eq:agn_frobenius}`:
    `IsHigherDimFrobeniusCompatibleOn`, `isHigherDimFrobeniusCompatibleOn_graph_of_contDiffOn`,
    `isHigherDimFrobeniusCompatibleOn_graph_of_analyticOnNhd`,
    `isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn`,
    `higherDim_frobenius_local_integrability_iff`, `eqOn_higherDimGeneratorSolOn_of_connected`.
  - Section 5.1 (`\label{sec:agn_realization}`, $(n - 1)$-D interfaces and recursive patch trees):
    `higherDimRealisedPatch`, `higherDimBaseInterface`, `higherDimTipInterface`,
    `IsHigherDimInheritedBoundaryData`, `higherDimEvolutionOp`, `HigherDimPatchTree`,
    `HigherDimAnalyticPatchTree`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06400

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Section 1: Hyperrectangular Domains and Coordinate Splitting -/

section HyperrectDomain

/-- Hyperrectangular generator domain $D = \prod_{i} [0, W_i] \subseteq \mathbb{R}^n$. -/
def hyperrectDomain {n : ℕ} (W : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc 0 (W i)

/-- Explicit set-product unfolding of `hyperrectDomain`. -/
lemma hyperrectDomain_def {n : ℕ} (W : Fin n → ℝ) :
    hyperrectDomain W = Set.univ.pi fun i ↦ Set.Icc 0 (W i) := by rfl

/-- Coordinatewise membership characterization of `hyperrectDomain`. -/
@[simp, grind =]
lemma mem_hyperrectDomain_iff {n : ℕ} {W s : Fin n → ℝ} :
    s ∈ hyperrectDomain W ↔ ∀ i : Fin n, 0 ≤ s i ∧ s i ≤ W i := by
  simp only [hyperrectDomain, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- Every hyperrectangular generator domain $\prod_i [0, W_i]$ is compact. -/
theorem isCompact_hyperrectDomain {n : ℕ} (W : Fin n → ℝ) : IsCompact (hyperrectDomain W) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every hyperrectangular generator domain $\prod_i [0, W_i]$ is convex over $\mathbb{R}$. -/
theorem convex_hyperrectDomain {n : ℕ} (W : Fin n → ℝ) : Convex ℝ (hyperrectDomain W) :=
  convex_pi fun _ _ ↦ convex_Icc 0 _

/-- `hyperrectDomain W` is nonempty whenever all side lengths $W_i$ are nonnegative. -/
theorem nonempty_hyperrectDomain {n : ℕ} {W : Fin n → ℝ} (hW : ∀ i : Fin n, 0 ≤ W i) :
    (hyperrectDomain W).Nonempty :=
  Set.univ_pi_nonempty_iff.mpr fun i ↦ Set.nonempty_Icc.mpr (hW i)

/-- The interior of `hyperrectDomain W` is the open box $\prod_i (0, W_i)$. -/
theorem interior_hyperrectDomain {n : ℕ} (W : Fin n → ℝ) :
    interior (hyperrectDomain W) = Set.univ.pi fun i ↦ Set.Ioo 0 (W i) := by
  rw [hyperrectDomain_def, interior_pi_set Set.finite_univ]; ext s; simp [interior_Icc]

/-- When every side length $W_i$ is strictly positive, `hyperrectDomain W` has nonempty interior
and Hausdorff dimension $n$. -/
theorem dimH_hyperrectDomain {n : ℕ} {W : Fin n → ℝ} (hW : ∀ i : Fin n, 0 < W i) :
    (interior (hyperrectDomain W)).Nonempty ∧ dimH (hyperrectDomain W) = (n : ℝ≥0∞) := by
  have hint : (interior (hyperrectDomain W)).Nonempty := ⟨fun i ↦ W i / 2, by
    rw [interior_hyperrectDomain]; intro i _; exact ⟨half_pos (hW i), half_lt_self (hW i)⟩⟩
  exact ⟨hint, by rw [Real.dimH_of_nonempty_interior hint, Module.finrank_fin_fun]⟩

/-- Continuous linear equivalence splitting `(Fin (n + 1) → ℝ)` into transverse interface
coordinates `Fin n → ℝ` and longitudinal depth `ℝ`, with inverse `Fin.snoc`. -/
def splitLastCLE (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin n → ℝ) × ℝ where
  toFun s := (Fin.init s, s (Fin.last n))
  invFun p := Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2
  left_inv s := Fin.snoc_init_self s
  right_inv p := Prod.ext (by ext i; simp) (by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castSucc i)).prodMk
      (continuous_apply (Fin.last n))
  continuous_invFun := by
    refine continuous_pi fun i ↦ Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]; exact continuous_snd
    · intro j; simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst

/-- Evaluation formula for `splitLastCLE`. -/
@[simp, grind =]
lemma splitLastCLE_apply {n : ℕ} (s : Fin (n + 1) → ℝ) :
    splitLastCLE n s = (Fin.init s, s (Fin.last n)) := by rfl

/-- Evaluation formula for the inverse of `splitLastCLE` via `Fin.snoc`. -/
@[simp, grind =]
lemma splitLastCLE_symm_apply {n : ℕ} (p : (Fin n → ℝ) × ℝ) :
    (splitLastCLE n).symm p = Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2 := by rfl

/-- Membership of `Fin.snoc c t` in `hyperrectDomain (Fin.snoc W L)` splits into transverse
interface membership `c ∈ hyperrectDomain W` and longitudinal membership `t ∈ [0, L]`. -/
lemma mem_hyperrectDomain_snoc_iff {n : ℕ} {W : Fin n → ℝ} {L : ℝ} {c : Fin n → ℝ} {t : ℝ} :
    Fin.snoc (α := fun _ ↦ ℝ) c t ∈ hyperrectDomain (Fin.snoc (α := fun _ ↦ ℝ) W L) ↔
      c ∈ hyperrectDomain W ∧ t ∈ Set.Icc 0 L := by
  simp only [mem_hyperrectDomain_iff, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hc, ht⟩ i ↦ Fin.lastCases ?_ ?_ i⟩
  · simpa using h (Fin.castSucc i)
  · simpa using h (Fin.last n)
  · simpa using ht
  · intro j; simpa using hc j

/-- Continuous linear equivalence identifying `Fin 2 → ℝ` with `ℝ × ℝ`. -/
def finTwoCLE : (Fin 2 → ℝ) ≃L[ℝ] ℝ × ℝ where
  toFun s := (s 0, s 1)
  invFun p := ![p.1, p.2]
  left_inv s := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_; fin_cases i <;> [exact continuous_fst; exact continuous_snd]

/-- Evaluation formula for `finTwoCLE`. -/
@[simp, grind =]
lemma finTwoCLE_apply (s : Fin 2 → ℝ) : finTwoCLE s = (s 0, s 1) := by rfl

/-- Evaluation formula for `finTwoCLE.symm`. -/
@[simp, grind =]
lemma finTwoCLE_symm_apply (p : ℝ × ℝ) : finTwoCLE.symm p = ![p.1, p.2] := by rfl

/-- Under `finTwoCLE`, the two-dimensional rectangular domain `patchDomain W L` pulls back to
`hyperrectDomain ![W, L]`. -/
theorem preimage_finTwoCLE_patchDomain (W L : ℝ) :
    finTwoCLE ⁻¹' patchDomain W L = hyperrectDomain ![W, L] := by
  ext s
  simp only [Set.mem_preimage, finTwoCLE_apply, mem_patchDomain_iff, mem_hyperrectDomain_iff]
  refine ⟨fun ⟨h0, h1⟩ i ↦ ?_, fun h ↦ ⟨h 0, h 1⟩⟩
  fin_cases i <;> [exact h0; exact h1]

/-- Affine slice embedding `c ↦ Fin.snoc c t₀` is real-analytic on all of `Fin n → ℝ`. -/
theorem analyticOnNhd_snoc_const (n : ℕ) (t₀ : ℝ) :
    AnalyticOnNhd ℝ (fun c : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) c t₀) Set.univ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (splitLastCLE n).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)
  have hEq : (fun c : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) c t₀) =
      fun c ↦ L c + Fin.snoc (α := fun _ ↦ ℝ) 0 t₀ := by
    ext c i; refine Fin.lastCases ?_ ?_ i <;> simp [L]
  rw [hEq]; exact (L.analyticOnNhd Set.univ).add analyticOnNhd_const

/-- Affine slice embedding `c ↦ Fin.snoc c t₀` is smooth ($C^\infty$) on `Fin n → ℝ`. -/
theorem contDiff_snoc_const (n : ℕ) (t₀ : ℝ) :
    ContDiff ℝ ⊤ (fun c : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) c t₀) :=
  contDiffOn_univ.mp ((analyticOnNhd_snoc_const n t₀).contDiffOn_of_completeSpace.of_le le_top)

/-- Derivative of the coordinate-line map `t ↦ Function.update s i t` equals `Pi.single i 1`. -/
theorem hasDerivAt_update {n : ℕ} (s : Fin n → ℝ) (i : Fin n) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update s i t) (Pi.single i (1 : ℝ)) t₀ := by
  have hEq : (fun t : ℝ ↦ Function.update s i t) =
      fun t : ℝ ↦ Function.update s i 0 + t • Pi.single i (1 : ℝ) := by
    ext t k; by_cases hk : k = i <;> simp [hk, Function.update_of_ne]
  rw [hEq]
  simpa using ((hasDerivAt_id t₀).smul_const (Pi.single i (1 : ℝ))).const_add
    (Function.update s i 0)

end HyperrectDomain

/-! ### Section 2: Higher-Dimensional Generator Systems and Frobenius Integrability -/

section GeneratorSystem

/-- Higher-dimensional generator vector field system $V_0, \ldots, V_{n-1}$ on
$\mathbb{R}^n \times \mathbb{R}^m$. -/
@[ext]
structure HigherDimGeneratorSystem (n m : ℕ) where
  /-- Indexed family of state-dependent generator vector fields
  $V_i : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^m$. -/
  V : Fin n → (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)

/-- Solution predicate $\partial X / \partial s_i = V_i(s, X)$ for all $i \in \mathrm{Fin}\,n$
on $U \subseteq \mathbb{R}^n$. -/
def IsHigherDimGeneratorSolOn {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ s ∈ U, ∀ i : Fin n,
    HasDerivAt (fun t : ℝ ↦ X (Function.update s i t)) (sys.V i s (X s)) (s i)

/-- Explicit unfolding of `IsHigherDimGeneratorSolOn`. -/
lemma isHigherDimGeneratorSolOn_def {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) (U : Set (Fin n → ℝ)) :
    IsHigherDimGeneratorSolOn sys X U ↔
      ∀ s ∈ U, ∀ i : Fin n,
        HasDerivAt (fun t : ℝ ↦ X (Function.update s i t)) (sys.V i s (X s)) (s i) := Iff.rfl

/-- Coordinate-derivative characterization of `IsHigherDimGeneratorSolOn`. -/
@[simp, grind =]
lemma isHigherDimGeneratorSolOn_iff {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)) (U : Set (Fin n → ℝ)) :
    IsHigherDimGeneratorSolOn sys X U ↔
      ∀ s ∈ U, ∀ i : Fin n,
        HasDerivAt (fun t : ℝ ↦ X (Function.update s i t)) (sys.V i s (X s)) (s i) := Iff.rfl

/-- Pointwise coordinate derivative along the $i$-th axis for a generator solution. -/
lemma IsHigherDimGeneratorSolOn.hasDerivAt {n m : ℕ} {sys : HigherDimGeneratorSystem n m}
    {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {U : Set (Fin n → ℝ)}
    (hX : IsHigherDimGeneratorSolOn sys X U) {s : Fin n → ℝ} (hs : s ∈ U) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ X (Function.update s i t)) (sys.V i s (X s)) (s i) := hX s hs i

/-- Monotonicity of `IsHigherDimGeneratorSolOn` with respect to domain inclusion. -/
lemma IsHigherDimGeneratorSolOn.mono {n m : ℕ} {sys : HigherDimGeneratorSystem n m}
    {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {U V : Set (Fin n → ℝ)}
    (hX : IsHigherDimGeneratorSolOn sys X V) (hUV : U ⊆ V) :
    IsHigherDimGeneratorSolOn sys X U := fun s hs ↦ hX s (hUV hs)

/-- Frobenius commutator compatibility $\partial_{s_j} V_i + (D_x V_i)(V_j) =
\partial_{s_i} V_j + (D_x V_j)(V_i)$ on $\Omega \subseteq \mathbb{R}^n \times \mathbb{R}^m$. -/
def IsHigherDimFrobeniusCompatibleOn {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ p ∈ Ω, ∀ i j : Fin n,
    fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2) (p.1 j) 1 +
      fderiv ℝ (fun y ↦ sys.V i p.1 y) p.2 (sys.V j p.1 p.2) =
    fderiv ℝ (fun t : ℝ ↦ sys.V j (Function.update p.1 i t) p.2) (p.1 i) 1 +
      fderiv ℝ (fun y ↦ sys.V j p.1 y) p.2 (sys.V i p.1 p.2)

/-- Explicit unfolding of `IsHigherDimFrobeniusCompatibleOn`. -/
lemma isHigherDimFrobeniusCompatibleOn_def {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))) :
    IsHigherDimFrobeniusCompatibleOn sys Ω ↔
      ∀ p ∈ Ω, ∀ i j : Fin n,
        fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2) (p.1 j) 1 +
          fderiv ℝ (fun y ↦ sys.V i p.1 y) p.2 (sys.V j p.1 p.2) =
        fderiv ℝ (fun t : ℝ ↦ sys.V j (Function.update p.1 i t) p.2) (p.1 i) 1 +
          fderiv ℝ (fun y ↦ sys.V j p.1 y) p.2 (sys.V i p.1 p.2) := Iff.rfl

/-- Simp characterization of `IsHigherDimFrobeniusCompatibleOn`. -/
@[simp, grind =]
lemma isHigherDimFrobeniusCompatibleOn_iff {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))) :
    IsHigherDimFrobeniusCompatibleOn sys Ω ↔
      ∀ p ∈ Ω, ∀ i j : Fin n,
        fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2) (p.1 j) 1 +
          fderiv ℝ (fun y ↦ sys.V i p.1 y) p.2 (sys.V j p.1 p.2) =
        fderiv ℝ (fun t : ℝ ↦ sys.V j (Function.update p.1 i t) p.2) (p.1 i) 1 +
          fderiv ℝ (fun y ↦ sys.V j p.1 y) p.2 (sys.V i p.1 p.2) := Iff.rfl

/-- Reformulation of `IsHigherDimFrobeniusCompatibleOn` using scalar `deriv` along coordinates. -/
theorem isHigherDimFrobeniusCompatibleOn_iff_deriv {n m : ℕ} (sys : HigherDimGeneratorSystem n m)
    (Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))) :
    IsHigherDimFrobeniusCompatibleOn sys Ω ↔
      ∀ p ∈ Ω, ∀ i j : Fin n,
        deriv (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2) (p.1 j) +
          fderiv ℝ (fun y ↦ sys.V i p.1 y) p.2 (sys.V j p.1 p.2) =
        deriv (fun t : ℝ ↦ sys.V j (Function.update p.1 i t) p.2) (p.1 i) +
          fderiv ℝ (fun y ↦ sys.V j p.1 y) p.2 (sys.V i p.1 p.2) := Iff.rfl

/-- Monotonicity of `IsHigherDimFrobeniusCompatibleOn` under domain inclusion. -/
lemma IsHigherDimFrobeniusCompatibleOn.mono {n m : ℕ} {sys : HigherDimGeneratorSystem n m}
    {Ω₁ Ω₂ : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    (h : IsHigherDimFrobeniusCompatibleOn sys Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsHigherDimFrobeniusCompatibleOn sys Ω₁ := fun p hp ↦ h p (hsub hp)

private lemma fderiv_sol_single_eq {n m : ℕ} {sys : HigherDimGeneratorSystem n m}
    {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hX_C2 : ContDiffOn ℝ 2 X U) (hX_sol : IsHigherDimGeneratorSolOn sys X U)
    {y : Fin n → ℝ} (hy : y ∈ U) (k : Fin n) :
    fderiv ℝ X y (Pi.single k (1 : ℝ)) = sys.V k y (X y) := by
  have hX_diff := (hX_C2.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hX_at : HasFDerivAt X (fderiv ℝ X y) (Function.update y k (y k)) := by
    simpa [Function.update_eq_self] using hX_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ X (Function.update y k t))
      (fderiv ℝ X y (Pi.single k (1 : ℝ))) (y k) := by
    simpa [Function.comp_def] using hX_at.comp_hasDerivAt (y k) (hasDerivAt_update y k (y k))
  exact hcomp.unique (hX_sol y hy k)

private lemma sndFDeriv_single_eq_frobenius_side {n m : ℕ} {sys : HigherDimGeneratorSystem n m}
    {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hX_C2 : ContDiffOn ℝ 2 X U) (hX_sol : IsHigherDimGeneratorSolOn sys X U)
    {s : Fin n → ℝ} (hs : s ∈ U) (i j : Fin n)
    (hV_diff : DifferentiableAt ℝ (Function.uncurry (sys.V i)) (s, X s)) :
    fderiv ℝ (fderiv ℝ X) s (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) =
      fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update s j t) (X s)) (s j) 1 +
        fderiv ℝ (fun y ↦ sys.V i s y) (X s) (sys.V j s (X s)) := by
  have hXs : ContDiffAt ℝ 2 X s := hX_C2.contDiffAt (hU.mem_nhds hs)
  have hX_diff : DifferentiableAt ℝ X s := hXs.differentiableAt (by simp)
  have hDf_diff : DifferentiableAt ℝ (fderiv ℝ X) s :=
    (hXs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : ((Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (Pi.single i (1 : ℝ))
  have h_lhs : fderiv ℝ (fun y ↦ fderiv ℝ X y (Pi.single i (1 : ℝ))) s (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ X) s (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
    have hev : HasFDerivAt (fun y ↦ fderiv ℝ X y (Pi.single i (1 : ℝ)))
        (ev.comp (fderiv ℝ (fderiv ℝ X) s)) s := ev.hasFDerivAt.comp s hDf_diff.hasFDerivAt
    rw [hev.fderiv]; rfl
  have h_ev_eq :
      (fun y ↦ fderiv ℝ X y (Pi.single i (1 : ℝ))) =ᶠ[𝓝 s] fun y ↦ sys.V i y (X y) := by
    filter_upwards [hU.mem_nhds hs] with y hy
    exact fderiv_sol_single_eq hU hX_C2 hX_sol hy i
  have h_comp : HasFDerivAt (fun y ↦ sys.V i y (X y))
      ((fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ X s))) s := by
    have hpair : HasFDerivAt (fun y ↦ (y, X y))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (fderiv ℝ X s)) s :=
      (hasFDerivAt_id s).prodMk hX_diff.hasFDerivAt
    exact hV_diff.hasFDerivAt.comp s hpair
  have h_rhs1 : fderiv ℝ (Function.uncurry (sys.V i)) (s, X s) (Pi.single j (1 : ℝ), 0) =
      fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update s j t) (X s)) (s j) 1 := by
    have hleft : HasFDerivAt (fun z : Fin n → ℝ ↦ Function.uncurry (sys.V i) (z, X s))
        ((fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)).comp
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) s := by
      simpa [Function.comp_def] using
        hV_diff.hasFDerivAt.comp s ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (X s) s))
    have hleft' : HasFDerivAt (fun z : Fin n → ℝ ↦ Function.uncurry (sys.V i) (z, X s))
        ((fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)).comp
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) (Function.update s j (s j)) := by
      simpa [Function.update_eq_self] using hleft
    have hline : HasDerivAt (fun t : ℝ ↦ sys.V i (Function.update s j t) (X s))
        (((fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)).comp
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) (Pi.single j (1 : ℝ))) (s j) := by
      simpa [Function.comp_def] using hleft'.comp_hasDerivAt (s j) (hasDerivAt_update s j (s j))
    rw [hline.hasFDerivAt.fderiv]; simp
  have h_rhs2 : fderiv ℝ (Function.uncurry (sys.V i)) (s, X s) (0, sys.V j s (X s)) =
      fderiv ℝ (fun y ↦ sys.V i s y) (X s) (sys.V j s (X s)) := by
    have hright : HasFDerivAt (fun y ↦ Function.uncurry (sys.V i) (s, y))
        ((fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)).comp
          ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℝ)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) (X s) :=
      hV_diff.hasFDerivAt.comp (X s) ((hasFDerivAt_const s (X s)).prodMk (hasFDerivAt_id (X s)))
    change fderiv ℝ (Function.uncurry (sys.V i)) (s, X s) (0, sys.V j s (X s)) =
      fderiv ℝ (fun y ↦ Function.uncurry (sys.V i) (s, y)) (X s) (sys.V j s (X s))
    rw [hright.fderiv]; rfl
  rw [← h_lhs, h_ev_eq.fderiv_eq, h_comp.fderiv]
  change fderiv ℝ (Function.uncurry (sys.V i)) (s, X s)
      (Pi.single j (1 : ℝ), fderiv ℝ X s (Pi.single j (1 : ℝ))) = _
  rw [fderiv_sol_single_eq hU hX_C2 hX_sol hs j]
  have hsplit : (Pi.single j (1 : ℝ), sys.V j s (X s)) =
      (Pi.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) +
        ((0 : Fin n → ℝ), sys.V j s (X s)) := by ext <;> simp
  rw [hsplit, ContinuousLinearMap.map_add, h_rhs1, h_rhs2]

/-- **Necessity of Frobenius compatibility for $C^2$ solutions** on an open domain $U$ via
symmetry of the second Fréchet derivative (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem isHigherDimFrobeniusCompatibleOn_graph_of_contDiffOn {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m} {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hX_C2 : ContDiffOn ℝ 2 X U)
    (hX_sol : IsHigherDimGeneratorSolOn sys X U)
    (hV_diff : ∀ i : Fin n, ∀ s ∈ U, DifferentiableAt ℝ (Function.uncurry (sys.V i)) (s, X s)) :
    IsHigherDimFrobeniusCompatibleOn sys ((fun s ↦ (s, X s)) '' U) := by
  rintro _ ⟨s, hs, rfl⟩ i j
  have hsymm : fderiv ℝ (fderiv ℝ X) s (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ X) s (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) :=
    ((hX_C2.contDiffAt (hU.mem_nhds hs)).isSymmSndFDerivAt (by simp)).eq
      (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  exact (sndFDeriv_single_eq_frobenius_side hU hX_C2 hX_sol hs i j (hV_diff i s hs)).symm.trans
    (hsymm.trans (sndFDeriv_single_eq_frobenius_side hU hX_C2 hX_sol hs j i (hV_diff j s hs)))

/-- **Necessity of Frobenius compatibility for real-analytic solutions** on an open domain $U$. -/
theorem isHigherDimFrobeniusCompatibleOn_graph_of_analyticOnNhd {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m} {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)}
    {U : Set (Fin n → ℝ)} {Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hX_an : AnalyticOnNhd ℝ X U)
    (hX_sol : IsHigherDimGeneratorSolOn sys X U) (hmap : ∀ s ∈ U, (s, X s) ∈ Ω)
    (hV_an : ∀ i : Fin n, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω) :
    IsHigherDimFrobeniusCompatibleOn sys ((fun s ↦ (s, X s)) '' U) :=
  isHigherDimFrobeniusCompatibleOn_graph_of_contDiffOn hU
    (hX_an.contDiffOn_of_completeSpace.of_le le_top) hX_sol
    fun i s hs ↦ (hV_an i (s, X s) (hmap s hs)).differentiableAt

/-- For jointly real-analytic generator fields on $\Omega$, `IsHigherDimFrobeniusCompatibleOn`
coincides with `PDE.IsFrobeniusCompatibleOn` for the uncurried vector field family. -/
theorem isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m}
    {Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω) :
    IsHigherDimFrobeniusCompatibleOn sys Ω ↔
      PDE.IsFrobeniusCompatibleOn (fun i ↦ Function.uncurry (sys.V i)) Ω := by
  rw [isHigherDimFrobeniusCompatibleOn_iff, PDE.isFrobeniusCompatibleOn_def]
  refine forall₂_congr fun p hp ↦ ?_
  rw [PDE.isFrobeniusCompatibleAt_def]
  have hpart : ∀ i j : Fin n,
      fderiv ℝ (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2) (p.1 j) 1 =
        fderiv ℝ (fun s ↦ sys.V i s p.2) p.1 (Pi.single j 1) := fun i j ↦ by
    have hVi_s : DifferentiableAt ℝ (fun s ↦ sys.V i s p.2) p.1 := by
      simpa [Function.comp_def] using
        ((hV i p hp).differentiableAt.hasFDerivAt.comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).differentiableAt
    have hVi_at : HasFDerivAt (fun s ↦ sys.V i s p.2)
        (fderiv ℝ (fun s ↦ sys.V i s p.2) p.1) (Function.update p.1 j (p.1 j)) := by
      simpa [Function.update_eq_self] using hVi_s.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ sys.V i (Function.update p.1 j t) p.2)
        (fderiv ℝ (fun s ↦ sys.V i s p.2) p.1 (Pi.single j 1)) (p.1 j) := by
      simpa [Function.comp_def] using
        hVi_at.comp_hasDerivAt (p.1 j) (hasDerivAt_update p.1 j (p.1 j))
    rw [hline.hasFDerivAt.fderiv]; simp
  exact forall₂_congr fun i j ↦ by
    dsimp only [Function.uncurry]
    rw [hpart i j, hpart j i]

/-- For any real-analytic map $X : U \to \mathbb{R}^m$ whose graph over $U$ lies in $\Omega$,
`IsHigherDimGeneratorSolOn` coincides with `PDE.IsFrobeniusSystemSolOn`. -/
theorem isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m}
    {X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {U : Set (Fin n → ℝ)}
    {Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    (hX_an : AnalyticOnNhd ℝ X U) (hmap : ∀ s ∈ U, (s, X s) ∈ Ω) :
    IsHigherDimGeneratorSolOn sys X U ↔
      PDE.IsFrobeniusSystemSolOn Ω (fun i ↦ Function.uncurry (sys.V i)) X U := by
  rw [isHigherDimGeneratorSolOn_iff, PDE.isFrobeniusSystemSolOn_iff_differentiableAt_single]
  refine ⟨fun h s hs ↦ ⟨hmap s hs, (hX_an s hs).differentiableAt, fun i ↦ ?_⟩,
    fun h s hs i ↦ ?_⟩
  · have hX_at : HasFDerivAt X (fderiv ℝ X s) (Function.update s i (s i)) := by
      simpa [Function.update_eq_self] using (hX_an s hs).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ X (Function.update s i t))
        (fderiv ℝ X s (Pi.single i (1 : ℝ))) (s i) := by
      simpa [Function.comp_def] using
        hX_at.comp_hasDerivAt (s i) (hasDerivAt_update s i (s i))
    exact hcomp.unique (h s hs i)
  · obtain ⟨_, hX_diff, hsingle⟩ := h s hs
    have hX_at : HasFDerivAt X (fderiv ℝ X s) (Function.update s i (s i)) := by
      simpa [Function.update_eq_self] using hX_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ X (Function.update s i t))
        (fderiv ℝ X s (Pi.single i (1 : ℝ))) (s i) := by
      simpa [Function.comp_def] using
        hX_at.comp_hasDerivAt (s i) (hasDerivAt_update s i (s i))
    rwa [hsingle i] at hcomp

/-- **Local real-analytic Frobenius integrability equivalence in arbitrary dimension.** On an open
domain $\Omega \subseteq \mathbb{R}^n \times \mathbb{R}^m$ with jointly real-analytic generator
fields $V_i$, Frobenius compatibility $[V_i, V_j] = 0$ holds on $\Omega$ if and only if through
every $(s_0, x_0) \in \Omega$ there exists a local real-analytic generator solution $X$ on an
open ball around $s_0$ with graph in $\Omega$ and $X(s_0) = x_0$. -/
theorem higherDim_frobenius_local_integrability_iff {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m}
    {Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    (hΩ : IsOpen Ω)
    (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω) :
    IsHigherDimFrobeniusCompatibleOn sys Ω ↔
      ∀ s₀ x₀, (s₀, x₀) ∈ Ω →
        ∃ δ > 0, ∃ X : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m),
          AnalyticOnNhd ℝ X (Metric.ball s₀ δ) ∧
          (∀ s ∈ Metric.ball s₀ δ, (s, X s) ∈ Ω) ∧
          IsHigherDimGeneratorSolOn sys X (Metric.ball s₀ δ) ∧
          X s₀ = x₀ := by
  rw [isHigherDimFrobeniusCompatibleOn_iff_isFrobeniusCompatibleOn hV,
    PDE.frobenius_local_integrability_iff hΩ hV]
  refine forall₃_congr fun s₀ x₀ _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    exists_congr fun X ↦ and_congr_right fun hX_an ↦ ?_
  refine ⟨fun ⟨hsol, hinit⟩ ↦ ?_, fun ⟨hmap, hsol, hinit⟩ ↦ ?_⟩
  · have hmap : ∀ s ∈ Metric.ball s₀ δ, (s, X s) ∈ Ω := fun _ hs ↦ hsol.mem_domain hs
    exact ⟨hmap, (isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX_an hmap).mpr hsol, hinit⟩
  · exact ⟨(isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX_an hmap).mp hsol, hinit⟩

/-- **Connected-domain uniqueness for higher-dimensional generator solutions.** Any two
real-analytic solutions $X_1, X_2$ of a real-analytic generator system on a connected open domain
$U \subseteq \mathbb{R}^n$ with graphs in an open set $\Omega$ that agree at one point $s_0 \in U$
agree everywhere on $U$. -/
theorem eqOn_higherDimGeneratorSolOn_of_connected {n m : ℕ}
    {sys : HigherDimGeneratorSystem n m}
    {Ω : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin m))}
    {U : Set (Fin n → ℝ)}
    {X₁ X₂ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m)} {s₀ : Fin n → ℝ}
    (hΩ : IsOpen Ω)
    (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (Function.uncurry (sys.V i)) Ω)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hs₀ : s₀ ∈ U)
    (hX₁_an : AnalyticOnNhd ℝ X₁ U) (hX₂_an : AnalyticOnNhd ℝ X₂ U)
    (hmap₁ : ∀ s ∈ U, (s, X₁ s) ∈ Ω) (hmap₂ : ∀ s ∈ U, (s, X₂ s) ∈ Ω)
    (hX₁_sol : IsHigherDimGeneratorSolOn sys X₁ U)
    (hX₂_sol : IsHigherDimGeneratorSolOn sys X₂ U)
    (h0 : X₁ s₀ = X₂ s₀) : Set.EqOn X₁ X₂ U :=
  PDE.eqOn_frobenius_of_connected hΩ hV hU_open hU_conn hs₀
    ((isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX₁_an hmap₁).mp hX₁_sol)
    ((isHigherDimGeneratorSolOn_iff_isFrobeniusSystemSolOn hX₂_an hmap₂).mp hX₂_sol) h0

end GeneratorSystem

/-! ### Section 3: Higher-Dimensional Interfaces, Patch Trees, and Analytic Inheritance -/

section HigherDimPatchTrees

/-- Geometric realisation $\gamma(s) = \pi(X(s)) \in \mathbb{R}^e$ of a $d$-dimensional generator
state $X : \mathbb{R}^d \to \mathbb{R}^m$. -/
def higherDimRealisedPatch {d m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e))
    (X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)) (s : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin e) := π (X s)

/-- Explicit evaluation formula for `higherDimRealisedPatch`. -/
lemma higherDimRealisedPatch_def {d m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e))
    (X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)) (s : Fin d → ℝ) :
    higherDimRealisedPatch π X s = π (X s) := by rfl

/-- Simp evaluation formula for `higherDimRealisedPatch`. -/
@[simp, grind =]
lemma higherDimRealisedPatch_apply {d m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e))
    (X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)) (s : Fin d → ℝ) :
    higherDimRealisedPatch π X s = π (X s) := by rfl

/-- Transverse $n$-dimensional base interface $c \mapsto \gamma(\mathrm{snoc}\,c\,0)$ of an
$(n + 1)$-dimensional realised patch $\gamma$. -/
def higherDimBaseInterface {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (c : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin e) := γ (Fin.snoc c 0)

/-- Explicit evaluation formula for `higherDimBaseInterface`. -/
lemma higherDimBaseInterface_def {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (c : Fin n → ℝ) :
    higherDimBaseInterface γ c = γ (Fin.snoc c 0) := by rfl

/-- Simp evaluation formula for `higherDimBaseInterface`. -/
@[simp, grind =]
lemma higherDimBaseInterface_apply {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (c : Fin n → ℝ) :
    higherDimBaseInterface γ c = γ (Fin.snoc c 0) := by rfl

/-- Transverse $n$-dimensional tip interface $c \mapsto \gamma(\mathrm{snoc}\,c\,L)$ at
longitudinal depth $L$ of an $(n + 1)$-dimensional realised patch $\gamma$. -/
def higherDimTipInterface {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (L : ℝ) (c : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin e) := γ (Fin.snoc c L)

/-- Explicit evaluation formula for `higherDimTipInterface`. -/
lemma higherDimTipInterface_def {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (L : ℝ) (c : Fin n → ℝ) :
    higherDimTipInterface γ L c = γ (Fin.snoc c L) := by rfl

/-- Simp evaluation formula for `higherDimTipInterface`. -/
@[simp, grind =]
lemma higherDimTipInterface_apply {n e : ℕ}
    (γ : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e)) (L : ℝ) (c : Fin n → ℝ) :
    higherDimTipInterface γ L c = γ (Fin.snoc c L) := by rfl

/-- Boundary state inheritance condition $X_{\mathrm{child}}(\mathrm{snoc}\,c\,0) =
T(X_{\mathrm{parent}}(\mathrm{snoc}\,c\,L))$ across an $n$-dimensional hyperrectangular interface
`hyperrectDomain W`. -/
def IsHigherDimInheritedBoundaryData {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ) (W : Fin n → ℝ)
    (Xp Xc : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ c ∈ hyperrectDomain W, Xc (Fin.snoc c 0) = T (Xp (Fin.snoc c L))

/-- Explicit unfolding of `IsHigherDimInheritedBoundaryData`. -/
lemma isHigherDimInheritedBoundaryData_def {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ) (W : Fin n → ℝ)
    (Xp Xc : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) :
    IsHigherDimInheritedBoundaryData T L W Xp Xc ↔
      ∀ c ∈ hyperrectDomain W, Xc (Fin.snoc c 0) = T (Xp (Fin.snoc c L)) := Iff.rfl

/-- Simp characterization of `IsHigherDimInheritedBoundaryData`. -/
@[simp, grind =]
lemma isHigherDimInheritedBoundaryData_iff {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (L : ℝ) (W : Fin n → ℝ)
    (Xp Xc : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) :
    IsHigherDimInheritedBoundaryData T L W Xp Xc ↔
      ∀ c ∈ hyperrectDomain W, Xc (Fin.snoc c 0) = T (Xp (Fin.snoc c L)) := Iff.rfl

/-- Higher-dimensional interface evolution operator evaluating the projected state at longitudinal
depth $L$ across the $n$-dimensional interface coordinates. -/
def higherDimEvolutionOp {n m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) (c : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin e) := π (X (Fin.snoc c L))

/-- Explicit evaluation formula for `higherDimEvolutionOp`. -/
lemma higherDimEvolutionOp_def {n m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) (c : Fin n → ℝ) :
    higherDimEvolutionOp π L X c = π (X (Fin.snoc c L)) := by rfl

/-- Simp evaluation formula for `higherDimEvolutionOp`. -/
@[simp, grind =]
lemma higherDimEvolutionOp_apply {n m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) (c : Fin n → ℝ) :
    higherDimEvolutionOp π L X c = π (X (Fin.snoc c L)) := by rfl

/-- The higher-dimensional interface evolution operator coincides with the tip interface of the
realised patch. -/
theorem higherDimEvolutionOp_eq_tipInterface {n m e : ℕ}
    (π : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e)) (L : ℝ)
    (X : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)) :
    higherDimEvolutionOp π L X = higherDimTipInterface (higherDimRealisedPatch π X) L := by rfl

/-- Higher-dimensional $N$-branching patch tree of patch dimension $n + 1$, interface dimension
$n$, state dimension $m$, and embedding dimension $e$, on $\prod_i [0, W_i] \times [0, L]$. -/
@[ext]
structure HigherDimPatchTree (N n m e : ℕ) where
  /-- Transverse interface side-length vector $W \in \mathbb{R}_{\ge 0}^n$. -/
  W : Fin n → ℝ
  /-- Longitudinal patch depth $L \ge 0$. -/
  L : ℝ
  /-- Nonnegativity of all transverse interface side lengths. -/
  hW : ∀ i : Fin n, 0 ≤ W i
  /-- Nonnegativity of the longitudinal patch depth. -/
  hL : 0 ≤ L
  /-- Word-indexed generator PDE system at each branch node. -/
  sys : Dynamics.Word (Fin N) → HigherDimGeneratorSystem (n + 1) m
  /-- Branch interface transport map $T_w^{(k)} : \mathbb{R}^m \to \mathbb{R}^m$ from parent $w$
  to child $w k$. -/
  transport : Dynamics.Word (Fin N) → Fin N →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Ambient geometric projection $\pi : \mathbb{R}^m \to \mathbb{R}^e$. -/
  proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin e)
  /-- Word-indexed patch generator state $X_w : \mathbb{R}^{n+1} \to \mathbb{R}^m$. -/
  state : Dynamics.Word (Fin N) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin m)
  /-- Every branch state solves its generator system on $\prod_i [0, W_i] \times [0, L]$. -/
  sol_state : ∀ w,
    IsHigherDimGeneratorSolOn (sys w) (state w) (hyperrectDomain (Fin.snoc W L))
  /-- Every child branch inherits its base interface state from its parent's tip interface via
  `transport w k`. -/
  inherited_state : ∀ w k,
    IsHigherDimInheritedBoundaryData (transport w k) L W (state w) (state (w ++ [k]))

/-- Projected geometric realisation $\gamma_w = \pi \circ X_w$ of branch $w$ in a
`HigherDimPatchTree`. -/
def HigherDimPatchTree.realised {N n m e : ℕ} (T : HigherDimPatchTree N n m e)
    (w : Dynamics.Word (Fin N)) : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e) :=
  higherDimRealisedPatch T.proj (T.state w)

/-- Unapplied definition of `HigherDimPatchTree.realised`. -/
lemma HigherDimPatchTree.realised_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e)
    (w : Dynamics.Word (Fin N)) :
    T.realised w = higherDimRealisedPatch T.proj (T.state w) := by rfl

/-- Pointwise evaluation of `HigherDimPatchTree.realised`. -/
@[simp, grind =]
lemma HigherDimPatchTree.realised_apply {N n m e : ℕ} (T : HigherDimPatchTree N n m e)
    (w : Dynamics.Word (Fin N)) (s : Fin (n + 1) → ℝ) :
    T.realised w s = T.proj (T.state w s) := by rfl

/-- Assembled geometric patch union $\bigcup_w \gamma_w(D) \subseteq \mathbb{R}^e$ of a
`HigherDimPatchTree`. -/
def HigherDimPatchTree.patchUnion {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    Set (EuclideanSpace ℝ (Fin e)) :=
  ⋃ w : Dynamics.Word (Fin N), T.realised w '' hyperrectDomain (Fin.snoc T.W T.L)

/-- Explicit union formula for `HigherDimPatchTree.patchUnion`. -/
lemma HigherDimPatchTree.patchUnion_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    T.patchUnion =
      ⋃ w : Dynamics.Word (Fin N), T.realised w '' hyperrectDomain (Fin.snoc T.W T.L) := by rfl

/-- Membership characterization of `HigherDimPatchTree.patchUnion`. -/
@[simp, grind =]
lemma HigherDimPatchTree.mem_patchUnion_iff {N n m e : ℕ} (T : HigherDimPatchTree N n m e)
    {x : EuclideanSpace ℝ (Fin e)} :
    x ∈ T.patchUnion ↔
      ∃ w : Dynamics.Word (Fin N),
        ∃ s ∈ hyperrectDomain (Fin.snoc T.W T.L), T.realised w s = x := by
  simp [HigherDimPatchTree.patchUnion]

/-- Higher-dimensional analytic patch tree with real-analytic generator fields, transport maps,
projection, and patch states on open neighborhoods satisfying Frobenius compatibility. -/
structure HigherDimAnalyticPatchTree (N n m e : ℕ) extends HigherDimPatchTree N n m e where
  /-- Open parameter neighborhood containing the compact patch domain at each word $w$. -/
  domNbhd : Dynamics.Word (Fin N) → Set (Fin (n + 1) → ℝ)
  /-- Open state-space neighborhood at each word $w$. -/
  stateNbhd : Dynamics.Word (Fin N) → Set (EuclideanSpace ℝ (Fin m))
  /-- Openness of `domNbhd w`. -/
  isOpen_domNbhd : ∀ w, IsOpen (domNbhd w)
  /-- Inclusion of the compact patch domain inside `domNbhd w`. -/
  patchDomain_subset : ∀ w, hyperrectDomain (Fin.snoc W L) ⊆ domNbhd w
  /-- Openness of `stateNbhd w`. -/
  isOpen_stateNbhd : ∀ w, IsOpen (stateNbhd w)
  /-- Joint real-analyticity of every generator vector field on `domNbhd w ×ˢ stateNbhd w`. -/
  analytic_V : ∀ w (i : Fin (n + 1)),
    AnalyticOnNhd ℝ (Function.uncurry ((sys w).V i)) (domNbhd w ×ˢ stateNbhd w)
  /-- Frobenius commutator compatibility on `domNbhd w ×ˢ stateNbhd w`. -/
  compatible : ∀ w, IsHigherDimFrobeniusCompatibleOn (sys w) (domNbhd w ×ˢ stateNbhd w)
  /-- Real-analyticity of every branch transport map on $\mathbb{R}^m$. -/
  analytic_transport : ∀ w k, AnalyticOnNhd ℝ (transport w k) Set.univ
  /-- Real-analyticity of every branch state `state w` on `domNbhd w`. -/
  analytic_state : ∀ w, AnalyticOnNhd ℝ (state w) (domNbhd w)
  /-- Generator-system solution property of `state w` throughout `domNbhd w`. -/
  sol_state_nbhd : ∀ w, IsHigherDimGeneratorSolOn (sys w) (state w) (domNbhd w)
  /-- Real-analyticity of the ambient projection `proj` on $\mathbb{R}^m$. -/
  analytic_proj : AnalyticOnNhd ℝ proj Set.univ

/-- Every realised patch $\gamma_w$ of a `HigherDimAnalyticPatchTree` is real-analytic on its open
parameter neighborhood `domNbhd w`. -/
theorem HigherDimAnalyticPatchTree.analytic_realised {N n m e : ℕ}
    (T : HigherDimAnalyticPatchTree N n m e) (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (T.realised w) (T.domNbhd w) :=
  T.analytic_proj.comp (T.analytic_state w) (Set.mapsTo_univ _ _)

/-- Every realised patch $\gamma_w$ of a `HigherDimAnalyticPatchTree` is real-analytic on the
compact hyperrectangular patch domain $\prod_i [0, W_i] \times [0, L]$. -/
theorem HigherDimAnalyticPatchTree.analytic_realised_on_domain {N n m e : ℕ}
    (T : HigherDimAnalyticPatchTree N n m e) (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (T.realised w) (hyperrectDomain (Fin.snoc T.W T.L)) :=
  (T.analytic_realised w).mono (T.patchDomain_subset w)

/-- Every $n$-dimensional base interface of a `HigherDimAnalyticPatchTree` is real-analytic on
`hyperrectDomain T.W`. -/
theorem HigherDimAnalyticPatchTree.analytic_baseInterface {N n m e : ℕ}
    (T : HigherDimAnalyticPatchTree N n m e) (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (higherDimBaseInterface (T.realised w)) (hyperrectDomain T.W) :=
  (T.analytic_realised w).comp ((analyticOnNhd_snoc_const n 0).mono (Set.subset_univ _))
    fun _ hc ↦ T.patchDomain_subset w
      (mem_hyperrectDomain_snoc_iff.mpr ⟨hc, Set.left_mem_Icc.mpr T.hL⟩)

/-- Every $n$-dimensional tip interface of a `HigherDimAnalyticPatchTree` is real-analytic on
`hyperrectDomain T.W`. -/
theorem HigherDimAnalyticPatchTree.analytic_tipInterface {N n m e : ℕ}
    (T : HigherDimAnalyticPatchTree N n m e) (w : Dynamics.Word (Fin N)) :
    AnalyticOnNhd ℝ (higherDimTipInterface (T.realised w) T.L) (hyperrectDomain T.W) :=
  (T.analytic_realised w).comp ((analyticOnNhd_snoc_const n T.L).mono (Set.subset_univ _))
    fun _ hc ↦ T.patchDomain_subset w
      (mem_hyperrectDomain_snoc_iff.mpr ⟨hc, Set.right_mem_Icc.mpr T.hL⟩)

/-- Under transparent transport (`T.transport w k = transparentTransport m`), the child patch
inherits both state and realised interface identically from its parent's tip interface. -/
theorem HigherDimAnalyticPatchTree.transparent_inheritance {N n m e : ℕ}
    (T : HigherDimAnalyticPatchTree N n m e) {w : Dynamics.Word (Fin N)} {k : Fin N}
    (htrans : T.transport w k = transparentTransport m) {c : Fin n → ℝ}
    (hc : c ∈ hyperrectDomain T.W) :
    T.state (w ++ [k]) (Fin.snoc c 0) = T.state w (Fin.snoc c T.L) ∧
      higherDimBaseInterface (T.realised (w ++ [k])) c =
        higherDimTipInterface (T.realised w) T.L c := by
  have hstate : T.state (w ++ [k]) (Fin.snoc c 0) = T.state w (Fin.snoc c T.L) := by
    have h := T.inherited_state w k c hc
    rwa [htrans, transparentTransport_apply] at h
  exact ⟨hstate, by simp [higherDimBaseInterface_apply, higherDimTipInterface_apply, hstate]⟩

end HigherDimPatchTrees

end Papers.arxiv_2606_06400
