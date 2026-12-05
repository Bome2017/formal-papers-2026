module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab Akramov, Carsten Trunk, Davron
   Matrasulov, "Discrete Dirac equation on quantum graphs: A model of a Dirac particle in a
   branched lattice", arXiv:2609.07539 (v1), https://arxiv.org/abs/2609.07539v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07539.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Quantum Graphs: Arbitrary Topologies and Star Graph

Formalization of Section 4 (`\label{sec_qg_theory}`, Eqs `(14)`-`(25)`) of `arXiv:2609.07539v1` on
canonical `SimpleGraph`, `Matrix`, `MetricGraph`, and `TauCeti.W12Complex` carriers.

## Main declarations

- `contGraphPhi`, `contGraphChi`, `contGraph_isContDiracSolOn`, `exists_w12Complex_contGraph`
- `ContGraphContinuity`, `contGraphPhi_continuity`
- `ContCurrentConservation`, `metricGraphHalfEdgeCurrent`,
  `contCurrentConservation_iff_incidHalfEdge_finsum`,
  `contCurrentConservation_iff_incidHalfEdge_finsum_toDiracMetricGraph`
- `ContSecularEqAt`, `contCurrentConservation_contGraphChi_iff`
- `contSecularMatrix`, `contSecularMatrix_isSymm`, `contSecularMatrix_mulVec_eq_zero_iff`,
  `exists_nontrivial_contCurrentConservation_iff_det_eq_zero`
- `StarGraph4VertexBC`, `starGraph4VertexBC_iff_continuity_and_currentConservation`,
  `contSecularMatrix_starGraph4_det_eq_cot`, `contSecularMatrix_starGraph4_det`,
  `contSecularMatrix_starGraph4_det_eq_zero_iff`,
  `exists_nontrivial_starGraph4VertexBC_iff_sum_tan_eq_zero`
- `starGraph4WitnessLen`, `starGraph4_witness_joint_satisfiability`,
  `exists_nontrivial_contStar_eigenmode`, `triangleGraph_witness_joint_satisfiability`

## Source correspondence

- `main.tex` (`arXiv:2609.07539v1`):
  - `\label{cont_graph}` (`\label{dirac_graph}` `(16)`, `\label{bc00}` `(17)`, `\label{bc5}` `(18)`,
    `\label{sol_continuous}` `(19)`, `\label{bc6}` `(20)`, and `(21)`-`(22)`): `contGraphPhi`,
    `contGraphChi`, `contGraph_isContDiracSolOn`, `ContGraphContinuity`,
    `ContCurrentConservation`, `ContSecularEqAt`, `contSecularMatrix`,
    `exists_nontrivial_contCurrentConservation_iff_det_eq_zero`.
  - `\label{dqs_graph}` (`(23)`, `\label{bc4}` `(24)`, and `(25)`): `StarGraph4VertexBC`,
    `starGraph4VertexBC_iff_continuity_and_currentConservation`,
    `contSecularMatrix_starGraph4_det`, `contSecularMatrix_starGraph4_det_eq_zero_iff`,
    `exists_nontrivial_starGraph4VertexBC_iff_sum_tan_eq_zero`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_07539

open Filter Function Set
open scoped Topology Matrix

public section

/-! ### 1. Edge Spinor, Dirac Equation (16), Continuity (17), and Sobolev Lift -/

private lemma hasDerivAt_ofReal_trig {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (k s x : ℝ) : HasDerivAt (fun t : ℝ ↦ (f (k * (t - s)) : ℂ))
      ((k : ℂ) * (f' (k * (x - s)) : ℂ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ k * (t - s)) k x := by
    simpa [mul_one] using ((hasDerivAt_id' x).sub_const s).const_mul k
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (((hf (k * (x - s))).comp x hlin).congr_deriv (mul_comm _ k))

private lemma contDiff_ofReal_trig_comb {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (c₀ c₁ c₂ : ℂ)
    (k s : ℝ) : ContDiff ℝ 1 (fun x ↦ c₀ * (c₁ * (f (k * x) : ℂ) - c₂ * (f (k * (x - s)) : ℂ))) :=
  contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((hf.of_le le_top).comp (contDiff_const.mul contDiff_id)))).sub (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp ((hf.of_le le_top).comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const))))))

section EdgeSpinor
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (φ : V → ℂ)

/-- First spinor component $\phi_{i,j}(x)$ of the continuous edge ansatz on edge `(i, j)`. -/
noncomputable def contGraphPhi (k : ℝ) (i j : V) (x : ℝ) : ℂ :=
  (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
    (φ j * (Real.sin (k * x) : ℂ) - φ i * (Real.sin (k * (x - L i j)) : ℂ))
/-- Definitional unfolding of `contGraphPhi`. -/
lemma contGraphPhi_def (k : ℝ) (i j : V) : contGraphPhi G L φ k i j = fun x ↦
    (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) * (φ j * (Real.sin (k * x) : ℂ) -
      φ i * (Real.sin (k * (x - L i j)) : ℂ)) := by ext x; rw [contGraphPhi]
/-- Pointwise evaluation of `contGraphPhi`. -/
@[simp, grind =] lemma contGraphPhi_apply (k : ℝ) (i j : V) (x : ℝ) :
    contGraphPhi G L φ k i j x = (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
      (φ j * (Real.sin (k * x) : ℂ) - φ i * (Real.sin (k * (x - L i j)) : ℂ)) := by
  rw [contGraphPhi_def]

/-- Second spinor component $\chi_{i,j}(x)$ of the continuous edge ansatz on edge `(i, j)`. -/
noncomputable def contGraphChi (m k ε : ℝ) (i j : V) (x : ℝ) : ℂ :=
  (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) * (φ j * ((diracGamma m k ε : ℂ) *
    (Real.cos (k * x) : ℂ)) - φ i * ((diracGamma m k ε : ℂ) * (Real.cos (k * (x - L i j)) : ℂ)))
/-- Definitional unfolding of `contGraphChi`. -/
lemma contGraphChi_def (m k ε : ℝ) (i j : V) : contGraphChi G L φ m k ε i j = fun x ↦
    (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) * (φ j * ((diracGamma m k ε : ℂ) *
      (Real.cos (k * x) : ℂ)) - φ i * ((diracGamma m k ε : ℂ) *
      (Real.cos (k * (x - L i j)) : ℂ))) := by ext x; rw [contGraphChi]
/-- Pointwise evaluation of `contGraphChi`. -/
@[simp, grind =] lemma contGraphChi_apply (m k ε : ℝ) (i j : V) (x : ℝ) :
    contGraphChi G L φ m k ε i j x = (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
      (φ j * ((diracGamma m k ε : ℂ) * (Real.cos (k * x) : ℂ)) -
        φ i * ((diracGamma m k ε : ℂ) * (Real.cos (k * (x - L i j)) : ℂ))) := by
  rw [contGraphChi_def]

/-- Derivative of `contGraphPhi G L φ k i j` at `x : ℝ`. -/
lemma hasDerivAt_contGraphPhi (k : ℝ) (i j : V) (x : ℝ) :
    HasDerivAt (contGraphPhi G L φ k i j) ((G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
      (k : ℂ) * (φ j * (Real.cos (k * x) : ℂ) - φ i * (Real.cos (k * (x - L i j)) : ℂ))) x := by
  rw [contGraphPhi_def]
  have hs0 : HasDerivAt (fun t : ℝ ↦ (Real.sin (k * t) : ℂ))
      ((k : ℂ) * (Real.cos (k * x) : ℂ)) x := by
    simpa only [sub_zero] using hasDerivAt_ofReal_trig Real.hasDerivAt_sin k 0 x
  exact (((hs0.const_mul (φ j)).fun_sub ((hasDerivAt_ofReal_trig Real.hasDerivAt_sin k
    (L i j) x).const_mul (φ i))).const_mul (G.adjMatrix ℂ i j /
      (Real.sin (k * L i j) : ℂ))).congr_deriv (by ring)

/-- Derivative of `contGraphChi G L φ m k ε i j` at `x : ℝ`. -/
lemma hasDerivAt_contGraphChi (m k ε : ℝ) (i j : V) (x : ℝ) :
    HasDerivAt (contGraphChi G L φ m k ε i j) (- (G.adjMatrix ℂ i j /
      (Real.sin (k * L i j) : ℂ)) * (diracGamma m k ε : ℂ) * (k : ℂ) * (φ j *
        (Real.sin (k * x) : ℂ) - φ i * (Real.sin (k * (x - L i j)) : ℂ))) x := by
  rw [contGraphChi_def]
  have hc (s : ℝ) : HasDerivAt (fun t : ℝ ↦ (Real.cos (k * (t - s)) : ℂ))
      (- (k : ℂ) * (Real.sin (k * (x - s)) : ℂ)) x := by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      hasDerivAt_ofReal_trig Real.hasDerivAt_cos k s x
  have hc0 : HasDerivAt (fun t : ℝ ↦ (Real.cos (k * t) : ℂ))
      (- (k : ℂ) * (Real.sin (k * x) : ℂ)) x := by simpa only [sub_zero] using hc 0
  exact ((((hc0.const_mul (diracGamma m k ε : ℂ)).const_mul (φ j)).fun_sub
    (((hc (L i j)).const_mul (diracGamma m k ε : ℂ)).const_mul (φ i))).const_mul
    (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ))).congr_deriv (by ring)

private lemma contGraph_dirac_pointwise {m k ε : ℝ} (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2)
    (i j : V) (x : ℝ) :
    (m : ℂ) * contGraphPhi G L φ k i j x -
      (- (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) * (diracGamma m k ε : ℂ) * (k : ℂ) *
        (φ j * (Real.sin (k * x) : ℂ) - φ i * (Real.sin (k * (x - L i j)) : ℂ))) =
      (ε : ℂ) * contGraphPhi G L φ k i j x ∧
    (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) * (k : ℂ) * (φ j * (Real.cos (k * x) : ℂ) -
        φ i * (Real.cos (k * (x - L i j)) : ℂ)) - (m : ℂ) * contGraphChi G L φ m k ε i j x =
      (ε : ℂ) * contGraphChi G L φ m k ε i j x := by
  have h1 : (m : ℂ) + (k : ℂ) * (diracGamma m k ε : ℂ) = (ε : ℂ) := by
    exact_mod_cast mass_add_mul_diracGamma m (ε := ε) hk
  have h2 : (k : ℂ) - (m : ℂ) * (diracGamma m k ε : ℂ) = (ε : ℂ) * (diracGamma m k ε : ℂ) := by
    exact_mod_cast sub_mass_mul_diracGamma m hk hε
  simp only [contGraphPhi_apply, contGraphChi_apply]
  refine ⟨?_, ?_⟩ <;> [linear_combination ((G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
      (φ j * (Real.sin (k * x) : ℂ) - φ i * (Real.sin (k * (x - L i j)) : ℂ))) * h1;
    linear_combination ((G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) *
      (φ j * (Real.cos (k * x) : ℂ) - φ i * (Real.cos (k * (x - L i j)) : ℂ))) * h2]

/-- Edge spinor `(contGraphPhi, contGraphChi)` satisfies the 1D Dirac system on `[0, L i j]`. -/
theorem contGraph_isContDiracSolOn {m k ε : ℝ} (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2)
    (i j : V) : IsContDiracSolOn m ε (L i j) (contGraphPhi G L φ k i j)
      (contGraphChi G L φ m k ε i j) := by
  rw [isContDiracSolOn_def]; intro x _
  obtain ⟨heq1, heq2⟩ := contGraph_dirac_pointwise G L φ hk hε i j x
  exact ⟨_, _, (hasDerivAt_contGraphPhi G L φ k i j x).hasDerivWithinAt,
    (hasDerivAt_contGraphChi G L φ m k ε i j x).hasDerivWithinAt, heq1, heq2⟩

/-- Left-endpoint vertex continuity: `contGraphPhi G L φ k i j 0 = φ i`. -/
theorem contGraphPhi_zero {k : ℝ} {i j : V} (hadj : G.Adj i j) (hsin : Real.sin (k * L i j) ≠ 0) :
    contGraphPhi G L φ k i j 0 = φ i := by
  have hsinC : (Real.sin (k * L i j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [contGraphPhi_apply, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_sub,
    Real.sin_neg, Complex.ofReal_neg, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, mul_neg,
    neg_neg]; field_simp

/-- Right-endpoint vertex continuity: `contGraphPhi G L φ k i j (L i j) = φ j`. -/
theorem contGraphPhi_edgeLen {k : ℝ} {i j : V} (hadj : G.Adj i j)
    (hsin : Real.sin (k * L i j) ≠ 0) : contGraphPhi G L φ k i j (L i j) = φ j := by
  have hsinC : (Real.sin (k * L i j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [contGraphPhi_apply, sub_self, mul_zero, Real.sin_zero, Complex.ofReal_zero,
    sub_zero, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]; field_simp

/-- Lift of `(contGraphPhi, contGraphChi)` to `TauCeti.W12Complex` on `Ioo 0 (L i j)`. -/
theorem exists_w12Complex_contGraph {m k ε : ℝ} {i j : V} (hL : 0 < L i j) (hadj : G.Adj i j)
    (hsin : Real.sin (k * L i j) ≠ 0) (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    ∃ uPhi uChi : TauCeti.W12Complex MeasureTheory.volume ⟨Set.Ioo 0 (L i j), isOpen_Ioo⟩,
      TauCeti.W12Complex.value uPhi =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 (L i j))]
        contGraphPhi G L φ k i j ∧
      TauCeti.W12Complex.value uChi =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 (L i j))]
        contGraphChi G L φ m k ε i j ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo 0 (L i j)),
        (m : ℂ) * TauCeti.W12Complex.value uPhi x - TauCeti.W12Complex.grad uChi x =
          (ε : ℂ) * TauCeti.W12Complex.value uPhi x ∧
        TauCeti.W12Complex.grad uPhi x - (m : ℂ) * TauCeti.W12Complex.value uChi x =
          (ε : ℂ) * TauCeti.W12Complex.value uChi x) ∧
      TauCeti.W12Complex.intervalTraceL hL uPhi = (φ i, φ j) := by
  have hcPhi : ContDiff ℝ 1 (contGraphPhi G L φ k i j) := by
    rw [contGraphPhi_def]; exact contDiff_ofReal_trig_comb Real.contDiff_sin _ _ _ k (L i j)
  have hcChi : ContDiff ℝ 1 (contGraphChi G L φ m k ε i j) := by
    rw [contGraphChi_def]
    simpa only [mul_assoc] using contDiff_ofReal_trig_comb Real.contDiff_cos
      (G.adjMatrix ℂ i j / (Real.sin (k * L i j) : ℂ)) (φ j * (diracGamma m k ε : ℂ))
      (φ i * (diracGamma m k ε : ℂ)) k (L i j)
  obtain ⟨uPhi, hPv, hPg, hPrep⟩ :=
    TauCeti.W12Complex.exists_of_isInH1Interval hL (TauCeti.isInH1Interval_of_contDiff hcPhi)
  obtain ⟨uChi, hCv, hCg, _⟩ :=
    TauCeti.W12Complex.exists_of_isInH1Interval hL (TauCeti.isInH1Interval_of_contDiff hcChi)
  refine ⟨uPhi, uChi, hPv, hCv, ?_, by
    rw [TauCeti.W12Complex.intervalTraceL_apply, hPrep, hPrep]
    exact Prod.ext (contGraphPhi_zero G L φ hadj hsin) (contGraphPhi_edgeLen G L φ hadj hsin)⟩
  filter_upwards [hPv, hPg, hCv, hCg] with x hxPv hxPg hxCv hxCg
  rw [hxPv, hxPg, hxCv, hxCg, (hasDerivAt_contGraphPhi G L φ k i j x).deriv,
    (hasDerivAt_contGraphChi G L φ m k ε i j x).deriv]
  exact contGraph_dirac_pointwise G L φ hk hε i j x

end EdgeSpinor

/-- Vertex continuity condition for edge values `φ_edge` across all oriented edges `i < j`. -/
def ContGraphContinuity {V : Type*} [LinearOrder V] (G : SimpleGraph V) (L : V → V → ℝ)
    (φ : V → ℂ) (φ_edge : V → V → ℝ → ℂ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj i j → i < j → φ_edge i j 0 = φ i ∧ φ_edge i j (L i j) = φ j
/-- Definitional unfolding of `ContGraphContinuity`. -/
lemma contGraphContinuity_def {V : Type*} [LinearOrder V] (G : SimpleGraph V) (L : V → V → ℝ)
    (φ : V → ℂ) (φ_edge : V → V → ℝ → ℂ) : ContGraphContinuity G L φ φ_edge = (∀ ⦃i j : V⦄,
      G.Adj i j → i < j → φ_edge i j 0 = φ i ∧ φ_edge i j (L i j) = φ j) := by
  rw [ContGraphContinuity]
/-- Characterization of `ContGraphContinuity`. -/
@[simp, grind =] lemma contGraphContinuity_iff {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (L : V → V → ℝ) (φ : V → ℂ) (φ_edge : V → V → ℝ → ℂ) : ContGraphContinuity G L φ φ_edge ↔
      ∀ ⦃i j : V⦄, G.Adj i j → i < j → φ_edge i j 0 = φ i ∧ φ_edge i j (L i j) = φ j := by
  rw [contGraphContinuity_def]

/-- `contGraphPhi` satisfies vertex continuity whenever `sin (k * L i j) ≠ 0` on edges `i < j`. -/
theorem contGraphPhi_continuity {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → V → ℝ) (φ : V → ℂ) {k : ℝ}
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → i < j → Real.sin (k * L i j) ≠ 0) :
    ContGraphContinuity G L φ (contGraphPhi G L φ k) := fun _ _ hadj hij ↦
  ⟨contGraphPhi_zero G L φ hadj (hsin hadj hij), contGraphPhi_edgeLen G L φ hadj (hsin hadj hij)⟩

/-! ### 2. Current Conservation (18), MetricGraph Compatibility, and Secular System (20) -/

/-- Vertex current conservation condition on `SimpleGraph V` with real couplings `lam`. -/
def ContCurrentConservation {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (φ : V → ℂ)
    (χ_edge : V → V → ℝ → ℂ) : Prop :=
  ∀ i : V, (∑ j : V with i < j, (G.adjMatrix ℝ i j : ℂ) * χ_edge i j 0) -
    (∑ j : V with j < i, (G.adjMatrix ℝ i j : ℂ) * χ_edge j i (L j i)) = (lam i : ℂ) * φ i
/-- Definitional unfolding of `ContCurrentConservation`. -/
lemma contCurrentConservation_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (φ : V → ℂ)
    (χ_edge : V → V → ℝ → ℂ) : ContCurrentConservation G L lam φ χ_edge = (∀ i : V,
      (∑ j : V with i < j, (G.adjMatrix ℝ i j : ℂ) * χ_edge i j 0) - (∑ j : V with j < i,
        (G.adjMatrix ℝ i j : ℂ) * χ_edge j i (L j i)) = (lam i : ℂ) * φ i) := by
  rw [ContCurrentConservation]
/-- Characterization of `ContCurrentConservation`. -/
@[simp, grind =] lemma contCurrentConservation_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (φ : V → ℂ)
    (χ_edge : V → V → ℝ → ℂ) : ContCurrentConservation G L lam φ χ_edge ↔ ∀ i : V,
      (∑ j : V with i < j, (G.adjMatrix ℝ i j : ℂ) * χ_edge i j 0) - (∑ j : V with j < i,
        (G.adjMatrix ℝ i j : ℂ) * χ_edge j i (L j i)) = (lam i : ℂ) * φ i := by
  rw [contCurrentConservation_def]

/-- Signed outward `χ`-trace along incident half-edges of `Γ : MetricGraph V BEdge Empty`. -/
noncomputable def metricGraphHalfEdgeCurrent {V BEdge : Type*} (Γ : MetricGraph V BEdge Empty)
    (χ_edge : V → V → ℝ → ℂ) (i : V) : Γ.IncidHalfEdge i → ℂ
  | .outEdge e _ => χ_edge (Γ.src e) (Γ.tgt e) 0
  | .inEdge e _ => - χ_edge (Γ.src e) (Γ.tgt e) (Γ.edgeLen e)
  | .ray r _ => Empty.elim r
/-- Definitional unfolding of `metricGraphHalfEdgeCurrent`. -/
lemma metricGraphHalfEdgeCurrent_def {V BEdge : Type*} (Γ : MetricGraph V BEdge Empty)
    (χ_edge : V → V → ℝ → ℂ) (i : V) (h : Γ.IncidHalfEdge i) :
    metricGraphHalfEdgeCurrent Γ χ_edge i h = match h with
      | .outEdge e _ => χ_edge (Γ.src e) (Γ.tgt e) 0
      | .inEdge e _ => - χ_edge (Γ.src e) (Γ.tgt e) (Γ.edgeLen e)
      | .ray r _ => Empty.elim r := by cases h <;> rw [metricGraphHalfEdgeCurrent]
/-- Outgoing half-edge evaluation of `metricGraphHalfEdgeCurrent`. -/
@[simp, grind =] lemma metricGraphHalfEdgeCurrent_outEdge {V BEdge : Type*}
    (Γ : MetricGraph V BEdge Empty) (χ_edge : V → V → ℝ → ℂ) {i : V} (e : BEdge)
    (he : Γ.src e = i) : metricGraphHalfEdgeCurrent Γ χ_edge i (.outEdge e he) =
      χ_edge (Γ.src e) (Γ.tgt e) 0 := by rw [metricGraphHalfEdgeCurrent_def]
/-- Incoming half-edge evaluation of `metricGraphHalfEdgeCurrent`. -/
@[simp, grind =] lemma metricGraphHalfEdgeCurrent_inEdge {V BEdge : Type*}
    (Γ : MetricGraph V BEdge Empty) (χ_edge : V → V → ℝ → ℂ) {i : V} (e : BEdge)
    (he : Γ.tgt e = i) : metricGraphHalfEdgeCurrent Γ χ_edge i (.inEdge e he) =
      - χ_edge (Γ.src e) (Γ.tgt e) (Γ.edgeLen e) := by rw [metricGraphHalfEdgeCurrent_def]

private lemma sum_subtype_filter {V : Type*} [Fintype V] (p : V → Prop) [DecidablePred p]
    (f : V → ℂ) : (∑ x : { j : V // p j }, f x.1) = ∑ j ∈ Finset.univ.filter p, f j := by
  let e : { j : V // p j } ≃ ↥(Finset.univ.filter p) := Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Fintype.sum_equiv e (fun x ↦ f x.1) (fun x ↦ f x.1) fun _ ↦ rfl, Finset.sum_coe_sort]

private lemma sum_metricGraphHalfEdgeCurrent_eq_sub {V BEdge : Type*} [Fintype BEdge]
    [DecidableEq V] (Γ : MetricGraph V BEdge Empty) (χ_edge : V → V → ℝ → ℂ) (i : V) :
    ∑ᶠ h : Γ.IncidHalfEdge i, metricGraphHalfEdgeCurrent Γ χ_edge i h =
      (∑ e : BEdge with Γ.src e = i, χ_edge i (Γ.tgt e) 0) -
        ∑ e : BEdge with Γ.tgt e = i, χ_edge (Γ.src e) i (Γ.edgeLen e) := by
  have : Fintype (Γ.IncidHalfEdge i) := Fintype.ofFinite _
  let eAll : Γ.IncidHalfEdge i ≃
      { e : BEdge // Γ.src e = i } ⊕ { e : BEdge // Γ.tgt e = i } :=
    { toFun := fun | .outEdge e h => .inl ⟨e, h⟩ | .inEdge e h => .inr ⟨e, h⟩ | .ray r _ => r.elim
      invFun := fun | .inl ⟨e, h⟩ => .outEdge e h | .inr ⟨e, h⟩ => .inEdge e h
      left_inv := fun | .outEdge _ _ => rfl | .inEdge _ _ => rfl | .ray r _ => r.elim
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp eAll.symm
    (metricGraphHalfEdgeCurrent Γ χ_edge i), Fintype.sum_sum_type, sub_eq_add_neg]
  congr 1
  · simp_rw [show ∀ x : { e : BEdge // Γ.src e = i }, metricGraphHalfEdgeCurrent Γ χ_edge i
        (eAll.symm (.inl x)) = χ_edge i (Γ.tgt x.1) 0 from fun x ↦ by
        dsimp [eAll]; rw [metricGraphHalfEdgeCurrent_outEdge, x.2]]
    exact sum_subtype_filter (fun e ↦ Γ.src e = i) (fun e ↦ χ_edge i (Γ.tgt e) 0)
  · simp_rw [show ∀ x : { e : BEdge // Γ.tgt e = i }, metricGraphHalfEdgeCurrent Γ χ_edge i
        (eAll.symm (.inr x)) = - χ_edge (Γ.src x.1) i (Γ.edgeLen x.1) from fun x ↦ by
        dsimp [eAll]; rw [metricGraphHalfEdgeCurrent_inEdge, x.2], Finset.sum_neg_distrib]
    exact congrArg Neg.neg
      (sum_subtype_filter (fun e ↦ Γ.tgt e = i) (fun e ↦ χ_edge (Γ.src e) i (Γ.edgeLen e)))

/-- Direct incident-half-edge decomposition on `toDiracMetricGraph G L hL_pos`. -/
theorem sum_metricGraphHalfEdgeCurrent_toDiracMetricGraph {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ)
    (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j) (χ_edge : V → V → ℝ → ℂ) (i : V) :
    ∑ᶠ h : (toDiracMetricGraph G L hL_pos).IncidHalfEdge i,
        metricGraphHalfEdgeCurrent (toDiracMetricGraph G L hL_pos) χ_edge i h =
      (∑ e : G.edgeSet with (toDiracMetricGraph G L hL_pos).src e = i,
        χ_edge i ((toDiracMetricGraph G L hL_pos).tgt e) 0) -
      (∑ e : G.edgeSet with (toDiracMetricGraph G L hL_pos).tgt e = i, χ_edge
        ((toDiracMetricGraph G L hL_pos).src e) i ((toDiracMetricGraph G L hL_pos).edgeLen e)) :=
  sum_metricGraphHalfEdgeCurrent_eq_sub (toDiracMetricGraph G L hL_pos) χ_edge i

private lemma ordered_metricGraph_edge {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (L : V → V → ℝ) (Γ : MetricGraph V G.edgeSet Empty)
    (hΓ : ∀ ⦃i j : V⦄, i < j → ∀ hadj : G.Adj i j, Γ.src ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = i ∧
      Γ.tgt ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = j ∧
      Γ.edgeLen ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = L i j) (e : G.edgeSet) :
    Γ.src e < Γ.tgt e ∧ G.Adj (Γ.src e) (Γ.tgt e) ∧ e.1 = s(Γ.src e, Γ.tgt e) ∧
      Γ.edgeLen e = L (Γ.src e) (Γ.tgt e) := by
  rcases e with ⟨p, hp⟩; induction p using Sym2.ind with | _ u v =>
  rcases lt_trichotomy u v with h | rfl | h
  · obtain ⟨hs, ht, hl⟩ := hΓ h (G.mem_edgeSet.mp hp)
    rw [hs, ht, hl]; exact ⟨h, G.mem_edgeSet.mp hp, rfl, rfl⟩
  · exact absurd rfl (G.mem_edgeSet.mp hp).ne
  · have hp' : s(v, u) ∈ G.edgeSet := by simpa [Sym2.eq_swap] using hp
    obtain ⟨hs, ht, hl⟩ := hΓ h (G.mem_edgeSet.mp hp')
    have hsw : (⟨s(u, v), hp⟩ : G.edgeSet) = ⟨s(v, u), hp'⟩ := Subtype.ext Sym2.eq_swap
    rw [hsw, hs, ht, hl]; exact ⟨h, G.mem_edgeSet.mp hp', rfl, rfl⟩

private lemma sum_filter_and_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Prop) [DecidablePred p] (i : V) (g : V → ℂ) :
    (∑ j : V with p j ∧ G.Adj i j, g j) = ∑ j : V with p j, (G.adjMatrix ℝ i j : ℂ) * g j := by
  rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp : p j <;> by_cases hadj : G.Adj i j <;> simp [hp, hadj, SimpleGraph.adjMatrix_apply]

/-- Kirchhoff compatibility relating `ContCurrentConservation` to `MetricGraph.IncidHalfEdge`
sums on any ordered rayless `Γ : MetricGraph V G.edgeSet Empty`. -/
theorem contCurrentConservation_iff_incidHalfEdge_finsum {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (Γ : MetricGraph V G.edgeSet Empty)
    (hΓ : ∀ ⦃i j : V⦄, i < j → ∀ hadj : G.Adj i j, Γ.src ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = i ∧
      Γ.tgt ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = j ∧
      Γ.edgeLen ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩ = L i j) (lam : V → ℝ) (φ : V → ℂ)
    (χ_edge : V → V → ℝ → ℂ) : ContCurrentConservation G L lam φ χ_edge ↔ ∀ i : V,
      (∑ᶠ h : Γ.IncidHalfEdge i, metricGraphHalfEdgeCurrent Γ χ_edge i h) =
        (lam i : ℂ) * φ i := by
  have hedge := ordered_metricGraph_edge G L Γ hΓ
  rw [contCurrentConservation_iff]; refine forall_congr' fun i ↦ ?_
  rw [sum_metricGraphHalfEdgeCurrent_eq_sub]
  have hOut : (∑ e : G.edgeSet with Γ.src e = i, χ_edge i (Γ.tgt e) 0) =
      ∑ j : V with i < j, (G.adjMatrix ℝ i j : ℂ) * χ_edge i j 0 := by
    rw [← sum_filter_and_adj G (i < ·) i (fun j ↦ χ_edge i j 0)]
    refine Finset.sum_bij (fun e _ ↦ Γ.tgt e) (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he ▸ (hedge e).1, he ▸ (hedge e).2.1⟩)
      (fun e₁ he₁ e₂ he₂ htgt ↦ Subtype.ext (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        rw [(hedge e₁).2.2.1, (hedge e₂).2.2.1, he₁, he₂, htgt]))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨⟨s(i, j), G.mem_edgeSet.mpr hj.2⟩, (hΓ hj.1 hj.2).1, (hΓ hj.1 hj.2).2.1⟩)
      (fun _ _ ↦ rfl)
  have hIn : (∑ e : G.edgeSet with Γ.tgt e = i, χ_edge (Γ.src e) i (Γ.edgeLen e)) =
      ∑ j : V with j < i, (G.adjMatrix ℝ i j : ℂ) * χ_edge j i (L j i) := by
    rw [← sum_filter_and_adj G (· < i) i (fun j ↦ χ_edge j i (L j i))]
    refine Finset.sum_bij (fun e _ ↦ Γ.src e) (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he ▸ (hedge e).1, (he ▸ (hedge e).2.1).symm⟩)
      (fun e₁ he₁ e₂ he₂ hsrc ↦ Subtype.ext (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        rw [(hedge e₁).2.2.1, (hedge e₂).2.2.1, he₁, he₂, hsrc]))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨⟨s(j, i), G.mem_edgeSet.mpr hj.2.symm⟩, (hΓ hj.1 hj.2.symm).2.1,
          (hΓ hj.1 hj.2.symm).1⟩)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; rw [(hedge e).2.2.2, he])
  rw [hOut, hIn]

/-- Direct Kirchhoff compatibility specialization on `toDiracMetricGraph G L hL_pos`. -/
theorem contCurrentConservation_iff_incidHalfEdge_finsum_toDiracMetricGraph {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ)
    (hL_pos : ∀ {i j : V}, G.Adj i j → 0 < L i j) (lam : V → ℝ) (φ : V → ℂ)
    (χ_edge : V → V → ℝ → ℂ) : ContCurrentConservation G L lam φ χ_edge ↔ ∀ i : V,
      (∑ᶠ h : (toDiracMetricGraph G L hL_pos).IncidHalfEdge i,
        metricGraphHalfEdgeCurrent (toDiracMetricGraph G L hL_pos) χ_edge i h) =
        (lam i : ℂ) * φ i :=
  contCurrentConservation_iff_incidHalfEdge_finsum G L (toDiracMetricGraph G L hL_pos)
    (fun _ _ hij hadj ↦ ⟨toDiracMetricGraph_src G L hL_pos hij hadj,
      toDiracMetricGraph_tgt G L hL_pos hij hadj,
      toDiracMetricGraph_edgeLen G L hL_pos hij hadj⟩)
    lam φ χ_edge

/-- Whenever `k ≠ 0` and `ε ^ 2 = k ^ 2 + m ^ 2`, `diracGamma m k ε ≠ 0`. -/
lemma diracGamma_ne_zero_of_sq (m : ℝ) {k ε : ℝ} (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    diracGamma m k ε ≠ 0 := by
  intro h; have hmul := diracGamma_mul_add_mass m hk hε
  rw [h, zero_mul] at hmul; exact hk hmul.symm

/-- Homogeneous secular linear equation at vertex `i : V` for continuous quantum graphs. -/
noncomputable def ContSecularEqAt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) : Prop :=
  (∑ j : V, G.adjMatrix ℂ i j * (φ j / Complex.sin (k * L j i) -
    φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j)))) =
    (lam i : ℂ) * φ i / (diracGamma m k ε : ℂ)
/-- Definitional unfolding of `ContSecularEqAt`. -/
lemma contSecularEqAt_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) :
    ContSecularEqAt G L lam m k ε φ i = ((∑ j : V, G.adjMatrix ℂ i j * (φ j /
      Complex.sin (k * L j i) - φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j)))) =
        (lam i : ℂ) * φ i / (diracGamma m k ε : ℂ)) := by rw [ContSecularEqAt]
/-- Characterization of `ContSecularEqAt`. -/
@[simp, grind =] lemma contSecularEqAt_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ) (φ : V → ℂ) (i : V) :
    ContSecularEqAt G L lam m k ε φ i ↔ (∑ j : V, G.adjMatrix ℂ i j * (φ j /
      Complex.sin (k * L j i) - φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j)))) =
        (lam i : ℂ) * φ i / (diracGamma m k ε : ℂ) := by rw [contSecularEqAt_def]

private lemma sum_split_lt_gt_of_diag_zero {V : Type*} [Fintype V] [LinearOrder V]
    (f : V → ℂ) (i : V) (hdiag : f i = 0) :
    ∑ j : V, f j = (∑ j : V with i < j, f j) + (∑ j : V with j < i, f j) := by
  have huniv : Finset.univ.erase i =
      (Finset.univ.filter fun j : V ↦ i < j) ∪ (Finset.univ.filter fun j : V ↦ j < i) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; exact (@ne_iff_lt_or_gt V _ j i).trans or_comm
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hdiag, zero_add, huniv,
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]

private lemma contGraphChi_summand_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → V → ℝ) (φ : V → ℂ) {m k ε : ℝ} (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) (i j : V) :
    ((G.adjMatrix ℝ i j : ℂ) * contGraphChi G L φ m k ε i j 0 = (diracGamma m k ε : ℂ) *
      (G.adjMatrix ℂ i j * (φ j / Complex.sin (k * L j i) -
        φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j))))) ∧
    (- ((G.adjMatrix ℝ i j : ℂ) * contGraphChi G L φ m k ε j i (L j i)) =
      (diracGamma m k ε : ℂ) * (G.adjMatrix ℂ i j * (φ j / Complex.sin (k * L j i) -
        φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j))))) := by
  by_cases hadj : G.Adj i j
  · have hsinC : Complex.sin (k * L i j) ≠ 0 := by
      simpa [Complex.ofReal_sin, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hsin hadj)
    simp only [contGraphChi_apply, SimpleGraph.adjMatrix_apply, hadj, hadj.symm, ↓reduceIte,
      Complex.ofReal_one, one_mul, mul_zero, Real.cos_zero, mul_one, zero_sub, mul_neg,
      Real.cos_neg, sub_self, (hL hadj).symm, Complex.ofReal_sin, Complex.ofReal_cos,
      Complex.ofReal_mul]
    constructor <;> [field_simp; (field_simp; ring)]
  · have hji : ¬ G.Adj j i := fun h ↦ hadj h.symm
    simp [contGraphChi_apply, SimpleGraph.adjMatrix_apply, hadj, hji]

/-- Current conservation for `contGraphChi` is equivalent to `ContSecularEqAt` at every vertex. -/
theorem contCurrentConservation_contGraphChi_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) {m k ε : ℝ}
    (φ : V → ℂ) (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) (hγ : diracGamma m k ε ≠ 0) :
    ContCurrentConservation G L lam φ (contGraphChi G L φ m k ε) ↔
      ∀ i : V, ContSecularEqAt G L lam m k ε φ i := by
  rw [contCurrentConservation_iff]; refine forall_congr' fun i ↦ ?_; rw [contSecularEqAt_iff]
  have hγC : (diracGamma m k ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have h1 : (∑ j : V with i < j, (G.adjMatrix ℝ i j : ℂ) * contGraphChi G L φ m k ε i j 0) =
      (diracGamma m k ε : ℂ) * ∑ j : V with i < j, G.adjMatrix ℂ i j * (φ j /
        Complex.sin (k * L j i) - φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
      (contGraphChi_summand_eq G L φ hL hsin i j).1
  have h2 : - (∑ j : V with j < i, (G.adjMatrix ℝ i j : ℂ) *
        contGraphChi G L φ m k ε j i (L j i)) = (diracGamma m k ε : ℂ) *
      ∑ j : V with j < i, G.adjMatrix ℂ i j * (φ j / Complex.sin (k * L j i) -
        φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦
      (contGraphChi_summand_eq G L φ hL hsin i j).2
  have hsplit := sum_split_lt_gt_of_diag_zero (fun j ↦ G.adjMatrix ℂ i j * (φ j /
    Complex.sin (k * L j i) - φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j)))) i
    (by simp [SimpleGraph.adjMatrix_apply])
  rw [sub_eq_add_neg, h1, h2, ← mul_add, ← hsplit, mul_comm (diracGamma m k ε : ℂ),
    eq_div_iff hγC]

/-- Specialization of `contCurrentConservation_contGraphChi_iff` for `k ≠ 0` and
`ε ^ 2 = k ^ 2 + m ^ 2`. -/
theorem contCurrentConservation_contGraphChi_iff_of_sq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ) {m k ε : ℝ}
    (φ : V → ℂ) (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) (hk : k ≠ 0)
    (hε : ε ^ 2 = k ^ 2 + m ^ 2) : ContCurrentConservation G L lam φ (contGraphChi G L φ m k ε) ↔
      ∀ i : V, ContSecularEqAt G L lam m k ε φ i :=
  contCurrentConservation_contGraphChi_iff G L lam φ hL hsin (diracGamma_ne_zero_of_sq m hk hε)

/-! ### 3. Secular Matrix (21)-(22) and Determinant Criterion -/

section SecularMatrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (L : V → V → ℝ) (lam : V → ℝ) (m k ε : ℝ)

/-- Secular matrix `M(k)` of the continuous quantum graph on `SimpleGraph V`. -/
noncomputable def contSecularMatrix : Matrix V V ℂ := Matrix.of fun i j ↦ if i = j then
    (lam i : ℂ) / (diracGamma m k ε : ℂ) + ∑ l : V, G.adjMatrix ℂ i l *
      (Complex.cos (k * L i l) / Complex.sin (k * L i l))
  else - G.adjMatrix ℂ i j / Complex.sin (k * L i j)
/-- Definitional unfolding of `contSecularMatrix`. -/
lemma contSecularMatrix_def : contSecularMatrix G L lam m k ε = Matrix.of fun i j ↦ if i = j then
    (lam i : ℂ) / (diracGamma m k ε : ℂ) + ∑ l : V, G.adjMatrix ℂ i l *
      (Complex.cos (k * L i l) / Complex.sin (k * L i l))
  else - G.adjMatrix ℂ i j / Complex.sin (k * L i j) := by rw [contSecularMatrix]
/-- Entrywise evaluation of `contSecularMatrix`. -/
@[simp, grind =] lemma contSecularMatrix_apply (i j : V) :
    contSecularMatrix G L lam m k ε i j = if i = j then (lam i : ℂ) / (diracGamma m k ε : ℂ) +
      ∑ l : V, G.adjMatrix ℂ i l * (Complex.cos (k * L i l) / Complex.sin (k * L i l))
    else - G.adjMatrix ℂ i j / Complex.sin (k * L i j) := by
  rw [contSecularMatrix_def, Matrix.of_apply]

/-- The secular matrix `contSecularMatrix` is symmetric whenever `L` is symmetric on edges. -/
theorem contSecularMatrix_isSymm (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i) :
    (contSecularMatrix G L lam m k ε).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, contSecularMatrix_apply, contSecularMatrix_apply]
  rcases eq_or_ne i j with rfl | hij; · rfl
  · simp only [hij, hij.symm, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · simp [SimpleGraph.adjMatrix_apply, hadj, hadj.symm, hL hadj]
    · have hji : ¬ G.Adj j i := fun h ↦ hadj h.symm; simp [SimpleGraph.adjMatrix_apply, hadj, hji]

/-- Matrix equation `contSecularMatrix G L lam m k ε *ᵥ φ = 0` is equivalent to
`ContSecularEqAt` at all vertices. -/
theorem contSecularMatrix_mulVec_eq_zero_iff (φ : V → ℂ)
    (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i) :
    contSecularMatrix G L lam m k ε *ᵥ φ = 0 ↔ ∀ i : V, ContSecularEqAt G L lam m k ε φ i := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, contSecularEqAt_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : contSecularMatrix G L lam m k ε i i * φ i =
      (lam i : ℂ) * φ i / (diracGamma m k ε : ℂ) + ∑ j : V, G.adjMatrix ℂ i j *
        (φ i * (Complex.cos (k * L i j) / Complex.sin (k * L i j))) := by
    simp only [contSecularMatrix_apply, ↓reduceIte, add_mul, Finset.sum_mul, div_mul_eq_mul_div]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff : (∑ j ∈ Finset.univ.erase i, contSecularMatrix G L lam m k ε i j * φ j) =
      - ∑ j : V, G.adjMatrix ℂ i j * (φ j / Complex.sin (k * L j i)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      show (- (G.adjMatrix ℂ i i * (φ i / Complex.sin (k * L i i)))) = 0 by
        simp [SimpleGraph.adjMatrix_apply], zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [contSecularMatrix_apply, (Finset.mem_erase.mp hj).1.symm, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, hL hadj]; ring
    · simp [SimpleGraph.adjMatrix_apply, hadj]
  rw [hdiag, hoff]; simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show ∀ a b c : ℂ, a + b + -c = a - (c - b) from fun _ _ _ ↦ by ring, sub_eq_zero, eq_comm]

end SecularMatrix

/-- Secular determinant criterion: existence of a nontrivial vertex vector `φ ≠ 0` satisfying
current conservation iff `(contSecularMatrix G L lam m k ε).det = 0`. -/
theorem exists_nontrivial_contCurrentConservation_iff_det_eq_zero {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ)
    {m k ε : ℝ} (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) (hγ : diracGamma m k ε ≠ 0) :
    (∃ φ : V → ℂ, φ ≠ 0 ∧ ContCurrentConservation G L lam φ (contGraphChi G L φ m k ε)) ↔
      (contSecularMatrix G L lam m k ε).det = 0 :=
  (exists_congr fun φ ↦ and_congr_right fun _ ↦
    (contCurrentConservation_contGraphChi_iff G L lam φ hL hsin hγ).trans
      (contSecularMatrix_mulVec_eq_zero_iff G L lam m k ε φ hL).symm).trans
    Matrix.exists_mulVec_eq_zero_iff

/-- Specialization of `exists_nontrivial_contCurrentConservation_iff_det_eq_zero` for `k ≠ 0`
and `ε ^ 2 = k ^ 2 + m ^ 2`. -/
theorem exists_nontrivial_contCurrentConservation_iff_det_eq_zero_of_sq {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → V → ℝ) (lam : V → ℝ)
    {m k ε : ℝ} (hL : ∀ ⦃i j : V⦄, G.Adj i j → L i j = L j i)
    (hsin : ∀ ⦃i j : V⦄, G.Adj i j → Real.sin (k * L i j) ≠ 0) (hk : k ≠ 0)
    (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    (∃ φ : V → ℂ, φ ≠ 0 ∧ ContCurrentConservation G L lam φ (contGraphChi G L φ m k ε)) ↔
      (contSecularMatrix G L lam m k ε).det = 0 :=
  exists_nontrivial_contCurrentConservation_iff_det_eq_zero G L lam hL hsin
    (diracGamma_ne_zero_of_sq m hk hε)

/-! ### 4. Continuous Quantum Star Graph (23)-(25) -/

/-- Vertex boundary conditions on `starGraph4` with zero vertex couplings (`lam = 0`). -/
def StarGraph4VertexBC (L : Fin 4 → Fin 4 → ℝ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℝ → ℂ) : Prop :=
  (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (L 0 j) = φ j ∧
    χ_edge 0 j (L 0 j) = 0) ∧ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 0 = 0
/-- Definitional unfolding of `StarGraph4VertexBC`. -/
lemma starGraph4VertexBC_def (L : Fin 4 → Fin 4 → ℝ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℝ → ℂ) : StarGraph4VertexBC L φ φ_edge χ_edge =
      ((∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (L 0 j) = φ j ∧
        χ_edge 0 j (L 0 j) = 0) ∧ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 0 = 0) := by
  rw [StarGraph4VertexBC]
/-- Characterization of `StarGraph4VertexBC`. -/
@[simp, grind =] lemma starGraph4VertexBC_iff (L : Fin 4 → Fin 4 → ℝ) (φ : Fin 4 → ℂ)
    (φ_edge χ_edge : Fin 4 → Fin 4 → ℝ → ℂ) : StarGraph4VertexBC L φ φ_edge χ_edge ↔
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (L 0 j) = φ j ∧
        χ_edge 0 j (L 0 j) = 0) ∧ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 0 = 0 := by
  rw [starGraph4VertexBC_def]

/-- `StarGraph4VertexBC` is the exact specialization of `ContGraphContinuity` and
`ContCurrentConservation` (`lam = 0`) to `starGraph4`. -/
theorem starGraph4VertexBC_iff_continuity_and_currentConservation (L : Fin 4 → Fin 4 → ℝ)
    (φ : Fin 4 → ℂ) (φ_edge χ_edge : Fin 4 → Fin 4 → ℝ → ℂ) : (ContGraphContinuity starGraph4 L φ
      φ_edge ∧ ContCurrentConservation starGraph4 L 0 φ χ_edge) ↔
      StarGraph4VertexBC L φ φ_edge χ_edge := by
  rw [contGraphContinuity_iff, contCurrentConservation_iff, starGraph4VertexBC_iff]
  have hcont : (∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → i < j → φ_edge i j 0 = φ i ∧
        φ_edge i j (L i j) = φ j) ↔
      (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), φ_edge 0 j 0 = φ 0 ∧ φ_edge 0 j (L 0 j) = φ j) := by
    refine ⟨fun h j hj ↦ ?_, fun h i j hadj hij ↦ ?_⟩
    · fin_cases hj <;> exact h (by simp) (by decide)
    · rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
      · exact h j (by fin_cases j <;> simp_all)
      · exact absurd hij (Fin.not_lt.mpr (Fin.zero_le i))
  have hcur : (∀ i : Fin 4, (∑ j : Fin 4 with i < j, (starGraph4.adjMatrix ℝ i j : ℂ) *
        χ_edge i j 0) - (∑ j : Fin 4 with j < i, (starGraph4.adjMatrix ℝ i j : ℂ) *
          χ_edge j i (L j i)) = ((0 : Fin 4 → ℝ) i : ℂ) * φ i) ↔
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j 0 = 0) ∧
        (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), χ_edge 0 j (L 0 j) = 0) := by
    refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨h0, hend⟩ i ↦ ?_⟩
    · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT, add_assoc] using h 0
    · fin_cases hj <;> [have hi := h 1; have hi := h 2; have hi := h 3] <;>
        simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hi
    · fin_cases i
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT, add_assoc] using h0
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 1 (by simp)
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 2 (by simp)
      · simpa [Finset.sum_filter, Fin.sum_univ_four, Fin.reduceLT] using hend 3 (by simp)
  rw [hcont, hcur]
  exact ⟨fun ⟨hc, hs, he⟩ ↦ ⟨fun j hj ↦ ⟨(hc j hj).1, (hc j hj).2, he j hj⟩, hs⟩,
    fun ⟨hm, hs⟩ ↦ ⟨fun j hj ↦ ⟨(hm j hj).1, (hm j hj).2.1⟩, hs, fun j hj ↦ (hm j hj).2.2⟩⟩

private def starArrowheadMatrix (c₀ : ℂ) (d s : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c₀
    else if i = 0 then -s j
    else if j = 0 then -s i
    else if i = j then d i
    else 0

private lemma det_star_matrix4 (c₁ c₂ c₃ s₁ s₂ s₃ : ℂ) :
    (starArrowheadMatrix (c₁ + c₂ + c₃) ![0, c₁, c₂, c₃] ![0, s₁, s₂, s₃]).det =
      (c₁ ^ 2 - s₁ ^ 2) * c₂ * c₃ + (c₂ ^ 2 - s₂ ^ 2) * c₁ * c₃ +
        (c₃ ^ 2 - s₃ ^ 2) * c₁ * c₂ := by
  simp [starArrowheadMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]; ring

private lemma starGraph4_symm_of_leaves {L : Fin 4 → Fin 4 → ℝ}
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0) :
    ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → L i j = L j i := by
  intro i j hadj; rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
  · exact hL j (by fin_cases j <;> simp_all)
  · exact (hL i (by fin_cases i <;> simp_all)).symm

private lemma starGraph4_sin_of_leaves {L : Fin 4 → Fin 4 → ℝ} {k : ℝ}
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * L 0 j) ≠ 0) :
    ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → Real.sin (k * L i j) ≠ 0 := by
  intro i j hadj; rcases starGraph4_adj_iff.mp hadj with ⟨_, rfl | rfl⟩
  · exact hsin j (by fin_cases j <;> simp_all)
  · have hi : i ∈ ({1, 2, 3} : Finset (Fin 4)) := by fin_cases i <;> simp_all
    simpa [← hL i hi] using hsin i hi

/-- Explicit cotangent-pair expansion of `(contSecularMatrix starGraph4 L 0 m k ε).det`. -/
theorem contSecularMatrix_starGraph4_det_eq_cot (L : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ)
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * L 0 j) ≠ 0) :
    (contSecularMatrix starGraph4 L 0 m k ε).det =
      - ((Complex.cos (k * L 0 2) / Complex.sin (k * L 0 2)) *
          (Complex.cos (k * L 0 3) / Complex.sin (k * L 0 3)) +
        (Complex.cos (k * L 0 1) / Complex.sin (k * L 0 1)) *
          (Complex.cos (k * L 0 3) / Complex.sin (k * L 0 3)) +
        (Complex.cos (k * L 0 1) / Complex.sin (k * L 0 1)) *
          (Complex.cos (k * L 0 2) / Complex.sin (k * L 0 2))) := by
  let c : Fin 4 → ℂ := fun j ↦ Complex.cos (k * L 0 j) / Complex.sin (k * L 0 j)
  let s : Fin 4 → ℂ := fun j ↦ 1 / Complex.sin (k * L 0 j)
  have hmat : contSecularMatrix starGraph4 L 0 m k ε =
      starArrowheadMatrix (c 1 + c 2 + c 3) ![0, c 1, c 2, c 3] ![0, s 1, s 2, s 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [starArrowheadMatrix, contSecularMatrix_apply, SimpleGraph.adjMatrix_apply,
        starGraph4_adj_iff, Fin.sum_univ_four, c, s, ← hL 1 (by simp), ← hL 2 (by simp),
        ← hL 3 (by simp)] <;> ring
  have hsq (j : Fin 4) (hj : j ∈ ({1, 2, 3} : Finset (Fin 4))) : c j ^ 2 - s j ^ 2 = -1 := by
    have hs : Complex.sin (k * L 0 j) ≠ 0 := by
      simpa [Complex.ofReal_sin, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hsin j hj)
    have htrig := Complex.sin_sq_add_cos_sq ((k : ℂ) * (L 0 j : ℂ))
    dsimp [c, s]; field_simp; linear_combination htrig
  rw [hmat, det_star_matrix4, hsq 1 (by simp), hsq 2 (by simp), hsq 3 (by simp)]; ring

/-- Explicit factorization of `(contSecularMatrix starGraph4 L 0 m k ε).det` in terms of
`∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Complex.tan (k * L 0 j)`. -/
theorem contSecularMatrix_starGraph4_det (L : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ)
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * L 0 j) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * L 0 j) ≠ 0) :
    (contSecularMatrix starGraph4 L 0 m k ε).det = - (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
        Complex.cos (k * L 0 j) / Complex.sin (k * L 0 j)) *
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Complex.tan (k * L 0 j)) := by
  rw [contSecularMatrix_starGraph4_det_eq_cot L m k ε hL hsin]
  have hs (j : Fin 4) (hj : j ∈ ({1, 2, 3} : Finset (Fin 4))) : Complex.sin (k * L 0 j) ≠ 0 := by
    simpa [Complex.ofReal_sin, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hsin j hj)
  have hc (j : Fin 4) (hj : j ∈ ({1, 2, 3} : Finset (Fin 4))) : Complex.cos (k * L 0 j) ≠ 0 := by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hcos j hj)
  have hs1 := hs 1 (by simp); have hs2 := hs 2 (by simp); have hs3 := hs 3 (by simp)
  have hc1 := hc 1 (by simp); have hc2 := hc 2 (by simp); have hc3 := hc 3 (by simp)
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.prod_singleton, Finset.sum_insert, Finset.sum_singleton,
    Complex.tan_eq_sin_div_cos]; field_simp; ring

/-- Secular determinant vanishing on `starGraph4` iff `∑ j ∈ {1, 2, 3}, Real.tan (k * L 0 j) = 0`.
-/
theorem contSecularMatrix_starGraph4_det_eq_zero_iff (L : Fin 4 → Fin 4 → ℝ) (m k ε : ℝ)
    (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * L 0 j) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * L 0 j) ≠ 0) :
    (contSecularMatrix starGraph4 L 0 m k ε).det = 0 ↔
      ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j) = 0 := by
  rw [contSecularMatrix_starGraph4_det L m k ε hL hsin hcos, neg_mul, neg_eq_zero, mul_eq_zero]
  have hprod : (∏ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Complex.cos (k * L 0 j) / Complex.sin (k * L 0 j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ div_ne_zero ?_ ?_
    · simpa [Complex.ofReal_cos, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hcos j hj)
    · simpa [Complex.ofReal_sin, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (hsin j hj)
  rw [or_iff_right hprod, show (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Complex.tan (k * L 0 j)) =
      ((∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j) : ℝ) : ℂ) by
      simp [Complex.ofReal_tan], Complex.ofReal_eq_zero]

/-- Existence of a nontrivial spinor satisfying `StarGraph4VertexBC` iff
`∑ j ∈ {1, 2, 3}, Real.tan (k * L 0 j) = 0`. -/
theorem exists_nontrivial_starGraph4VertexBC_iff_sum_tan_eq_zero (L : Fin 4 → Fin 4 → ℝ)
    {m k ε : ℝ} (hL : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0)
    (hsin : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * L 0 j) ≠ 0)
    (hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * L 0 j) ≠ 0)
    (hk : k ≠ 0) (hε : ε ^ 2 = k ^ 2 + m ^ 2) :
    (∃ φ : Fin 4 → ℂ, φ ≠ 0 ∧ StarGraph4VertexBC L φ (contGraphPhi starGraph4 L φ k)
        (contGraphChi starGraph4 L φ m k ε)) ↔
      ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j) = 0 := by
  have hsymm := starGraph4_symm_of_leaves hL; have hsin' := starGraph4_sin_of_leaves hL hsin
  refine (exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_).trans
    ((exists_nontrivial_contCurrentConservation_iff_det_eq_zero_of_sq starGraph4 L 0 hsymm hsin'
      hk hε).trans (contSecularMatrix_starGraph4_det_eq_zero_iff L m k ε hL hsin hcos))
  rw [← starGraph4VertexBC_iff_continuity_and_currentConservation]
  exact and_iff_right (contGraphPhi_continuity starGraph4 L φ fun i j hadj _ ↦ hsin' hadj)

/-! ### 5. Non-Vacuity Witnesses -/

/-- Edge-length witness on `starGraph4`: `L 0 1 = 1.2`, `L 0 2 = 1.7`, `L 0 3 = 2.1`. -/
def starGraph4WitnessLen (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1.2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1.7
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 2.1 else 1
/-- Definitional unfolding of `starGraph4WitnessLen`. -/
lemma starGraph4WitnessLen_def (i j : Fin 4) : starGraph4WitnessLen i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1.2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1.7
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 2.1 else 1 := by rw [starGraph4WitnessLen]

/-- Joint satisfiability of continuous quantum graph and star-graph hypotheses on `starGraph4`. -/
theorem starGraph4_witness_joint_satisfiability :
    (∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → 0 < starGraph4WitnessLen i j) ∧
    (∀ i j : Fin 4, starGraph4WitnessLen i j = starGraph4WitnessLen j i) ∧
    (∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → Real.sin (1 * starGraph4WitnessLen i j) ≠ 0) ∧
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (1 * starGraph4WitnessLen 0 j) ≠ 0) ∧
    ((1 : ℝ) ≠ 0 ∧ diracEnergy 1 1 ^ 2 = 1 ^ 2 + 1 ^ 2 ∧
      diracGamma 1 1 (diracEnergy 1 1) ≠ 0) ∧
    (contSecularMatrix starGraph4 starGraph4WitnessLen 0 1 1 (diracEnergy 1 1)).IsSymm ∧
    (∀ φ : Fin 4 → ℂ, ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
      IsContDiracSolOn 1 (diracEnergy 1 1) (starGraph4WitnessLen i j)
        (contGraphPhi starGraph4 starGraph4WitnessLen φ 1 i j)
        (contGraphChi starGraph4 starGraph4WitnessLen φ 1 1 (diracEnergy 1 1) i j)) ∧
    (∀ φ : Fin 4 → ℂ, ContGraphContinuity starGraph4 starGraph4WitnessLen φ
      (contGraphPhi starGraph4 starGraph4WitnessLen φ 1)) := by
  have hsymm : ∀ i j : Fin 4, starGraph4WitnessLen i j = starGraph4WitnessLen j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [starGraph4WitnessLen_def]
  have hpi1 := Real.pi_gt_d2; have hpi2 := Real.pi_lt_d2
  have hsin : ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
      Real.sin (1 * starGraph4WitnessLen i j) ≠ 0 := fun i j _ ↦ by
    rw [one_mul, starGraph4WitnessLen_def]
    split_ifs <;> exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)).ne'
  have h01 : starGraph4WitnessLen 0 1 = 1.2 := by simp [starGraph4WitnessLen_def]
  have h02 : starGraph4WitnessLen 0 2 = 1.7 := by simp [starGraph4WitnessLen_def]
  have h03 : starGraph4WitnessLen 0 3 = 2.1 := by simp [starGraph4WitnessLen_def]
  have hcos : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      Real.cos (1 * starGraph4WitnessLen 0 j) ≠ 0 := fun j hj ↦ by
    fin_cases hj
    · rw [one_mul, h01]; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    · rw [one_mul, h02]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne
    · rw [one_mul, h03]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne
  have hε := diracEnergy_sq 1 1
  refine ⟨fun i j _ ↦ by rw [starGraph4WitnessLen_def]; split_ifs <;> norm_num,
    hsymm, hsin, hcos, ⟨one_ne_zero, hε, diracGamma_ne_zero 1 one_ne_zero⟩,
    contSecularMatrix_isSymm _ _ _ _ _ _ (fun i j _ ↦ hsymm i j),
    fun φ i j _ ↦ contGraph_isContDiracSolOn _ _ φ one_ne_zero hε i j,
    fun φ ↦ contGraphPhi_continuity _ _ φ fun i j hadj _ ↦ hsin hadj⟩

private lemma starGraph4WitnessLen_01 : starGraph4WitnessLen 0 1 = 1.2 := by
  simp [starGraph4WitnessLen_def]

private lemma starGraph4WitnessLen_02 : starGraph4WitnessLen 0 2 = 1.7 := by
  simp [starGraph4WitnessLen_def]

private lemma starGraph4WitnessLen_03 : starGraph4WitnessLen 0 3 = 2.1 := by
  simp [starGraph4WitnessLen_def]

private lemma starGraph4Witness_sum_tan_eq (k : ℝ) :
    ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * starGraph4WitnessLen 0 j) =
      Real.sin (k * 1.2) / Real.cos (k * 1.2) +
        (Real.sin (k * 1.7) / Real.cos (k * 1.7) + Real.sin (k * 2.1) / Real.cos (k * 2.1)) := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton, starGraph4WitnessLen_01,
    starGraph4WitnessLen_02, starGraph4WitnessLen_03, Real.tan_eq_sin_div_cos]

private lemma starGraph4Witness_trig_ne_zero {k : ℝ} (hk : k ∈ Set.Icc (0.8 : ℝ) 0.9) :
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.sin (k * starGraph4WitnessLen 0 j) ≠ 0) ∧
    (∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.cos (k * starGraph4WitnessLen 0 j) ≠ 0) := by
  have hk1 : (0.8 : ℝ) ≤ k := hk.1
  have hk2 : k ≤ 0.9 := hk.2
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases hj
    · rw [starGraph4WitnessLen_01]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · rw [starGraph4WitnessLen_02]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · rw [starGraph4WitnessLen_03]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · fin_cases hj
    · rw [starGraph4WitnessLen_01]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    · rw [starGraph4WitnessLen_02]
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    · rw [starGraph4WitnessLen_03]
      exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)).ne

private lemma starGraph4Witness_secularSum_neg :
    ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan ((0.8 : ℝ) * starGraph4WitnessLen 0 j) < 0 := by
  have hpi1 := Real.pi_gt_d2; have hpi2 := Real.pi_lt_d2
  rw [starGraph4Witness_sum_tan_eq]
  have ht1 : Real.sin (0.8 * 1.2) / Real.cos (0.8 * 1.2) < 1.7 := by
    have hs : Real.sin (0.8 * 1.2) < 0.8 * 1.2 := Real.sin_lt (by norm_num)
    have hgt := Real.sin_gt_sub_cube (x := Real.pi / 2 - 0.8 * 1.2) (by linarith)
    have hpow : (Real.pi / 2 - 0.8 * 1.2) ^ 3 ≤ (0.615 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc : (0.57 : ℝ) < Real.cos (0.8 * 1.2) := by
      rw [← Real.sin_pi_div_two_sub]; linarith
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht2 : Real.sin (0.8 * 1.7) / Real.cos (0.8 * 1.7) < 4.81 := by
    have hs : Real.sin (0.8 * 1.7) ≤ 1 := Real.sin_le_one _
    have hgt := Real.sin_gt_sub_cube (x := Real.pi / 2 - 0.8 * 1.7) (by linarith)
    have hpow : (Real.pi / 2 - 0.8 * 1.7) ^ 3 ≤ (0.215 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc : (0.208 : ℝ) < Real.cos (0.8 * 1.7) := by
      rw [← Real.sin_pi_div_two_sub]; linarith
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht3 : Real.sin (0.8 * 2.1) / Real.cos (0.8 * 2.1) < -9 := by
    have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := 0.8 * 2.1 - Real.pi / 2)
    have hpow : (0.8 * 2.1 - Real.pi / 2) ^ 2 ≤ (0.11 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hs : (0.99 : ℝ) < Real.sin (0.8 * 2.1) := by
      have heq : Real.sin (0.8 * 2.1) = Real.cos (0.8 * 2.1 - Real.pi / 2) := by
        rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
      rw [heq]; linarith
    have hlt := Real.sin_lt (x := 0.8 * 2.1 - Real.pi / 2) (by linarith)
    have hc_neg : Real.cos (0.8 * 2.1) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hc_gt : (-0.11 : ℝ) < Real.cos (0.8 * 2.1) := by
      have heq : Real.cos (0.8 * 2.1) = -Real.sin (0.8 * 2.1 - Real.pi / 2) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
      rw [heq]; linarith
    rw [div_lt_iff_of_neg hc_neg]; nlinarith
  linarith

private lemma starGraph4Witness_secularSum_pos :
    0 < ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan ((0.9 : ℝ) * starGraph4WitnessLen 0 j) := by
  have hpi1 := Real.pi_gt_d2; have hpi2 := Real.pi_lt_d2
  rw [starGraph4Witness_sum_tan_eq]
  have ht1 : (1.7 : ℝ) < Real.sin (0.9 * 1.2) / Real.cos (0.9 * 1.2) := by
    have hs := Real.sin_gt_sub_cube (x := (0.9 * 1.2 : ℝ)) (by norm_num)
    have hlt := Real.sin_lt (x := Real.pi / 2 - 0.9 * 1.2) (by linarith)
    have hc_pos : 0 < Real.cos (0.9 * 1.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc_lt : Real.cos (0.9 * 1.2) < 0.495 := by
      rw [← Real.sin_pi_div_two_sub]; linarith
    exact (lt_div_iff₀ hc_pos).mpr (by norm_num at hs; nlinarith)
  have ht2 : (22 : ℝ) < Real.sin (0.9 * 1.7) / Real.cos (0.9 * 1.7) := by
    have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - 0.9 * 1.7)
    have hpow : (Real.pi / 2 - 0.9 * 1.7) ^ 2 ≤ (0.045 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hs : (0.99 : ℝ) < Real.sin (0.9 * 1.7) := by
      rw [← Real.cos_pi_div_two_sub]; linarith
    have hlt := Real.sin_lt (x := Real.pi / 2 - 0.9 * 1.7) (by linarith)
    have hc_pos : 0 < Real.cos (0.9 * 1.7) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hc_lt : Real.cos (0.9 * 1.7) < 0.045 := by
      rw [← Real.sin_pi_div_two_sub]; linarith
    exact (lt_div_iff₀ hc_pos).mpr (by nlinarith)
  have ht3 : (-3.4 : ℝ) < Real.sin (0.9 * 2.1) / Real.cos (0.9 * 2.1) := by
    have hs : Real.sin (0.9 * 2.1) ≤ 1 := Real.sin_le_one _
    have hgt := Real.sin_gt_sub_cube (x := 0.9 * 2.1 - Real.pi / 2) (by linarith)
    have hpow : (0.9 * 2.1 - Real.pi / 2) ^ 3 ≤ (0.32 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hc_neg : Real.cos (0.9 * 2.1) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hc_lt : Real.cos (0.9 * 2.1) < -0.30 := by
      have heq : Real.cos (0.9 * 2.1) = -Real.sin (0.9 * 2.1 - Real.pi / 2) := by
        rw [← Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
      rw [heq]; linarith
    rw [lt_div_iff_of_neg hc_neg]; nlinarith
  linarith

/-- Existence of a nontrivial continuous star-graph Dirac eigenmode on `starGraph4WitnessLen`
(`m = 1`) with wave number `k ∈ (0.8, 0.9)`. -/
theorem exists_nontrivial_contStar_eigenmode :
    let L := starGraph4WitnessLen
    ∃ k ∈ Set.Ioo (0.8 : ℝ) 0.9,
      (∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j) = 0) ∧
      (contSecularMatrix starGraph4 L 0 1 k (diracEnergy 1 k)).det = 0 ∧
      ∃ φ : Fin 4 → ℂ, φ ≠ 0 ∧
        StarGraph4VertexBC L φ (contGraphPhi starGraph4 L φ k)
          (contGraphChi starGraph4 L φ 1 k (diracEnergy 1 k)) ∧
        ContGraphContinuity starGraph4 L φ (contGraphPhi starGraph4 L φ k) ∧
        ContCurrentConservation starGraph4 L 0 φ
          (contGraphChi starGraph4 L φ 1 k (diracEnergy 1 k)) ∧
        ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j →
          IsContDiracSolOn 1 (diracEnergy 1 k) (L i j)
            (contGraphPhi starGraph4 L φ k i j)
            (contGraphChi starGraph4 L φ 1 k (diracEnergy 1 k) i j) := by
  intro L
  let f : ℝ → ℝ := fun k ↦ ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)), Real.tan (k * L 0 j)
  have hterm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)),
      ContinuousOn (fun k : ℝ ↦ Real.tan (k * L 0 j)) (Set.Icc (0.8 : ℝ) 0.9) := by
    intro j hj
    simp_rw [Real.tan_eq_sin_div_cos]
    exact ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn).div
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn)
      fun k hk ↦ (starGraph4Witness_trig_ne_zero hk).2 j hj
  have hf_cont : ContinuousOn f (Set.Icc (0.8 : ℝ) 0.9) := by
    dsimp only [f]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    exact (hterm 1 (by simp)).add ((hterm 2 (by simp)).add (hterm 3 (by simp)))
  have hneg := starGraph4Witness_secularSum_neg
  have hpos := starGraph4Witness_secularSum_pos
  have h0mem : (0 : ℝ) ∈ Set.Icc (f 0.8) (f 0.9) := ⟨hneg.le, hpos.le⟩
  obtain ⟨k, hkIcc, hk0⟩ := intermediate_value_Icc (by norm_num : (0.8 : ℝ) ≤ 0.9) hf_cont h0mem
  have hk08 : k ≠ 0.8 := fun h ↦ by rw [h] at hk0; linarith
  have hk09 : k ≠ 0.9 := fun h ↦ by rw [h] at hk0; linarith
  have hkIoo : k ∈ Set.Ioo (0.8 : ℝ) 0.9 :=
    ⟨lt_of_le_of_ne hkIcc.1 hk08.symm, lt_of_le_of_ne hkIcc.2 hk09⟩
  have hL_symm : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), L 0 j = L j 0 := fun j _ ↦ by
    fin_cases j <;> simp [L, starGraph4WitnessLen_def]
  obtain ⟨hsin, hcos⟩ := starGraph4Witness_trig_ne_zero hkIcc
  have hk_ne : k ≠ 0 := by linarith [hkIoo.1]
  have hε : diracEnergy 1 k ^ 2 = k ^ 2 + 1 ^ 2 := diracEnergy_sq 1 k
  have hdet : (contSecularMatrix starGraph4 L 0 1 k (diracEnergy 1 k)).det = 0 :=
    (contSecularMatrix_starGraph4_det_eq_zero_iff L 1 k (diracEnergy 1 k)
      hL_symm hsin hcos).mpr hk0
  obtain ⟨φ, hφ_ne, hbc⟩ :=
    (exists_nontrivial_starGraph4VertexBC_iff_sum_tan_eq_zero L hL_symm hsin hcos hk_ne hε).mpr hk0
  have hsin' : ∀ ⦃i j : Fin 4⦄, starGraph4.Adj i j → Real.sin (k * L i j) ≠ 0 :=
    starGraph4_sin_of_leaves hL_symm hsin
  have hcbc := (starGraph4VertexBC_iff_continuity_and_currentConservation L φ
    (contGraphPhi starGraph4 L φ k) (contGraphChi starGraph4 L φ 1 k (diracEnergy 1 k))).mpr hbc
  exact ⟨k, hkIoo, hk0, hdet, φ, hφ_ne, hbc, hcbc.1, hcbc.2,
    fun i j _ ↦ contGraph_isContDiracSolOn starGraph4 L φ hk_ne hε i j⟩

/-- Joint satisfiability on `(⊤ : SimpleGraph (Fin 3))` with `L = 1` and `lam = ![1, 0, -1]`. -/
theorem triangleGraph_witness_joint_satisfiability :
    let G : SimpleGraph (Fin 3) := ⊤
    let L : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let lam : Fin 3 → ℝ := ![1, 0, -1]
    (∀ ⦃i j : Fin 3⦄, G.Adj i j → 0 < L i j) ∧ (∀ i j : Fin 3, L i j = L j i) ∧
    (∀ ⦃i j : Fin 3⦄, G.Adj i j → Real.sin (1 * L i j) ≠ 0) ∧
    ((1 : ℝ) ≠ 0 ∧ diracEnergy 1 1 ^ 2 = 1 ^ 2 + 1 ^ 2 ∧
      diracGamma 1 1 (diracEnergy 1 1) ≠ 0) ∧
    (contSecularMatrix G L lam 1 1 (diracEnergy 1 1)).IsSymm ∧
    (∀ φ : Fin 3 → ℂ, ∀ ⦃i j : Fin 3⦄, G.Adj i j →
      IsContDiracSolOn 1 (diracEnergy 1 1) (L i j)
        (contGraphPhi G L φ 1 i j) (contGraphChi G L φ 1 1 (diracEnergy 1 1) i j)) ∧
    (∀ φ : Fin 3 → ℂ, ContGraphContinuity G L φ (contGraphPhi G L φ 1)) ∧
    (∀ φ : Fin 3 → ℂ, ContCurrentConservation G L lam φ (contGraphChi G L φ 1 1 (diracEnergy 1 1))
        ↔ contSecularMatrix G L lam 1 1 (diracEnergy 1 1) *ᵥ φ = 0) := by
  intro G L lam
  have hsin : ∀ ⦃i j : Fin 3⦄, G.Adj i j → Real.sin (1 * L i j) ≠ 0 := fun _ _ _ ↦ by
    rw [one_mul]
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_d2])).ne'
  have hε := diracEnergy_sq 1 1; have hγ := diracGamma_ne_zero 1 one_ne_zero
  refine ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ rfl, hsin, ⟨one_ne_zero, hε, hγ⟩,
    contSecularMatrix_isSymm G L lam 1 1 _ (fun _ _ _ ↦ rfl),
    fun φ i j _ ↦ contGraph_isContDiracSolOn G L φ one_ne_zero hε i j,
    fun φ ↦ contGraphPhi_continuity G L φ fun i j hadj _ ↦ hsin hadj,
    fun φ ↦ (contCurrentConservation_contGraphChi_iff G L lam φ (fun _ _ _ ↦ rfl) hsin
      hγ).trans (contSecularMatrix_mulVec_eq_zero_iff G L lam 1 1 _ φ (fun _ _ _ ↦ rfl)).symm⟩

end

end Papers.arxiv_2609_07539
