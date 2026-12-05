module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin
   Li, Ye Ji, Chun-Gang Zhu, "Bijectivity analysis of rational T-spline surfaces via Bernstein
   representations", arXiv:2608.09838, https://arxiv.org/abs/2608.09838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Bivariate
public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Rational T-Spline Surfaces, Bézier Extraction Operators, and Rational Bézier Elements

Core data structures and evaluation APIs for rational T-spline surface parametrizations,
element-wise Bézier extraction operators, and homogeneous/rational Bézier patches:

- `Papers.arxiv_2608_09838.RationalBezierPatch`: element-wise rational Bézier patch
  $\bm{x}^e(\xi, \eta) = \mathbf{F}^e(\xi, \eta) / W^e(\xi, \eta)$ of bi-degree $(p, q)$ in
  $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), with numerator `num`, scalar weight denominator
  `denom`, rational evaluation `eval`, Euclidean vector evaluation `evalVec`, control-point/weight
  constructor `ofCtrlWeight`, non-rational specialization `ofPolynomial`, and box restriction
  `restrictBox`.
- `Papers.arxiv_2608_09838.TSplineElement`: parametric element description on a T-mesh carrying
  bi-degree `(degU, degV)`, element reparametrization
  `paramMap : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)`, active basis index embedding `activeIdx`, and
  Bézier extraction matrix `extraction`, together with the induced `extractedPatch`.
- `Papers.arxiv_2608_09838.RationalTSpline`: global rational T-spline surface over
  `domain ⊆ EuclideanSpace ℝ (Fin 2)` with positive weights `weight`, blending functions
  `blending`, rational basis `rationalBasis` (via `NURBS.basis`), surface evaluation `eval`
  (via `NURBS.point`), and extraction predicate
  `Papers.arxiv_2608_09838.TSplineElement.IsExtractedFrom`.
- `Papers.arxiv_2608_09838.SubpatchBox`: dyadic quadtree subpatch node pairing subdivision depth
  and indices with a positive-degree homogeneous `RationalBezierPatch`.
- `Papers.arxiv_2608_09838.BijectivityStatus`: three-valued classification status (`valid`,
  `invalid`, `undetermined`) for hierarchical bijectivity checking.

## Main declarations

- `Papers.arxiv_2608_09838.RationalBezierPatch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.num`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.denom`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.eval`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.evalVec`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.ofCtrlWeight`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.ofPolynomial`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.restrictBox`
- `Papers.arxiv_2608_09838.TSplineElement`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedHomogCtrl`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedWeight`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedPatch`,
  `Papers.arxiv_2608_09838.TSplineElement.IsExtractedFrom`
- `Papers.arxiv_2608_09838.RationalTSpline`,
  `Papers.arxiv_2608_09838.RationalTSpline.rationalBasis`,
  `Papers.arxiv_2608_09838.RationalTSpline.eval`,
  `Papers.arxiv_2608_09838.SubpatchBox`, `Papers.arxiv_2608_09838.BijectivityStatus`

## Source correspondence

From `jssc-module.tex` (`arXiv:2608.09838v1`):
- Section 2.1: `Papers.arxiv_2608_09838.RationalTSpline`,
  `Papers.arxiv_2608_09838.RationalTSpline.rationalBasis`,
  `Papers.arxiv_2608_09838.RationalTSpline.eval`.
- Section 2.2: `Papers.arxiv_2608_09838.TSplineElement`,
  `Papers.arxiv_2608_09838.TSplineElement.IsExtractedFrom`,
  `Papers.arxiv_2608_09838.TSplineElement.extractedPatch`.
- Section 3.1: `Papers.arxiv_2608_09838.RationalBezierPatch`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.num`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.denom`,
  `Papers.arxiv_2608_09838.RationalBezierPatch.eval`.
- Sections 3.5–3.6: `Papers.arxiv_2608_09838.SubpatchBox`,
  `Papers.arxiv_2608_09838.BijectivityStatus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09838

open PaperLib

/-- Element-wise rational Bézier patch $\bm{x}^e(\xi, \eta) = \mathbf{F}^e(\xi, \eta) /
W^e(\xi, \eta)$ of bi-degree $(p, q)$ in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure RationalBezierPatch (p q d : ℕ) where
  /-- Homogeneous Bernstein numerator control net $\mathbf{F}^e_{r,s} \in \mathbb{R}^d$. -/
  homogCtrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d)
  /-- Bernstein denominator weight net $W^e_{r,s} \in \mathbb{R}$. -/
  weight : Fin (p + 1) → Fin (q + 1) → ℝ

namespace RationalBezierPatch

variable {p q d : ℕ}

/-- Homogeneous numerator polynomial $\mathbf{F}^e(\xi, \eta) \in \mathbb{R}^d$. -/
noncomputable def num (P : RationalBezierPatch p q d) (ξ η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Bezier.patch P.homogCtrl ξ η

/-- Definitional unfolding of `RationalBezierPatch.num`. -/
theorem num_def (P : RationalBezierPatch p q d) :
    P.num = fun ξ η ↦ Bezier.patch P.homogCtrl ξ η := rfl

@[simp, grind =]
theorem num_apply (P : RationalBezierPatch p q d) (ξ η : ℝ) :
    P.num ξ η = Bezier.patch P.homogCtrl ξ η := rfl

/-- Scalar weight denominator polynomial $W^e(\xi, \eta) \in \mathbb{R}$. -/
noncomputable def denom (P : RationalBezierPatch p q d) (ξ η : ℝ) : ℝ :=
  Bezier.patch P.weight ξ η

/-- Definitional unfolding of `RationalBezierPatch.denom`. -/
theorem denom_def (P : RationalBezierPatch p q d) :
    P.denom = fun ξ η ↦ Bezier.patch P.weight ξ η := rfl

@[simp, grind =]
theorem denom_apply (P : RationalBezierPatch p q d) (ξ η : ℝ) :
    P.denom ξ η = Bezier.patch P.weight ξ η := rfl

/-- Rational Bézier evaluation $\bm{x}^e(\xi, \eta) = (W^e(\xi, \eta))^{-1} \mathbf{F}^e(\xi,
\eta)$ (defined for $W^e(\xi, \eta) \neq 0$). -/
noncomputable def eval (P : RationalBezierPatch p q d) (ξ η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (P.denom ξ η)⁻¹ • P.num ξ η

/-- Definitional unfolding of `RationalBezierPatch.eval`. -/
theorem eval_def (P : RationalBezierPatch p q d) :
    P.eval = fun ξ η ↦ (P.denom ξ η)⁻¹ • P.num ξ η := rfl

@[simp, grind =]
theorem eval_apply (P : RationalBezierPatch p q d) (ξ η : ℝ) :
    P.eval ξ η = (P.denom ξ η)⁻¹ • P.num ξ η := rfl

/-- Evaluation of a rational Bézier patch as a map on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def evalVec (P : RationalBezierPatch p q d) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin d) :=
  P.eval (z 0) (z 1)

/-- Definitional unfolding of `RationalBezierPatch.evalVec`. -/
theorem evalVec_def (P : RationalBezierPatch p q d) :
    P.evalVec = fun z ↦ P.eval (z 0) (z 1) := rfl

@[simp, grind =]
theorem evalVec_apply (P : RationalBezierPatch p q d) (z : EuclideanSpace ℝ (Fin 2)) :
    P.evalVec z = P.eval (z 0) (z 1) := rfl

/-- Construct a rational Bézier patch from affine control points `ctrl` and weights `w` by
setting $\mathbf{F}_{r,s} = w_{r,s} \mathbf{P}_{r,s}$. -/
noncomputable def ofCtrlWeight (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (w : Fin (p + 1) → Fin (q + 1) → ℝ) : RationalBezierPatch p q d where
  homogCtrl r s := w r s • ctrl r s
  weight := w

@[simp, grind =]
theorem ofCtrlWeight_homogCtrl (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (w : Fin (p + 1) → Fin (q + 1) → ℝ) (r : Fin (p + 1)) (s : Fin (q + 1)) :
    (ofCtrlWeight ctrl w).homogCtrl r s = w r s • ctrl r s := rfl

@[simp, grind =]
theorem ofCtrlWeight_weight (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (w : Fin (p + 1) → Fin (q + 1) → ℝ) :
    (ofCtrlWeight ctrl w).weight = w := rfl

/-- Strict positivity of `denom` on $[0, 1]^2$ when all control weights are strictly positive. -/
theorem denom_pos_of_weight_pos (P : RationalBezierPatch p q d) (hw : ∀ r s, 0 < P.weight r s)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    0 < P.denom ξ η := by
  rw [denom_apply, ← Bezier.bivariateBlossom_const_diag]
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty (Function.uncurry P.weight) := by
    rw [Finset.lt_inf'_iff]
    intro ⟨r, s⟩ _
    exact hw r s
  exact lt_of_lt_of_le hmin
    (Bezier.min_le_bivariateBlossom P.weight (fun _ ↦ hξ) (fun _ ↦ hη))

/-- Non-rational (polynomial) Bézier patch viewed as a rational patch with unit weights. -/
noncomputable def ofPolynomial (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d)) :
    RationalBezierPatch p q d where
  homogCtrl := ctrl
  weight _ _ := 1

@[simp, grind =]
theorem ofPolynomial_homogCtrl (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d)) :
    (ofPolynomial ctrl).homogCtrl = ctrl := rfl

@[simp, grind =]
theorem ofPolynomial_weight (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (r : Fin (p + 1)) (s : Fin (q + 1)) :
    (ofPolynomial ctrl).weight r s = 1 := rfl

theorem denom_ofPolynomial (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (ξ η : ℝ) :
    (ofPolynomial ctrl).denom ξ η = 1 := by
  rw [denom_apply]
  exact Bezier.patch_const (1 : ℝ) ξ η

theorem eval_ofPolynomial (ctrl : Fin (p + 1) → Fin (q + 1) → EuclideanSpace ℝ (Fin d))
    (ξ η : ℝ) :
    (ofPolynomial ctrl).eval ξ η = Bezier.patch ctrl ξ η := by
  rw [eval_apply, denom_ofPolynomial, inv_one, one_smul, num_apply, ofPolynomial_homogCtrl]

/-- Affine box restriction of a rational Bézier patch in homogeneous coordinates to
$[u_0, u_1] \times [v_0, v_1]$. -/
noncomputable def restrictBox (P : RationalBezierPatch p q d) (u₀ u₁ v₀ v₁ : ℝ) :
    RationalBezierPatch p q d where
  homogCtrl := Bezier.restrictBox P.homogCtrl u₀ u₁ v₀ v₁
  weight := Bezier.restrictBox P.weight u₀ u₁ v₀ v₁

/-- Definitional unfolding of `RationalBezierPatch.restrictBox`. -/
theorem restrictBox_def (P : RationalBezierPatch p q d) (u₀ u₁ v₀ v₁ : ℝ) :
    P.restrictBox u₀ u₁ v₀ v₁ =
      ⟨Bezier.restrictBox P.homogCtrl u₀ u₁ v₀ v₁,
        Bezier.restrictBox P.weight u₀ u₁ v₀ v₁⟩ := rfl

@[simp, grind =]
theorem restrictBox_homogCtrl (P : RationalBezierPatch p q d) (u₀ u₁ v₀ v₁ : ℝ) :
    (P.restrictBox u₀ u₁ v₀ v₁).homogCtrl = Bezier.restrictBox P.homogCtrl u₀ u₁ v₀ v₁ := rfl

@[simp, grind =]
theorem restrictBox_weight (P : RationalBezierPatch p q d) (u₀ u₁ v₀ v₁ : ℝ) :
    (P.restrictBox u₀ u₁ v₀ v₁).weight = Bezier.restrictBox P.weight u₀ u₁ v₀ v₁ := rfl

/-- Rational box reparametrization: restricting in homogeneous coordinates reparametrizes `eval`
affinely onto $[u_0, u_1] \times [v_0, v_1]$. -/
theorem eval_restrictBox (P : RationalBezierPatch p q d) (u₀ u₁ v₀ v₁ ξ η : ℝ) :
    (P.restrictBox u₀ u₁ v₀ v₁).eval ξ η =
      P.eval ((1 - ξ) * u₀ + ξ * u₁) ((1 - η) * v₀ + η * v₁) := by
  simp only [eval_apply, denom_apply, num_apply, restrictBox_weight, restrictBox_homogCtrl,
    Bezier.patch_restrictBox]

end RationalBezierPatch

/-- Global rational T-spline surface over a parametric domain `domain ⊆ EuclideanSpace ℝ (Fin 2)`
with positive weights `weight` and blending functions `blending`. -/
structure RationalTSpline (d : ℕ) where
  /-- Number of global T-spline basis functions. -/
  numBasis : ℕ
  /-- Global control points $\mathbf{P}_i \in \mathbb{R}^d$. -/
  ctrl : Fin numBasis → EuclideanSpace ℝ (Fin d)
  /-- Global NURBS/T-spline weights $w_i > 0$. -/
  weight : Fin numBasis → ℝ
  /-- Strict positivity of all global weights. -/
  weight_pos : ∀ i, 0 < weight i
  /-- Global T-spline blending functions $N_i(\xi, \eta)$. -/
  blending : Fin numBasis → EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Parametric domain $\Omega \subset \mathbb{R}^2$. -/
  domain : Set (EuclideanSpace ℝ (Fin 2))

namespace RationalTSpline

variable {d : ℕ}

/-- Rational T-spline basis function $R_i(x) = \frac{N_i(x) w_i}{\sum_j N_j(x) w_j}$ computed
via `NURBS.basis`. -/
noncomputable def rationalBasis (S : RationalTSpline d) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin S.numBasis) : ℝ :=
  NURBS.basis S.weight (fun j ↦ S.blending j x) i

/-- Definitional unfolding of `RationalTSpline.rationalBasis`. -/
theorem rationalBasis_def (S : RationalTSpline d) (x : EuclideanSpace ℝ (Fin 2)) :
    S.rationalBasis x = NURBS.basis S.weight (fun j ↦ S.blending j x) := rfl

@[simp, grind =]
theorem rationalBasis_apply (S : RationalTSpline d) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin S.numBasis) :
    S.rationalBasis x i = NURBS.basis S.weight (fun j ↦ S.blending j x) i := rfl

/-- Evaluation of the rational T-spline surface $\bm{x}(x) = \sum_i R_i(x) \mathbf{P}_i$ via
`NURBS.point`. -/
noncomputable def eval (S : RationalTSpline d) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin d) :=
  NURBS.point S.weight (fun j ↦ S.blending j x) S.ctrl

/-- Definitional unfolding of `RationalTSpline.eval`. -/
theorem eval_def (S : RationalTSpline d) :
    S.eval = fun x ↦ NURBS.point S.weight (fun j ↦ S.blending j x) S.ctrl := rfl

@[simp, grind =]
theorem eval_apply (S : RationalTSpline d) (x : EuclideanSpace ℝ (Fin 2)) :
    S.eval x = NURBS.point S.weight (fun j ↦ S.blending j x) S.ctrl := rfl

end RationalTSpline

/-- Element-wise Bézier extraction data for a parametric T-mesh element with global basis count
`n` and ambient dimension `d`. -/
structure TSplineElement (n d : ℕ) where
  /-- Degree $p$ in the first reference coordinate $\xi$. -/
  degU : ℕ
  /-- Degree $q$ in the second reference coordinate $\eta$. -/
  degV : ℕ
  /-- Reparametrization $\Phi_e : [0, 1]^2 \to \Omega$ mapping reference coordinates to the element
  domain. -/
  paramMap : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Number of T-spline basis functions supported on the element. -/
  localCount : ℕ
  /-- Global indices $I_e(a)$ of the locally active T-spline basis functions. -/
  activeIdx : Fin localCount → Fin n
  /-- Element Bézier extraction matrix $\mathbf{C}^e$ satisfying $\mathbf{N}^e = \mathbf{C}^e
  \mathbf{B}$. -/
  extraction : Matrix (Fin localCount) (Fin (degU + 1) × Fin (degV + 1)) ℝ

namespace TSplineElement

variable {d : ℕ}

/-- Extracted homogeneous control points $\mathbf{F}^e_{r,s} = \sum_a (w_{I_e(a)}
C^e_{a,(r,s)}) \mathbf{P}_{I_e(a)}$. -/
noncomputable def extractedHomogCtrl (S : RationalTSpline d) (e : TSplineElement S.numBasis d)
    (r : Fin (e.degU + 1)) (s : Fin (e.degV + 1)) : EuclideanSpace ℝ (Fin d) :=
  ∑ a : Fin e.localCount,
    (S.weight (e.activeIdx a) * e.extraction a (r, s)) • S.ctrl (e.activeIdx a)

/-- Definitional unfolding of `TSplineElement.extractedHomogCtrl`. -/
theorem extractedHomogCtrl_def (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    e.extractedHomogCtrl S = fun r s ↦ ∑ a : Fin e.localCount,
      (S.weight (e.activeIdx a) * e.extraction a (r, s)) • S.ctrl (e.activeIdx a) := rfl

@[simp, grind =]
theorem extractedHomogCtrl_apply (S : RationalTSpline d) (e : TSplineElement S.numBasis d)
    (r : Fin (e.degU + 1)) (s : Fin (e.degV + 1)) :
    e.extractedHomogCtrl S r s = ∑ a : Fin e.localCount,
      (S.weight (e.activeIdx a) * e.extraction a (r, s)) • S.ctrl (e.activeIdx a) := rfl

/-- Extracted Bernstein weights $W^e_{r,s} = \sum_a w_{I_e(a)} C^e_{a,(r,s)}$. -/
noncomputable def extractedWeight (S : RationalTSpline d) (e : TSplineElement S.numBasis d)
    (r : Fin (e.degU + 1)) (s : Fin (e.degV + 1)) : ℝ :=
  ∑ a : Fin e.localCount, S.weight (e.activeIdx a) * e.extraction a (r, s)

/-- Definitional unfolding of `TSplineElement.extractedWeight`. -/
theorem extractedWeight_def (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    e.extractedWeight S = fun r s ↦
      ∑ a : Fin e.localCount, S.weight (e.activeIdx a) * e.extraction a (r, s) := rfl

@[simp, grind =]
theorem extractedWeight_apply (S : RationalTSpline d) (e : TSplineElement S.numBasis d)
    (r : Fin (e.degU + 1)) (s : Fin (e.degV + 1)) :
    e.extractedWeight S r s =
      ∑ a : Fin e.localCount, S.weight (e.activeIdx a) * e.extraction a (r, s) := rfl

/-- Element-wise rational Bézier patch obtained from `S` via the extraction operator `e`. -/
noncomputable def extractedPatch (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    RationalBezierPatch e.degU e.degV d where
  homogCtrl := e.extractedHomogCtrl S
  weight := e.extractedWeight S

@[simp, grind =]
theorem extractedPatch_homogCtrl (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    (e.extractedPatch S).homogCtrl = e.extractedHomogCtrl S := rfl

@[simp, grind =]
theorem extractedPatch_weight (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    (e.extractedPatch S).weight = e.extractedWeight S := rfl

/-- Exact Bézier extraction condition $\mathbf{N}^e = \mathbf{C}^e \mathbf{B}$ on an element
$e$ of a rational T-spline surface $S$: `paramMap` lands in `S.domain`, `activeIdx` is injective,
all inactive basis functions vanish on the element, and each active basis function equals the
`extraction`-weighted combination of tensor-product Bernstein basis polynomials. -/
def IsExtractedFrom (S : RationalTSpline d) (e : TSplineElement S.numBasis d) : Prop :=
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, e.paramMap ξ η ∈ S.domain) ∧
  Function.Injective e.activeIdx ∧
  (∀ i : Fin S.numBasis, i ∉ Set.range e.activeIdx →
    ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, S.blending i (e.paramMap ξ η) = 0) ∧
  (∀ (a : Fin e.localCount) (ξ : ℝ) (_ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) (_ : η ∈ Set.Icc (0 : ℝ) 1),
    S.blending (e.activeIdx a) (e.paramMap ξ η) =
      ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1),
        e.extraction a (r, s) *
          ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
            (bernsteinPolynomial ℝ e.degV s.val).eval η))

/-- Definitional unfolding of `TSplineElement.IsExtractedFrom`. -/
theorem isExtractedFrom_def (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    IsExtractedFrom S e =
      ((∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, e.paramMap ξ η ∈ S.domain) ∧
      Function.Injective e.activeIdx ∧
      (∀ i : Fin S.numBasis, i ∉ Set.range e.activeIdx →
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, S.blending i (e.paramMap ξ η) = 0) ∧
      (∀ (a : Fin e.localCount) (ξ : ℝ) (_ : ξ ∈ Set.Icc (0 : ℝ) 1)
        (η : ℝ) (_ : η ∈ Set.Icc (0 : ℝ) 1),
        S.blending (e.activeIdx a) (e.paramMap ξ η) =
          ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1),
            e.extraction a (r, s) *
              ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
                (bernsteinPolynomial ℝ e.degV s.val).eval η))) := rfl

@[grind =]
theorem isExtractedFrom_iff (S : RationalTSpline d) (e : TSplineElement S.numBasis d) :
    IsExtractedFrom S e ↔
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, e.paramMap ξ η ∈ S.domain) ∧
      Function.Injective e.activeIdx ∧
      (∀ i : Fin S.numBasis, i ∉ Set.range e.activeIdx →
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, S.blending i (e.paramMap ξ η) = 0) ∧
      (∀ (a : Fin e.localCount) (ξ : ℝ) (_ : ξ ∈ Set.Icc (0 : ℝ) 1)
        (η : ℝ) (_ : η ∈ Set.Icc (0 : ℝ) 1),
        S.blending (e.activeIdx a) (e.paramMap ξ η) =
          ∑ r : Fin (e.degU + 1), ∑ s : Fin (e.degV + 1),
            e.extraction a (r, s) *
              ((bernsteinPolynomial ℝ e.degU r.val).eval ξ *
                (bernsteinPolynomial ℝ e.degV s.val).eval η)) := Iff.rfl

end TSplineElement

/-- Dyadic quadtree subpatch node recording subdivision level `level`, cell indices
`(colIdx, rowIdx)`, and the restricted homogeneous rational Bézier patch `patch`. -/
@[ext]
structure SubpatchBox (p q d : ℕ) where
  /-- Dyadic subdivision level $\ell$. -/
  level : ℕ
  /-- Column index $\alpha_1 < 2^\ell$. -/
  colIdx : ℕ
  /-- Row index $\alpha_2 < 2^\ell$. -/
  rowIdx : ℕ
  /-- Homogeneous rational Bézier patch on $Q_{\ell,(\alpha_1,\alpha_2)}$. -/
  patch : RationalBezierPatch (p + 1) (q + 1) d

/-- Three-valued classification output of hierarchical bijectivity checking
(`Valid`, `Invalid`, or `Undetermined`). -/
inductive BijectivityStatus
  | valid
  | invalid
  | undetermined
  deriving DecidableEq, Repr

end Papers.arxiv_2608_09838
