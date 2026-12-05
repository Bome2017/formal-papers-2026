module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Keith-Norambuena, "An
   Information-Geometric Justification for Composite Coherence in Event-Based Narrative
   Extraction", arXiv:2606.29118 (v1), https://arxiv.org/abs/2606.29118v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ProductCurvature
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Basic
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Chentsov
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Geodesics
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonExpansion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2606_29118.Combinators
public import Papers.arxiv_2606_29118.InformationTheoryConnections
public import Papers.arxiv_2606_29118.MetricAndHellinger
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Product Manifold Geometry, Cost Decomposition, Chentsov Compatibility, and Soft Membership

Formalization of Sections 3, 4.2, and 6.3 of `arXiv:2606.29118v1`, under standard Lean axioms:

- **Associated product metric (`thm:metric-gm`)**: `ell2ProdMetric`, `prodMetric`, `docProdMetric`,
  $C_{\mathrm{Quad}} = 1 - d_\times^2$, separate monotonicity, and open-simplex non-functionality.
- **Exact cost decomposition (`thm:geodesic`)**: $h(x) = -\log(1 - x)$, monotonicity and strict
  convexity on $[0, 1)$, positivity characterization, and additive log-coherence identity.
- **Fisher–Rao substitution & infinitesimal limit (`rem:fisher-connection`, `rem:infinitesimal`)**:
  `bhattacharyyaAngle` bridge, `fisherApproxJSDist`, $\Delta_2^\circ$ non-triviality, $O(t^3)$
  substitution remainder, $O(\epsilon^3)$ product Taylor expansion, and affine order comparisons.
- **Chentsov uniqueness & local compatibility (`thm:chentsov`, `cor:canonical-topic`)**:
  uniqueness, $(8\ln 2)^{-1}$ metric proportionality, $2\ln 2$ curvature, speed and mixed Hessian
  compatibility, and finite-distance non-functionality on $\Delta_3^\circ$.
- **Product-of-spheres structure (`prop:spheres`)**: `prodSphereSimplexFRMetric`,
  `prodSphereSimplexJSDMetric`, `prodSphereRadiusTwoMetric`, local Riemannian isometry
  `prodSphericalEmbed`, line-element identity, and nonnegative sectional curvature.
- **Soft membership vs. hard assignment (`prop:soft-membership`)**: positive definiteness and full
  $(0, 1]$ range on `OpenProbSimplex`, vs. $p_j^{-1} \to +\infty$ and $\{0, 1\}$ vertex collapse.

## Source correspondence (`arXiv:2606.29118v1`)

`coherence_metric_paper_arxiv.tex`: Sec. 4.2 (`thm:metric-gm`) -> Sec. 1; Sec. 3.2
(`thm:geodesic`, `rem:fisher-connection`, `rem:infinitesimal`) -> Secs. 2–3; Sec. 3.3
(`thm:chentsov`, `cor:canonical-topic`) -> Sec. 4; Sec. 3.4 (`prop:spheres`) -> Sec. 5;
Sec. 6.3 (`prop:soft-membership`) -> Sec. 6.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Convexity Filter Finset Manifold Metric Module Real Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2606_29118

/-! ### Private Shared Helpers -/

private def simplexSeg {ι : Type*}
    (p q : InformationTheory.ProbSimplex ι) (s : ℝ) : InformationTheory.ProbSimplex ι :=
  let a := max 0 (min 1 s)
  Convexity.convexCombPair (1 - a) a (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
    (le_max_left _ _) (by ring) p q

private lemma simplexSeg_weights {ι : Type*}
    (p q : InformationTheory.ProbSimplex ι) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : ι) :
    (simplexSeg p q s).weights i = (1 - s) * p.weights i + s * q.weights i := by
  have ha : max 0 (min 1 s) = s := by rw [min_eq_right hs1, max_eq_right hs0]
  simp only [simplexSeg, Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha]

private lemma simplexSeg_zero {ι : Type*} (p q : InformationTheory.ProbSimplex ι) :
    simplexSeg p q 0 = p := by
  ext i; simp [simplexSeg_weights p q le_rfl zero_le_one i]

private lemma simplexSeg_one {ι : Type*} (p q : InformationTheory.ProbSimplex ι) :
    simplexSeg p q 1 = q := by
  ext i; simp [simplexSeg_weights p q zero_le_one le_rfl i]

private lemma continuous_simplexSeg {ι : Type*} [Finite ι]
    (p q : InformationTheory.ProbSimplex ι) : Continuous (simplexSeg p q) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff,
    continuous_pi_iff]
  intro i
  have ha : Continuous (fun s : ℝ ↦ max 0 (min 1 s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hfun : (fun s : ℝ ↦ (simplexSeg p q s).weights i) =
      fun s ↦ (1 - max 0 (min 1 s)) * p.weights i + max 0 (min 1 s) * q.weights i := by
    ext s; simp [simplexSeg, Convexity.StdSimplex.weights_convexCombPair]
  change Continuous (fun s ↦ (simplexSeg p q s).weights i)
  rw [hfun]
  exact ((continuous_const.sub ha).mul continuous_const).add (ha.mul continuous_const)

private lemma simplexSeg_pos_of_left {ι : Type*}
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i)
    (q : InformationTheory.ProbSimplex ι) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (i : ι) :
    0 < (simplexSeg p q s).weights i := by
  rw [simplexSeg_weights p q hs0 hs1.le i]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs1) (hp i))
    (mul_nonneg hs0 (q.weights_nonneg i))

private lemma isBigO_pow_succ_nhds_zero (k : ℕ) :
    (fun t : ℝ ↦ t ^ (k + 1)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ k) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) k) ht.le

/-! ### Section 1: Associated Product Metric and Non-Functionality (`thm:metric-gm`) -/

section ProductMetric

/-- Normalized $\ell^2$-product distance
$d_\times(x, y) = \sqrt{d_1(x_1, y_1)^2 + d_2(x_2, y_2)^2} / \sqrt{2}$ on $X_1 \times X_2$. -/
def ell2ProdMetric {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ) (x y : X₁ × X₂) : ℝ :=
  √(d₁ x.1 y.1 ^ 2 + d₂ x.2 y.2 ^ 2) / √2

theorem ell2ProdMetric_def {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) : ell2ProdMetric d₁ d₂ x y = √(d₁ x.1 y.1 ^ 2 + d₂ x.2 y.2 ^ 2) / √2 := (rfl)
theorem ell2ProdMetric_nonneg {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ)
    (x y : X₁ × X₂) : 0 ≤ ell2ProdMetric d₁ d₂ x y :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
theorem ell2ProdMetric_sq {X₁ X₂ : Type*} (d₁ : X₁ → X₁ → ℝ) (d₂ : X₂ → X₂ → ℝ) (x y : X₁ × X₂) :
    ell2ProdMetric d₁ d₂ x y ^ 2 = (1 / 2) * (d₁ x.1 y.1 ^ 2 + d₂ x.2 y.2 ^ 2) := by
  rw [ell2ProdMetric_def, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt zero_le_two]; ring
theorem ell2ProdMetric_comm {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) (x y : X₁ × X₂) :
    ell2ProdMetric d₁ d₂ x y = ell2ProdMetric d₁ d₂ y x := by
  rw [ell2ProdMetric_def, ell2ProdMetric_def, h₁.comm, h₂.comm]
theorem ell2ProdMetric_self {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) (x : X₁ × X₂) :
    ell2ProdMetric d₁ d₂ x x = 0 := by simp [ell2ProdMetric_def, h₁.self, h₂.self]
theorem ell2ProdMetric_eq_zero_iff {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) (x y : X₁ × X₂) :
    ell2ProdMetric d₁ d₂ x y = 0 ↔ x = y := by
  rw [ell2ProdMetric_def, div_eq_zero_iff, or_iff_left (Real.sqrt_ne_zero'.mpr zero_lt_two),
    Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun hsum ↦ ?_, fun h ↦ by subst h; simp [h₁.self, h₂.self]⟩
  exact Prod.ext
    ((h₁.eq_zero_iff _ _).mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (d₂ x.2 y.2)])))
    ((h₂.eq_zero_iff _ _).mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (d₁ x.1 y.1)])))

/-- **Theorem `thm:metric-gm` (abstract $\ell^2$-product)**: if `d₁` and `d₂` are proper metrics on
`X₁` and `X₂`, then `ell2ProdMetric d₁ d₂` is a proper metric on `X₁ × X₂`. -/
theorem isRealMetric_ell2ProdMetric {X₁ X₂ : Type*} {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (h₁ : IsRealMetric d₁) (h₂ : IsRealMetric d₂) : IsRealMetric (ell2ProdMetric d₁ d₂) := by
  rw [isRealMetric_iff]
  refine ⟨ell2ProdMetric_nonneg d₁ d₂, ell2ProdMetric_eq_zero_iff h₁ h₂,
    ell2ProdMetric_comm h₁ h₂, fun x y z ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d₁ x.1 y.1, d₂ x.2 y.2]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d₁ y.1 z.1, d₂ y.2 z.2]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![d₁ x.1 z.1, d₂ x.2 z.2]
  have hnorm (a b : ℝ) :
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hle : ‖w‖ ≤ ‖u + v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg (u + v))]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have ht1 := h₁.triangle x.1 y.1 z.1; have ht2 := h₂.triangle x.2 y.2 z.2
    have hn1 := h₁.nonneg x.1 z.1; have hn2 := h₂.nonneg x.2 z.2
    simp only [w, u, v, PiLp.add_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_le_sq' (by linarith) ht1, sq_le_sq' (by linarith) ht2]
  have htri : ‖w‖ ≤ ‖u‖ + ‖v‖ := hle.trans (norm_add_le u v)
  rw [hnorm, hnorm, hnorm] at htri
  rw [ell2ProdMetric_def, ell2ProdMetric_def, ell2ProdMetric_def, ← add_div]
  exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg 2)

section ConcreteProductMetric

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Associated normalized $\ell^2$-product metric
$d_\times(x, y) = \frac{1}{\sqrt{2}}\sqrt{(d_{\mathrm{ang}}/\pi)^2 + d_{\mathrm{JS}, 2}^2}$
on $\mathbb{S} \times \Delta_\iota$ (Eq. `eq:product-metric`). -/
def prodMetric (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) : ℝ :=
  ell2ProdMetric (normAngularDist (E := E)) (InformationTheory.finiteJSDistBase2 (ι := ι)) x y

theorem prodMetric_def (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y = ell2ProdMetric (normAngularDist (E := E))
      (InformationTheory.finiteJSDistBase2 (ι := ι)) x y := (rfl)
theorem prodMetric_eq (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y = (1 / √2) * √((angularDist x.1 y.1 / Real.pi) ^ 2 +
      InformationTheory.finiteJSDistBase2 x.2 y.2 ^ 2) := by
  rw [prodMetric_def, ell2ProdMetric_def, normAngularDist_def]; ring
theorem prodMetric_sq (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y ^ 2 = (1 / 2) * (normAngularDist x.1 y.1 ^ 2 +
      InformationTheory.finiteJSDistBase2 x.2 y.2 ^ 2) := ell2ProdMetric_sq _ _ x y
theorem prodMetric_nonneg (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    0 ≤ prodMetric x y := ell2ProdMetric_nonneg _ _ x y
theorem prodMetric_le_one (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y ≤ 1 := by
  rw [prodMetric_def, ell2ProdMetric_def, div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
  have hm := normAngularDist_mem_Icc x.1 y.1
  exact Real.sqrt_le_sqrt (by
    nlinarith [hm.1, hm.2, InformationTheory.finiteJSDistBase2_nonneg x.2 y.2,
      InformationTheory.finiteJSDistBase2_le_one x.2 y.2])
theorem prodMetric_mem_Icc (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y ∈ Set.Icc (0 : ℝ) 1 := ⟨prodMetric_nonneg x y, prodMetric_le_one x y⟩
theorem prodMetric_comm (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y = prodMetric y x :=
  ell2ProdMetric_comm isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2 x y
@[simp, grind =]
theorem prodMetric_self (x : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x x = 0 :=
  ell2ProdMetric_self isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2 x
@[simp]
theorem prodMetric_eq_zero_iff (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x y = 0 ↔ x = y :=
  ell2ProdMetric_eq_zero_iff isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2 x y
theorem prodMetric_triangle (x y z : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    prodMetric x z ≤ prodMetric x y + prodMetric y z :=
  (isRealMetric_ell2ProdMetric isRealMetric_normAngularDist
    isRealMetric_finiteJSDistBase2).triangle x y z

theorem continuous_prodMetric :
    Continuous (fun xy : (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ×
        (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) ↦
      prodMetric xy.1 xy.2) := by
  let X := Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι
  have h1 : Continuous (fun xy : X × X ↦ angularDist xy.1.1 xy.2.1 / Real.pi) :=
    ((continuous_angularDist (E := E)).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).div_const Real.pi
  have h2 : Continuous (fun xy : X × X ↦ InformationTheory.finiteJSDistBase2 xy.1.2 xy.2.2) :=
    (continuous_finiteJSDistBase2 (ι := ι)).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  exact (((h1.pow 2).add (h2.pow 2)).sqrt.div_const √2).congr fun xy ↦ by
    rw [prodMetric_def, ell2ProdMetric_def, normAngularDist_def]
    simp only [Pi.add_apply, Pi.pow_apply]

/-- **Theorem `thm:metric-gm`**: `prodMetric` is a proper real metric on
$\mathbb{S} \times \Delta_\iota$. -/
theorem isRealMetric_prodMetric : IsRealMetric (prodMetric (E := E) (ι := ι)) :=
  isRealMetric_ell2ProdMetric isRealMetric_normAngularDist isRealMetric_finiteJSDistBase2

/-- Explicit `MetricSpace` structure on $\mathbb{S} \times \Delta_\iota$ induced by
`prodMetric` (kept as an explicit `def` to avoid colliding with Mathlib's product `MetricSpace`).
-/
@[instance_reducible]
def prodMetricSpace :
    MetricSpace (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :=
  let _ : PseudoMetricSpace (Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :=
    { dist := prodMetric, dist_self := prodMetric_self, dist_comm := prodMetric_comm,
      dist_triangle := prodMetric_triangle }
  MetricSpace.mk fun h ↦ (prodMetric_eq_zero_iff _ _).mp h

theorem prodMetricSpace_dist (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    @dist _ (prodMetricSpace (E := E) (ι := ι)).toDist x y = prodMetric x y := (rfl)

section DocMetric

variable {Doc : Type*} (repr : Doc → Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι)

/-- Footnote 1 of Theorem `thm:metric-gm`: pulled back to a document collection `Doc` along
`repr`, `docProdMetric` is a pseudometric vanishing iff representations agree. -/
def docProdMetric (i j : Doc) : ℝ := prodMetric (repr i) (repr j)

theorem docProdMetric_def (i j : Doc) : docProdMetric repr i j = prodMetric (repr i) (repr j) :=
  (rfl)
theorem docProdMetric_nonneg (i j : Doc) : 0 ≤ docProdMetric repr i j := prodMetric_nonneg _ _
@[simp] theorem docProdMetric_self (i : Doc) : docProdMetric repr i i = 0 := prodMetric_self _
theorem docProdMetric_comm (i j : Doc) : docProdMetric repr i j = docProdMetric repr j i :=
  prodMetric_comm _ _
theorem docProdMetric_triangle (i j k : Doc) :
    docProdMetric repr i k ≤ docProdMetric repr i j + docProdMetric repr j k :=
  prodMetric_triangle _ _ _
theorem docProdMetric_eq_zero_iff (i j : Doc) : docProdMetric repr i j = 0 ↔ repr i = repr j :=
  prodMetric_eq_zero_iff _ _

end DocMetric

/-- Exact relation between the Quad combinator and the product metric:
$C_{\mathrm{Quad}}(A, T) = 1 - d_\times^2$. -/
theorem coherenceQuad_eq_one_sub_prodMetric_sq
    (x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι) :
    coherenceQuad (angularSim x.1 y.1) (topicSim x.2 y.2) = 1 - prodMetric x y ^ 2 := by
  rw [coherenceQuad_def, angularSim_eq_one_sub_normAngularDist, topicSim_def, prodMetric_sq]; ring

/-- **Theorem `thm:metric-gm` (separate monotonicity)**: `compositeCoherence` is antitone in
each component distance `angularDist` and `finiteJSDistBase2`. -/
theorem compositeCoherence_antitone_dists {u₁ u₂ u₁' u₂' : Metric.sphere (0 : E) 1}
    {p₁ p₂ p₁' p₂' : InformationTheory.ProbSimplex ι}
    (hu : angularDist u₁ u₂ ≤ angularDist u₁' u₂')
    (hp : InformationTheory.finiteJSDistBase2 p₁ p₂ ≤
      InformationTheory.finiteJSDistBase2 p₁' p₂') :
    compositeCoherence u₁' u₂' p₁' p₂' ≤ compositeCoherence u₁ u₂ p₁ p₂ := by
  rw [compositeCoherence_def, compositeCoherence_def, coherenceGM_def, coherenceGM_def]
  have hA : angularSim u₁' u₂' ≤ angularSim u₁ u₂ := by
    rw [angularSim_def, angularSim_def]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hu Real.pi_pos.le) 1
  have hT : topicSim p₁' p₂' ≤ topicSim p₁ p₂ := by rw [topicSim_def, topicSim_def]; linarith
  exact Real.sqrt_le_sqrt (mul_le_mul hA hT (topicSim_mem_Icc p₁' p₂').1
    (le_trans (angularSim_mem_Icc u₁' u₂').1 hA))

theorem compositeCoherence_strict_antitone_left
    {u₁ u₂ u₁' u₂' : Metric.sphere (0 : E) 1} {p₁ p₂ : InformationTheory.ProbSimplex ι}
    (hu : angularDist u₁ u₂ < angularDist u₁' u₂')
    (hp : InformationTheory.finiteJSDistBase2 p₁ p₂ < 1) :
    compositeCoherence u₁' u₂' p₁ p₂ < compositeCoherence u₁ u₂ p₁ p₂ := by
  rw [compositeCoherence_def, compositeCoherence_def, coherenceGM_def, coherenceGM_def]
  have hA : angularSim u₁' u₂' < angularSim u₁ u₂ := by
    rw [angularSim_def, angularSim_def]
    exact sub_lt_sub_left (div_lt_div_of_pos_right hu Real.pi_pos) 1
  have hTpos : 0 < topicSim p₁ p₂ := by rw [topicSim_def]; linarith
  exact Real.sqrt_lt_sqrt (mul_nonneg (angularSim_mem_Icc u₁' u₂').1 hTpos.le)
    (mul_lt_mul_of_pos_right hA hTpos)

theorem compositeCoherence_strict_antitone_right
    {u₁ u₂ : Metric.sphere (0 : E) 1} {p₁ p₂ p₁' p₂' : InformationTheory.ProbSimplex ι}
    (hu : angularDist u₁ u₂ < Real.pi)
    (hp : InformationTheory.finiteJSDistBase2 p₁ p₂ <
      InformationTheory.finiteJSDistBase2 p₁' p₂') :
    compositeCoherence u₁ u₂ p₁' p₂' < compositeCoherence u₁ u₂ p₁ p₂ := by
  rw [compositeCoherence_def, compositeCoherence_def, coherenceGM_def, coherenceGM_def]
  have hApos : 0 < angularSim u₁ u₂ := by
    rw [angularSim_def, sub_pos, div_lt_one Real.pi_pos]; exact hu
  have hT : topicSim p₁' p₂' < topicSim p₁ p₂ := by rw [topicSim_def, topicSim_def]; linarith
  exact Real.sqrt_lt_sqrt (mul_nonneg hApos.le (topicSim_mem_Icc p₁' p₂').1)
    (mul_lt_mul_of_pos_left hT hApos)

private def greatCirclePt (e₀ e₁ : E) (θ : ℝ) : E := Real.cos θ • e₀ + Real.sin θ • e₁

private lemma greatCirclePt_mem_sphere {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (horth : ⟪e₀, e₁⟫_ℝ = 0) (θ : ℝ) : greatCirclePt e₀ e₁ θ ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖greatCirclePt e₀ e₁ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [greatCirclePt, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    rw [h00, h11, horth, h10]; linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (greatCirclePt e₀ e₁ θ)]

private lemma angularDist_greatCirclePt {e₀ e₁ : E} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (horth : ⟪e₀, e₁⟫_ℝ = 0) {θ : ℝ} (hlo : 0 ≤ θ) (hhi : θ ≤ Real.pi) :
    angularDist ⟨greatCirclePt e₀ e₁ 0, greatCirclePt_mem_sphere he₀ he₁ horth 0⟩
      ⟨greatCirclePt e₀ e₁ θ, greatCirclePt_mem_sphere he₀ he₁ horth θ⟩ = θ := by
  rw [angularDist_def, Metric.sphericalDist_def]
  change Real.arccos ⟪greatCirclePt e₀ e₁ 0, greatCirclePt e₀ e₁ θ⟫_ℝ = θ
  have hin : ⟪greatCirclePt e₀ e₁ 0, greatCirclePt e₀ e₁ θ⟫_ℝ = Real.cos θ := by
    simp only [greatCirclePt, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow, horth]
    ring
  rw [hin, Real.arccos_cos hlo hhi]

/-- **Theorem `thm:metric-gm` (non-functionality and non-monotonicity in `prodMetric`)**: whenever
$\dim E \ge 2$ and $|\iota| \ge 2$, there exist pairs in $\mathbb{S} \times \Delta_\iota^\circ$
with equal `prodMetric` distance and strictly different `compositeCoherence`. -/
theorem exists_open_sphereSimplex_equal_prodMetric_ne_compositeCoherence
    (hE : 2 ≤ Module.finrank ℝ E) (hι : 2 ≤ Fintype.card ι) :
    ∃ x₁ x₂ y₁ y₂ : Metric.sphere (0 : E) 1 × InformationTheory.OpenProbSimplex ι,
      prodMetric (x₁.1, x₁.2.1) (x₂.1, x₂.2.1) = prodMetric (y₁.1, y₁.2.1) (y₂.1, y₂.2.1) ∧
        compositeCoherence y₁.1 y₂.1 y₁.2.1 y₂.2.1 <
          compositeCoherence x₁.1 x₂.1 x₁.2.1 x₂.2.1 := by
  let _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let B := stdOrthonormalBasis ℝ E
  let e₀ : E := B ⟨0, by omega⟩; let e₁ : E := B ⟨1, by omega⟩
  have he₀ : ‖e₀‖ = 1 := B.orthonormal.1 _; have he₁ : ‖e₁‖ = 1 := B.orthonormal.1 _
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := B.orthonormal.2 (by simp [Fin.ext_iff])
  have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, i₁, hi_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  classical
  let r₀ : InformationTheory.OpenProbSimplex ι := InformationTheory.OpenProbSimplex.ofFun
    (fun _ ↦ 1 / (Fintype.card ι : ℝ)) (fun _ ↦ one_div_pos.mpr hK_pos)
    (by simp [Finset.sum_const, nsmul_eq_mul, hK_pos.ne'])
  let w₁ : ι → ℝ := fun i ↦ if i = i₀ then 1 / (2 * (Fintype.card ι : ℝ))
    else if i = i₁ then 3 / (2 * (Fintype.card ι : ℝ)) else 1 / (Fintype.card ι : ℝ)
  have hw₁_sum : ∑ i : ι, w₁ i = 1 := by
    have hsp (i : ι) : w₁ i = 1 / (Fintype.card ι : ℝ) +
        ((if i = i₁ then 1 / (2 * (Fintype.card ι : ℝ)) else 0) -
          (if i = i₀ then 1 / (2 * (Fintype.card ι : ℝ)) else 0)) := by
      dsimp [w₁]; split_ifs with h0 h1
      · exact absurd (h0.symm.trans h1) hi_ne
      all_goals ring
    simp only [hsp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sub_self, add_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hK_pos.ne']
  let r₁ : InformationTheory.OpenProbSimplex ι := InformationTheory.OpenProbSimplex.ofFun w₁
    (fun i ↦ by dsimp [w₁]; split_ifs <;> positivity) hw₁_sum
  have hr_ne : r₀.1 ≠ r₁.1 := fun h ↦ by
    have h0 := congrArg (fun p : InformationTheory.ProbSimplex ι ↦ p.weights i₀) h
    simp only [r₀, r₁, InformationTheory.OpenProbSimplex.ofFun_weights, w₁, ↓reduceIte] at h0
    field_simp [hK_pos.ne'] at h0; linarith
  let s₀ : ℝ := InformationTheory.finiteJSDistBase2 r₀.1 r₁.1
  have hs₀_pos : 0 < s₀ := (InformationTheory.finiteJSDistBase2_nonneg r₀.1 r₁.1).lt_of_ne'
    (mt (InformationTheory.finiteJSDistBase2_eq_zero_iff r₀.1 r₁.1).mp hr_ne)
  let s : ℝ := min s₀ (1 / 2)
  have hs_pos : 0 < s := lt_min hs₀_pos (by norm_num)
  let f : ℝ → ℝ := fun t ↦ InformationTheory.finiteJSDistBase2 r₀.1 (simplexSeg r₀.1 r₁.1 t)
  have hf_cont : Continuous f := (continuous_finiteJSDistBase2 (ι := ι)).comp
    (continuous_const.prodMk (continuous_simplexSeg r₀.1 r₁.1))
  have hf01 : f 0 = 0 ∧ f 1 = s₀ := ⟨by simp [f, simplexSeg_zero], by simp [f, simplexSeg_one, s₀]⟩
  have hsqrt2_gt1 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_pos : 0 < s / √2 := div_pos hs_pos (Real.sqrt_pos.mpr zero_lt_two)
  obtain ⟨tA, htA_mem, htA⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
    (by rw [hf01.1, hf01.2]; exact ⟨hs_pos.le, min_le_left _ _⟩)
  obtain ⟨tB, htB_mem, htB⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
    (by rw [hf01.1, hf01.2]
        exact ⟨hs2_pos.le, (div_lt_self hs_pos hsqrt2_gt1).le.trans (min_le_left _ _)⟩)
  have hseg_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
      0 < (simplexSeg r₀.1 r₁.1 t).weights i := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [simplexSeg_one]; exact r₁.2 i
    · exact simplexSeg_pos_of_left r₀.2 r₁.1 ht.1 ht1 i
  let rA : InformationTheory.OpenProbSimplex ι := ⟨simplexSeg r₀.1 r₁.1 tA, hseg_pos htA_mem⟩
  let rB : InformationTheory.OpenProbSimplex ι := ⟨simplexSeg r₀.1 r₁.1 tB, hseg_pos htB_mem⟩
  let u₀ : Metric.sphere (0 : E) 1 :=
    ⟨greatCirclePt e₀ e₁ 0, greatCirclePt_mem_sphere he₀ he₁ horth 0⟩
  let u₁ : Metric.sphere (0 : E) 1 := ⟨greatCirclePt e₀ e₁ (Real.pi * (s / √2)),
    greatCirclePt_mem_sphere he₀ he₁ horth (Real.pi * (s / √2))⟩
  have hu_norm : normAngularDist u₀ u₁ = s / √2 := by
    rw [normAngularDist_def, angularDist_greatCirclePt he₀ he₁ horth
      (mul_nonneg Real.pi_pos.le hs2_pos.le)
      (mul_le_of_le_one_right Real.pi_pos.le ((div_lt_self hs_pos hsqrt2_gt1).le.trans
        ((min_le_right _ _).trans (by norm_num)))), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  refine ⟨(u₀, r₀), (u₀, rA), (u₀, r₀), (u₁, rB), ?_, ?_⟩
  · rw [prodMetric_def, prodMetric_def, ell2ProdMetric_def, ell2ProdMetric_def]
    simp only [normAngularDist_self, hu_norm]
    rw [show InformationTheory.finiteJSDistBase2 r₀.1 rA.1 = s from htA,
      show InformationTheory.finiteJSDistBase2 r₀.1 rB.1 = s / √2 from htB,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq hs_pos.le,
      show (s / √2) ^ 2 + (s / √2) ^ 2 = s ^ 2 by rw [div_pow, Real.sq_sqrt zero_le_two]; ring,
      Real.sqrt_sq hs_pos.le]
  · have hCx : compositeCoherence u₀ u₀ r₀.1 rA.1 = √(1 - s) := by
      rw [compositeCoherence_def, coherenceGM_def, angularSim_self, one_mul, topicSim_def,
        show InformationTheory.finiteJSDistBase2 r₀.1 rA.1 = s from htA]
    have hCy : compositeCoherence u₀ u₁ r₀.1 rB.1 = 1 - s / √2 := by
      rw [compositeCoherence_def, coherenceGM_def, angularSim_eq_one_sub_normAngularDist, hu_norm,
        topicSim_def, show InformationTheory.finiteJSDistBase2 r₀.1 rB.1 = s / √2 from htB,
        ← sq, Real.sqrt_sq (by linarith [div_lt_self hs_pos hsqrt2_gt1, min_le_right s₀ (1 / 2)])]
    rw [hCx, hCy, Real.lt_sqrt
      (by linarith [div_lt_self hs_pos hsqrt2_gt1, min_le_right s₀ (1 / 2)])]
    have hsqrt2_gt : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : (2 : ℝ) / √2 = √2 := by
      rw [div_eq_iff (Real.sqrt_pos.mpr zero_lt_two).ne', Real.mul_self_sqrt zero_le_two]
    have hsq_rhs : (1 - s / √2) ^ 2 = 1 - √2 * s + s ^ 2 / 2 := by
      rw [sub_sq, div_pow, Real.sq_sqrt zero_le_two,
        show 2 * 1 * (s / √2) = (2 / √2) * s by ring, hdiv]
      ring
    rw [hsq_rhs]; nlinarith [show (0 : ℝ) < √2 - 1 - s / 2 by linarith [min_le_right s₀ (1 / 2)]]

theorem compositeCoherence_not_function_of_prodMetric
    (hE : 2 ≤ Module.finrank ℝ E) (hι : 2 ≤ Fintype.card ι) :
    ¬ ∃ f : ℝ → ℝ, ∀ x y : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι,
      compositeCoherence x.1 y.1 x.2 y.2 = f (prodMetric x y) := by
  rintro ⟨f, hf⟩
  obtain ⟨x₁, x₂, y₁, y₂, hprod, hlt⟩ :=
    exists_open_sphereSimplex_equal_prodMetric_ne_compositeCoherence (E := E) (ι := ι) hE hι
  have hx := hf (x₁.1, x₁.2.1) (x₂.1, x₂.2.1); have hy := hf (y₁.1, y₁.2.1) (y₂.1, y₂.2.1)
  rw [hprod] at hx; linarith

theorem compositeCoherence_not_antitone_prodMetric
    (hE : 2 ≤ Module.finrank ℝ E) (hι : 2 ≤ Fintype.card ι) :
    ¬ ∀ x₁ x₂ y₁ y₂ : Metric.sphere (0 : E) 1 × InformationTheory.ProbSimplex ι,
      prodMetric x₁ x₂ ≤ prodMetric y₁ y₂ →
        compositeCoherence y₁.1 y₂.1 y₁.2 y₂.2 ≤ compositeCoherence x₁.1 x₂.1 x₁.2 x₂.2 := by
  intro hanti
  obtain ⟨x₁, x₂, y₁, y₂, hprod, hlt⟩ :=
    exists_open_sphereSimplex_equal_prodMetric_ne_compositeCoherence (E := E) (ι := ι) hE hι
  linarith [hanti (y₁.1, y₁.2.1) (y₂.1, y₂.2.1) (x₁.1, x₁.2.1) (x₂.1, x₂.2.1) hprod.ge]

end ConcreteProductMetric

end ProductMetric

/-! ### Section 2: Exact Product Cost Decomposition and Cost Function (`thm:geodesic`) -/

section ProductCostDecomposition

/-- Scalar cost function $h(x) = -\log(1 - x)$ on $[0, 1)$. -/
def coherenceCostFun (x : ℝ) : ℝ := -Real.log (1 - x)

theorem coherenceCostFun_def (x : ℝ) : coherenceCostFun x = -Real.log (1 - x) := (rfl)
@[simp] theorem coherenceCostFun_zero : coherenceCostFun 0 = 0 := by simp [coherenceCostFun_def]

theorem coherenceCostFun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ coherenceCostFun x := by
  rw [coherenceCostFun_def, neg_nonneg]
  exact Real.log_nonpos (sub_nonneg.mpr hx1.le) (by linarith)

theorem strictMonoOn_coherenceCostFun : StrictMonoOn coherenceCostFun (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [coherenceCostFun_def, coherenceCostFun_def, neg_lt_neg_iff]
  exact Real.log_lt_log (sub_pos.mpr hy.2) (by linarith)

theorem strictConvexOn_coherenceCostFun :
    StrictConvexOn ℝ (Set.Ico (0 : ℝ) 1) coherenceCostFun := by
  refine ⟨convex_Ico (0 : ℝ) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog := _root_.strictConcaveOn_log_Ioi.2
    (show (1 - x) ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr hx.2)
    (show (1 - y) ∈ Set.Ioi (0 : ℝ) from sub_pos.mpr hy.2) (fun h ↦ hxy (by linarith)) ha hb hab
  have haff : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  rw [haff] at hlog; simp only [coherenceCostFun_def, smul_eq_mul] at hlog ⊢; linarith

theorem convexOn_coherenceCostFun : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) coherenceCostFun :=
  strictConvexOn_coherenceCostFun.convexOn

section ExactDecomp

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Positivity characterization for `compositeCoherence`:
$C > 0 \iff d_{\mathrm{ang}}(u_1, u_2) < \pi \wedge d_{\mathrm{JS}, 2}(p_1, p_2) < 1$. -/
theorem compositeCoherence_pos_iff (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    0 < compositeCoherence u₁ u₂ p₁ p₂ ↔
      angularDist u₁ u₂ < Real.pi ∧ InformationTheory.finiteJSDistBase2 p₁ p₂ < 1 := by
  have hA0 := (angularSim_mem_Icc u₁ u₂).1; have hT0 := (topicSim_mem_Icc p₁ p₂).1
  have hA_pos : 0 < angularSim u₁ u₂ ↔ angularDist u₁ u₂ < Real.pi := by
    rw [angularSim_def, sub_pos, div_lt_one Real.pi_pos]
  have hT_pos : 0 < topicSim p₁ p₂ ↔ InformationTheory.finiteJSDistBase2 p₁ p₂ < 1 := by
    rw [topicSim_def, sub_pos]
  rw [compositeCoherence_def, coherenceGM_def, Real.sqrt_pos, ← hA_pos, ← hT_pos]
  exact ⟨fun h ↦ ⟨lt_of_le_of_ne hA0 (fun h0 ↦ by simp [← h0] at h),
      lt_of_le_of_ne hT0 (fun h0 ↦ by simp [← h0] at h)⟩, fun h ↦ mul_pos h.1 h.2⟩

/-- **Proposition `thm:geodesic` (Eq. `eq:exact-decomp`)**: whenever $d_{\mathrm{ang}} < \pi$ and
$d_{\mathrm{JS}, 2} < 1$,
$-\log C = \frac{1}{2} h(d_{\mathrm{ang}}/\pi) + \frac{1}{2} h(d_{\mathrm{JS}, 2})$. -/
theorem neg_log_compositeCoherence_eq {u₁ u₂ : Metric.sphere (0 : E) 1}
    {p₁ p₂ : InformationTheory.ProbSimplex ι} (hu : angularDist u₁ u₂ < Real.pi)
    (hp : InformationTheory.finiteJSDistBase2 p₁ p₂ < 1) :
    -Real.log (compositeCoherence u₁ u₂ p₁ p₂) =
      (1 / 2) * coherenceCostFun (normAngularDist u₁ u₂) +
        (1 / 2) * coherenceCostFun (InformationTheory.finiteJSDistBase2 p₁ p₂) := by
  have hA : angularSim u₁ u₂ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by rw [angularSim_def, sub_pos, div_lt_one Real.pi_pos]; exact hu,
      (angularSim_mem_Icc u₁ u₂).2⟩
  have hT : topicSim p₁ p₂ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by rw [topicSim_def, sub_pos]; exact hp, (topicSim_mem_Icc p₁ p₂).2⟩
  rw [compositeCoherence_def, neg_log_coherenceGM hA hT, coherenceCostFun_def,
    coherenceCostFun_def, ← angularSim_eq_one_sub_normAngularDist, ← topicSim_def]
  ring

end ExactDecomp

end ProductCostDecomposition

/-! ### Section 3: Fisher–Rao Substitution and Infinitesimal Expansion (`rem:fisher-connection`,
`rem:infinitesimal`) -/

section FisherSubstitutionAndInfinitesimal

section FisherApproxJSDist

variable {ι : Type*} [Fintype ι]

/-- Fisher–Rao substitution $d_{\mathrm{FR}}(p, q) / \sqrt{2 \ln 2}$ for the base-2
Jensen–Shannon distance (Eq. `eq:fisher-substitution`). -/
def fisherApproxJSDist (p q : InformationTheory.ProbSimplex ι) : ℝ :=
  InformationTheory.bhattacharyyaAngle p q / √(2 * Real.log 2)

theorem fisherApproxJSDist_def (p q : InformationTheory.ProbSimplex ι) :
    fisherApproxJSDist p q = InformationTheory.bhattacharyyaAngle p q / √(2 * Real.log 2) := (rfl)
theorem fisherApproxJSDist_nonneg (p q : InformationTheory.ProbSimplex ι) :
    0 ≤ fisherApproxJSDist p q :=
  div_nonneg (InformationTheory.bhattacharyyaAngle_nonneg p q) (Real.sqrt_nonneg _)
theorem fisherApproxJSDist_lt_one_iff (p q : InformationTheory.ProbSimplex ι) :
    fisherApproxJSDist p q < 1 ↔ InformationTheory.bhattacharyyaAngle p q < √(2 * Real.log 2) :=
  div_lt_one (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two)))

theorem sqrt_two_mul_log_two_lt_pi_div_two : √(2 * Real.log 2) < Real.pi / 2 := by
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlt1 : √(2 * Real.log 2) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  linarith [Real.pi_gt_three]

/-- Non-triviality of $d_{\mathrm{FR}} / \sqrt{2\ln 2} < 1$ on $\Delta_2^\circ$. -/
theorem exists_open_simplex_fisherApproxJSDist_ge_one :
    ∃ p q : InformationTheory.OpenProbSimplex (Fin 2),
      1 ≤ fisherApproxJSDist p.toProbSimplex q.toProbSimplex := by
  let p : InformationTheory.OpenProbSimplex (Fin 2) :=
    InformationTheory.OpenProbSimplex.ofFun ![1 / 100, 99 / 100]
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) (by simp [Fin.sum_univ_two]; norm_num)
  let q : InformationTheory.OpenProbSimplex (Fin 2) :=
    InformationTheory.OpenProbSimplex.ofFun ![99 / 100, 1 / 100]
      (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩) (by simp [Fin.sum_univ_two]; norm_num)
  refine ⟨p, q, ?_⟩
  have hBC_lt :
      InformationTheory.simplexBhattacharyya p.toProbSimplex q.toProbSimplex < 1 / 4 := by
    rw [InformationTheory.simplexBhattacharyya_def, Fin.sum_univ_two]
    simp only [p, q, InformationTheory.OpenProbSimplex.ofFun_weights, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [show √(99 / 10000 : ℝ) < 1 / 10 from by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin_gt : (1 / 4 : ℝ) < Real.cos (6 / 5) := by
    rw [← Real.sin_pi_div_two_sub]
    have hsin_mono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : 3 / 10 ≤ Real.pi / 2 - 6 / 5)
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 3 / 10)]
  have h65_lt :
      6 / 5 < InformationTheory.bhattacharyyaAngle p.toProbSimplex q.toProbSimplex := by
    rw [InformationTheory.bhattacharyyaAngle_def,
      ← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 6 / 5) (by linarith)]
    exact Real.arccos_lt_arccos
      (by linarith [InformationTheory.simplexBhattacharyya_nonneg p.toProbSimplex q.toProbSimplex])
      (lt_trans hBC_lt hsin_gt) (Real.cos_le_one _)
  have hsqrt_lt : √(2 * Real.log 2) < 6 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.log_two_lt_d9]
  rw [fisherApproxJSDist_def, one_le_div
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos one_lt_two)))]
  exact (lt_trans hsqrt_lt h65_lt).le

end FisherApproxJSDist

section FisherSubstCost

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Right-hand side of Eq. `eq:fisher-substitution`:
$\frac{1}{2} h(d_{\mathrm{ang}}/\pi) + \frac{1}{2} h(d_{\mathrm{FR}}/\sqrt{2\ln 2})$. -/
def fisherSubstCost (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) : ℝ :=
  (1 / 2) * coherenceCostFun (normAngularDist u₁ u₂) +
    (1 / 2) * coherenceCostFun (fisherApproxJSDist p₁ p₂)

theorem fisherSubstCost_def (u₁ u₂ : Metric.sphere (0 : E) 1)
    (p₁ p₂ : InformationTheory.ProbSimplex ι) :
    fisherSubstCost u₁ u₂ p₁ p₂ = (1 / 2) * coherenceCostFun (normAngularDist u₁ u₂) +
      (1 / 2) * coherenceCostFun (fisherApproxJSDist p₁ p₂) := (rfl)

/-- Pointwise upper bound: wherever $d_{\mathrm{FR}} / \sqrt{2\ln 2} < 1$ and
$d_{\mathrm{ang}} < \pi$, $-\log C \le \mathrm{fisherSubstCost}$. -/
theorem neg_log_compositeCoherence_le_fisherSubstCost
    {u₁ u₂ : Metric.sphere (0 : E) 1} {p₁ p₂ : InformationTheory.ProbSimplex ι}
    (hu : angularDist u₁ u₂ < Real.pi) (hp : fisherApproxJSDist p₁ p₂ < 1) :
    -Real.log (compositeCoherence u₁ u₂ p₁ p₂) ≤ fisherSubstCost u₁ u₂ p₁ p₂ := by
  have hle : InformationTheory.finiteJSDistBase2 p₁ p₂ ≤ fisherApproxJSDist p₁ p₂ := by
    rw [fisherApproxJSDist_def]
    exact finiteJSDistBase2_le_bhattacharyyaAngle_div_sqrt_two_log_two p₁ p₂
  have hp_lt : InformationTheory.finiteJSDistBase2 p₁ p₂ < 1 := lt_of_le_of_lt hle hp
  rw [neg_log_compositeCoherence_eq hu hp_lt, fisherSubstCost_def]
  have hmono := strictMonoOn_coherenceCostFun.monotoneOn
    ⟨InformationTheory.finiteJSDistBase2_nonneg p₁ p₂, hp_lt⟩
    ⟨fisherApproxJSDist_nonneg p₁ p₂, hp⟩ hle
  linarith

private lemma abs_coherenceCostFun_sub_le {a b : ℝ} (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2) :
    |coherenceCostFun a - coherenceCostFun b| ≤ 2 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have h1a : 0 < 1 - a := by linarith
  have hdiv : Real.log ((1 - a) / (1 - b)) ≤ (1 - a) / (1 - b) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1a (by linarith))
  rw [Real.log_div h1a.ne' (by linarith)] at hdiv
  have hpos := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith : 1 - b ≤ 1 - a))
  have hbd : (1 - a) / (1 - b) - 1 ≤ 2 * (b - a) :=
    calc (1 - a) / (1 - b) - 1 = (b - a) / (1 - b) := by
          field_simp [(by linarith : 1 - b ≠ 0)]; ring
      _ ≤ (b - a) / (1 / 2) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by norm_num) (by linarith)
      _ = 2 * (b - a) := by ring
  simp only [coherenceCostFun_def]
  rw [show |-Real.log (1 - a) - -Real.log (1 - b)| = |Real.log (1 - a) - Real.log (1 - b)|
      by rw [← abs_neg]; ring_nf, abs_of_nonneg hpos, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

/-- **Remark `rem:fisher-connection`**: along any affine curve $q(t) = p + t v$ from an interior
point $p \in \Delta_\iota^\circ$, substituting $d_{\mathrm{JS}, 2} \to d_{\mathrm{FR}} /
\sqrt{2\ln 2}$ inside $-\log C$ commits an $O(t^3)$ error as $t \to 0$. -/
theorem isBigO_neg_log_compositeCoherence_sub_fisherSubstCost
    {u₁ u₂ : ℝ → Metric.sphere (0 : E) 1}
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), angularDist (u₁ t) (u₂ t) < Real.pi)
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ -Real.log (compositeCoherence (u₁ t) (u₂ t) p (q t)) -
        fisherSubstCost (u₁ t) (u₂ t) p (q t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  have hq0 : q 0 = p :=
    Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using hq.self_of_nhds i)
  have hq_cont : ContinuousAt q 0 := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuousAt_iff,
      continuousAt_pi]
    exact fun i ↦
      (ContinuousAt.add continuousAt_const (continuousAt_id.mul continuousAt_const)).congr
        (hq.mono fun t hqt ↦ (hqt i).symm)
  have hev_jsd : ∀ᶠ t in 𝓝 (0 : ℝ), InformationTheory.finiteJSDistBase2 p (q t) ≤ 1 / 2 :=
    (((continuous_finiteJSDistBase2 (ι := ι)).comp
      (continuous_const.prodMk continuous_id)).continuousAt.comp hq_cont).eventually
      (Iic_mem_nhds (by simp [hq0]))
  have hev_fr : ∀ᶠ t in 𝓝 (0 : ℝ), fisherApproxJSDist p (q t) ≤ 1 / 2 :=
    (((InformationTheory.continuous_bhattacharyyaAngle (ι := ι)).div_const
      √(2 * Real.log 2) |>.comp (continuous_const.prodMk continuous_id)).continuousAt.comp
      hq_cont).eventually (Iic_mem_nhds (by
        dsimp only [Function.comp_apply, id_eq]
        rw [hq0, InformationTheory.bhattacharyyaAngle_self, zero_div]; norm_num))
  obtain ⟨C, hC⟩ := (InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_pow_three hp hq).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hu, hev_jsd, hev_fr, hC] with t hut hjsd_t hfr_t hCt
  rw [neg_log_compositeCoherence_eq hut (by linarith), fisherSubstCost_def,
    show ((1 / 2) * coherenceCostFun (normAngularDist (u₁ t) (u₂ t)) +
        (1 / 2) * coherenceCostFun (InformationTheory.finiteJSDistBase2 p (q t))) -
      ((1 / 2) * coherenceCostFun (normAngularDist (u₁ t) (u₂ t)) +
        (1 / 2) * coherenceCostFun (fisherApproxJSDist p (q t))) =
      (1 / 2) * (coherenceCostFun (InformationTheory.finiteJSDistBase2 p (q t)) -
        coherenceCostFun (fisherApproxJSDist p (q t))) by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← InformationTheory.bhattacharyyaAngle_def,
    ← fisherApproxJSDist_def] at hCt
  linarith [abs_coherenceCostFun_sub_le hjsd_t hfr_t]

end FisherSubstCost

/-- **Scalar Taylor expansion for `coherenceCostFun`**:
$-\log(1 - x) - (x + x^2/2) = O(x^3)$ as $x \to 0$. -/
theorem isBigO_coherenceCostFun_sub_quadratic :
    (fun x : ℝ ↦ coherenceCostFun x - (x + x ^ 2 / 2)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ 3) := by
  let g : ℝ → ℝ := fun x ↦ coherenceCostFun x - (x + x ^ 2 / 2)
  have hg_deriv : ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (y ^ 2 / (1 - y)) y := by
    intro y hy
    have h1y : 1 - y ≠ 0 := by linarith [hy.1, hy.2]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by ring)
    have hlog : HasDerivAt coherenceCostFun (1 / (1 - y)) y :=
      (hd.log h1y).neg.congr_deriv (by ring)
    have hpoly := (hasDerivAt_id y).add (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))
    refine (hlog.sub hpoly).congr_deriv ?_; field_simp [h1y]; ring
  have hmvt {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ 1 / 2) (hab : a < b) :
      |g b - g a| ≤ 2 * max |a| |b| ^ 2 * |b - a| := by
    have hcont : ContinuousOn g (Set.Icc a b) := fun y hy ↦
      (hg_deriv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun y ↦ y ^ 2 / (1 - y)) hab hcont
      fun y hy ↦ hg_deriv y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hc_abs : |c| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hc.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hc.2]⟩
    have hslope_bd : c ^ 2 / (1 - c) ≤ 2 * max |a| |b| ^ 2 :=
      calc c ^ 2 / (1 - c) ≤ max |a| |b| ^ 2 / (1 / 2) :=
            div_le_div₀ (sq_nonneg _) (by rw [← sq_abs c]; nlinarith [abs_nonneg c])
              (by norm_num) (by linarith [hc.2])
        _ = 2 * max |a| |b| ^ 2 := by ring
    have hdiff : g b - g a = (c ^ 2 / (1 - c)) * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope; linarith
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg c) (by linarith [hc.2, hb]))]
    exact mul_le_mul_of_nonneg_right hslope_bd (abs_nonneg _)
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
    show |x| ^ 3 = x ^ 2 * |x| by rw [pow_succ, sq_abs]]
  have hg0 : g 0 = 0 := by simp [g]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have h := hmvt (by linarith [hx.1]) (by norm_num) hx_neg
    rw [hg0, zero_sub, abs_neg, abs_zero, zero_sub, abs_neg, max_eq_left (abs_nonneg x),
      sq_abs] at h; linarith
  · simp
  · have h := hmvt (by norm_num) (by linarith [hx.2]) hx_pos
    rw [hg0, sub_zero, abs_zero, sub_zero, max_eq_right (abs_nonneg x), sq_abs] at h; linarith

section ProductInfinitesimal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private lemma isBigO_comp_cube {β : Type*} {F : Filter β} {f ε : β → ℝ} (h : f =O[F] ε) :
    ((fun x : ℝ ↦ x ^ 3) ∘ f) =O[F] (fun b ↦ (ε b) ^ 3) := by
  have hpow := h.pow 3; rw [Asymptotics.isBigO_iff] at hpow ⊢
  simpa [Real.norm_eq_abs] using hpow

/-- **Remark `rem:infinitesimal` (Eq. `eq:geodesic-approx`, product Taylor form)**:
as $d_{\mathrm{ang}}/\pi, d_{\mathrm{JS}, 2} \to 0$ at rate $O(\epsilon)$,
$-\log C = \frac{1}{2}(d_1 + d_2) + \frac{1}{4}(d_1^2 + d_2^2) + O(\epsilon^3)$. -/
theorem isBigO_neg_log_compositeCoherence_taylor_prod {β : Type*} {F : Filter β}
    {ε : β → ℝ} {u₁ u₂ : β → Metric.sphere (0 : E) 1}
    {p₁ p₂ : β → InformationTheory.ProbSimplex ι}
    (h1_ten : Tendsto (fun b ↦ normAngularDist (u₁ b) (u₂ b)) F (𝓝 0))
    (h2_ten : Tendsto (fun b ↦ InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) F (𝓝 0))
    (h1_O : (fun b ↦ normAngularDist (u₁ b) (u₂ b)) =O[F] ε)
    (h2_O : (fun b ↦ InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) =O[F] ε) :
    (fun b ↦ -Real.log (compositeCoherence (u₁ b) (u₂ b) (p₁ b) (p₂ b)) -
        ((1 / 2) * (normAngularDist (u₁ b) (u₂ b) +
            InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) +
          (1 / 4) * (normAngularDist (u₁ b) (u₂ b) ^ 2 +
            InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b) ^ 2))) =O[F]
      (fun b ↦ (ε b) ^ 3) := by
  have hO1 := (isBigO_coherenceCostFun_sub_quadratic.comp_tendsto h1_ten).trans
    (isBigO_comp_cube h1_O)
  have hO2 := (isBigO_coherenceCostFun_sub_quadratic.comp_tendsto h2_ten).trans
    (isBigO_comp_cube h2_O)
  refine ((hO1.const_mul_left (1 / 2)).add (hO2.const_mul_left (1 / 2))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [h1_ten.eventually (Iio_mem_nhds zero_lt_one),
    h2_ten.eventually (Iio_mem_nhds zero_lt_one)] with b hb1 hb2
  have hu : angularDist (u₁ b) (u₂ b) < Real.pi := by
    rw [normAngularDist_def, div_lt_one Real.pi_pos] at hb1; exact hb1
  dsimp only [Function.comp_apply]; rw [neg_log_compositeCoherence_eq hu hb2]; ring

/-- **Remark `rem:infinitesimal` (product-metric form)**:
$-\log C = \frac{1}{2}(d_1 + d_2) + \frac{1}{2} d_\times^2 + O(\epsilon^3)$. -/
theorem isBigO_neg_log_compositeCoherence_taylor_prodMetric {β : Type*} {F : Filter β}
    {ε : β → ℝ} {u₁ u₂ : β → Metric.sphere (0 : E) 1}
    {p₁ p₂ : β → InformationTheory.ProbSimplex ι}
    (h1_ten : Tendsto (fun b ↦ normAngularDist (u₁ b) (u₂ b)) F (𝓝 0))
    (h2_ten : Tendsto (fun b ↦ InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) F (𝓝 0))
    (h1_O : (fun b ↦ normAngularDist (u₁ b) (u₂ b)) =O[F] ε)
    (h2_O : (fun b ↦ InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) =O[F] ε) :
    (fun b ↦ -Real.log (compositeCoherence (u₁ b) (u₂ b) (p₁ b) (p₂ b)) -
        ((1 / 2) * (normAngularDist (u₁ b) (u₂ b) +
            InformationTheory.finiteJSDistBase2 (p₁ b) (p₂ b)) +
          (1 / 2) * prodMetric (u₁ b, p₁ b) (u₂ b, p₂ b) ^ 2)) =O[F]
      (fun b ↦ (ε b) ^ 3) :=
  (isBigO_neg_log_compositeCoherence_taylor_prod h1_ten h2_ten h1_O h2_O).congr_left
    fun b ↦ by rw [prodMetric_sq]; ring

end ProductInfinitesimal

section OrderComparisonAffine

variable {ι : Type*} [Fintype ι]

/-- **Remark `rem:infinitesimal` (first-order entry of $d_{\mathrm{JS}, 2}$)**: along any
nontrivial affine perturbation $q(t) = p + t v$ ($v \ne 0$) from $p \in \Delta_\iota^\circ$,
$d_{\mathrm{JS}, 2}(p, q(t)) / |t|$ has a strictly positive limit as $t \to 0$. -/
theorem tendsto_finiteJSDistBase2_div_abs_pos_of_affine
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    (hv : v ≠ 0) {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) / |t|) (𝓝[≠] 0) (𝓝 L) := by
  have hq0 : q 0 = p :=
    Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ by simpa using hq.self_of_nhds i)
  have hqv (i : ι) : HasDerivAt (fun t : ℝ ↦ (q t).weights i) (v i) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p.weights i)).congr_of_eventuallyEq
      (hq.mono fun t hqt ↦ hqt i) |>.congr_deriv (by ring)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i : ι, v i ^ 2 / p.weights i := Finset.sum_pos'
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos (sq_pos_of_ne_zero hi₀) (hp i₀)⟩
  exact ⟨√((1 / (8 * Real.log 2)) * ∑ i : ι, v i ^ 2 / p.weights i),
    Real.sqrt_pos.mpr (mul_pos (one_div_pos.mpr
      (mul_pos (by norm_num) (Real.log_pos one_lt_two))) hsum_pos),
    InformationTheory.tendsto_finiteJSDistBase2_div_abs hp hq0 hqv⟩

/-- **Remark `rem:infinitesimal` (second-order entry of $\mathrm{JSD}_2$)**: along any affine
perturbation $q(t) = p + t v$ from $p \in \Delta_\iota^\circ$, $\mathrm{JSD}_2(p, q(t)) = O(t^2)$.
-/
theorem isBigO_finiteJSDBase2_sq_of_affine
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDBase2 p (q t)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
  (((InformationTheory.isBigO_finiteJSDBase2_sub_fisherRao_pow_three hp hq).trans
    (isBigO_pow_succ_nhds_zero 2)).add (Asymptotics.isBigO_const_mul_self
      ((1 / (8 * Real.log 2) : ℝ) * ∑ i : ι, v i ^ 2 / p.weights i)
      (fun t : ℝ ↦ t ^ 2) (𝓝 0))).congr_left fun t ↦ by ring

/-- **Remark `rem:infinitesimal` (fourth-order agreement of squared distances)**: substituting
$d_{\mathrm{JS}, 2} \to d_{\mathrm{FR}}/\sqrt{2\ln 2}$ inside the squared distance errs at
$O(t^4)$. -/
theorem isBigO_finiteJSDistBase2_sq_sub_fisherApproxJSDist_sq_pow_four
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) ^ 2 -
        fisherApproxJSDist p (q t) ^ 2) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 4) := by
  refine ((InformationTheory.isBigO_finiteJSD_sub_half_sq_arccos hp hq).const_mul_left
    (Real.log 2)⁻¹).congr_left fun t ↦ ?_
  rw [InformationTheory.sq_finiteJSDistBase2, InformationTheory.finiteJSDBase2_def,
    fisherApproxJSDist_def, InformationTheory.bhattacharyyaAngle_def, div_pow,
    Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)]
  field_simp [(Real.log_pos one_lt_two).ne']

theorem isBigO_finiteJSDistBase2_sq_sub_fisherApproxJSDist_sq_pow_three
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) ^ 2 -
        fisherApproxJSDist p (q t) ^ 2) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) :=
  (isBigO_finiteJSDistBase2_sq_sub_fisherApproxJSDist_sq_pow_four hp hq).trans
    (isBigO_pow_succ_nhds_zero 3)

theorem isBigO_finiteJSDistBase2_sub_fisherApproxJSDist_pow_three
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) -
        fisherApproxJSDist p (q t)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 3) := by
  simpa only [fisherApproxJSDist_def, InformationTheory.bhattacharyyaAngle_def] using
    InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_pow_three hp hq

theorem isBigO_finiteJSDistBase2_sub_fisherApproxJSDist_sq
    {p : InformationTheory.ProbSimplex ι} (hp : ∀ i : ι, 0 < p.weights i) {v : ι → ℝ}
    {q : ℝ → InformationTheory.ProbSimplex ι}
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, (q t).weights i = p.weights i + t * v i) :
    (fun t : ℝ ↦ InformationTheory.finiteJSDistBase2 p (q t) -
        fisherApproxJSDist p (q t)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  simpa only [fisherApproxJSDist_def, InformationTheory.bhattacharyyaAngle_def] using
    InformationTheory.isBigO_finiteJSDistBase2_sub_arccos_sq hp hq

end OrderComparisonAffine

end FisherSubstitutionAndInfinitesimal

/-! ### Section 4: Chentsov's Theorem and Local Fisher–Rao Compatibility (`thm:chentsov`,
`cor:canonical-topic`) -/

section ChentsovCompatibility

open InformationTheory

/-- **Theorem `thm:chentsov` (Chentsov's uniqueness theorem, statistical-family form)**. -/
theorem chentsov_uniqueness_paper (g : StatisticalMetricFamily)
    (hInv : IsCongruentMarkovInvariant g) (hSymm : IsSymmetricPosDefMetricFamily g)
    (hCont : IsContinuousMetricFamily g) :
    ∃! c : ℝ, 0 < c ∧
      ∀ (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n)) (u v : simplexTangent (Fin n)),
        g n p u v = c * fisherRaoInner p u v :=
  chentsov_uniqueness g hInv hSymm hCont

/-- **Theorem `thm:chentsov` (Riemannian bundle form)**. -/
theorem chentsov_uniqueness_riemannian_paper
    (g : ∀ k : ℕ, ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p))
    (hInv : ∀ (k m : ℕ) (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1)))
      (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
      (g m).inner (K.mapOpenSimplex p) (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u)
          (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) = (g k).inner p u v) :
    ∃! c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
        (g k).inner p u v = c * (fisherRaoRiemannianMetric k).inner p u v :=
  chentsov_uniqueness_riemannianMetric g hInv

theorem jsdBase2RiemannianMetric_inner_eq (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (jsdBase2RiemannianMetric k).inner p u v =
      (1 / (8 * Real.log 2)) * (fisherRaoRiemannianMetric k).inner p u v :=
  jsdBase2RiemannianMetric_inner k p u v

theorem sectionalCurvature_jsdBase2RiemannianMetric_eq (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    {u v : TangentSpace (𝓡 k) p} (huv : LinearIndependent ℝ ![u, v]) :
    (jsdBase2RiemannianMetric k).sectionalCurvature p u v = 2 * Real.log 2 ∧
      (jsdBase2RiemannianMetric k).sectionalCurvature p u v =
        (1 / (8 * Real.log 2))⁻¹ * (fisherRaoRiemannianMetric k).sectionalCurvature p u v := by
  have h1 := sectionalCurvature_jsdBase2RiemannianMetric k p huv
  refine ⟨h1, ?_⟩
  rw [h1, sectionalCurvature_fisherRaoRiemannianMetric k p huv]
  field_simp [(Real.log_pos one_lt_two).ne']; ring

theorem jsdBase2RiemannianMetric_markovCongruence_invariant {k m : ℕ}
    (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1))) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (jsdBase2RiemannianMetric m).inner (K.mapOpenSimplex p)
        (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u) (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) =
      (jsdBase2RiemannianMetric k).inner p u v :=
  jsdBase2RiemannianMetric_pullback_markovCongruence K p u v

/-- **Corollary `cor:canonical-topic` (Local Fisher–Rao compatibility)**:
$(8\ln 2)^{-1}$ metric proportionality, $2\ln 2$ curvature, Markov invariance, infinitesimal speed,
and mixed Hessian compatibility. -/
theorem local_fisher_rao_compatibility :
    (∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
      (jsdBase2RiemannianMetric k).inner p u v =
        (1 / (8 * Real.log 2)) * (fisherRaoRiemannianMetric k).inner p u v) ∧
    (∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
      LinearIndependent ℝ ![u, v] →
        (jsdBase2RiemannianMetric k).sectionalCurvature p u v = 2 * Real.log 2 ∧
          (jsdBase2RiemannianMetric k).sectionalCurvature p u v =
            (1 / (8 * Real.log 2))⁻¹ * (fisherRaoRiemannianMetric k).sectionalCurvature p u v) ∧
    (∀ (k m : ℕ) (K : MarkovCongruence (Fin (k + 1)) (Fin (m + 1)))
        (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p),
      (jsdBase2RiemannianMetric m).inner (K.mapOpenSimplex p)
          (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p u)
          (mfderiv (𝓡 k) (𝓡 m) K.mapOpenSimplex p v) =
        (jsdBase2RiemannianMetric k).inner p u v) ∧
    (∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u : TangentSpace (𝓡 k) p)
        (γ : ℝ → ProbSimplex (Fin (k + 1))),
      γ 0 = p.toProbSimplex →
      (∀ i : Fin (k + 1),
        HasDerivAt (fun t : ℝ ↦ (γ t).weights i) ((openSimplexTangentEquiv k p u).1 i) 0) →
      Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p.toProbSimplex (γ t) / |t|) (𝓝[≠] 0)
          (𝓝 (√((jsdBase2RiemannianMetric k).inner p u u))) ∧
        Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p.toProbSimplex (γ t) ^ 2 / t ^ 2) (𝓝[≠] 0)
            (𝓝 ((jsdBase2RiemannianMetric k).inner p u u))) ∧
    (∀ (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p)
        (γ₁ γ₂ : ℝ → ProbSimplex (Fin (k + 1))),
      γ₁ 0 = p.toProbSimplex → γ₂ 0 = p.toProbSimplex →
      (∀ i : Fin (k + 1),
        HasDerivAt (fun s : ℝ ↦ (γ₁ s).weights i) ((openSimplexTangentEquiv k p u).1 i) 0) →
      (∀ i : Fin (k + 1),
        HasDerivAt (fun t : ℝ ↦ (γ₂ t).weights i) ((openSimplexTangentEquiv k p v).1 i) 0) →
      -(1 / 2) * deriv (fun s : ℝ ↦
          deriv (fun t : ℝ ↦ finiteJSDBase2 (γ₁ s) (γ₂ t)) 0) 0 =
        (jsdBase2RiemannianMetric k).inner p u v) :=
  ⟨jsdBase2RiemannianMetric_inner_eq,
   fun k p _ _ huv ↦ sectionalCurvature_jsdBase2RiemannianMetric_eq k p huv,
   fun _ _ K p u v ↦ jsdBase2RiemannianMetric_markovCongruence_invariant K p u v,
   fun _ p u _ hγ0 hγu ↦
     ⟨tendsto_finiteJSDistBase2_div_abs_eq_norm p u hγ0 hγu,
      tendsto_finiteJSDistBase2_sq_div_sq p u hγ0 hγu⟩,
   fun _ p u v _ _ hγ₁0 hγ₂0 hγ₁u hγ₂v ↦
     mixed_hessian_finiteJSDBase2_eq_jsdBase2RiemannianMetric p u v hγ₁0 hγ₂0 hγ₁u hγ₂v⟩

/-- **Corollary `cor:canonical-topic` (finite-distance non-functionality)**: on
`OpenProbSimplex (Fin 3)`, `finiteJSDistBase2` is not a function of `bhattacharyyaAngle`. -/
theorem not_function_of_bhattacharyyaAngle_finiteJSDistBase2 :
    ¬ ∃ f : ℝ → ℝ, ∀ p q : OpenProbSimplex (Fin 3),
      finiteJSDistBase2 p.toProbSimplex q.toProbSimplex =
        f (bhattacharyyaAngle p.toProbSimplex q.toProbSimplex) := by
  rintro ⟨f, hf⟩
  obtain ⟨p₁, q₁, p₂, q₂, hp₁, hq₁, hp₂, hq₂, hB, _, hne⟩ :=
    exists_open_simplex_same_bhattacharyya_ne_finiteJSDBase2
  have h1 := hf ⟨p₁, hp₁⟩ ⟨q₁, hq₁⟩; have h2 := hf ⟨p₂, hp₂⟩ ⟨q₂, hq₂⟩
  have hang : bhattacharyyaAngle p₁ q₁ = bhattacharyyaAngle p₂ q₂ := by
    rw [bhattacharyyaAngle_def, bhattacharyyaAngle_def, hB]
  rw [hang] at h1; exact hne (h1.trans h2.symm)

theorem not_function_of_fisherRaoDist_finiteJSDistBase2 :
    ¬ ∃ f : ℝ → ℝ, ∀ p q : OpenProbSimplex (Fin 3),
      finiteJSDistBase2 p.toProbSimplex q.toProbSimplex =
        f (fisherRaoDist p.toProbSimplex q.toProbSimplex) := by
  rintro ⟨f, hf⟩
  exact not_function_of_bhattacharyyaAngle_finiteJSDistBase2
    ⟨fun x ↦ f (2 * x), fun p q ↦ by rw [hf p q, fisherRaoDist_def]⟩

theorem not_function_of_fisherRaoDist_topicSim :
    ¬ ∃ f : ℝ → ℝ, ∀ p q : OpenProbSimplex (Fin 3),
      topicSim p.toProbSimplex q.toProbSimplex =
        f (fisherRaoDist p.toProbSimplex q.toProbSimplex) := by
  rintro ⟨f, hf⟩
  exact not_function_of_fisherRaoDist_finiteJSDistBase2
    ⟨fun x ↦ 1 - f x, fun p q ↦ by
      linarith [hf p q, topicSim_def p.toProbSimplex q.toProbSimplex]⟩

end ChentsovCompatibility

/-! ### Section 5: Unified Product-of-Spheres Structure (`prop:spheres`) -/

section ProductOfSpheres

open Bundle.ContMDiffRiemannianMetric TauCeti.Manifold
open InformationTheory

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ)

/-- Product Riemannian metric on $\mathbb{S}^n \times \Delta_{k+1}^\circ$ combining the round
sphere metric with the Fisher–Rao metric. -/
def prodSphereSimplexFRMetric :
    ContMDiffRiemannianMetric ((𝓡 n).prod (𝓡 k)) ∞
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
      (fun p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)) ↦
        TangentSpace ((𝓡 n).prod (𝓡 k)) p) :=
  ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE le_top).prodTangentSpace
    (fisherRaoRiemannianMetric k)

/-- Product Riemannian metric on $\mathbb{S}^n \times \Delta_{k+1}^\circ$ combining the round
sphere metric with the base-2 Jensen–Shannon metric. -/
def prodSphereSimplexJSDMetric :
    ContMDiffRiemannianMetric ((𝓡 n).prod (𝓡 k)) ∞
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
      (fun p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)) ↦
        TangentSpace ((𝓡 n).prod (𝓡 k)) p) :=
  ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE le_top).prodTangentSpace
    (jsdBase2RiemannianMetric k)

/-- Product Riemannian metric on $\mathbb{S}^n \times \mathbb{S}^k$ using the unit round metric
on the first factor and the radius-$2$ round metric on the second factor. -/
def prodSphereRadiusTwoMetric :
    ContMDiffRiemannianMetric ((𝓡 n).prod (𝓡 k)) ∞
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
      (fun p : sphere (0 : E) 1 × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        TangentSpace ((𝓡 n).prod (𝓡 k)) p) :=
  ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE le_top).prodTangentSpace
    (@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
      ⟨finrank_euclideanSpace_fin⟩ 2 two_pos)

/-- Square-root product embedding $\mathbb{S}^n \times \Delta_{k+1}^\circ \to
\mathbb{S}^n \times \mathbb{S}^k$ given by `(u, p) ↦ (u, √p)`. -/
def prodSphericalEmbed :
    sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)) →
      sphere (0 : E) 1 × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  Prod.map id (openSqrtUnitEmbed k)

theorem prodSphereSimplexFRMetric_inner
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    (prodSphereSimplexFRMetric E n k).inner p u v =
      (TauCeti.sphereRoundMetric (E := E) (n := n)).inner p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        (fisherRaoRiemannianMetric k).inner p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [prodSphereSimplexFRMetric, prodTangentSpace_inner, ofLE_inner]

theorem prodSphereSimplexJSDMetric_inner
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    (prodSphereSimplexJSDMetric E n k).inner p u v =
      (TauCeti.sphereRoundMetric (E := E) (n := n)).inner p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        (jsdBase2RiemannianMetric k).inner p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [prodSphereSimplexJSDMetric, prodTangentSpace_inner, ofLE_inner]

theorem prodSphereRadiusTwoMetric_inner
    (p : sphere (0 : E) 1 × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    (prodSphereRadiusTwoMetric E n k).inner p u v =
      (TauCeti.sphereRoundMetric (E := E) (n := n)).inner p.1
          (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 +
        (@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
          ⟨finrank_euclideanSpace_fin⟩ 2 two_pos).inner p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [prodSphereRadiusTwoMetric, prodTangentSpace_inner, ofLE_inner]

theorem contMDiff_prodSphericalEmbed {m : ℕ∞ω} :
    ContMDiff ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) m (prodSphericalEmbed E k) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  contMDiff_fst.prodMk ((contMDiff_openSqrtUnitEmbed k).comp contMDiff_snd)

theorem tangentSpaceProdEquiv_mfderiv_prodSphericalEmbed_apply
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    tangentSpaceProdEquiv (prodSphericalEmbed E k p)
        (mfderiv ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) (prodSphericalEmbed E k) p u) =
      ((tangentSpaceProdEquiv p u).1,
        mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p.2 (tangentSpaceProdEquiv p u).2) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_prodMap_apply (mdifferentiableAt_id : MDifferentiableAt (𝓡 n) (𝓡 n)
      (id : sphere (0 : E) 1 → _) p.1)
    ((contMDiff_openSqrtUnitEmbed k (m := 1) p.2).mdifferentiableAt one_ne_zero)
    (tangentSpaceProdEquiv p u)
  rw [ContinuousLinearEquiv.symm_apply_apply, tangentSpaceProdEquiv_symm_apply, mfderiv_id,
    ContinuousLinearMap.id_apply] at h
  rw [tangentSpaceProdEquiv_apply]; exact h

theorem isInvertible_mfderiv_prodSphericalEmbed
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1))) :
    (mfderiv ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) (prodSphericalEmbed E k) p).IsInvertible :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  isInvertible_mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_openSqrtUnitEmbed k (m := 1) p.2).mdifferentiableAt one_ne_zero)
    ⟨.refl ℝ _, by rw [mfderiv_id, ContinuousLinearEquiv.coe_refl]⟩
    (isInvertible_mfderiv_openSqrtUnitEmbed k p.2)

theorem injective_mfderiv_prodSphericalEmbed
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1))) :
    Function.Injective
      (mfderiv ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) (prodSphericalEmbed E k) p) :=
  (isInvertible_mfderiv_prodSphericalEmbed E n k p).bijective.1

theorem prodSphereRadiusTwoMetric_inner_mfderiv_prodSphericalEmbed
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    (prodSphereRadiusTwoMetric E n k).inner (prodSphericalEmbed E k p)
        (mfderiv ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) (prodSphericalEmbed E k) p u)
        (mfderiv ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k)) (prodSphericalEmbed E k) p v) =
      (prodSphereSimplexFRMetric E n k).inner p u v := by
  rw [prodSphereRadiusTwoMetric_inner, prodSphereSimplexFRMetric_inner,
    tangentSpaceProdEquiv_mfderiv_prodSphericalEmbed_apply,
    tangentSpaceProdEquiv_mfderiv_prodSphericalEmbed_apply]
  exact congrArg₂ (· + ·) rfl (sphereRoundMetricOfRadius_pullback_eq_fisherRao k p.2
    (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2)

/-- **Proposition `prop:spheres` (pullback metric identity)**:
`prodSphereSimplexFRMetric` is the pullback of `prodSphereRadiusTwoMetric` along
`prodSphericalEmbed`. -/
theorem prodSphereSimplexFRMetric_pullback_eq :
    (prodSphereRadiusTwoMetric E n k).pullback (prodSphericalEmbed E k)
        ((contMDiff_prodSphericalEmbed E n k (m := ω)).of_le le_top)
        (injective_mfderiv_prodSphericalEmbed E n k) =
      prodSphereSimplexFRMetric E n k := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  ext p u v
  rw [pullback_inner, prodSphereRadiusTwoMetric_inner_mfderiv_prodSphericalEmbed]

/-- **Proposition `prop:spheres` (local Riemannian isometry)**: `prodSphericalEmbed` is a local
Riemannian isometry from $(\mathbb{S}^n \times \Delta_{k+1}^\circ, \mathrm{FR})$ onto
$(\mathbb{S}^n \times \mathbb{S}^k, g_{1} \oplus g_{2})$. -/
theorem isLocalRiemannianIsometry_prodSphericalEmbed :
    let _ : RiemannianBundle (fun p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)) ↦
        TangentSpace ((𝓡 n).prod (𝓡 k)) p) :=
      ⟨(prodSphereSimplexFRMetric E n k).toRiemannianMetric⟩
    let _ : RiemannianBundle
        (fun x : sphere (0 : E) 1 × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
          TangentSpace ((𝓡 n).prod (𝓡 k)) x) :=
      ⟨(prodSphereRadiusTwoMetric E n k).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry ((𝓡 n).prod (𝓡 k)) ((𝓡 n).prod (𝓡 k))
      (prodSphericalEmbed E k) :=
  let _ : RiemannianBundle (fun p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)) ↦
      TangentSpace ((𝓡 n).prod (𝓡 k)) p) :=
    ⟨(prodSphereSimplexFRMetric E n k).toRiemannianMetric⟩
  let _ : RiemannianBundle
      (fun x : sphere (0 : E) 1 × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        TangentSpace ((𝓡 n).prod (𝓡 k)) x) :=
    ⟨(prodSphereRadiusTwoMetric E n k).toRiemannianMetric⟩
  { contMDiff := (contMDiff_prodSphericalEmbed E n k (m := ω)).of_le le_top
    isInvertible_mfderiv := isInvertible_mfderiv_prodSphericalEmbed E n k
    inner_mfderiv := prodSphereRadiusTwoMetric_inner_mfderiv_prodSphericalEmbed E n k }

/-- **Proposition `prop:spheres` (coordinate line-element identity)**:
$ds^2 = \|dv_{\mathbb{S}}\|^2 + \sum_j dp_j^2 / p_j = \|dv_{\mathbb{S}}\|^2 + \sum_j d\xi_j^2$.
-/
theorem coord_norm_prodRadiusTwoEmbed (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    (prodSphereSimplexFRMetric E n k).inner p u u =
      ‖mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p.1 (tangentSpaceProdEquiv p u).1‖ ^ 2 +
        ∑ j : Fin (k + 1),
          ((openSimplexTangentEquiv k p.2 (tangentSpaceProdEquiv p u).2).1 j) ^ 2 /
            p.2.toProbSimplex.weights j ∧
    (prodSphereSimplexFRMetric E n k).inner p u u =
      ‖mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p.1 (tangentSpaceProdEquiv p u).1‖ ^ 2 +
        ∑ j : Fin (k + 1),
          (mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p.2
            (tangentSpaceProdEquiv p u).2 j) ^ 2 := by
  let u₁ := (tangentSpaceProdEquiv p u).1
  let u₂ := (tangentSpaceProdEquiv p u).2
  have hs : (TauCeti.sphereRoundMetric (E := E) (n := n)).inner p.1 u₁ u₁ =
      ‖mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p.1 u₁‖ ^ 2 := by
    rw [TauCeti.sphereRoundMetric_inner, real_inner_self_eq_norm_sq]
  rw [prodSphereSimplexFRMetric_inner, hs]
  refine ⟨?_, ?_⟩
  · rw [fisherRaoRiemannianMetric_inner, fisherRaoInner_def]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [sq])
  · rw [fisherRaoRiemannianMetric_inner, ← inner_mvfderiv_openSqrtRadiusTwoEmbed k p.2 u₂ u₂,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs])

private lemma nonneg_sectionalCurvature_sphereRoundMetric_ofLE (x : sphere (0 : E) 1)
    {u v : TangentSpace (𝓡 n) x} (huv : LinearIndependent ℝ ![u, v]) :
    0 ≤ ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top).sectionalCurvature
      x u v := by
  rw [sectionalCurvature_eq_sectionalCurvature_leviCivitaConnection
      ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE (m := ∞) le_top)
      (toRiemannianMetric_ofLE _ _).symm,
    ((TauCeti.hasConstantSectionalCurvature_sphere (E := E) (n := n)).hasSectionalCurvatureAt
      x).sectionalCurvature_eq u v huv]
  norm_num

/-- **Proposition `prop:spheres` (nonnegative sectional curvature, Fisher–Rao factor)**:
$(\mathbb{S}^n \times \Delta_{k+1}^\circ, \text{FR})$ has nonnegative sectional curvature. -/
theorem nonneg_sectionalCurvature_prodSphereSimplexFRMetric
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    0 ≤ (prodSphereSimplexFRMetric E n k).sectionalCurvature p u v :=
  sectionalCurvature_prodTangentSpace_nonneg
    ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE le_top) (fisherRaoRiemannianMetric k) p
    (fun _ _ h ↦ nonneg_sectionalCurvature_sphereRoundMetric_ofLE E n p.1 h)
    (fun _ _ h ↦ by rw [sectionalCurvature_fisherRaoRiemannianMetric k p.2 h]; norm_num) u v

/-- **Proposition `prop:spheres` (nonnegative sectional curvature, base-2 JSD factor)**:
$(\mathbb{S}^n \times \Delta_{k+1}^\circ, \text{JSD}_2)$ has nonnegative sectional curvature. -/
theorem nonneg_sectionalCurvature_prodSphereSimplexJSDMetric
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace ((𝓡 n).prod (𝓡 k)) p) :
    0 ≤ (prodSphereSimplexJSDMetric E n k).sectionalCurvature p u v :=
  sectionalCurvature_prodTangentSpace_nonneg
    ((TauCeti.sphereRoundMetric (E := E) (n := n)).ofLE le_top) (jsdBase2RiemannianMetric k) p
    (fun _ _ h ↦ nonneg_sectionalCurvature_sphereRoundMetric_ofLE E n p.1 h)
    (fun _ _ h ↦ by
      rw [sectionalCurvature_jsdBase2RiemannianMetric k p.2 h]
      exact mul_nonneg zero_le_two (Real.log_pos one_lt_two).le) u v

end ProductOfSpheres

/-! ### Section 6: Soft Membership vs. Hard Assignment (`prop:soft-membership`) -/

section SoftVsHardMembership

open InformationTheory

section SoftMembership

variable {ι : Type*} [Fintype ι]

/-- **Remark `prop:soft-membership` (non-degeneracy on $\Delta_\iota^\circ$)**: on
`OpenProbSimplex ι`, every $p_i^{-1}$ is finite and positive and `fisherRaoInner` is strictly
positive definite. -/
theorem fisherRaoInner_pos_def_openProbSimplex (p : OpenProbSimplex ι) :
    (∀ i : ι, 0 < (p.toProbSimplex.weights i)⁻¹ ∧ 0 < p.toProbSimplex.weights i) ∧
      (∀ u : simplexTangent ι, u ≠ 0 → 0 < fisherRaoInner p u u) :=
  ⟨fun i ↦ ⟨inv_pos.mpr (p.pos i), p.pos i⟩, fun _ hu ↦ fisherRaoInner_pos_of_ne_zero p hu⟩

theorem fisherRaoRiemannianMetric_pos_def {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    {u : TangentSpace (𝓡 k) p} (hu : u ≠ 0) :
    0 < (fisherRaoRiemannianMetric k).inner p u u :=
  (fisherRaoRiemannianMetric k).pos p u hu

theorem jsdBase2RiemannianMetric_pos_def {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    {u : TangentSpace (𝓡 k) p} (hu : u ≠ 0) :
    0 < (jsdBase2RiemannianMetric k).inner p u u :=
  (jsdBase2RiemannianMetric k).pos p u hu

/-- **Remark `prop:soft-membership` (open-simplex topic similarity lies in $(0, 1]$)**. -/
theorem topicSim_openProbSimplex_mem_Ioc (p q : OpenProbSimplex ι) :
    topicSim p.toProbSimplex q.toProbSimplex ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (topicSim_mem_Icc p.toProbSimplex q.toProbSimplex).1 fun heq ↦ ?_,
    (topicSim_mem_Icc p.toProbSimplex q.toProbSimplex).2⟩
  obtain ⟨i⟩ := nonempty_of_openProbSimplex p
  linarith [mul_pos (p.pos i) (q.pos i),
    (topicSim_eq_zero_iff p.toProbSimplex q.toProbSimplex).mp heq.symm i]

/-- **Remark `prop:soft-membership` (full $(0, 1]$ range on $\Delta_\iota^\circ$)**:
when $|\iota| \ge 2$, `topicSim` attains every value $t \in (0, 1]$ on `OpenProbSimplex ι`. -/
theorem exists_openProbSimplex_topicSim_eq (hι : 2 ≤ Fintype.card ι) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ p q : OpenProbSimplex ι,
      topicSim p.toProbSimplex q.toProbSimplex = t := by
  intro t ht
  have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, i₁, hi_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let r₀ : OpenProbSimplex ι := OpenProbSimplex.ofFun (fun _ ↦ 1 / (Fintype.card ι : ℝ))
    (fun _ ↦ one_div_pos.mpr hK_pos) (by simp [Finset.sum_const, nsmul_eq_mul, hK_pos.ne'])
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · exact ⟨r₀, r₀, topicSim_self r₀.toProbSimplex⟩
  · classical
    let pC := simplexSeg r₀.toProbSimplex (StdSimplex.single i₀)
    let qC := simplexSeg r₀.toProbSimplex (StdSimplex.single i₁)
    let g : ℝ → ℝ := fun s ↦ topicSim (pC s) (qC s)
    have hg_cont : Continuous g :=
      (continuous_topicSim (ι := ι)).comp ((continuous_simplexSeg _ _).prodMk
        (continuous_simplexSeg _ _))
    have hg0 : g 0 = 1 := by simp [g, pC, qC, simplexSeg_zero]
    have hg1 : g 1 = 0 := by
      rw [show g 1 = topicSim (pC 1) (qC 1) from rfl,
        show pC 1 = StdSimplex.single i₀ from simplexSeg_one _ _,
        show qC 1 = StdSimplex.single i₁ from simplexSeg_one _ _, topicSim_eq_zero_iff]
      intro i; by_cases h0 : i = i₀
      · subst h0; simp [StdSimplex.weights_single, hi_ne.symm]
      · simp [StdSimplex.weights_single, h0]
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn
      (by rw [hg1, hg0]; exact ⟨ht.1.le, ht_lt1.le⟩)
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦ by subst h1; linarith [hg1, ht.1]
    exact ⟨⟨pC s, simplexSeg_pos_of_left r₀.pos _ hs.1 hs1⟩,
      ⟨qC s, simplexSeg_pos_of_left r₀.pos _ hs.1 hs1⟩, hs_eq⟩

/-- **Remark `prop:soft-membership` (product-manifold non-degeneracy)**: both
`prodSphereSimplexFRMetric` and `prodSphereSimplexJSDMetric` are strictly positive definite. -/
theorem prodSphereSimplexFRMetric_pos_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ)
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    {u : TangentSpace ((𝓡 n).prod (𝓡 k)) p} (hu : u ≠ 0) :
    0 < (prodSphereSimplexFRMetric E n k).inner p u u :=
  (prodSphereSimplexFRMetric E n k).pos p u hu

theorem prodSphereSimplexJSDMetric_pos_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ)
    (p : sphere (0 : E) 1 × OpenProbSimplex (Fin (k + 1)))
    {u : TangentSpace ((𝓡 n).prod (𝓡 k)) p} (hu : u ≠ 0) :
    0 < (prodSphereSimplexJSDMetric E n k).inner p u u :=
  (prodSphereSimplexJSDMetric E n k).pos p u hu

end SoftMembership

section HardAssignmentDegeneration

/-- **Remark `prop:soft-membership` (metric degeneration)**: $1/x \to +\infty$ as $x \to 0^+$. -/
theorem tendsto_inv_atTop_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero

private lemma tendsto_one_sub_comap_nhdsGT_zero :
    Tendsto (fun s : Set.Ico (0 : ℝ) 1 ↦ 1 - s.1)
      (comap Subtype.val (𝓝[<] (1 : ℝ))) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      (ContinuousAt.sub continuousAt_const continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self] at ht; exact ht.comp tendsto_comap
  · filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with s hs; exact sub_pos.mpr hs

/-- Along $p(s) = (1 - s) u + s \delta_i$ approaching $\delta_i$ ($s \to 1^-$), every off-vertex
inverse weight $p(s)_j^{-1}$ ($j \ne i$) diverges to $+\infty$. -/
theorem tendsto_simplex_boundary_inv_weight_atTop {ι : Type*}
    (u : OpenProbSimplex ι) {i j : ι} (hij : j ≠ i) :
    let p_s : Set.Ico (0 : ℝ) 1 → OpenProbSimplex ι := fun s ↦
      ⟨convexCombPair (1 - s.1) s.1 (sub_nonneg.mpr s.2.2.le) s.2.1 (by ring)
          u.toProbSimplex (StdSimplex.single i),
        fun l ↦ by
          simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr s.2.2) (u.pos l))
            (mul_nonneg s.2.1 ((StdSimplex.single (R := ℝ) i).weights_nonneg l))⟩
    Tendsto (fun s : Set.Ico (0 : ℝ) 1 ↦ ((p_s s).toProbSimplex.weights j)⁻¹)
      (comap Subtype.val (𝓝[<] (1 : ℝ))) atTop := by
  intro p_s
  have h1s := tendsto_nhdsWithin_iff.mp tendsto_one_sub_comap_nhdsGT_zero
  have hmul : Tendsto (fun s : Set.Ico (0 : ℝ) 1 ↦ (1 - s.1) * u.toProbSimplex.weights j)
      (comap Subtype.val (𝓝[<] (1 : ℝ))) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h1s.1.mul_const (u.toProbSimplex.weights j),
      h1s.2.mono fun s hs ↦ mul_pos hs (u.pos j)⟩
  refine (tendsto_inv_nhdsGT_zero.comp hmul).congr fun s ↦ ?_
  classical
  simp [p_s, StdSimplex.weights_convexCombPair, StdSimplex.weights_single, hij.symm]

/-- Along $p(s) = (1 - s) u + s \delta_i$ ($s \to 1^-$), the Fisher–Rao metric norm of the tangent
direction $e_i - e_j$ ($j \ne i$) diverges to $+\infty$. -/
theorem tendsto_simplex_boundary_fisherRaoInner_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : OpenProbSimplex ι) {i j : ι} (hij : j ≠ i) :
    let p_s : Set.Ico (0 : ℝ) 1 → OpenProbSimplex ι := fun s ↦
      ⟨convexCombPair (1 - s.1) s.1 (sub_nonneg.mpr s.2.2.le) s.2.1 (by ring)
          u.toProbSimplex (StdSimplex.single i),
        fun l ↦ by
          simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr s.2.2) (u.pos l))
            (mul_nonneg s.2.1 ((StdSimplex.single (R := ℝ) i).weights_nonneg l))⟩
    let v : simplexTangent ι :=
      ⟨fun l ↦ (if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0), by simp⟩
    Tendsto (fun s : Set.Ico (0 : ℝ) 1 ↦ fisherRaoInner (p_s s) v v)
      (comap Subtype.val (𝓝[<] (1 : ℝ))) atTop := by
  intro p_s v
  refine tendsto_atTop_mono (fun s ↦ ?_) (tendsto_simplex_boundary_inv_weight_atTop u hij)
  rw [fisherRaoInner_def,
    show ((p_s s).toProbSimplex.weights j)⁻¹ =
      v.1 j * v.1 j / (p_s s).toProbSimplex.weights j by simp [v, hij]]
  exact Finset.single_le_sum
    (fun l _ ↦ div_nonneg (mul_self_nonneg _) (openProbSimplex_nonneg _ l)) (Finset.mem_univ j)

/-- **Remark `prop:soft-membership` (binary collapse on one-hot vertices)**:
$d_{\mathrm{JS}, 2}(\delta_i, \delta_j) = 0$ if $i = j$ and $1$ if $i \ne j$. -/
theorem finiteJSDistBase2_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    finiteJSDistBase2 (StdSimplex.single (R := ℝ) i) (StdSimplex.single (R := ℝ) j) =
      if i = j then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · rw [finiteJSDistBase2_def, (finiteJSDBase2_eq_one_iff _ _).mpr fun l ↦ by
      by_cases hl : l = i
      · subst hl; simp [StdSimplex.weights_single, Ne.symm h]
      · simp [StdSimplex.weights_single, hl], Real.sqrt_one]

/-- **Remark `prop:soft-membership` (binary collapse on one-hot vertices)**:
$T(\delta_i, \delta_j) = 1$ if $i = j$ and $0$ if $i \ne j$. -/
theorem topicSim_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    topicSim (StdSimplex.single (R := ℝ) i) (StdSimplex.single (R := ℝ) j) =
      if i = j then 1 else 0 := by
  rw [topicSim_def, finiteJSDistBase2_single]; split_ifs <;> norm_num

theorem topicSim_single_mem_binary {ι : Type*} [Fintype ι] (i j : ι) :
    topicSim (StdSimplex.single (R := ℝ) i) (StdSimplex.single (R := ℝ) j) ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [topicSim_single]; split_ifs <;> simp

theorem finiteJSDistBase2_single_mem_binary {ι : Type*} [Fintype ι] (i j : ι) :
    finiteJSDistBase2 (StdSimplex.single (R := ℝ) i) (StdSimplex.single (R := ℝ) j) ∈
      ({0, 1} : Set ℝ) := by
  classical
  rw [finiteJSDistBase2_single]; split_ifs <;> simp

end HardAssignmentDegeneration

end SoftVsHardMembership

end Papers.arxiv_2606_29118
