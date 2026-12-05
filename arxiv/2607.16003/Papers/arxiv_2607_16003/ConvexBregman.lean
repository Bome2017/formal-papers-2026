module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Analysis, Bregman Geometry, and One-Step Descent (`arXiv:2607.16003`)

Formalization of the convex-analytic foundations, Bregman distance geometry, sparse $\ell_1+\ell_2$
potential and soft-thresholding conjugate, error-bound assumption, and deterministic one-step
descent lemma from Lionel Tondji, Abakar A. Mahamat, and Idriss Tondji, *Accelerated Exact Recovery
from Noisy Data via Averaging and Noise-Aware Adaptive Bregman-Kaczmarz* (`arXiv:2607.16003v1`),
Sections 1.1, 3, and 4.1.

## Main declarations

- **Subdifferential and Fenchel conjugate**: `Papers.arxiv_2607_16003.subdiff`,
  `Papers.arxiv_2607_16003.subdiff_def`, `Papers.arxiv_2607_16003.mem_subdiff_iff`,
  `Papers.arxiv_2607_16003.convex_subdiff`, `Papers.arxiv_2607_16003.isClosed_subdiff`,
  `Papers.arxiv_2607_16003.fConj`, `Papers.arxiv_2607_16003.fConj_def`,
  `Papers.arxiv_2607_16003.fConj_eq_sSup`,
  `Papers.arxiv_2607_16003.continuous_of_convexOn_univ`,
  `Papers.arxiv_2607_16003.continuous_of_strongConvexOn_univ`,
  `Papers.arxiv_2607_16003.nonempty_subdiff_of_convexOn`,
  `Papers.arxiv_2607_16003.isCompact_subdiff_of_convexOn`,
  `Papers.arxiv_2607_16003.strongConvexOn_iff_forall_mem_subdiff`,
  `Papers.arxiv_2607_16003.tendsto_atTop_of_strongConvexOn`,
  `Papers.arxiv_2607_16003.strictConvexOn_of_strongConvexOn`,
  `Papers.arxiv_2607_16003.fenchelConjugate_coe_ne_top_of_strongConvexOn`,
  `Papers.arxiv_2607_16003.convexOn_fConj`, `Papers.arxiv_2607_16003.tendsto_fConj_atTop`,
  `Papers.arxiv_2607_16003.hasLipschitzGrad_fConj`, `Papers.arxiv_2607_16003.hasGradientAt_fConj`,
  `Papers.arxiv_2607_16003.fConj_apply_le_add_inner_add_sq`,
  `Papers.arxiv_2607_16003.add_fConj_eq_inner_iff_mem_subdiff`,
  `Papers.arxiv_2607_16003.gradient_fConj_mem_subdiff`,
  `Papers.arxiv_2607_16003.gradient_fConj_eq_of_mem_subdiff`,
  `Papers.arxiv_2607_16003.mem_subdiff_iff_gradient_fConj_eq`,
  `Papers.arxiv_2607_16003.existsUnique_isMinOn_of_strongConvexOn`,
  `Papers.arxiv_2607_16003.existsUnique_isMinOn_linearSystem`.
- **Bregman distance and one-step descent**: `Papers.arxiv_2607_16003.bregmanDist`,
  `Papers.arxiv_2607_16003.bregmanDist_def`, `Papers.arxiv_2607_16003.bregmanDist_self`,
  `Papers.arxiv_2607_16003.bregmanDist_eq_fConj`,
  `Papers.arxiv_2607_16003.bregmanDist_ge_half_mul_norm_sq`,
  `Papers.arxiv_2607_16003.bregmanDist_nonneg`, `Papers.arxiv_2607_16003.bregmanDist_eq_zero_iff`,
  `Papers.arxiv_2607_16003.bregmanDist_three_point`,
  `Papers.arxiv_2607_16003.bregmanDist_oneStep_le_of_mem_subdiff`,
  `Papers.arxiv_2607_16003.bregmanDist_oneStep_le`.
- **Sparse Kaczmarz potential and error bound**: `Papers.arxiv_2607_16003.sparseL1L2`,
  `Papers.arxiv_2607_16003.sparseL1L2_def`, `Papers.arxiv_2607_16003.strongConvexOn_sparseL1L2`,
  `Papers.arxiv_2607_16003.continuous_sparseL1L2`, `Papers.arxiv_2607_16003.fConj_sparseL1L2`,
  `Papers.arxiv_2607_16003.hasGradientAt_fConj_sparseL1L2`,
  `Papers.arxiv_2607_16003.gradient_fConj_sparseL1L2`,
  `HasBregmanErrorBound`, `hasBregmanErrorBound_def`,
  `Papers.arxiv_2607_16003.hasBregmanErrorBound_iff`,
  `Papers.arxiv_2607_16003.HasBregmanErrorBound.pos`,
  `Papers.arxiv_2607_16003.HasBregmanErrorBound.bound`,
  `Papers.arxiv_2607_16003.hasBregmanErrorBound_one_half_norm_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16003v1`):
- Section 1.1 (`\label{eq:PB}`, lines 118–130): `existsUnique_isMinOn_of_strongConvexOn`,
  `existsUnique_isMinOn_linearSystem`.
- Section 3 (`\label{sec:basicnotions}`, lines 486–553):
  - Lines 492–499: `continuous_of_convexOn_univ`, `subdiff`, `nonempty_subdiff_of_convexOn`,
    `isCompact_subdiff_of_convexOn`, `convex_subdiff`, `strongConvexOn_iff_forall_mem_subdiff`.
  - Lines 500–513 (`\label{eq:Lip}`): `tendsto_atTop_of_strongConvexOn`, `fConj`,
    `fenchelConjugate_coe_ne_top_of_strongConvexOn`, `convexOn_fConj`, `tendsto_fConj_atTop`,
    `hasLipschitzGrad_fConj`, `fConj_apply_le_add_inner_add_sq`.
  - Lines 515–524 (`\label{def:D}`): `bregmanDist`, `add_fConj_eq_inner_iff_mem_subdiff`,
    `bregmanDist_eq_fConj`.
  - Lines 526–533 (`\label{eq:spf}`): `sparseL1L2`, `strongConvexOn_sparseL1L2`,
    `fConj_sparseL1L2`, `gradient_fConj_sparseL1L2`, `hasGradientAt_fConj_sparseL1L2`.
  - Lines 535–540 (`\label{eq:D}`): `bregmanDist_ge_half_mul_norm_sq`, `bregmanDist_nonneg`,
    `bregmanDist_eq_zero_iff`.
  - Lines 545–551 (`\label{ass:errorbound}`): `HasBregmanErrorBound`.
- Section 4.1 (`\label{lem:onestep}`, lines 579–599): `bregmanDist_oneStep_le_of_mem_subdiff`,
  `bregmanDist_oneStep_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2607_16003

/-! ### 1. Subdifferential and Fenchel conjugate -/

section SubdiffAndConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convex_epigraph_coe {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | ((f p.1 : ℝ) : EReal) ≤ p.2} :=
  (VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr
    (strongConvexOn_zero.mpr hf)).convex_epigraph le_rfl

/-- The subdifferential $\partial f(x) = \{x^* \in E \mid \forall y,\, f(x) + \langle x^*,
y - x \rangle \le f(y)\}$ of a real-valued function $f : E \to \mathbb{R}$. -/
noncomputable def subdiff (f : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x

/-- Definitional unfolding of `Papers.arxiv_2607_16003.subdiff`. -/
theorem subdiff_def (f : E → ℝ) (x : E) :
    subdiff f x = TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := rfl

/-- Membership characterization for `Papers.arxiv_2607_16003.subdiff`. -/
@[simp, grind =]
theorem mem_subdiff_iff {f : E → ℝ} {x xStar : E} :
    xStar ∈ subdiff f x ↔ ∀ y, f x + ⟪xStar, y - x⟫_ℝ ≤ f y := by
  rw [subdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- The subdifferential `subdiff f x` is a convex subset of `E`. -/
theorem convex_subdiff (f : E → ℝ) (x : E) : Convex ℝ (subdiff f x) :=
  TauCeti.convex_subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x

/-- The subdifferential `subdiff f x` is a closed subset of `E`. -/
theorem isClosed_subdiff (f : E → ℝ) (x : E) : IsClosed (subdiff f x) :=
  TauCeti.isClosed_subdifferential (innerₗ E)
    (fun z ↦ (continuous_const.inner continuous_id).congr fun w ↦ (innerₗ_apply_apply z w).symm)
    (fun z ↦ (f z : EReal)) x

/-- The real-valued Fenchel conjugate
$f^*(x^*) = (\sup_y \langle x^*, y\rangle - f(y))_{\mathbb{R}}$
of a real-valued function $f : E \to \mathbb{R}$. When the extended-real conjugate takes $+\infty$,
`.toReal` defaults to `0`; finite-value guarantees are provided by coercivity / strong convexity
lemmas. -/
noncomputable def fConj (f : E → ℝ) (xStar : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar).toReal

/-- Definitional unfolding of `Papers.arxiv_2607_16003.fConj`. -/
theorem fConj_def (f : E → ℝ) (xStar : E) :
    fConj f xStar =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar).toReal := rfl

/-- Equivalence between upper boundedness of `y ↦ ⟪xStar, y⟫_ℝ - f y` and finiteness of the
extended-real Fenchel conjugate at `xStar`. -/
theorem bddAbove_range_inner_sub_iff_fenchelConjugate_ne_top {f : E → ℝ} {xStar : E} :
    BddAbove (Set.range fun y : E ↦ ⟪xStar, y⟫_ℝ - f y) ↔
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ne_top_of_le_ne_top (EReal.coe_ne_top C) (TauCeti.fenchelConjugate_le (innerₗ E) ?_)
    intro y
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hC ⟨y, rfl⟩
  · intro hfin
    refine ⟨fConj f xStar, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [fConj_def, real_inner_comm]
    linarith [TauCeti.inner_sub_toReal_fenchelConjugate_le hfin y]

/-- Supremum formula for `fConj` when the extended-real Fenchel conjugate is finite at `xStar`. -/
theorem fConj_eq_sSup {f : E → ℝ} {xStar : E}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤) :
    fConj f xStar = sSup (Set.range fun y : E ↦ ⟪xStar, y⟫_ℝ - f y) := by
  have hbd : BddAbove (Set.range fun y : E ↦ ⟪xStar, y⟫_ℝ - f y) :=
    bddAbove_range_inner_sub_iff_fenchelConjugate_ne_top.mpr hfin
  let S : ℝ := sSup (Set.range fun y : E ↦ ⟪xStar, y⟫_ℝ - f y)
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
  · have hle : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≤ (S : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact le_csSup hbd ⟨y, rfl⟩
    rw [← TauCeti.coe_toReal_fenchelConjugate_coe hfin, EReal.coe_le_coe_iff] at hle
    exact hle
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [fConj_def, real_inner_comm]
    linarith [TauCeti.inner_sub_toReal_fenchelConjugate_le hfin y]

/-- Fenchel–Young inequality in subtraction form when the conjugate at `xStar` is finite. -/
theorem sub_le_fConj_of_ne_top {f : E → ℝ} {xStar : E}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤) (x : E) :
    ⟪x, xStar⟫_ℝ - f x ≤ fConj f xStar := by
  linarith [TauCeti.inner_sub_toReal_fenchelConjugate_le hfin x, fConj_def f xStar]

/-- Fenchel–Young inequality in additive form when the conjugate at `xStar` is finite. -/
theorem inner_le_add_fConj_of_ne_top {f : E → ℝ} {xStar : E}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤) (x : E) :
    ⟪x, xStar⟫_ℝ ≤ f x + fConj f xStar :=
  TauCeti.inner_le_add_toReal_fenchelConjugate hfin x

/-- Fenchel's equality: if `xStar ∈ subdiff f x`, then `f x + fConj f xStar = ⟪x, xStar⟫_ℝ`. -/
theorem add_fConj_eq_inner_of_mem_subdiff {f : E → ℝ} {x xStar : E} (hx : xStar ∈ subdiff f x) :
    f x + fConj f xStar = ⟪x, xStar⟫_ℝ := by
  simpa [fConj_def, innerₗ_apply_apply, EReal.toReal_coe] using
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hx

/-- Fenchel's equality characterization when `fenchelConjugate ... xStar ≠ ⊤`. -/
theorem add_fConj_eq_inner_iff_mem_subdiff_of_ne_top {f : E → ℝ} {x xStar : E}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤) :
    f x + fConj f xStar = ⟪x, xStar⟫_ℝ ↔ xStar ∈ subdiff f x := by
  refine ⟨fun heq ↦ ?_, add_fConj_eq_inner_of_mem_subdiff⟩
  rw [subdiff_def, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
  rw [← TauCeti.coe_toReal_fenchelConjugate_coe hfin, ← EReal.coe_add, innerₗ_apply_apply,
    EReal.coe_eq_coe_iff]
  exact heq

/-- Every `μ`-strongly convex function on `Set.univ` with `μ > 0` is strictly convex. -/
theorem strictConvexOn_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) : StrictConvexOn ℝ Set.univ f :=
  hf.strictConvexOn hμ

end SubdiffAndConjugate

/-! ### 2. Finite-dimensional continuity, subdifferential compactness, and characterization -/

section FiniteDimensionalSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, every globally convex real-valued function is continuous. -/
theorem continuous_of_convexOn_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (by simpa only [interior_univ] using hf.continuousOn isOpen_univ)

/-- In finite dimensions, every globally `μ`-strongly convex function (`0 ≤ μ`) is continuous. -/
theorem continuous_of_strongConvexOn_univ {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) : Continuous f :=
  continuous_of_convexOn_univ (hf.convexOn (fun _ ↦ by positivity))

/-- In finite dimensions, every globally convex real-valued function has a nonempty subdifferential
at every point. -/
theorem nonempty_subdiff_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (subdiff f x).Nonempty := by
  refine TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe hf) (fun _ ↦ EReal.coe_ne_bot _) ?_
  simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, Set.ofPred_true, interior_univ,
    Set.mem_univ]

/-- In finite dimensions, the subdifferential `subdiff f x` of a globally convex real-valued
function is compact at every point. -/
theorem isCompact_subdiff_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (subdiff f x) := by
  have himg := TauCeti.isCompact_subgradientImage (E := E)
    (f := fun z ↦ (f z : EReal)) (convex_epigraph_coe hf) (fun _ ↦ EReal.coe_ne_bot _)
    (K := {x}) isCompact_singleton (by
      simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, Set.ofPred_true, interior_univ,
        Set.subset_univ])
  rwa [TauCeti.subgradientImage_singleton] at himg

/-- In finite dimensions, the subdifferential `subdiff f x` of a globally convex real-valued
function is nonempty, compact, and convex. -/
theorem subdiff_nonempty_isCompact_convex {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (subdiff f x).Nonempty ∧ IsCompact (subdiff f x) ∧ Convex ℝ (subdiff f x) :=
  ⟨nonempty_subdiff_of_convexOn hf x, isCompact_subdiff_of_convexOn hf x, convex_subdiff f x⟩

/-- First-order subgradient characterization of `μ`-strong convexity in finite dimensions for a
globally convex function `f : E → ℝ`. -/
theorem strongConvexOn_iff_forall_mem_subdiff {μ : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y xStar : E, xStar ∈ subdiff f x →
        f x + ⟪xStar, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  constructor
  · intro hsc x y xStar hx
    have hsc_e := VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hsc
    have hle := hsc_e.toReal_add_inner_add_sq_le hx (EReal.coe_ne_top (f y))
    simpa only [EReal.toReal_coe, real_inner_comm] using hle
  · intro hsub
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set z : E := a • x + b • y
    obtain ⟨zStar, hzStar⟩ := nonempty_subdiff_of_convexOn hf z
    have hzx := hsub z x zStar hzStar
    have hzy := hsub z y zStar hzStar
    have hxz : x - z = b • (x - y) := by
      rw [show x - z = (a + b) • x - (a • x + b • y) by rw [hab, one_smul]]; module
    have hyz : y - z = (-a) • (x - y) := by
      rw [show y - z = (a + b) • y - (a • x + b • y) by rw [hab, one_smul]]; module
    rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at hzx
    rw [hyz, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ha, mul_pow] at hzy
    have ha1 := mul_le_mul_of_nonneg_left hzx ha
    have hb1 := mul_le_mul_of_nonneg_left hzy hb
    have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    have hnorm : a * ((μ / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * ((μ / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) =
        a * b * ((μ / 2) * ‖x - y‖ ^ 2) := by
      rw [show a * ((μ / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) + b * ((μ / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) =
        (a + b) * (a * b * ((μ / 2) * ‖x - y‖ ^ 2)) by ring, hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- Characterization of `μ`-strong convexity (`0 ≤ μ`) in finite dimensions as global convexity
together with the subgradient paraboloid inequality. -/
theorem strongConvexOn_iff_convexOn_and_forall_mem_subdiff {μ : ℝ} (hμ : 0 ≤ μ) {f : E → ℝ} :
    StrongConvexOn Set.univ μ f ↔
      ConvexOn ℝ Set.univ f ∧
        ∀ x y xStar : E, xStar ∈ subdiff f x →
          f x + ⟪xStar, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hsc ↦ ?_, fun ⟨hf, hsub⟩ ↦ (strongConvexOn_iff_forall_mem_subdiff hf).mpr hsub⟩
  have hf : ConvexOn ℝ Set.univ f := hsc.convexOn (fun _ ↦ by positivity)
  exact ⟨hf, (strongConvexOn_iff_forall_mem_subdiff hf).mp hsc⟩

end FiniteDimensionalSubdiff

/-! ### 3. Hilbert-space strong convexity, conjugate smoothness, and constrained minimization -/

section HilbertStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a Hilbert space, a continuous globally convex function has a nonempty subdifferential at
every point. -/
theorem nonempty_subdiff_of_continuous_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (x : E) : (subdiff f x).Nonempty := by
  let U : Set (E × ℝ) := {p : E × ℝ | f p.1 < p.2}
  have hU_open : IsOpen U := isOpen_lt (hf_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [U, Set.mem_ofPred_eq] at hx₁ hx₂
    have hle := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hle
    simp only [U, Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.smul_fst,
      Prod.fst_add]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_mul, zero_add, one_mul] at hle ⊢
      exact hle.trans_lt hx₂
    · have h1 : a * f x₁ < a * r₁ := mul_lt_mul_of_pos_left hx₁ ha_pos
      have h2 : b * f x₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hx₂.le hb
      exact hle.trans_lt (by linarith)
  have hx_not : (x, f x) ∉ U := by simp [U]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hU_conv hU_open hx_not
  let ℓ : E →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  set a : ℝ := φ (0, 1)
  have hφ_eq (y : E) (r : ℝ) : φ (y, r) = ℓ y + a * r := by
    have hyr : ((y, r) : E × ℝ) = (y, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hyr, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have ha_pos : 0 < a := by
    have hlt := hφ (x, f x + 1) (by simp [U])
    rw [hφ_eq, hφ_eq] at hlt
    linarith
  let xStar : E := (InnerProductSpace.toDual ℝ E).symm ((-a⁻¹) • ℓ)
  refine ⟨xStar, mem_subdiff_iff.mpr fun y ↦ ?_⟩
  have hle_ep : φ (x, f x) ≤ φ (y, f y) := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt := hφ (y, f y + ε / (2 * a)) (by
      simp only [U, Set.mem_ofPred_eq]
      linarith [div_pos hε (by positivity : 0 < 2 * a)])
    rw [hφ_eq, hφ_eq] at hlt
    have heq : a * (f y + ε / (2 * a)) = a * f y + ε / 2 := by
      field_simp [ha_pos.ne']
    rw [hφ_eq, hφ_eq]
    linarith
  rw [hφ_eq, hφ_eq] at hle_ep
  have hxy : ⟪xStar, y - x⟫_ℝ = -a⁻¹ * (ℓ y - ℓ x) := by
    change (InnerProductSpace.toDual ℝ E xStar) (y - x) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [smul_apply, smul_eq_mul, map_sub]
    ring
  rw [hxy]
  have hmul := mul_le_mul_of_nonneg_left (show a * (f x - f y) ≤ ℓ y - ℓ x by linarith)
    (inv_pos.mpr ha_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul] at hmul
  linarith

private lemma strongConvex_fenchelConjugate_spec {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    (∀ xStar : E, TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤) ∧
      (∀ xStar : E, HasGradientAt (fConj f) (gradient (fConj f) xStar) xStar) ∧
      TauCeti.HasLipschitzGrad μ⁻¹ (fConj f) (gradient (fConj f)) ∧
      (∀ xStar : E,
        TauCeti.subdifferential (innerₗ E)
          (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) xStar =
            {gradient (fConj f) xStar}) ∧
      IsCocoercive μ (gradient (fConj f)) ∧
      LipschitzWith (Real.toNNReal μ⁻¹) (gradient (fConj f)) :=
  VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    ⟨fun z ↦ EReal.coe_ne_bot (f z), 0, EReal.coe_ne_top (f 0)⟩
    (convex_epigraph_coe (hf.convexOn (fun _ ↦ by positivity)))
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
    hμ
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf)

/-- A continuous `μ`-strongly convex function (`μ > 0`) on a Hilbert space is coercive:
`f x → +∞` as `‖x‖ → +∞`. -/
theorem tendsto_atTop_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    Tendsto f (comap norm atTop) atTop := by
  obtain ⟨x₀Star, hx₀⟩ :=
    nonempty_subdiff_of_continuous_convexOn (hf.convexOn (fun _ ↦ by positivity)) hf_cont 0
  have hsc := VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  have hquad : ∀ x : E, f 0 - ‖x₀Star‖ * ‖x‖ + (μ / 2) * ‖x‖ ^ 2 ≤ f x := fun x ↦ by
    have hle := hsc.toReal_add_inner_add_sq_le hx₀ (EReal.coe_ne_top (f x))
    simp only [EReal.toReal_coe, sub_zero] at hle
    have hcs : -⟪x, x₀Star⟫_ℝ ≤ ‖x₀Star‖ * ‖x‖ := by
      rw [real_inner_comm]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm x₀Star x)
    linarith
  refine tendsto_atTop_mono hquad ?_
  have hquad_lim : Tendsto (fun t : ℝ ↦ f 0 - ‖x₀Star‖ * t + (μ / 2) * t ^ 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 1 (2 * (‖x₀Star‖ + |M - f 0| + 1) / μ), fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : 2 * (‖x₀Star‖ + |M - f 0| + 1) / μ ≤ t := (le_max_right _ _).trans ht
    have hmul : ‖x₀Star‖ + |M - f 0| + 1 ≤ (μ / 2) * t := by
      have h1 := mul_le_mul_of_nonneg_left ht2 (half_pos hμ).le
      have h2 : (μ / 2) * (2 * (‖x₀Star‖ + |M - f 0| + 1) / μ) = ‖x₀Star‖ + |M - f 0| + 1 := by
        field_simp [hμ.ne']
      linarith
    have hsq : |M - f 0| + 1 ≤ (μ / 2) * t ^ 2 - ‖x₀Star‖ * t := by
      have h1 := mul_le_mul_of_nonneg_left hmul (zero_le_one.trans ht1)
      have h2 := mul_le_mul_of_nonneg_right ht1 (by positivity : 0 ≤ |M - f 0| + 1)
      nlinarith [norm_nonneg x₀Star]
    linarith [le_abs_self (M - f 0)]
  exact hquad_lim.comp tendsto_comap

/-- For a continuous `μ`-strongly convex function (`μ > 0`) on a Hilbert space, the extended-real
Fenchel conjugate is everywhere finite. -/
theorem fenchelConjugate_coe_ne_top_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (xStar : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar ≠ ⊤ :=
  (strongConvex_fenchelConjugate_spec hμ hf hf_cont).1 xStar

/-- Supremum formula for `fConj` of a continuous `μ`-strongly convex function (`μ > 0`). -/
theorem fConj_eq_sSup_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (xStar : E) :
    fConj f xStar = sSup (Set.range fun y : E ↦ ⟪xStar, y⟫_ℝ - f y) :=
  fConj_eq_sSup (fenchelConjugate_coe_ne_top_of_strongConvexOn hμ hf hf_cont xStar)

/-- The Fenchel conjugate `fConj f` of a continuous `μ`-strongly convex function (`μ > 0`) is
globally convex on `Set.univ`. -/
theorem convexOn_fConj {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    ConvexOn ℝ Set.univ (fConj f) := by
  have hall := fenchelConjugate_coe_ne_top_of_strongConvexOn hμ hf hf_cont
  have hdom : {y : E | TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y ≠ ⊤} =
      Set.univ := Set.eq_univ_of_forall hall
  change ConvexOn ℝ Set.univ
    (fun y ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) y).toReal)
  simpa only [hdom] using TauCeti.convexOn_toReal_fenchelConjugate_coe f

/-- The Fenchel conjugate `fConj f` of a continuous `μ`-strongly convex function (`μ > 0`) is
coercive: `fConj f xStar → +∞` as `‖xStar‖ → +∞`. -/
theorem tendsto_fConj_atTop {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    Tendsto (fConj f) (comap norm atTop) atTop := by
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (hf_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f 0)
      zero_lt_one))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hlow : ∀ xStar : E, δ * ‖xStar‖ - (f 0 + 1) ≤ fConj f xStar := fun xStar ↦ by
    have hfin := fenchelConjugate_coe_ne_top_of_strongConvexOn hμ hf hf_cont xStar
    by_cases hx0 : xStar = 0
    · subst hx0
      have h0 := sub_le_fConj_of_ne_top hfin 0
      simp only [inner_zero_left, zero_sub, norm_zero, mul_zero] at h0 ⊢
      linarith
    · have hxn : 0 < ‖xStar‖ := norm_pos_iff.mpr hx0
      let y : E := (δ / ‖xStar‖) • xStar
      have hy_ball : y ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hδ_pos hxn).le, div_mul_cancel₀ _ hxn.ne']
        exact half_lt_self hr_pos
      have hfy : f y ≤ f 0 + 1 := by
        have hy_dist := Metric.mem_ball.mp (hr_ball hy_ball)
        rw [Real.dist_eq] at hy_dist
        linarith [(abs_lt.mp hy_dist).2]
      have hsub := sub_le_fConj_of_ne_top hfin y
      have hxy : ⟪y, xStar⟫_ℝ = δ * ‖xStar‖ := by
        dsimp only [y]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hxn.ne']
      linarith
  refine tendsto_atTop_mono hlow ?_
  have hlin : Tendsto (fun t : ℝ ↦ δ * t - (f 0 + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨(M + f 0 + 1) / δ, fun t ht ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left ht hδ_pos.le
    rw [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    linarith
  exact hlin.comp tendsto_comap

/-- The Fenchel conjugate `fConj f` of a continuous `μ`-strongly convex function (`μ > 0`) has
`(1 / μ)`-Lipschitz gradient `gradient (fConj f)`. -/
theorem hasLipschitzGrad_fConj {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    TauCeti.HasLipschitzGrad (1 / μ) (fConj f) (gradient (fConj f)) := by
  simpa only [one_div] using (strongConvex_fenchelConjugate_spec hμ hf hf_cont).2.2.1

/-- The Fenchel conjugate `fConj f` of a continuous `μ`-strongly convex function (`μ > 0`) is
Fréchet differentiable everywhere with gradient `gradient (fConj f) xStar`. -/
theorem hasGradientAt_fConj {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (xStar : E) :
    HasGradientAt (fConj f) (gradient (fConj f) xStar) xStar :=
  (strongConvex_fenchelConjugate_spec hμ hf hf_cont).2.1 xStar

/-- Quadratic smoothness upper bound (descent lemma) for the Fenchel conjugate of a continuous
`μ`-strongly convex function (`μ > 0`). -/
theorem fConj_apply_le_add_inner_add_sq {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (xStar yStar : E) :
    fConj f yStar ≤
      fConj f xStar + ⟪gradient (fConj f) xStar, yStar - xStar⟫_ℝ +
        (1 / (2 * μ)) * ‖yStar - xStar‖ ^ 2 := by
  have hdesc :=
    (hasLipschitzGrad_fConj hμ hf hf_cont).apply_le_add_inner_add_div_norm_sq xStar yStar
  rwa [show (1 / μ) / 2 = 1 / (2 * μ) by ring] at hdesc

/-- Fenchel's equality characterization for a continuous `μ`-strongly convex function (`μ > 0`):
`f x + fConj f xStar = ⟪x, xStar⟫_ℝ ↔ xStar ∈ subdiff f x`. -/
theorem add_fConj_eq_inner_iff_mem_subdiff {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) {x xStar : E} :
    f x + fConj f xStar = ⟪x, xStar⟫_ℝ ↔ xStar ∈ subdiff f x :=
  add_fConj_eq_inner_iff_mem_subdiff_of_ne_top
    (fenchelConjugate_coe_ne_top_of_strongConvexOn hμ hf hf_cont xStar)

/-- Conjugate-gradient inversion: for a continuous `μ`-strongly convex function (`μ > 0`),
`xStar ∈ subdiff f x ↔ gradient (fConj f) xStar = x`. -/
theorem mem_subdiff_iff_gradient_fConj_eq {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) {x xStar : E} :
    xStar ∈ subdiff f x ↔ gradient (fConj f) xStar = x := by
  have hflip : (innerₗ E).flip = innerₗ E := by ext u v; simp [innerₗ_apply_apply]
  have hbi : TauCeti.fenchelConjugate (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal))) = fun z ↦ (f z : EReal) :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (convex_epigraph_coe (hf.convexOn (fun _ ↦ by positivity)))
      (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
      (fun z ↦ EReal.coe_ne_bot (f z))
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) (x := x) (y := xStar)
    (by rw [hflip]; exact congrFun hbi x)
  rw [hflip] at hrec
  have hsing := (strongConvex_fenchelConjugate_spec hμ hf hf_cont).2.2.2.1 xStar
  rw [subdiff_def, ← hrec, hsing, Set.mem_singleton_iff, eq_comm]

/-- For a continuous `μ`-strongly convex function (`μ > 0`),
`xStar ∈ subdiff f (gradient (fConj f) xStar)` at every `xStar : E`. -/
theorem gradient_fConj_mem_subdiff {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) (xStar : E) :
    xStar ∈ subdiff f (gradient (fConj f) xStar) :=
  (mem_subdiff_iff_gradient_fConj_eq hμ hf hf_cont).mpr rfl

/-- If `xStar ∈ subdiff f x` for a continuous `μ`-strongly convex function (`μ > 0`), then
`gradient (fConj f) xStar = x`. -/
theorem gradient_fConj_eq_of_mem_subdiff {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) {x xStar : E}
    (hx : xStar ∈ subdiff f x) : gradient (fConj f) xStar = x :=
  (mem_subdiff_iff_gradient_fConj_eq hμ hf hf_cont).mp hx

/-- Existence and uniqueness of the constrained minimizer of a continuous `μ`-strongly convex
function (`μ > 0`) on any nonempty closed convex subset `C : Set E` of a Hilbert space. -/
theorem existsUnique_isMinOn_of_strongConvexOn {C : Set E} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_cont : Continuous f) :
    ∃! xHat : E, xHat ∈ C ∧ IsMinOn f C xHat := by
  obtain ⟨x₀Star, hx₀⟩ :=
    nonempty_subdiff_of_continuous_convexOn (hf.convexOn (fun _ ↦ by positivity)) hf_cont 0
  have hsc_e := VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  have hbd : BddBelow (f '' C) := by
    refine ⟨f 0 - ‖x₀Star‖ ^ 2 / (2 * μ), ?_⟩
    rintro _ ⟨y, _, rfl⟩
    have hle := hsc_e.toReal_add_inner_add_sq_le hx₀ (EReal.coe_ne_top (f y))
    simp only [EReal.toReal_coe, sub_zero] at hle
    have hcs : -⟪y, x₀Star⟫_ℝ ≤ ‖x₀Star‖ * ‖y‖ := by
      rw [real_inner_comm]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm x₀Star y)
    have hsq : 0 ≤ (μ / 2) * ‖y‖ ^ 2 - ‖x₀Star‖ * ‖y‖ + ‖x₀Star‖ ^ 2 / (2 * μ) := by
      rw [show (μ / 2) * ‖y‖ ^ 2 - ‖x₀Star‖ * ‖y‖ + ‖x₀Star‖ ^ 2 / (2 * μ) =
        (μ / 2) * (‖y‖ - ‖x₀Star‖ / μ) ^ 2 by field_simp [hμ.ne']; ring]
      positivity
    linarith
  set m : ℝ := sInf (f '' C)
  have hz_ex : ∀ n : ℕ, ∃ z ∈ C, f z < m + 1 / ((n : ℝ) + 1) := fun n ↦
    let ⟨_, ⟨z, hzC, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hC_ne.image f)
      (lt_add_of_pos_right m (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    ⟨z, hzC, hlt⟩
  choose z hzC hzm using hz_ex
  have hm_le : ∀ y ∈ C, m ≤ f y := fun y hy ↦ csInf_le hbd ⟨y, hy, rfl⟩
  have hpair (n k : ℕ) :
      ‖z n - z k‖ ^ 2 ≤ (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
    set mid : E := (1 / 2 : ℝ) • z n + (1 / 2 : ℝ) • z k
    have hmid_C : mid ∈ C :=
      hC_conv (hzC n) (hzC k) (by norm_num) (by norm_num) (by norm_num)
    have hcomb := hf.2 (Set.mem_univ (z n)) (Set.mem_univ (z k))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcomb
    have hmid_ge : m ≤ f mid := hm_le mid hmid_C
    have h8 : (μ / 8) * ‖z n - z k‖ ^ 2 ≤ (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) / 2 := by
      linarith [hzm n, hzm k]
    have hmul := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 8 / μ)
    rw [show (8 / μ) * ((μ / 8) * ‖z n - z k‖ ^ 2) = ‖z n - z k‖ ^ 2 by field_simp [hμ.ne'],
      show (8 / μ) * ((1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) / 2) =
        (4 / μ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) by ring] at hmul
    exact hmul
  have hcauchy : CauchySeq z := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (μ * ε ^ 2))
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hN1 : 8 / (μ * ε ^ 2) < (N : ℝ) + 1 := hN.trans (lt_add_one _)
    have hN_lt : (4 / μ) * (2 / ((N : ℝ) + 1)) < ε ^ 2 := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < μ * ε ^ 2)).mp hN1
      rw [div_mul_div_comm, show (4 : ℝ) * 2 = 8 by norm_num,
        div_lt_iff₀ (by positivity : 0 < μ * ((N : ℝ) + 1))]
      nlinarith
    have hsq_lt : ‖z n - z k‖ ^ 2 < ε ^ 2 := by
      have hle := (hpair n k).trans (mul_le_mul_of_nonneg_left (add_le_add hn_le hk_le)
        (by positivity : 0 ≤ 4 / μ))
      rw [show 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) by ring] at hle
      exact hle.trans_lt hN_lt
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (z n - z k)]
  obtain ⟨xHat, hxHat_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxHat_C : xHat ∈ C := hC_closed.mem_of_tendsto hxHat_lim (Eventually.of_forall hzC)
  have hxHat_min : IsMinOn f C xHat := fun y hy ↦ by
    have hf_lim : Tendsto (fun n ↦ f (z n)) atTop (𝓝 (f xHat)) :=
      (hf_cont.tendsto xHat).comp hxHat_lim
    have h1 : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa only [add_zero, one_div] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle_m : f xHat ≤ m :=
      le_of_tendsto_of_tendsto hf_lim h1 (Eventually.of_forall fun n ↦ (hzm n).le)
    exact hle_m.trans (hm_le y hy)
  refine ⟨xHat, ⟨hxHat_C, hxHat_min⟩, fun x' ⟨hx'_C, hx'_min⟩ ↦ ?_⟩
  have hC_sc : StrongConvexOn C μ f :=
    ⟨hC_conv, fun _ _ _ _ _ _ ha hb hab ↦ hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  exact hC_sc.eq_of_isMinOn hμ hx'_C hxHat_C hx'_min hxHat_min

end HilbertStrongConvex

section ProblemPB

/-- Existence and uniqueness of the minimum-$f$ solution to a consistent linear system
`A *ᵥ x.ofLp = b.ofLp` in `EuclideanSpace ℝ (Fin n)` for a `μ`-strongly convex potential
(`μ > 0`). -/
theorem existsUnique_isMinOn_linearSystem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hcons : ∃ x : EuclideanSpace ℝ (Fin n), A *ᵥ x.ofLp = b.ofLp)
    {μ : ℝ} (hμ : 0 < μ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : StrongConvexOn Set.univ μ f) :
    ∃! xHat : EuclideanSpace ℝ (Fin n),
      xHat ∈ {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp = b.ofLp} ∧
        IsMinOn f {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp = b.ofLp} xHat := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp = b.ofLp}
  have hC_ne : C.Nonempty := hcons
  have hC_eq : C = A.toEuclideanLin ⁻¹' {b} := by
    ext x
    simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Matrix.toLpLin_apply]
    exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩
  have hC_closed : IsClosed C := by
    rw [hC_eq]
    exact isClosed_singleton.preimage A.toEuclideanLin.continuous_of_finiteDimensional
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    exact (convex_singleton b).linear_preimage A.toEuclideanLin
  exact existsUnique_isMinOn_of_strongConvexOn hC_ne hC_closed hC_conv hμ hf
    (continuous_of_convexOn_univ (hf.convexOn (fun _ ↦ by positivity)))

end ProblemPB

/-! ### 4. Bregman distance and one-step descent -/

section BregmanDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Bregman distance $D_f^{x^*}(x, y) = f(y) - f(x) - \langle x^*, y - x\rangle$
between `x` and `y` with respect to `f : E → ℝ` and subgradient `xStar ∈ subdiff f x`. -/
def bregmanDist (f : E → ℝ) (xStar x y : E) : ℝ :=
  f y - f x - ⟪xStar, y - x⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2607_16003.bregmanDist`. -/
theorem bregmanDist_def (f : E → ℝ) (xStar x y : E) :
    bregmanDist f xStar x y = f y - f x - ⟪xStar, y - x⟫_ℝ := rfl

/-- The Bregman distance from `x` to `x` vanishes. -/
@[simp, grind =]
theorem bregmanDist_self (f : E → ℝ) (xStar x : E) : bregmanDist f xStar x x = 0 := by
  simp [bregmanDist]

/-- Conjugate form of the Bregman distance: if `xStar ∈ subdiff f x`, then
$D_f^{x^*}(x, y) = f^*(x^*) - \langle x^*, y\rangle + f(y)$. -/
theorem bregmanDist_eq_fConj {f : E → ℝ} {xStar x : E} (hx : xStar ∈ subdiff f x) (y : E) :
    bregmanDist f xStar x y = fConj f xStar - ⟪xStar, y⟫_ℝ + f y := by
  have hfy := add_fConj_eq_inner_of_mem_subdiff hx
  have hcomm : ⟪xStar, x⟫_ℝ = ⟪x, xStar⟫_ℝ := real_inner_comm _ _
  rw [bregmanDist_def, inner_sub_right]
  linarith

/-- Quadratic lower bound on the Bregman distance for a `μ`-strongly convex function:
$(\mu / 2) \|x - y\|^2 \le D_f^{x^*}(x, y)$ whenever `xStar ∈ subdiff f x`. -/
theorem bregmanDist_ge_half_mul_norm_sq {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) {xStar x : E} (hx : xStar ∈ subdiff f x) (y : E) :
    (μ / 2) * ‖x - y‖ ^ 2 ≤ bregmanDist f xStar x y := by
  have hsc := VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  have hle := hsc.toReal_add_inner_add_sq_le hx (EReal.coe_ne_top (f y))
  simp only [EReal.toReal_coe, norm_sub_rev y x] at hle
  have hcomm : ⟪xStar, y - x⟫_ℝ = ⟪y - x, xStar⟫_ℝ := real_inner_comm _ _
  rw [bregmanDist_def]
  linarith

/-- Nonnegativity of the Bregman distance whenever `xStar ∈ subdiff f x`. -/
theorem bregmanDist_nonneg {f : E → ℝ} {xStar x : E} (hx : xStar ∈ subdiff f x) (y : E) :
    0 ≤ bregmanDist f xStar x y := by
  have hsub := mem_subdiff_iff.mp hx y
  rw [bregmanDist_def]
  linarith

/-- Definiteness of the Bregman distance for a `μ`-strongly convex function (`μ > 0`):
$D_f^{x^*}(x, y) = 0 \iff x = y$ whenever `xStar ∈ subdiff f x`. -/
theorem bregmanDist_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ μ f) {xStar x : E} (hx : xStar ∈ subdiff f x) (y : E) :
    bregmanDist f xStar x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by subst heq; simp⟩
  have hle := bregmanDist_ge_half_mul_norm_sq hf hx y
  rw [h0] at hle
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Bregman three-point identity: for arbitrary `x, y, z : E` and `xStar, yStar : E`,
$D_f^{x^*}(x, z) = D_f^{x^*}(x, y) + D_f^{y^*}(y, z) + \langle y^* - x^*, z - y \rangle$. -/
theorem bregmanDist_three_point (f : E → ℝ) (xStar x yStar y z : E) :
    bregmanDist f xStar x z =
      bregmanDist f xStar x y + bregmanDist f yStar y z + ⟪yStar - xStar, z - y⟫_ℝ := by
  rw [bregmanDist_def, bregmanDist_def, bregmanDist_def, inner_sub_left,
    show z - x = (z - y) + (y - x) by abel, inner_add_right]
  ring

/-- Deterministic one-step Bregman descent bound in subgradient form for `1`-strongly convex `f`. -/
theorem bregmanDist_oneStep_le_of_mem_subdiff {f : E → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {x₀ x₀Star x₁ x₁Star d xHat : E} {η : ℝ}
    (hx₀ : x₀Star ∈ subdiff f x₀) (hx₁Star : x₁Star = x₀Star - η • d) :
    bregmanDist f x₁Star x₁ xHat ≤
      bregmanDist f x₀Star x₀ xHat + η * ⟪d, xHat - x₀⟫_ℝ + (η ^ 2 / 2) * ‖d‖ ^ 2 := by
  have h3 := bregmanDist_three_point f x₀Star x₀ x₁Star x₁ xHat
  have hlb := bregmanDist_ge_half_mul_norm_sq hf hx₀ x₁
  have hdiff : x₁Star - x₀Star = -(η • d) := by rw [hx₁Star]; abel
  have hin : -⟪x₁Star - x₀Star, xHat - x₁⟫_ℝ =
      η * ⟪d, xHat - x₀⟫_ℝ + η * ⟪d, x₀ - x₁⟫_ℝ := by
    rw [hdiff, inner_neg_left, neg_neg, real_inner_smul_left,
      show xHat - x₁ = (xHat - x₀) + (x₀ - x₁) by abel, inner_add_right]
    ring
  have hsq : 0 ≤ ‖(x₀ - x₁) - η • d‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm d (x₀ - x₁)] at hsq
  linarith

/-- Deterministic one-step Bregman descent lemma for continuous `1`-strongly convex `f` on a
Hilbert space. -/
theorem bregmanDist_oneStep_le [CompleteSpace E] {f : E → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    (hf_cont : Continuous f) {x₀ x₀Star x₁ x₁Star d xHat : E} {η : ℝ}
    (hx₀ : x₀ = gradient (fConj f) x₀Star)
    (hx₁Star : x₁Star = x₀Star - η • d)
    (hx₁ : x₁ = gradient (fConj f) x₁Star) :
    bregmanDist f x₁Star x₁ xHat ≤
      bregmanDist f x₀Star x₀ xHat + η * ⟪d, xHat - x₀⟫_ℝ + (η ^ 2 / 2) * ‖d‖ ^ 2 := by
  have hsub₀ : x₀Star ∈ subdiff f x₀ :=
    hx₀ ▸ gradient_fConj_mem_subdiff zero_lt_one hf hf_cont x₀Star
  have hsub₁ : x₁Star ∈ subdiff f x₁ :=
    hx₁ ▸ gradient_fConj_mem_subdiff zero_lt_one hf hf_cont x₁Star
  rw [bregmanDist_eq_fConj hsub₁ xHat, bregmanDist_eq_fConj hsub₀ xHat]
  have hlip := fConj_apply_le_add_inner_add_sq zero_lt_one hf hf_cont x₀Star x₁Star
  have hdiff : x₁Star - x₀Star = -(η • d) := by rw [hx₁Star]; abel
  rw [← hx₀, hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hlip
  have hlin : ⟪x₁Star, xHat⟫_ℝ = ⟪x₀Star, xHat⟫_ℝ - η * ⟪d, xHat⟫_ℝ := by
    rw [hx₁Star, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm d x₀,
    show (1 : ℝ) / (2 * 1) * (η ^ 2 * ‖d‖ ^ 2) = (η ^ 2 / 2) * ‖d‖ ^ 2 by ring] at hlip
  rw [inner_sub_right, mul_sub, hlin]
  linarith

end BregmanDistance

/-! ### 5. Sparse Kaczmarz potential and error bound assumption -/

section SparsePotential

/-- The sparse Kaczmarz potential $f(x) = \lambda \|x\|_1 + \frac{1}{2} \|x\|_2^2$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sparseL1L2 {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_16003.sparseL1L2`. -/
theorem sparseL1L2_def {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sparseL1L2 lam x = lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem sparseL1L2_zero {n : ℕ} (lam : ℝ) : sparseL1L2 lam (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [sparseL1L2_def]

/-- For `0 ≤ lam`, `sparseL1L2 lam` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_sparseL1L2 {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ 1 (sparseL1L2 lam : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ sparseL1L2 lam x - 1 / 2 * ‖x‖ ^ 2) =
      fun x ↦ lam * ∑ j : Fin n, |x j| := by
    ext x
    rw [sparseL1L2_def]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsum : ∑ j : Fin n, |(a • x + b • y) j| ≤
      a * (∑ j : Fin n, |x j|) + b * (∑ j : Fin n, |y j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc lam * ∑ j : Fin n, |(a • x + b • y) j|
      ≤ lam * (a * (∑ j : Fin n, |x j|) + b * (∑ j : Fin n, |y j|)) :=
        mul_le_mul_of_nonneg_left hsum hlam
    _ = a * (lam * ∑ j : Fin n, |x j|) + b * (lam * ∑ j : Fin n, |y j|) := by ring

/-- Continuity of `sparseL1L2 lam` on `EuclideanSpace ℝ (Fin n)` for every `lam : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sparseL1L2 {n : ℕ} (lam : ℝ) :
    Continuous (sparseL1L2 lam : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [show (sparseL1L2 lam : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2 from funext (sparseL1L2_def lam)]
  have hcomp : ∀ j : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |x j|) := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).abs
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, |x j|) := by
    have hsub : ∀ s : Finset (Fin n),
        Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, |x j|) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s has ih => simp only [Finset.sum_insert has]; exact (hcomp a).add ih
    exact hsub Finset.univ
  exact (continuous_const.mul hsum).add (continuous_const.mul (continuous_norm.pow 2))

private lemma mul_softThreshold_sub_lam_abs {lam t : ℝ} (hlam : 0 ≤ lam) :
    t * Real.softThreshold lam t - lam * |Real.softThreshold lam t| =
      (Real.softThreshold lam t) ^ 2 := by
  rcases le_or_gt |t| lam with habs | habs
  · simp [Real.softThreshold_of_abs_le habs]
  · rcases lt_abs.mp habs with ht | ht
    · have hs := Real.softThreshold_of_ge hlam ht.le
      rw [abs_of_nonneg (by linarith), hs]; ring
    · have hs := Real.softThreshold_of_le_neg hlam (by linarith)
      rw [abs_of_nonpos (by linarith), hs]; ring

private lemma inner_softThreshold_sub_sparseL1L2 {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ⟪xStar, EuclideanSpace.softThreshold lam xStar⟫_ℝ -
        sparseL1L2 lam (EuclideanSpace.softThreshold lam xStar) =
      (1 / 2) * ‖EuclideanSpace.softThreshold lam xStar‖ ^ 2 := by
  set s := EuclideanSpace.softThreshold lam xStar
  have hid : ⟪xStar, s⟫_ℝ - lam * (∑ j : Fin n, |s j|) = ‖s‖ ^ 2 := by
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [s, EuclideanSpace.softThreshold_apply, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    exact mul_softThreshold_sub_lam_abs (t := xStar j) hlam
  rw [sparseL1L2_def]
  linarith

/-- Explicit formula for the Fenchel conjugate of `sparseL1L2 lam` (`0 ≤ lam`):
$f^*(x^*) = \frac{1}{2} \|S_\lambda(x^*)\|_2^2$. -/
theorem fConj_sparseL1L2 {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    fConj (sparseL1L2 lam) xStar = (1 / 2) * ‖EuclideanSpace.softThreshold lam xStar‖ ^ 2 := by
  set s := EuclideanSpace.softThreshold lam xStar
  have hval := inner_softThreshold_sub_sparseL1L2 hlam xStar
  have hfin := fenchelConjugate_coe_ne_top_of_strongConvexOn zero_lt_one
    (strongConvexOn_sparseL1L2 hlam) (continuous_sparseL1L2 lam) xStar
  refine le_antisymm ?_ ?_
  · have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (sparseL1L2 lam z : EReal)) xStar ≤
        (((1 / 2) * ‖s‖ ^ 2 : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ _) fun y ↦ ?_
      rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hgap := EuclideanSpace.proximal_gap_softThreshold hlam xStar y
      rw [norm_sub_sq_real xStar s, norm_sub_sq_real xStar y] at hgap
      have hys : 0 ≤ (1 / 2 : ℝ) * ‖y - s‖ ^ 2 := by positivity
      rw [sparseL1L2_def] at hval ⊢
      linarith
    rw [← TauCeti.coe_toReal_fenchelConjugate_coe hfin, EReal.coe_le_coe_iff] at hle
    exact hle
  · have hsub := sub_le_fConj_of_ne_top hfin s
    rw [real_inner_comm] at hsub
    linarith

/-- Gradient formula for the Fenchel conjugate of `sparseL1L2 lam` (`0 ≤ lam`):
$\nabla f^*(x^*) = S_\lambda(x^*)$. -/
theorem gradient_fConj_sparseL1L2 {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    gradient (fConj (sparseL1L2 lam)) xStar = EuclideanSpace.softThreshold lam xStar := by
  set s := EuclideanSpace.softThreshold lam xStar
  have hsc := strongConvexOn_sparseL1L2 (n := n) hlam
  have hcont := continuous_sparseL1L2 (n := n) lam
  have hconv := convexOn_fConj zero_lt_one hsc hcont
  have hd := (hasGradientAt_fConj zero_lt_one hsc hcont xStar).hasFDerivAt
  have hsub : s ∈ subdiff (fConj (sparseL1L2 lam)) xStar := by
    rw [mem_subdiff_iff]
    intro yStar
    have hfin := fenchelConjugate_coe_ne_top_of_strongConvexOn zero_lt_one hsc hcont yStar
    have hle := sub_le_fConj_of_ne_top hfin s
    have hval := inner_softThreshold_sub_sparseL1L2 hlam xStar
    rw [← fConj_sparseL1L2 hlam xStar] at hval
    have hcomm1 : ⟪s, yStar⟫_ℝ = ⟪yStar, s⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪s, xStar⟫_ℝ = ⟪xStar, s⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right]
    linarith
  rw [subdiff_def, TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv hd] at hsub
  exact hsub.symm

/-- Fréchet differentiability and gradient of the Fenchel conjugate of `sparseL1L2 lam` (`0 ≤ lam`):
`HasGradientAt (fConj (sparseL1L2 lam)) (EuclideanSpace.softThreshold lam xStar) xStar`. -/
theorem hasGradientAt_fConj_sparseL1L2 {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fConj (sparseL1L2 lam)) (EuclideanSpace.softThreshold lam xStar) xStar := by
  rw [← gradient_fConj_sparseL1L2 hlam xStar]
  exact hasGradientAt_fConj zero_lt_one (strongConvexOn_sparseL1L2 hlam)
    (continuous_sparseL1L2 lam) xStar

end SparsePotential

section ErrorBound

/-- The Bregman error bound assumption for a linear system $A x = b$, potential $f$, solution
$\hat{x}$, and error bound constant $\theta > 0$: for every primal-dual pair $(x, x^*)$ with
$x^* \in \partial f(x) \cap \mathcal{R}(A^\top)$, one has
$\theta D_f^{x^*}(x, \hat{x}) \le \|A x - b\|_2^2$. -/
def HasBregmanErrorBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x xStar : EuclideanSpace ℝ (Fin n),
    xStar ∈ subdiff f x → xStar ∈ LinearMap.range Aᵀ.toEuclideanLin →
      θ * bregmanDist f xStar x xHat ≤ ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_16003.HasBregmanErrorBound`. -/
theorem hasBregmanErrorBound_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasBregmanErrorBound A b f xHat θ =
      (0 < θ ∧ ∀ x xStar : EuclideanSpace ℝ (Fin n),
        xStar ∈ subdiff f x → xStar ∈ LinearMap.range Aᵀ.toEuclideanLin →
          θ * bregmanDist f xStar x xHat ≤ ‖A.toEuclideanLin x - b‖ ^ 2) := rfl

section ErrorBoundAPI

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {xHat : EuclideanSpace ℝ (Fin n)} {θ : ℝ}

/-- Characterization of `Papers.arxiv_2607_16003.HasBregmanErrorBound`. -/
@[simp, grind =]
theorem hasBregmanErrorBound_iff :
    HasBregmanErrorBound A b f xHat θ ↔
      0 < θ ∧ ∀ x xStar : EuclideanSpace ℝ (Fin n),
        xStar ∈ subdiff f x → xStar ∈ LinearMap.range Aᵀ.toEuclideanLin →
          θ * bregmanDist f xStar x xHat ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := Iff.rfl

/-- Positivity of the error bound constant $\theta > 0$ from `HasBregmanErrorBound`. -/
theorem HasBregmanErrorBound.pos (h : HasBregmanErrorBound A b f xHat θ) : 0 < θ := h.1

/-- The Bregman error bound inequality $\theta D_f^{x^*}(x, \hat{x}) \le \|A x - b\|_2^2$ for any
$x^* \in \partial f(x) \cap \mathcal{R}(A^\top)$. -/
theorem HasBregmanErrorBound.bound (h : HasBregmanErrorBound A b f xHat θ)
    {x xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ subdiff f x)
    (hr : xStar ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    θ * bregmanDist f xStar x xHat ≤ ‖A.toEuclideanLin x - b‖ ^ 2 :=
  h.2 x xStar hx hr

end ErrorBoundAPI

/-- Concrete non-vacuity witness for `HasBregmanErrorBound`: for the identity matrix on
$\mathbb{R}^n$, $f(x) = \frac{1}{2}\|x\|_2^2 = \mathrm{sparseL1L2}\ 0\ x$, and exact solution
$\hat{x} = b$, the error bound holds with $\theta = 2$. -/
theorem hasBregmanErrorBound_one_half_norm_sq {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    HasBregmanErrorBound (1 : Matrix (Fin n) (Fin n) ℝ) b (sparseL1L2 0) b 2 := by
  refine ⟨by norm_num, fun x xStar hx _ ↦ ?_⟩
  have hx_eq : xStar = x := by
    have hg := gradient_fConj_eq_of_mem_subdiff zero_lt_one
      (strongConvexOn_sparseL1L2 (n := n) le_rfl) (continuous_sparseL1L2 0) hx
    rw [gradient_fConj_sparseL1L2 le_rfl, EuclideanSpace.softThreshold_zero_left] at hg
    exact hg
  rw [hx_eq, bregmanDist_def, sparseL1L2_def, sparseL1L2_def, Matrix.toLpLin_one,
    LinearMap.id_apply]
  simp only [zero_mul, zero_add]
  have hexp : ‖b‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, b - x⟫_ℝ + ‖b - x‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real x (b - x)
  rw [norm_sub_rev x b]
  linarith

end ErrorBound

end Papers.arxiv_2607_16003
