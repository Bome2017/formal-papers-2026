/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Peyman Mohajerin
   Esfahani, Sergio Grammatico, "A Hybrid Algorithm for Monotone Variational Inequalities",
   arXiv:2604.03658 (v1), https://arxiv.org/abs/2604.03658. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize

import TauCeti.Analysis.Convex.Differentiability

/-!
# Mixed Variational Inequalities, Proximal Residuals, and Restricted Gap Merit Functions

Foundational variational-inequality definitions, proximal optimality characterizations, affine
momentum norm identities, ergodic averages, restricted gap merit functions, and canonical problem
reductions for adaptive golden-ratio methods with variable momentum.

## Main declarations

- **Effective domain and `TauCeti.InGamma0` bridges**: `effectiveDom`, `effectiveDom_def`,
  `mem_effectiveDom_iff`, `effectiveDom_nonempty_of_isProper`,
  `effectiveDom_nonempty_of_inGamma0`, `convex_effectiveDom`, `convex_effectiveDom_of_inGamma0`,
  `convexOn_toReal_effectiveDom`, `isProperPotential_of_inGamma0`,
  `isStronglyConvexWith_zero_of_inGamma0`, `inGamma0_charIndicator`, `effectiveDom_charIndicator`,
  `inGamma0_zero`, `effectiveDom_zero`.
- **Mixed variational inequality and merit function**: `meritPsi`, `meritPsi_def`,
  `meritPsi_apply`, `meritPsi_self`, `meritPsi_zero_right`, `meritPsi_charIndicator_right`,
  `convexOn_meritPsi_right`, `IsMixedVISolution`, `isMixedVISolution_def`,
  `isMixedVISolution_iff`, `IsMixedVISolution.mem_effectiveDom`,
  `IsMixedVISolution.meritPsi_nonneg`, `isMixedVISolution_iff_ereal`,
  `isMixedVISolution_charIndicator_iff`, `isMixedVISolution_zero_iff`,
  `meritPsi_add_meritPsi_swap`, `meritPsi_le_inner_add_sub_of_monotone`,
  `meritPsi_nonpos_of_isMixedVISolution`, `isMixedVISolution_iff_forall_meritPsi_nonpos`.
- **Proximal optimality, proximal residuals, and affine momentum identities**:
  `eq_proximalOp_iff_inner_ge_sub`, `proximalOp_mem_effectiveDom`, `inner_proximalOp_ge_sub`,
  `eq_proximalOp_one_iff_inner_ge_sub`, `proximalOp_charIndicator_eq_hilbertProjection`,
  `proximalOp_zero`, `proxResidual`, `proxResidual_def`, `proxResidual_apply`, `proxResidualNorm`,
  `proxResidualNorm_def`, `proxResidualNorm_apply`, `proxResidualNorm_nonneg`,
  `proxResidualNorm_mono`, `proxResidualNorm_div_anti`, `proxResidual_eq_zero_iff`,
  `proxResidualNorm_eq_zero_iff`, `norm_affineComb_sq`, `norm_sub_sq_of_extrapolated_momentum`.
- **Ergodic averages and restricted gap function**: `ergodicAvg`, `ergodicAvg_def`,
  `ergodicAvg_apply`, `ergodicAvg_mem_effectiveDom`, `meritPsi_ergodicAvg_le`, `restrictedBallDom`,
  `restrictedBallDom_def`, `mem_restrictedBallDom_iff`, `nonempty_restrictedBallDom`,
  `convex_restrictedBallDom`, `restrictedGap`, `restrictedGap_def`, `restrictedGap_apply`,
  `bddAbove_image_meritPsi_restrictedBallDom`, `meritPsi_le_restrictedGap`, `restrictedGap_le_iff`,
  `restrictedGap_nonneg`, `convexOn_restrictedGap`, `isMixedVISolution_of_restrictedGap_nonpos`,
  `isMixedVISolution_of_restrictedGap_eq_zero`.
- **Canonical problem reductions**: `isMixedVISolution_gradient_iff_isMin`,
  `IsCompositeSaddlePoint`, `isCompositeSaddlePoint_def`, `isCompositeSaddlePoint_iff`,
  `saddleOperator`, `saddleOperator_def`, `saddleOperator_apply`, `saddlePotential`,
  `saddlePotential_def`, `saddlePotential_apply`, `inGamma0_saddlePotential`,
  `isMixedVISolution_saddleOperator_iff`, `isMixedVISolution_id_sub_zero_iff`,
  `isMonotoneOperator_id_sub_of_lipschitzWith_one`.

## Source correspondence

Read against `main.tex` (`arXiv:2604.03658v1`):

- Section I (lines 142–161): Eq. (1) (`IsMixedVISolution`, `isMixedVISolution_iff_ereal`),
  Eq. (2) (`isMixedVISolution_charIndicator_iff`, `meritPsi_charIndicator_right`,
  `inGamma0_charIndicator`, `effectiveDom_charIndicator`,
  `proximalOp_charIndicator_eq_hilbertProjection`), composite minimization
  (`isMixedVISolution_gradient_iff_isMin`), convex-concave saddle-point problem
  (`IsCompositeSaddlePoint`, `saddleOperator`, `saddlePotential`, `inGamma0_saddlePotential`,
  `isMixedVISolution_saddleOperator_iff`), and fixed-point reformulation
  (`isMixedVISolution_id_sub_zero_iff`, `isMonotoneOperator_id_sub_of_lipschitzWith_one`,
  `isMixedVISolution_zero_iff`, `inGamma0_zero`).
- Preliminaries (lines 216, 285–301, 351–354, 403): proximal residual (`proxResidual`,
  `proxResidualNorm`, `proxResidual_eq_zero_iff`, `proxResidualNorm_eq_zero_iff`,
  `proxResidualNorm_mono`, `proxResidualNorm_div_anti`), Eq. (3a)
  (`eq_proximalOp_iff_inner_ge_sub`, `eq_proximalOp_one_iff_inner_ge_sub`,
  `proximalOp_mem_effectiveDom`, `inner_proximalOp_ge_sub`), Eq. (3b) (`norm_affineComb_sq`),
  merit function $\Psi(x, y)$ (`meritPsi`, `convexOn_meritPsi_right`,
  `meritPsi_le_inner_add_sub_of_monotone`, `meritPsi_nonpos_of_isMixedVISolution`,
  `isMixedVISolution_iff_forall_meritPsi_nonpos`), and Eq. (10)
  (`norm_sub_sq_of_extrapolated_momentum`).
- Ergodic sequence $X_k$ and restricted gap $e_r(y)$ (Theorem 3.1, lines 526–533, Section V
  Appendix lines 882–895): `ergodicAvg`, `ergodicAvg_mem_effectiveDom`, `meritPsi_ergodicAvg_le`,
  `restrictedBallDom`, `restrictedGap`, `bddAbove_image_meritPsi_restrictedBallDom`,
  `meritPsi_le_restrictedGap`, `restrictedGap_le_iff`, `restrictedGap_nonneg`,
  `convexOn_restrictedGap`, `isMixedVISolution_of_restrictedGap_nonpos`,
  `isMixedVISolution_of_restrictedGap_eq_zero`.

## Formalization notes

- In the Section V (Appendix) proof of Theorem 3.1 (line 887), the summary of Lemma 3 of Malitsky
  (2020) writes $\|\tilde{x} - \hat{x}\| \le r$ when concluding that $e_r(\tilde{x}) = 0$ implies
  $\tilde{x}$ solves Eq. (1); the strict interior bound $\|\tilde{x} - \hat{x}\| < r$ is needed so
  test segments toward arbitrary points of $\mathrm{dom}\, g$ stay inside $\mathbb{B}(\hat{x}, r)$
  (`isMixedVISolution_of_restrictedGap_nonpos`, `isMixedVISolution_of_restrictedGap_eq_zero`).
- In the intermediate fraction on line 888, the weights $\lambda_i$ in
  $\sum_{i=1}^k \lambda_i \Psi(x, x^i)$ are omitted in the numerator (`meritPsi_ergodicAvg_le`).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace

namespace Papers.arxiv_2604_03658

open VariationalAnalysis

/-! ### 1. Effective domain and `TauCeti.InGamma0` bridges -/

section EffectiveDomBasic

variable {E : Type*}

/-- The *effective domain* $\mathrm{dom}\, g = \{x \in E \mid g(x) \neq +\infty\}$ of an
extended-real functional $g : E \to \overline{\mathbb{R}}$. -/
def effectiveDom (g : E → EReal) : Set E := {x : E | g x ≠ ⊤}
/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def (g : E → EReal) : effectiveDom g = {x : E | g x ≠ ⊤} := rfl
/-- Membership characterization of `effectiveDom`. -/
@[simp, grind =] theorem mem_effectiveDom_iff {g : E → EReal} {x : E} :
    x ∈ effectiveDom g ↔ g x ≠ ⊤ := Iff.rfl
/-- Every proper functional (`TauCeti.IsProper`) has nonempty effective domain. -/
theorem effectiveDom_nonempty_of_isProper {g : E → EReal} (hg : TauCeti.IsProper g) :
    (effectiveDom g).Nonempty := hg.exists_ne_top
/-- The effective domain of the characteristic indicator $\delta_S$ equals $S$. -/
@[simp] theorem effectiveDom_charIndicator (S : Set E) : effectiveDom (charIndicator S) = S :=
  setOf_charIndicator_ne_top S
/-- The effective domain of $0 : E \to \overline{\mathbb{R}}$ is `Set.univ`. -/
@[simp] theorem effectiveDom_zero : effectiveDom (0 : E → EReal) = Set.univ :=
  eq_univ_of_forall fun _ ↦ EReal.coe_ne_top 0

private lemma toReal_charIndicator (S : Set E) (x : E) : (charIndicator S x).toReal = 0 := by
  by_cases hx : x ∈ S <;> simp [hx]

end EffectiveDomBasic

section EffectiveDomConvex

/-- The effective domain of any extended-real functional with convex real epigraph is convex. -/
theorem convex_effectiveDom {E : Type*} [AddCommMonoid E] [SMul ℝ E] {g : E → EReal}
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) : Convex ℝ (effectiveDom g) :=
  TauCeti.convex_setOf_ne_top hg

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- Every functional in $\Gamma_0(E)$ (`TauCeti.InGamma0`) has nonempty effective domain. -/
theorem effectiveDom_nonempty_of_inGamma0 {g : E → EReal} (hg : TauCeti.InGamma0 g) :
    (effectiveDom g).Nonempty := effectiveDom_nonempty_of_isProper hg.isProper
/-- Every functional in $\Gamma_0(E)$ has convex effective domain. -/
theorem convex_effectiveDom_of_inGamma0 {g : E → EReal} (hg : TauCeti.InGamma0 g) :
    Convex ℝ (effectiveDom g) := convex_effectiveDom hg.convex_epigraph
/-- For $g \in \Gamma_0(E)$, $x \mapsto (g(x)).\mathrm{toReal}$ is convex on `effectiveDom g`. -/
theorem convexOn_toReal_effectiveDom {g : E → EReal} (hg : TauCeti.InGamma0 g) :
    ConvexOn ℝ (effectiveDom g) (fun x ↦ (g x).toReal) :=
  TauCeti.convexOn_toReal hg.convex_epigraph hg.isProper.ne_bot
/-- Bridge from `TauCeti.InGamma0` to `VariationalAnalysis.IsProperPotential`. -/
theorem isProperPotential_of_inGamma0 {g : E → EReal} (hg : TauCeti.InGamma0 g) :
    IsProperPotential g := isProperPotential_iff.mpr ⟨hg.isProper.ne_bot, hg.isProper.exists_ne_top⟩
/-- The characteristic indicator $\delta_S$ of any nonempty, convex, closed subset $S \subseteq E$
belongs to $\Gamma_0(E)$. -/
theorem inGamma0_charIndicator {S : Set E} (hne : S.Nonempty) (hconv : Convex ℝ S)
    (hclosed : IsClosed S) : TauCeti.InGamma0 (charIndicator S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact TauCeti.inGamma0_iff.mpr
    ⟨TauCeti.isProper_iff.mpr ⟨charIndicator_ne_bot S, x₀,
        by rw [charIndicator_of_mem hx₀]; exact EReal.coe_ne_top 0⟩,
      convex_epigraph_charIndicator_iff.mpr hconv,
      lowerSemicontinuous_charIndicator_iff.mpr hclosed⟩
/-- The identically zero functional $0 : E \to \overline{\mathbb{R}}$ belongs to $\Gamma_0(E)$. -/
theorem inGamma0_zero : TauCeti.InGamma0 (0 : E → EReal) := by
  change TauCeti.InGamma0 (fun _ : E ↦ ((0 : ℝ) : EReal))
  exact TauCeti.inGamma0_coe_of_convexOn (convexOn_const 0 convex_univ) continuous_const

end EffectiveDomConvex

section Gamma0InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every $g \in \Gamma_0(V)$ on a real inner product space is $0$-strongly convex. -/
theorem isStronglyConvexWith_zero_of_inGamma0 {g : V → EReal} (hg : TauCeti.InGamma0 g) :
    IsStronglyConvexWith 0 g := isStronglyConvexWith_zero_iff.mpr hg.convex_epigraph

end Gamma0InnerProduct

/-! ### 2. Mixed variational inequality, constrained VI, and merit function $\Psi$ -/

section MixedVIAndMerit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *mixed variational inequality merit function*
$\Psi(x, y) := \langle F(x), y - x \rangle + \mathrm{re}(g(y)) - \mathrm{re}(g(x))$. -/
def meritPsi (F : V → V) (g : V → EReal) (x y : V) : ℝ :=
  ⟪F x, y - x⟫_ℝ + (g y).toReal - (g x).toReal
/-- Definitional unfolding of `meritPsi`. -/
theorem meritPsi_def (F : V → V) (g : V → EReal) :
    meritPsi F g = fun x y ↦ ⟪F x, y - x⟫_ℝ + (g y).toReal - (g x).toReal := rfl
/-- Pointwise evaluation formula for `meritPsi`. -/
@[grind =] theorem meritPsi_apply (F : V → V) (g : V → EReal) (x y : V) :
    meritPsi F g x y = ⟪F x, y - x⟫_ℝ + (g y).toReal - (g x).toReal := rfl
/-- Diagonal vanishing $\Psi(x, x) = 0$. -/
@[simp] theorem meritPsi_self (F : V → V) (g : V → EReal) (x : V) : meritPsi F g x x = 0 := by
  simp [meritPsi_apply]
/-- For $g = 0$, $\Psi(x, y) = \langle F(x), y - x \rangle$. -/
@[simp] theorem meritPsi_zero_right (F : V → V) (x y : V) : meritPsi F 0 x y = ⟪F x, y - x⟫_ℝ := by
  simp [meritPsi_apply]
/-- For $g = \delta_A$, $\Psi(x, y) = \langle F(x), y - x \rangle$. -/
@[simp] theorem meritPsi_charIndicator_right (F : V → V) (A : Set V) (x y : V) :
    meritPsi F (charIndicator A) x y = ⟪F x, y - x⟫_ℝ := by
  simp [meritPsi_apply, toReal_charIndicator]

/-- For $g \in \Gamma_0(V)$ and $x \in V$, $y \mapsto \Psi(x, y)$ is convex on `effectiveDom g`. -/
theorem convexOn_meritPsi_right {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g) (x : V) :
    ConvexOn ℝ (effectiveDom g) (meritPsi F g x) := by
  have hlin : ConvexOn ℝ (effectiveDom g) (fun y ↦ ⟪F x, y - x⟫_ℝ - (g x).toReal) := by
    refine ⟨convex_effectiveDom_of_inGamma0 hg, fun y _ z _ a b ha hb hab ↦ ?_⟩; dsimp only
    have hcomb : a • y + b • z - x = a • (y - x) + b • (z - x) := by
      calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y - x) + b • (z - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hgx : (g x).toReal = (a + b) * (g x).toReal := by rw [hab, one_mul]
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul,
      smul_eq_mul]
    linarith
  convert hlin.add (convexOn_toReal_effectiveDom hg) using 1
  ext y; rw [Pi.add_apply, meritPsi_apply]; ring

/-- A point $x^* \in V$ solves the *mixed variational inequality* for $(F, g)$ if
$g(x^*) \neq +\infty$ and $\Psi(x^*, x) \ge 0$ for all $x \in \mathrm{dom}\, g$. -/
def IsMixedVISolution (F : V → V) (g : V → EReal) (xStar : V) : Prop :=
  g xStar ≠ ⊤ ∧ ∀ x : V, g x ≠ ⊤ → 0 ≤ meritPsi F g xStar x
/-- Definitional unfolding of `IsMixedVISolution`. -/
theorem isMixedVISolution_def (F : V → V) (g : V → EReal) (xStar : V) :
    IsMixedVISolution F g xStar = (g xStar ≠ ⊤ ∧ ∀ x : V, g x ≠ ⊤ → 0 ≤ meritPsi F g xStar x) := rfl
/-- Characterization of `IsMixedVISolution`. -/
@[grind =] theorem isMixedVISolution_iff {F : V → V} {g : V → EReal} {xStar : V} :
    IsMixedVISolution F g xStar ↔ g xStar ≠ ⊤ ∧ ∀ x : V, g x ≠ ⊤ → 0 ≤ meritPsi F g xStar x :=
  Iff.rfl
/-- Every solution of the mixed variational inequality lies in `effectiveDom g`. -/
theorem IsMixedVISolution.mem_effectiveDom {F : V → V} {g : V → EReal} {xStar : V}
    (h : IsMixedVISolution F g xStar) : xStar ∈ effectiveDom g := h.1
/-- Every solution $x^*$ satisfies $0 \le \Psi(x^*, x)$ on `effectiveDom g`. -/
theorem IsMixedVISolution.meritPsi_nonneg {F : V → V} {g : V → EReal} {xStar x : V}
    (h : IsMixedVISolution F g xStar) (hx : g x ≠ ⊤) : 0 ≤ meritPsi F g xStar x := h.2 x hx

/-- Equivalence between `IsMixedVISolution` and the extended-real formulation
$0 \le (\langle F(x^*), x - x^* \rangle - \mathrm{re}(g(x^*))) + g(x)$ across all $x \in V$ when
$g$ is proper. -/
theorem isMixedVISolution_iff_ereal {F : V → V} {g : V → EReal} (hg : TauCeti.IsProper g)
    {xStar : V} :
    IsMixedVISolution F g xStar ↔
      g xStar ≠ ⊤ ∧ ∀ x : V,
        (0 : EReal) ≤ ((⟪F xStar, x - xStar⟫_ℝ - (g xStar).toReal : ℝ) : EReal) + g x := by
  rw [isMixedVISolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases eq_or_ne (g x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.coe_add_top]; exact le_top
    · rw [← EReal.coe_toReal hx_top (hg.ne_bot x), ← EReal.coe_add, EReal.coe_nonneg]
      have hpsi := h x hx_top; rw [meritPsi_apply] at hpsi; linarith
  · have hle := h x
    rw [← EReal.coe_toReal hx (hg.ne_bot x), ← EReal.coe_add, EReal.coe_nonneg] at hle
    rw [meritPsi_apply]; linarith

/-- Specializing $g = \delta_A$ reduces the mixed variational inequality to
`GameTheory.IsVariationalInequalitySol A F xStar`. -/
@[simp] theorem isMixedVISolution_charIndicator_iff {F : V → V} {A : Set V} {xStar : V} :
    IsMixedVISolution F (charIndicator A) xStar ↔
      GameTheory.IsVariationalInequalitySol A F xStar := by
  have hdom (z : V) : charIndicator A z ≠ ⊤ ↔ z ∈ A := by
    rw [ne_eq, charIndicator_eq_top_iff, not_not]
  simp only [isMixedVISolution_iff, GameTheory.isVariationalInequalitySol_iff, hdom,
    meritPsi_charIndicator_right]

/-- Specializing $g = 0$ reduces the mixed variational inequality to $F(x^*) = 0$. -/
@[simp] theorem isMixedVISolution_zero_iff {F : V → V} {xStar : V} :
    IsMixedVISolution F 0 xStar ↔ F xStar = 0 := by
  rw [isMixedVISolution_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h0 ↦ ⟨EReal.coe_ne_top 0, fun x _ ↦ ?_⟩⟩
  · have htest := h (xStar - F xStar) (EReal.coe_ne_top 0)
    rw [meritPsi_zero_right, sub_sub_cancel_left, inner_neg_right,
      real_inner_self_eq_norm_sq] at htest
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F xStar)])
  · rw [meritPsi_zero_right, h0, inner_zero_left]

/-- Antisymmetric pairing identity:
$\Psi(x, y) + \Psi(y, x) = -\langle F(x) - F(y), x - y \rangle$. -/
theorem meritPsi_add_meritPsi_swap (F : V → V) (g : V → EReal) (x y : V) :
    meritPsi F g x y + meritPsi F g y x = -⟪F x - F y, x - y⟫_ℝ := by
  rw [meritPsi_apply, meritPsi_apply, inner_sub_left,
    show y - x = -(x - y) by abel, inner_neg_right]
  ring

/-- If $F$ is monotone on `effectiveDom g`, then for all $x, y \in \mathrm{dom}\, g$,
$\Psi(x, y) \le \langle F(y), y - x \rangle + \mathrm{re}(g(y)) - \mathrm{re}(g(x))$. -/
theorem meritPsi_le_inner_add_sub_of_monotone {F : V → V} {g : V → EReal}
    (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F) {x y : V}
    (hx : g x ≠ ⊤) (hy : g y ≠ ⊤) :
    meritPsi F g x y ≤ ⟪F y, y - x⟫_ℝ + (g y).toReal - (g x).toReal := by
  have hmono := (GameTheory.isMonotoneOperatorOn_iff.mp hF) y hy x hx
  rw [inner_sub_left] at hmono; rw [meritPsi_apply]; linarith

/-- **Minty direction for mixed variational inequalities**: if $F$ is monotone on `effectiveDom g`
and $x^*$ solves the mixed variational inequality, then $\Psi(x, x^*) \le 0$ for all
$x \in \mathrm{dom}\, g$. -/
theorem meritPsi_nonpos_of_isMixedVISolution {F : V → V} {g : V → EReal}
    (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F) {xStar x : V}
    (hxStar : IsMixedVISolution F g xStar) (hx : g x ≠ ⊤) : meritPsi F g x xStar ≤ 0 := by
  have hmono := (GameTheory.isMonotoneOperatorOn_iff.mp hF) x hx xStar hxStar.1
  linarith [meritPsi_add_meritPsi_swap F g x xStar, hxStar.meritPsi_nonneg hx]

private lemma isMixedVISolution_of_segment_meritPsi_nonpos {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) {y : V} (hy : g y ≠ ⊤)
    (hF_cont : ContinuousWithinAt F (effectiveDom g) y)
    (hseg : ∀ z : V, g z ≠ ⊤ → ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
      meritPsi F g ((1 - t) • y + t • z) y ≤ 0) :
    IsMixedVISolution F g y := by
  refine ⟨hy, fun z hz ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hseg z hz; set δ' : ℝ := min 1 δ
  have hδ'_pos : 0 < δ' := lt_min zero_lt_one hδ_pos
  let t : ℕ → ℝ := fun n ↦ δ' / ((n : ℝ) + 1)
  let w : ℕ → V := fun n ↦ (1 - t n) • y + t n • z
  have ht_pos (n : ℕ) : 0 < t n := div_pos hδ'_pos (by positivity)
  have ht_le_δ' (n : ℕ) : t n ≤ δ' :=
    div_le_self hδ'_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_le_one (n : ℕ) : t n ≤ 1 := (ht_le_δ' n).trans (min_le_left 1 δ)
  have hw_dom (n : ℕ) : w n ∈ effectiveDom g :=
    (convex_effectiveDom_of_inGamma0 hg) hy hz (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le
      (sub_add_cancel 1 (t n))
  have hstep (n : ℕ) : 0 ≤ ⟪F (w n), z - y⟫_ℝ + (g z).toReal - (g y).toReal := by
    have hg_conv := (convexOn_toReal_effectiveDom hg).2 hy hz
      (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le (sub_add_cancel 1 (t n))
    simp only [smul_eq_mul] at hg_conv
    have hpsi := hδ (t n) (ht_pos n) ((ht_le_δ' n).trans (min_le_right 1 δ))
    have hsub : y - w n = -(t n • (z - y)) := by
      dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [meritPsi_apply, hsub, inner_neg_right, real_inner_smul_right] at hpsi
    exact nonneg_of_mul_nonneg_right (by linarith) (ht_pos n)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := δ')).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [t, div_eq_mul_inv] using h
  have hw_lim : Tendsto w atTop (𝓝 y) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • y + t n • z) atTop
        (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • z)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const y).add (ht_lim.smul_const z)
    simpa [w] using h1
  have hF_lim : Tendsto (fun n ↦ F (w n)) atTop (𝓝 (F y)) :=
    hF_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall hw_dom⟩)
  rw [meritPsi_apply]
  exact ge_of_tendsto'
    (((hF_lim.inner tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds) hstep

/-- **Minty characterization of mixed variational inequalities**: for $g \in \Gamma_0(V)$ and an
operator $F : V \to V$ that is monotone and continuous on `effectiveDom g`, $x^*$ solves the mixed
variational inequality iff $g(x^*) \neq +\infty$ and $\Psi(x, x^*) \le 0$ on `effectiveDom g`. -/
theorem isMixedVISolution_iff_forall_meritPsi_nonpos {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF_mono : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    (hF_cont : ContinuousOn F (effectiveDom g)) {xStar : V} :
    IsMixedVISolution F g xStar ↔
      g xStar ≠ ⊤ ∧ ∀ x : V, g x ≠ ⊤ → meritPsi F g x xStar ≤ 0 := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ meritPsi_nonpos_of_isMixedVISolution hF_mono h hx⟩,
    fun ⟨hxStar, hminty⟩ ↦
      isMixedVISolution_of_segment_meritPsi_nonpos hg hxStar (hF_cont xStar hxStar)
        fun z hz ↦ ⟨1, zero_lt_one, fun t ht0 ht1 ↦ hminty _ <|
          (convex_effectiveDom_of_inGamma0 hg) hxStar hz (sub_nonneg.mpr ht1) ht0.le
            (sub_add_cancel 1 t)⟩⟩

end MixedVIAndMerit

/-! ### 3. Proximal optimality, proximal residuals, and affine norm identities -/

section ProximalResidualDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *proximal-gradient residual vector*
$J(x, \tau) := x - \mathrm{prox}_{\tau g}(x - \tau F(x))$ at step size $\tau \ge 0$. -/
noncomputable def proxResidual (F : V → V) (g : V → EReal) (τ : ℝ≥0) (x : V) : V :=
  x - proximalOp g τ (x - (τ : ℝ) • F x)
/-- Definitional unfolding of `proxResidual`. -/
theorem proxResidual_def (F : V → V) (g : V → EReal) (τ : ℝ≥0) :
    proxResidual F g τ = fun x ↦ x - proximalOp g τ (x - (τ : ℝ) • F x) := rfl
/-- Evaluation formula for `proxResidual`. -/
@[simp, grind =] theorem proxResidual_apply (F : V → V) (g : V → EReal) (τ : ℝ≥0) (x : V) :
    proxResidual F g τ x = x - proximalOp g τ (x - (τ : ℝ) • F x) := rfl
/-- The *proximal-gradient residual norm* $\|x - \mathrm{prox}_{\tau g}(x - \tau F(x))\|$. -/
noncomputable def proxResidualNorm (F : V → V) (g : V → EReal) (τ : ℝ≥0) (x : V) : ℝ :=
  ‖proxResidual F g τ x‖
/-- Definitional unfolding of `proxResidualNorm`. -/
theorem proxResidualNorm_def (F : V → V) (g : V → EReal) (τ : ℝ≥0) :
    proxResidualNorm F g τ = fun x ↦ ‖proxResidual F g τ x‖ := rfl
/-- Evaluation formula for `proxResidualNorm`. -/
@[simp, grind =] theorem proxResidualNorm_apply (F : V → V) (g : V → EReal) (τ : ℝ≥0) (x : V) :
    proxResidualNorm F g τ x = ‖x - proximalOp g τ (x - (τ : ℝ) • F x)‖ := rfl
/-- The proximal-gradient residual norm is everywhere nonnegative. -/
theorem proxResidualNorm_nonneg (F : V → V) (g : V → EReal) (τ : ℝ≥0) (x : V) :
    0 ≤ proxResidualNorm F g τ x := norm_nonneg _

/-- **Affine combination norm-square identity**: for all $x, y \in V$ and $a \in \mathbb{R}$,
$\|a x + (1 - a) y\|^2 = a \|x\|^2 + (1 - a) \|y\|^2 - a(1 - a) \|x - y\|^2$. -/
theorem norm_affineComb_sq (x y : V) (a : ℝ) :
    ‖a • x + (1 - a) • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by
  rw [add_comm (a • x), norm_one_sub_smul_add_smul_sq a y x, norm_sub_rev y x]; ring

/-- **Extrapolated momentum norm-square identity**: if $\phi > 1$ and
$\bar{x}^{\mathrm{next}} = \phi^{-1}((\phi - 1) x^{\mathrm{next}} + \bar{x})$, then for all $x$,
$\|x^{\mathrm{next}} - x\|^2 = \frac{\phi}{\phi - 1}\|\bar{x}^{\mathrm{next}} - x\|^2 -
\frac{1}{\phi - 1}\|\bar{x} - x\|^2 + \frac{1}{\phi}\|x^{\mathrm{next}} - \bar{x}\|^2$. -/
theorem norm_sub_sq_of_extrapolated_momentum {phi : ℝ} (hphi : 1 < phi)
    {x xNext xBar xBarNext : V} (hbar : xBarNext = phi⁻¹ • ((phi - 1) • xNext + xBar)) :
    ‖xNext - x‖ ^ 2 =
      (phi / (phi - 1)) * ‖xBarNext - x‖ ^ 2 -
        (1 / (phi - 1)) * ‖xBar - x‖ ^ 2 + (1 / phi) * ‖xNext - xBar‖ ^ 2 := by
  have hphi_ne : phi ≠ 0 := by linarith
  have hphi1_ne : phi - 1 ≠ 0 := by linarith
  set a : ℝ := (phi - 1) / phi
  have h1a : 1 - a = phi⁻¹ := by dsimp only [a]; field_simp [hphi_ne]; ring
  have hsum : phi⁻¹ * (phi - 1) + phi⁻¹ = 1 := by field_simp [hphi_ne]; ring
  have hx_eq : (phi⁻¹ * (phi - 1)) • x + phi⁻¹ • x = x := by rw [← add_smul, hsum, one_smul]
  have hcomb : xBarNext - x = a • (xNext - x) + (1 - a) • (xBar - x) := by
    calc xBarNext - x
        = (phi⁻¹ * (phi - 1)) • xNext + phi⁻¹ • xBar -
            ((phi⁻¹ * (phi - 1)) • x + phi⁻¹ • x) := by rw [hbar, smul_add, smul_smul, hx_eq]
      _ = a • (xNext - x) + (1 - a) • (xBar - x) := by
            rw [h1a, show a = phi⁻¹ * (phi - 1) by dsimp only [a]; ring, smul_sub, smul_sub]; abel
  have hsq := norm_affineComb_sq (xNext - x) (xBar - x) a
  rw [← hcomb, show (xNext - x) - (xBar - x) = xNext - xBar by abel, h1a] at hsq
  have hmul := congrArg (fun t ↦ (phi / (phi - 1)) * t) hsq
  dsimp only [a] at hmul; field_simp [hphi_ne, hphi1_ne] at hmul ⊢; linarith

end ProximalResidualDefs

section ProximalHilbertOptimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **First-order variational characterization of the proximal operator**: for $g \in \Gamma_0(V)$
and $\tau > 0$, $y = \mathrm{prox}_{\tau g}(x)$ iff $g(y) \neq +\infty$ and
$\tau (\mathrm{re}(g(y)) - \mathrm{re}(g(z))) \le \langle y - x, z - y \rangle$ on
$\mathrm{dom}\, g$. -/
theorem eq_proximalOp_iff_inner_ge_sub {g : V → EReal} (hg : TauCeti.InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) {x y : V} :
    y = proximalOp g τ x ↔
      g y ≠ ⊤ ∧ ∀ z : V, g z ≠ ⊤ → (τ : ℝ) * ((g y).toReal - (g z).toReal) ≤ ⟪y - x, z - y⟫_ℝ := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [eq_proximalOp_iff_forall_toReal_add_le (isProperPotential_of_inGamma0 hg)
    (isStronglyConvexWith_zero_of_inGamma0 hg) le_rfl hg.lowerSemicontinuous hτ]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [zero_div, zero_mul, add_zero, show x - y = -(y - x) by abel, inner_neg_left]
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left
      (show (g y).toReal - (g z).toReal ≤ (τ : ℝ)⁻¹ * ⟪y - x, z - y⟫_ℝ by linarith) hτ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hτ_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hτ_pos.ne', one_mul] at hmul; linarith

/-- For $g \in \Gamma_0(V)$ and $\tau > 0$, $g(\mathrm{prox}_{\tau g}(x)) \neq +\infty$. -/
theorem proximalOp_mem_effectiveDom {g : V → EReal} (hg : TauCeti.InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : V) : g (proximalOp g τ x) ≠ ⊤ :=
  ((eq_proximalOp_iff_inner_ge_sub hg hτ).mp rfl).1
/-- Variational optimality inequality for $\mathrm{prox}_{\tau g}(x)$ on `effectiveDom g`. -/
theorem inner_proximalOp_ge_sub {g : V → EReal} (hg : TauCeti.InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : V) {z : V} (hz : g z ≠ ⊤) :
    (τ : ℝ) * ((g (proximalOp g τ x)).toReal - (g z).toReal) ≤
      ⟪proximalOp g τ x - x, z - proximalOp g τ x⟫_ℝ :=
  ((eq_proximalOp_iff_inner_ge_sub hg hτ).mp rfl).2 z hz
/-- Unit-step variational characterization of $\mathrm{prox}_g(x)$ ($\tau = 1$) for
$g \in \Gamma_0(V)$. -/
theorem eq_proximalOp_one_iff_inner_ge_sub {g : V → EReal} (hg : TauCeti.InGamma0 g) {x y : V} :
    y = proximalOp g 1 x ↔
      g y ≠ ⊤ ∧ ∀ z : V, g z ≠ ⊤ → (g y).toReal - (g z).toReal ≤ ⟪y - x, z - y⟫_ℝ := by
  simpa using eq_proximalOp_iff_inner_ge_sub hg zero_lt_one (x := x) (y := y)

/-- For nonempty, convex, closed $A \subseteq V$ and $\tau > 0$, $\mathrm{prox}_{\tau \delta_A}$
coincides with `GameTheory.hilbertProjection`. -/
theorem proximalOp_charIndicator_eq_hilbertProjection {A : Set V} (hne : A.Nonempty)
    (hconv : Convex ℝ A) (hclosed : IsClosed A) {τ : ℝ≥0} (hτ : 0 < τ) (x : V) :
    proximalOp (charIndicator A) τ x =
      GameTheory.hilbertProjection A hne hclosed.isComplete hconv x := by
  symm; rw [eq_proximalOp_iff_inner_ge_sub (inGamma0_charIndicator hne hconv hclosed) hτ]
  have hmem := GameTheory.hilbertProjection_mem A hne hclosed.isComplete hconv x
  refine ⟨by rw [charIndicator_of_mem hmem]; exact EReal.coe_ne_top 0, fun z hz ↦ ?_⟩
  have hzA : z ∈ A := by rwa [ne_eq, charIndicator_eq_top_iff, not_not] at hz
  have hproj := GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv x hzA
  rw [toReal_charIndicator, toReal_charIndicator, sub_self, mul_zero,
    show GameTheory.hilbertProjection A hne hclosed.isComplete hconv x - x =
      -(x - GameTheory.hilbertProjection A hne hclosed.isComplete hconv x) by abel, inner_neg_left]
  linarith

/-- For $\tau > 0$, the proximal operator of $0 : V \to \overline{\mathbb{R}}$ is the identity. -/
@[simp] theorem proximalOp_zero {τ : ℝ≥0} (hτ : 0 < τ) (x : V) :
    proximalOp (0 : V → EReal) τ x = x := by
  symm; rw [eq_proximalOp_iff_inner_ge_sub inGamma0_zero hτ]
  exact ⟨EReal.coe_ne_top 0, fun _ _ ↦ by simp⟩

/-- Step-norm monotonicity of `proxResidualNorm` in the step size $0 < \tau_1 \le \tau_2$. -/
theorem proxResidualNorm_mono {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x : V) :
    proxResidualNorm F g τ₁ x ≤ proxResidualNorm F g τ₂ x :=
  norm_sub_proximalOp_sub_smul_le (isProperPotential_of_inGamma0 hg) hg.convex_epigraph
    hg.lowerSemicontinuous hτ₁ hτ x (F x)
/-- Scaled residual antitonicity of `proxResidualNorm` in the step size $0 < \tau_1 \le \tau_2$. -/
theorem proxResidualNorm_div_anti {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x : V) :
    proxResidualNorm F g τ₂ x / (τ₂ : ℝ) ≤ proxResidualNorm F g τ₁ x / (τ₁ : ℝ) :=
  norm_sub_proximalOp_sub_smul_div_le (isProperPotential_of_inGamma0 hg) hg.convex_epigraph
    hg.lowerSemicontinuous hτ₁ hτ x (F x)

/-- **Proximal-residual characterization of mixed VI solutions**: for $g \in \Gamma_0(V)$ and
$\tau > 0$, `proxResidual F g τ xStar = 0` iff `IsMixedVISolution F g xStar`. -/
theorem proxResidual_eq_zero_iff {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {τ : ℝ≥0} (hτ : 0 < τ) {xStar : V} :
    proxResidual F g τ xStar = 0 ↔ IsMixedVISolution F g xStar := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [proxResidual_apply, sub_eq_zero, eq_proximalOp_iff_inner_ge_sub hg hτ, isMixedVISolution_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [sub_sub_cancel, real_inner_smul_left, meritPsi_apply]
  exact ⟨fun h ↦ by linarith [le_of_mul_le_mul_left h hτ_pos],
    fun h ↦ mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le⟩
/-- **Proximal-residual norm characterization of mixed VI solutions**: for $g \in \Gamma_0(V)$ and
$\tau > 0$, `proxResidualNorm F g τ xStar = 0` iff `IsMixedVISolution F g xStar`. -/
theorem proxResidualNorm_eq_zero_iff {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {τ : ℝ≥0} (hτ : 0 < τ) {xStar : V} :
    proxResidualNorm F g τ xStar = 0 ↔ IsMixedVISolution F g xStar := by
  rw [proxResidualNorm_apply, ← proxResidual_apply, norm_eq_zero, proxResidual_eq_zero_iff hg hτ]

end ProximalHilbertOptimality

/-! ### 4. Ergodic averages $X_k$ and restricted gap / merit function $e_r(y)$ -/

section RestrictedBallBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- The *restricted ball domain* $\mathcal{U} = \mathrm{dom}\, g \cap \overline{B}(\hat{x}, r)$. -/
def restrictedBallDom (g : X → EReal) (xHat : X) (r : ℝ) : Set X :=
  effectiveDom g ∩ Metric.closedBall xHat r
/-- Definitional unfolding of `restrictedBallDom`. -/
theorem restrictedBallDom_def (g : X → EReal) (xHat : X) (r : ℝ) :
    restrictedBallDom g xHat r = effectiveDom g ∩ Metric.closedBall xHat r := rfl
/-- Membership characterization of `restrictedBallDom`. -/
@[simp, grind =] theorem mem_restrictedBallDom_iff {g : X → EReal} {xHat : X} {r : ℝ} {x : X} :
    x ∈ restrictedBallDom g xHat r ↔ g x ≠ ⊤ ∧ x ∈ Metric.closedBall xHat r := Iff.rfl
/-- When $\hat{x} \in \mathrm{dom}\, g$ and $r \ge 0$, `restrictedBallDom g xHat r` is nonempty. -/
theorem nonempty_restrictedBallDom {g : X → EReal} {xHat : X} {r : ℝ}
    (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) : (restrictedBallDom g xHat r).Nonempty :=
  ⟨xHat, hxHat, Metric.mem_closedBall_self hr⟩

end RestrictedBallBasic

section ErgodicAndRestrictedGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The $k$-step *ergodic average*
$X_k := \bigl(\sum_{i=1}^k \lambda_i\bigr)^{-1} \sum_{i=1}^k \lambda_i x^i$. -/
noncomputable def ergodicAvg (lam : ℕ → ℝ) (x : ℕ → V) (k : ℕ) : V :=
  (∑ i ∈ Finset.Icc 1 k, lam i)⁻¹ • ∑ i ∈ Finset.Icc 1 k, lam i • x i
/-- Definitional unfolding of `ergodicAvg`. -/
theorem ergodicAvg_def (lam : ℕ → ℝ) (x : ℕ → V) (k : ℕ) :
    ergodicAvg lam x k = (∑ i ∈ Finset.Icc 1 k, lam i)⁻¹ • ∑ i ∈ Finset.Icc 1 k, lam i • x i := rfl
/-- Evaluation formula for `ergodicAvg`. -/
@[simp, grind =] theorem ergodicAvg_apply (lam : ℕ → ℝ) (x : ℕ → V) (k : ℕ) :
    ergodicAvg lam x k = (∑ i ∈ Finset.Icc 1 k, lam i)⁻¹ • ∑ i ∈ Finset.Icc 1 k, lam i • x i := rfl

/-- If $g \in \Gamma_0(V)$, $k \ge 1$, and $\lambda_i > 0$ with $x^i \in \mathrm{dom}\, g$ for all
$1 \le i \le k$, then $X_k \in \mathrm{dom}\, g$. -/
theorem ergodicAvg_mem_effectiveDom {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {lam : ℕ → ℝ} {x : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hlam : ∀ i ∈ Finset.Icc 1 k, 0 < lam i) (hx : ∀ i ∈ Finset.Icc 1 k, g (x i) ≠ ⊤) :
    g (ergodicAvg lam x k) ≠ ⊤ :=
  (convex_effectiveDom_of_inGamma0 hg).centerMass_mem (fun i hi ↦ (hlam i hi).le)
    (Finset.sum_pos hlam ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩) hx

/-- **Jensen's inequality for $\Psi(z, \cdot)$ along ergodic averages**:
$\Psi(z, X_k) \le \bigl(\sum_{i=1}^k \lambda_i \Psi(z, x^i)\bigr) / \sum_{i=1}^k \lambda_i$. -/
theorem meritPsi_ergodicAvg_le {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    {lam : ℕ → ℝ} {x : ℕ → V} {k : ℕ} (hk : 1 ≤ k)
    (hlam : ∀ i ∈ Finset.Icc 1 k, 0 < lam i) (hx : ∀ i ∈ Finset.Icc 1 k, g (x i) ≠ ⊤) (z : V) :
    meritPsi F g z (ergodicAvg lam x k) ≤
      (∑ i ∈ Finset.Icc 1 k, lam i * meritPsi F g z (x i)) / ∑ i ∈ Finset.Icc 1 k, lam i := by
  have hjensen := (convexOn_meritPsi_right (F := F) hg z).map_centerMass_le
    (fun i hi ↦ (hlam i hi).le) (Finset.sum_pos hlam ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩) hx
  simpa only [Finset.centerMass, ergodicAvg_apply, Function.comp_apply, smul_eq_mul,
    div_eq_inv_mul] using hjensen

/-- For $g \in \Gamma_0(V)$, `restrictedBallDom g xHat r` is convex. -/
theorem convex_restrictedBallDom {g : V → EReal} (hg : TauCeti.InGamma0 g) (xHat : V) (r : ℝ) :
    Convex ℝ (restrictedBallDom g xHat r) :=
  (convex_effectiveDom_of_inGamma0 hg).inter (convex_closedBall xHat r)

/-- The *restricted gap (merit) function*
$e_r(y) := \sup_{x \in \mathrm{dom}\, g \cap \overline{B}(\hat{x}, r)} \Psi(x, y)$. -/
noncomputable def restrictedGap (F : V → V) (g : V → EReal) (xHat : V) (r : ℝ) (y : V) : ℝ :=
  sSup ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r)
/-- Definitional unfolding of `restrictedGap`. -/
theorem restrictedGap_def (F : V → V) (g : V → EReal) (xHat : V) (r : ℝ) :
    restrictedGap F g xHat r =
      fun y ↦ sSup ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r) := rfl
/-- Evaluation formula for `restrictedGap`. -/
@[simp, grind =] theorem restrictedGap_apply (F : V → V) (g : V → EReal) (xHat : V) (r : ℝ)
    (y : V) :
    restrictedGap F g xHat r y =
      sSup ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r) := rfl

/-- Every $x \in \mathcal{U}$ bounds `restrictedGap F g xHat r y` from below when bounded above. -/
theorem meritPsi_le_restrictedGap {F : V → V} {g : V → EReal} {xHat : V} {r : ℝ} {x y : V}
    (hbdd : BddAbove ((fun z ↦ meritPsi F g z y) '' restrictedBallDom g xHat r))
    (hx : x ∈ restrictedBallDom g xHat r) :
    meritPsi F g x y ≤ restrictedGap F g xHat r y := le_csSup hbdd (mem_image_of_mem _ hx)

/-- Upper-bound characterization of `restrictedGap F g xHat r y` when $\hat{x} \in
\mathrm{dom}\, g$, $r \ge 0$, and the image is bounded above. -/
theorem restrictedGap_le_iff {F : V → V} {g : V → EReal} {xHat : V} {r c : ℝ} {y : V}
    (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r)
    (hbdd : BddAbove ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r)) :
    restrictedGap F g xHat r y ≤ c ↔ ∀ x ∈ restrictedBallDom g xHat r, meritPsi F g x y ≤ c := by
  rw [restrictedGap_apply, csSup_le_iff hbdd ((nonempty_restrictedBallDom hxHat hr).image _),
    forall_mem_image]

/-- Nonnegativity of `restrictedGap` at any $y \in \mathcal{U}$ when bounded above. -/
theorem restrictedGap_nonneg {F : V → V} {g : V → EReal} {xHat : V} {r : ℝ} {y : V}
    (hy : y ∈ restrictedBallDom g xHat r)
    (hbdd : BddAbove ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r)) :
    0 ≤ restrictedGap F g xHat r y := by
  simpa only [meritPsi_self] using meritPsi_le_restrictedGap hbdd hy

/-- **Boundedness above of $x \mapsto \Psi(x, y)$ on
$\mathrm{dom}\, g \cap \overline{B}(\hat{x}, r)$** in finite dimensions (without requiring
$\mathrm{dom}\, g$ to be closed). -/
theorem bddAbove_image_meritPsi_restrictedBallDom [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F)
    (xHat : V) {r : ℝ} (hr : 0 ≤ r) (y : V) :
    BddAbove ((fun x ↦ meritPsi F g x y) '' restrictedBallDom g xHat r) := by
  have hK_comp : IsCompact (Metric.closedBall xHat r) := isCompact_closedBall xHat r
  obtain ⟨xMin, _, hxMin_le⟩ := (hg.lowerSemicontinuous.lowerSemicontinuousOn _).exists_isMinOn
    ⟨xHat, Metric.mem_closedBall_self hr⟩ hK_comp
  have hφ_cont : Continuous (fun x : V ↦ ⟪F x, y - x⟫_ℝ + (g y).toReal) :=
    (hF_cont.inner (continuous_const.sub continuous_id)).add continuous_const
  obtain ⟨M, hM⟩ := (hK_comp.image hφ_cont).bddAbove
  refine ⟨M - (g xMin).toReal, ?_⟩
  rintro _ ⟨x, ⟨hx_dom, hx_ball⟩, rfl⟩
  have hφ_le : ⟪F x, y - x⟫_ℝ + (g y).toReal ≤ M := hM (mem_image_of_mem _ hx_ball)
  have hg_le : (g xMin).toReal ≤ (g x).toReal :=
    EReal.toReal_le_toReal (hxMin_le hx_ball) (hg.isProper.ne_bot xMin) hx_dom
  dsimp only; rw [meritPsi_apply]; linarith

/-- **Convexity of the restricted gap function** $e_r$ on `effectiveDom g` in finite dimensions. -/
theorem convexOn_restrictedGap [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F)
    {xHat : V} {r : ℝ} (hxHat : g xHat ≠ ⊤) (hr : 0 ≤ r) :
    ConvexOn ℝ (effectiveDom g) (restrictedGap F g xHat r) := by
  refine ⟨convex_effectiveDom_of_inGamma0 hg, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [restrictedGap_le_iff hxHat hr
    (bddAbove_image_meritPsi_restrictedBallDom hg hF_cont xHat hr (a • y₁ + b • y₂))]
  intro x hx
  have hconv := (convexOn_meritPsi_right (F := F) hg x).2 hy₁ hy₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  have h1 := meritPsi_le_restrictedGap
    (bddAbove_image_meritPsi_restrictedBallDom hg hF_cont xHat hr y₁) hx
  have h2 := meritPsi_le_restrictedGap
    (bddAbove_image_meritPsi_restrictedBallDom hg hF_cont xHat hr y₂) hx
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- **Optimality of interior zeros of the restricted gap function**: in finite dimensions, if
$g \in \Gamma_0(V)$, $F : V \to V$ is continuous, $y \in \mathrm{dom}\, g$ satisfies
$\|y - \hat{x}\| < r$, and $e_r(y) \le 0$, then $y$ solves the mixed variational inequality. -/
theorem isMixedVISolution_of_restrictedGap_nonpos [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F)
    {xHat y : V} {r : ℝ} (hy_dom : g y ≠ ⊤) (hy_ball : ‖y - xHat‖ < r)
    (hgap : restrictedGap F g xHat r y ≤ 0) :
    IsMixedVISolution F g y := by
  have hr : 0 ≤ r := (norm_nonneg (y - xHat)).trans hy_ball.le
  have hy_mem : y ∈ restrictedBallDom g xHat r :=
    ⟨hy_dom, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy_ball.le)⟩
  have hbdd := bddAbove_image_meritPsi_restrictedBallDom (F := F) hg hF_cont xHat hr y
  have hle_zero : ∀ x ∈ restrictedBallDom g xHat r, meritPsi F g x y ≤ 0 :=
    forall_mem_image.mp ((csSup_le_iff hbdd ⟨_, mem_image_of_mem _ hy_mem⟩).mp hgap)
  refine isMixedVISolution_of_segment_meritPsi_nonpos hg hy_dom hF_cont.continuousWithinAt
    fun z hz ↦ ?_
  set ε : ℝ := r - ‖y - xHat‖
  have hε_pos : 0 < ε := sub_pos.mpr hy_ball
  refine ⟨min 1 (ε / (‖z - y‖ + 1)), lt_min zero_lt_one (div_pos hε_pos (by positivity)),
    fun t ht0 ht_le ↦ hle_zero _ ⟨(convex_effectiveDom_of_inGamma0 hg) hy_dom hz
      (sub_nonneg.mpr (ht_le.trans (min_le_left _ _))) ht0.le (sub_add_cancel 1 t), ?_⟩⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : (1 - t) • y + t • z - xHat = (y - xHat) + t • (z - y) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have ht_div : t * (‖z - y‖ + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (ht_le.trans (min_le_right _ _))
  calc ‖(1 - t) • y + t • z - xHat‖ = ‖(y - xHat) + t • (z - y)‖ := by rw [hsub]
    _ ≤ ‖y - xHat‖ + ‖t • (z - y)‖ := norm_add_le _ _
    _ = ‖y - xHat‖ + t * ‖z - y‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    _ ≤ r := by dsimp only [ε] at ht_div; nlinarith [ht0]

/-- Equality specialization of `isMixedVISolution_of_restrictedGap_nonpos`. -/
theorem isMixedVISolution_of_restrictedGap_eq_zero [FiniteDimensional ℝ V]
    {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g) (hF_cont : Continuous F)
    {xHat y : V} {r : ℝ} (hy_dom : g y ≠ ⊤) (hy_ball : ‖y - xHat‖ < r)
    (hgap : restrictedGap F g xHat r y = 0) :
    IsMixedVISolution F g y :=
  isMixedVISolution_of_restrictedGap_nonpos hg hF_cont hy_dom hy_ball hgap.le

end ErgodicAndRestrictedGap

/-! ### 5. Canonical problem formulations (composite minimization, saddle points, fixed points) -/

section CompositeMinimization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Composite minimization optimality equivalence**: if $f : V \to \mathbb{R}$ is globally convex
with gradient `gradF` everywhere and $g \in \Gamma_0(V)$, then $x^*$ solves the mixed variational
inequality for $(\nabla f, g)$ iff $x^* \in \mathrm{dom}\, g$ minimizes $f + \mathrm{re}(g)$ on
$\mathrm{dom}\, g$. -/
theorem isMixedVISolution_gradient_iff_isMin {f : V → ℝ} {gradF : V → V} {g : V → EReal}
    (hf : ConvexOn ℝ Set.univ f) (hgrad : ∀ x : V, HasGradientAt f (gradF x) x)
    (hg : TauCeti.InGamma0 g) {xStar : V} :
    IsMixedVISolution gradF g xStar ↔
      g xStar ≠ ⊤ ∧ ∀ x : V, g x ≠ ⊤ → f xStar + (g xStar).toReal ≤ f x + (g x).toReal := by
  rw [isMixedVISolution_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun hvi x hx ↦ ?_, fun hmin x hx ↦ ?_⟩
  · have hsub := hf.inner_gradient_sub_le (hgrad xStar).differentiableAt x
    rw [(hgrad xStar).gradient] at hsub
    have hpsi := hvi x hx; rw [meritPsi_apply] at hpsi; linarith
  · have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • (x - xStar)) (x - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
    have hderiv : HasDerivAt (fun s : ℝ ↦ f (xStar + s • (x - xStar)))
        ⟪gradF xStar, x - xStar⟫_ℝ 0 := by
      have hc := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
        (by simpa using (hgrad xStar).hasFDerivAt) hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht_pos (n : ℕ) : 0 < t n := Nat.one_div_pos_of_nat
    have ht_le_one (n : ℕ) : t n ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hquot (n : ℕ) : (g xStar).toReal - (g x).toReal ≤
        slope (fun s : ℝ ↦ f (xStar + s • (x - xStar))) 0 (t n) := by
      set w : V := (1 - t n) • xStar + t n • x
      have hw_eq : w = xStar + t n • (x - xStar) := by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
      have hw_dom : g w ≠ ⊤ := (convex_effectiveDom_of_inGamma0 hg) hxStar hx
        (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le (sub_add_cancel 1 (t n))
      have hg_conv := (convexOn_toReal_effectiveDom hg).2 hxStar hx
        (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le (sub_add_cancel 1 (t n))
      simp only [smul_eq_mul] at hg_conv
      have hmin_w := hmin w hw_dom
      rw [slope_def_field, zero_smul, add_zero, sub_zero, ← hw_eq]
      exact (le_div_iff₀ (ht_pos n)).mpr (by linarith)
    have ht_nhds : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ (ht_pos n).ne'⟩
    have hle := ge_of_tendsto' ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp ht_nhds) hquot
    rw [meritPsi_apply]; linarith

end CompositeMinimization

section SaddlePointDefs

/-- A pair $(y^*, z^*) \in E_1 \times E_2$ is a *composite saddle point* of
$(y, z) \mapsto \mathrm{re}(g_1(y)) + f(y, z) - \mathrm{re}(g_2(z))$ over
$\mathrm{dom}\, g_1 \times \mathrm{dom}\, g_2$. -/
def IsCompositeSaddlePoint {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (g₁ : E₁ → EReal) (g₂ : E₂ → EReal)
    (yStar : E₁) (zStar : E₂) : Prop :=
  g₁ yStar ≠ ⊤ ∧ g₂ zStar ≠ ⊤ ∧
    (∀ z : E₂, g₂ z ≠ ⊤ → (g₁ yStar).toReal + f (yStar, z) - (g₂ z).toReal ≤
      (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal) ∧
    (∀ y : E₁, g₁ y ≠ ⊤ → (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal ≤
      (g₁ y).toReal + f (y, zStar) - (g₂ zStar).toReal)
/-- Definitional unfolding of `IsCompositeSaddlePoint`. -/
theorem isCompositeSaddlePoint_def {E₁ E₂ : Type*} (f : E₁ × E₂ → ℝ) (g₁ : E₁ → EReal)
    (g₂ : E₂ → EReal) (yStar : E₁) (zStar : E₂) :
    IsCompositeSaddlePoint f g₁ g₂ yStar zStar =
      (g₁ yStar ≠ ⊤ ∧ g₂ zStar ≠ ⊤ ∧
        (∀ z : E₂, g₂ z ≠ ⊤ → (g₁ yStar).toReal + f (yStar, z) - (g₂ z).toReal ≤
          (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal) ∧
        (∀ y : E₁, g₁ y ≠ ⊤ → (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal ≤
          (g₁ y).toReal + f (y, zStar) - (g₂ zStar).toReal)) := rfl
/-- Characterization of `IsCompositeSaddlePoint`. -/
@[simp, grind =] theorem isCompositeSaddlePoint_iff {E₁ E₂ : Type*} {f : E₁ × E₂ → ℝ}
    {g₁ : E₁ → EReal} {g₂ : E₂ → EReal} {yStar : E₁} {zStar : E₂} :
    IsCompositeSaddlePoint f g₁ g₂ yStar zStar ↔
      g₁ yStar ≠ ⊤ ∧ g₂ zStar ≠ ⊤ ∧
        (∀ z : E₂, g₂ z ≠ ⊤ → (g₁ yStar).toReal + f (yStar, z) - (g₂ z).toReal ≤
          (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal) ∧
        (∀ y : E₁, g₁ y ≠ ⊤ → (g₁ yStar).toReal + f (yStar, zStar) - (g₂ zStar).toReal ≤
          (g₁ y).toReal + f (y, zStar) - (g₂ zStar).toReal) := Iff.rfl

/-- The *saddle-point operator* $(y, z) \mapsto (\nabla_y f(y, z), -\nabla_z f(y, z))$ on
`WithLp 2 (V₁ × V₂)`. -/
def saddleOperator {V₁ V₂ : Type*} [Neg V₂] (gradY : V₁ × V₂ → V₁) (gradZ : V₁ × V₂ → V₂)
    (p : WithLp 2 (V₁ × V₂)) : WithLp 2 (V₁ × V₂) :=
  WithLp.toLp 2 (gradY (WithLp.ofLp p), -gradZ (WithLp.ofLp p))
/-- Definitional unfolding of `saddleOperator`. -/
theorem saddleOperator_def {V₁ V₂ : Type*} [Neg V₂] (gradY : V₁ × V₂ → V₁)
    (gradZ : V₁ × V₂ → V₂) :
    saddleOperator gradY gradZ =
      fun p ↦ WithLp.toLp 2 (gradY (WithLp.ofLp p), -gradZ (WithLp.ofLp p)) := rfl
/-- Evaluation formula for `saddleOperator`. -/
@[simp, grind =] theorem saddleOperator_apply {V₁ V₂ : Type*} [Neg V₂] (gradY : V₁ × V₂ → V₁)
    (gradZ : V₁ × V₂ → V₂) (p : WithLp 2 (V₁ × V₂)) :
    saddleOperator gradY gradZ p =
      WithLp.toLp 2 (gradY (WithLp.ofLp p), -gradZ (WithLp.ofLp p)) := rfl

/-- The separable *saddle-point potential* $(y, z) \mapsto g_1(y) + g_2(z)$ on
`WithLp 2 (V₁ × V₂)`. -/
noncomputable def saddlePotential {V₁ V₂ : Type*} (g₁ : V₁ → EReal) (g₂ : V₂ → EReal)
    (p : WithLp 2 (V₁ × V₂)) : EReal :=
  g₁ (WithLp.ofLp p).1 + g₂ (WithLp.ofLp p).2
/-- Definitional unfolding of `saddlePotential`. -/
theorem saddlePotential_def {V₁ V₂ : Type*} (g₁ : V₁ → EReal) (g₂ : V₂ → EReal) :
    saddlePotential g₁ g₂ = fun p ↦ g₁ (WithLp.ofLp p).1 + g₂ (WithLp.ofLp p).2 := rfl
/-- Evaluation formula for `saddlePotential`. -/
@[simp, grind =] theorem saddlePotential_apply {V₁ V₂ : Type*} (g₁ : V₁ → EReal) (g₂ : V₂ → EReal)
    (p : WithLp 2 (V₁ × V₂)) :
    saddlePotential g₁ g₂ p = g₁ (WithLp.ofLp p).1 + g₂ (WithLp.ofLp p).2 := rfl

private lemma exists_lt_ereal_of_ne_bot {u : EReal} (hb : u ≠ ⊥) : ∃ q : ℝ, (q : EReal) < u := by
  rcases eq_or_ne u ⊤ with rfl | ht
  · exact ⟨0, EReal.coe_lt_top 0⟩
  · exact ⟨u.toReal - 1,
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal ht hb)⟩

private lemma lowerSemicontinuous_add_of_ne_bot {X : Type*} [TopologicalSpace X]
    {φ₁ φ₂ : X → EReal} (hb₁ : ∀ x, φ₁ x ≠ ⊥) (hb₂ : ∀ x, φ₂ x ≠ ⊥)
    (hlsc₁ : LowerSemicontinuous φ₁) (hlsc₂ : LowerSemicontinuous φ₂) :
    LowerSemicontinuous (fun x ↦ φ₁ x + φ₂ x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c
  induction c with
  | top =>
    rw [show (fun x ↦ φ₁ x + φ₂ x) ⁻¹' Ioi (⊤ : EReal) = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ not_top_lt (mem_Ioi.mp (mem_preimage.mp h))]
    exact isOpen_empty
  | bot =>
    rw [show (fun x ↦ φ₁ x + φ₂ x) ⁻¹' Ioi (⊥ : EReal) = univ from
      eq_univ_of_forall fun z ↦ mem_Ioi.mpr (bot_lt_iff_ne_bot.mpr fun h ↦
        (EReal.add_eq_bot_iff.mp h).elim (hb₁ z) (hb₂ z))]
    exact isOpen_univ
  | coe r =>
    rw [isOpen_iff_eventually]; intro x hx; simp only [mem_preimage, mem_Ioi] at hx
    obtain ⟨q₁, q₂, hq₁, hq₂, hrq⟩ :
        ∃ q₁ q₂ : ℝ, (q₁ : EReal) < φ₁ x ∧ (q₂ : EReal) < φ₂ x ∧ r < q₁ + q₂ := by
      rcases eq_or_ne (φ₁ x) ⊤ with ht₁ | ht₁
      · obtain ⟨q₂, hq₂⟩ := exists_lt_ereal_of_ne_bot (hb₂ x)
        exact ⟨r - q₂ + 1, q₂, ht₁ ▸ EReal.coe_lt_top _, hq₂, by linarith⟩
      · rcases eq_or_ne (φ₂ x) ⊤ with ht₂ | ht₂
        · obtain ⟨q₁, hq₁⟩ := exists_lt_ereal_of_ne_bot (hb₁ x)
          exact ⟨q₁, r - q₁ + 1, hq₁, ht₂ ▸ EReal.coe_lt_top _, by linarith⟩
        · rw [← EReal.coe_toReal ht₁ (hb₁ x), ← EReal.coe_toReal ht₂ (hb₂ x),
            ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx
          set ε : ℝ := ((φ₁ x).toReal + (φ₂ x).toReal - r) / 3
          exact ⟨(φ₁ x).toReal - ε, (φ₂ x).toReal - ε,
            (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith)).trans_eq
              (EReal.coe_toReal ht₁ (hb₁ x)),
            (EReal.coe_lt_coe_iff.mpr (by dsimp only [ε]; linarith)).trans_eq
              (EReal.coe_toReal ht₂ (hb₂ x)),
            by dsimp only [ε]; linarith⟩
    filter_upwards [(hlsc₁.isOpen_preimage (q₁ : EReal)).mem_nhds hq₁,
      (hlsc₂.isOpen_preimage (q₂ : EReal)).mem_nhds hq₂] with z hz₁ hz₂
    exact (EReal.coe_lt_coe_iff.mpr hrq).trans_le
      (by rw [EReal.coe_add]; exact add_le_add (mem_Ioi.mp hz₁).le (mem_Ioi.mp hz₂).le)

end SaddlePointDefs

section SaddlePointTheorems

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

private lemma ne_top_of_add_le_coe {a b : EReal} {r : ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : a + b ≤ (r : EReal)) : a ≠ ⊤ ∧ b ≠ ⊤ :=
  ⟨fun ht ↦ EReal.coe_ne_top r (top_le_iff.mp (by rwa [ht, EReal.top_add_of_ne_bot hb] at h)),
    fun ht ↦ EReal.coe_ne_top r (top_le_iff.mp (by rwa [ht, EReal.add_top_of_ne_bot ha] at h))⟩

/-- If $g_1 \in \Gamma_0(V_1)$ and $g_2 \in \Gamma_0(V_2)$ on real inner product spaces $V_1, V_2$,
then `saddlePotential g₁ g₂` belongs to $\Gamma_0(\mathrm{WithLp}\, 2\, (V_1 \times V_2))$. -/
theorem inGamma0_saddlePotential {g₁ : V₁ → EReal} {g₂ : V₂ → EReal}
    (hg₁ : TauCeti.InGamma0 g₁) (hg₂ : TauCeti.InGamma0 g₂) :
    TauCeti.InGamma0 (saddlePotential g₁ g₂) := by
  obtain ⟨y₀, hy₀⟩ := hg₁.isProper.exists_ne_top; obtain ⟨z₀, hz₀⟩ := hg₂.isProper.exists_ne_top
  have hb₁ (p : WithLp 2 (V₁ × V₂)) : g₁ (WithLp.ofLp p).1 ≠ ⊥ := hg₁.isProper.ne_bot _
  have hb₂ (p : WithLp 2 (V₁ × V₂)) : g₂ (WithLp.ofLp p).2 ≠ ⊥ := hg₂.isProper.ne_bot _
  refine TauCeti.inGamma0_iff.mpr ⟨TauCeti.isProper_iff.mpr
    ⟨fun p h ↦ (EReal.add_eq_bot_iff.mp h).elim (hb₁ p) (hb₂ p),
      WithLp.toLp 2 (y₀, z₀), EReal.add_ne_top hy₀ hz₀⟩, ?_,
    lowerSemicontinuous_add_of_ne_bot hb₁ hb₂
      (hg₁.lowerSemicontinuous.comp (WithLp.fstL 2 ℝ V₁ V₂).continuous)
      (hg₂.lowerSemicontinuous.comp (WithLp.sndL 2 ℝ V₁ V₂).continuous)⟩
  intro q hq r hr a b ha hb hab; simp only [mem_ofPred_eq, saddlePotential_apply] at hq hr ⊢
  obtain ⟨hqt₁, hqt₂⟩ := ne_top_of_add_le_coe (hb₁ q.1) (hb₂ q.1) hq
  obtain ⟨hrt₁, hrt₂⟩ := ne_top_of_add_le_coe (hb₁ r.1) (hb₂ r.1) hr
  rw [← EReal.coe_toReal hqt₁ (hb₁ q.1), ← EReal.coe_toReal hqt₂ (hb₂ q.1),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  rw [← EReal.coe_toReal hrt₁ (hb₁ r.1), ← EReal.coe_toReal hrt₂ (hb₂ r.1),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hr
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hg₁.convex_epigraph hqt₁ hrt₁ ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hg₂.convex_epigraph hqt₂ hrt₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left hq ha, mul_le_mul_of_nonneg_left hr hb]

/-- **Convex-concave composite saddle-point reduction to mixed variational inequality**: when
$f : V_1 \times V_2 \to \mathbb{R}$ is convex in $y$ with partial gradient `gradY`, concave in $z$
with partial gradient `gradZ`, and $g_1 \in \Gamma_0(V_1)$, $g_2 \in \Gamma_0(V_2)$ on Hilbert
spaces $V_1, V_2$, `IsMixedVISolution (saddleOperator gradY gradZ) (saddlePotential g₁ g₂) pStar`
holds iff `IsCompositeSaddlePoint f g₁ g₂ (WithLp.ofLp pStar).1 (WithLp.ofLp pStar).2`. -/
theorem isMixedVISolution_saddleOperator_iff [CompleteSpace V₁] [CompleteSpace V₂]
    {f : V₁ × V₂ → ℝ} {gradY : V₁ × V₂ → V₁} {gradZ : V₁ × V₂ → V₂}
    {g₁ : V₁ → EReal} {g₂ : V₂ → EReal}
    (hf_conv : ∀ z : V₂, ConvexOn ℝ Set.univ (fun y ↦ f (y, z)))
    (hf_conc : ∀ y : V₁, ConcaveOn ℝ Set.univ (fun z ↦ f (y, z)))
    (hgradY : ∀ y : V₁, ∀ z : V₂, HasGradientAt (fun y' ↦ f (y', z)) (gradY (y, z)) y)
    (hgradZ : ∀ y : V₁, ∀ z : V₂, HasGradientAt (fun z' ↦ f (y, z')) (gradZ (y, z)) z)
    (hg₁ : TauCeti.InGamma0 g₁) (hg₂ : TauCeti.InGamma0 g₂)
    {pStar : WithLp 2 (V₁ × V₂)} :
    IsMixedVISolution (saddleOperator gradY gradZ) (saddlePotential g₁ g₂) pStar ↔
      IsCompositeSaddlePoint f g₁ g₂ (WithLp.ofLp pStar).1 (WithLp.ofLp pStar).2 := by
  set yStar : V₁ := (WithLp.ofLp pStar).1; set zStar : V₂ := (WithLp.ofLp pStar).2
  have hdom_iff (p : WithLp 2 (V₁ × V₂)) :
      saddlePotential g₁ g₂ p ≠ ⊤ ↔ g₁ (WithLp.ofLp p).1 ≠ ⊤ ∧ g₂ (WithLp.ofLp p).2 ≠ ⊤ := by
    rw [saddlePotential_apply]
    refine ⟨fun h ↦ ⟨fun ht₁ ↦ h ?_, fun ht₂ ↦ h ?_⟩, fun ⟨ht₁, ht₂⟩ ↦ EReal.add_ne_top ht₁ ht₂⟩
    · rw [ht₁, EReal.top_add_of_ne_bot (hg₂.isProper.ne_bot _)]
    · rw [ht₂, EReal.add_top_of_ne_bot (hg₁.isProper.ne_bot _)]
  have hpsi_split {y : V₁} {z : V₂}
      (hyS : g₁ yStar ≠ ⊤) (hzS : g₂ zStar ≠ ⊤) (hy : g₁ y ≠ ⊤) (hz : g₂ z ≠ ⊤) :
      meritPsi (saddleOperator gradY gradZ) (saddlePotential g₁ g₂) pStar (WithLp.toLp 2 (y, z)) =
        meritPsi (fun y' ↦ gradY (y', zStar)) g₁ yStar y +
          meritPsi (fun z' ↦ -gradZ (yStar, z')) g₂ zStar z := by
    rw [meritPsi_apply, meritPsi_apply, meritPsi_apply, saddleOperator_apply,
      WithLp.prod_inner_apply, saddlePotential_apply, saddlePotential_apply,
      EReal.toReal_add hy (hg₁.isProper.ne_bot y) hz (hg₂.isProper.ne_bot z),
      EReal.toReal_add hyS (hg₁.isProper.ne_bot yStar) hzS (hg₂.isProper.ne_bot zStar)]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, yStar, zStar]; ring
  have hvi_y := isMixedVISolution_gradient_iff_isMin (hf_conv zStar)
    (fun y ↦ hgradY y zStar) hg₁ (xStar := yStar)
  have hgradZ_neg : ∀ z : V₂, HasGradientAt (fun z' ↦ -f (yStar, z')) (-gradZ (yStar, z)) z :=
    fun z ↦ hasGradientAt_iff_hasFDerivAt.mpr
      ((map_neg (InnerProductSpace.toDual ℝ V₂) (gradZ (yStar, z))).symm ▸
        (hgradZ yStar z).hasFDerivAt.neg)
  have hvi_z := isMixedVISolution_gradient_iff_isMin (neg_convexOn_iff.mpr (hf_conc yStar))
    hgradZ_neg hg₂ (xStar := zStar)
  simp only [Pi.neg_apply] at hvi_z
  rw [isMixedVISolution_iff, hdom_iff pStar, isCompositeSaddlePoint_iff]
  refine ⟨fun ⟨⟨hyS, hzS⟩, hvi⟩ ↦ ⟨hyS, hzS, ?_, ?_⟩, fun ⟨hyS, hzS, hmax, hmin⟩ ↦ ⟨⟨hyS, hzS⟩, ?_⟩⟩
  · have hz_sol : IsMixedVISolution (fun z' ↦ -gradZ (yStar, z')) g₂ zStar := by
      refine ⟨hzS, fun z hz ↦ ?_⟩
      have h := hvi (WithLp.toLp 2 (yStar, z)) ((hdom_iff _).mpr ⟨hyS, hz⟩)
      rwa [hpsi_split hyS hzS hyS hz, meritPsi_self, zero_add] at h
    exact fun z hz ↦ by linarith [(hvi_z.mp hz_sol).2 z hz]
  · have hy_sol : IsMixedVISolution (fun y' ↦ gradY (y', zStar)) g₁ yStar := by
      refine ⟨hyS, fun y hy ↦ ?_⟩
      have h := hvi (WithLp.toLp 2 (y, zStar)) ((hdom_iff _).mpr ⟨hy, hzS⟩)
      rwa [hpsi_split hyS hzS hy hzS, meritPsi_self, add_zero] at h
    exact fun y hy ↦ by linarith [(hvi_y.mp hy_sol).2 y hy]
  · intro p hp; obtain ⟨hy, hz⟩ := (hdom_iff p).mp hp
    have hy_sol := hvi_y.mpr ⟨hyS, fun y' hy' ↦ by linarith [hmin y' hy']⟩
    have hz_sol := hvi_z.mpr ⟨hzS, fun z' hz' ↦ by linarith [hmax z' hz']⟩
    rw [show p = WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2) from rfl,
      hpsi_split hyS hzS hy hz]
    exact add_nonneg (hy_sol.meritPsi_nonneg hy) (hz_sol.meritPsi_nonneg hz)

end SaddlePointTheorems

section FixedPointProblem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Fixed-point reformulation as a mixed variational inequality**: with $F(x) = x - T(x)$ and
$g = 0$, `IsMixedVISolution (fun x ↦ x - T x) 0 xStar` holds iff `T xStar = xStar`. -/
theorem isMixedVISolution_id_sub_zero_iff {T : V → V} {xStar : V} :
    IsMixedVISolution (fun x ↦ x - T x) 0 xStar ↔ T xStar = xStar := by
  rw [isMixedVISolution_zero_iff, sub_eq_zero, eq_comm]

/-- For every nonexpansive ($1$-Lipschitz) operator $T : V \to V$ on a real inner product space,
$\mathrm{Id} - T$ is a monotone operator. -/
theorem isMonotoneOperator_id_sub_of_lipschitzWith_one {T : V → V} (hT : LipschitzWith 1 T) :
    IsMonotoneOperator (fun x ↦ x - T x) := by
  rw [isMonotoneOperator_iff]; intro x y
  have hlip : ‖T x - T y‖ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; simpa using hT.dist_le_mul x y
  have hcs : ⟪T x - T y, x - y⟫_ℝ ≤ ‖x - y‖ ^ 2 :=
    (real_inner_le_norm (T x - T y) (x - y)).trans <| by
      rw [sq]; exact mul_le_mul_of_nonneg_right hlip (norm_nonneg (x - y))
  rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel, inner_sub_left,
    real_inner_self_eq_norm_sq]
  linarith

end FixedPointProblem

end Papers.arxiv_2604_03658
