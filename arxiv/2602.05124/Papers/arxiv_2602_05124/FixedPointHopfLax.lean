module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Stanley Osher, "Scalable
   Fixed-Point Framework for High-Dimensional Hamilton-Jacobi Equations", arXiv:2602.05124 (v1),
   https://arxiv.org/abs/2602.05124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import PaperLib.Analysis.PDE.HopfLaxViscosity.Evolution
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.PDE.HopfLax.Basic

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Differentiability

/-!
# Fixed-Point Representation and Convergence for the Hopf--Lax Formula

Formalizes Section 2.1 and Theorem 2.1 of Yesom Park and Stanley Osher, *Scalable Fixed-Point
Framework for High-Dimensional Hamilton--Jacobi Equations* (`arXiv:2602.05124v1`), over any real
inner product / Hilbert space `E`: extended-real and real Hopf--Lax functionals bridged to
`TauCeti.hopfLax` and `TauCeti.PDE.hopfLaxEvo` (both for bounded-below data and for general
Lipschitz initial data via coercive minimizer attainment); the Picard operator, iterates, residuals,
and tolerance-stopping solver `picardHopfLaxAlg`; contraction and strict variational optimality
(`hopfLaxMinimizer`, `fixedPoint_convergence_hopfLax`); Bolza optimal control via Jensen's
inequality; envelope differentiability, the classical Hamilton--Jacobi PDE `u_t + H(∇u) = 0`,
`u(x, s) → g(x)` as `s → 0⁺`, and the evolutionary Crandall--Lions viscosity solution bridge
(`isEvolutiveHJSolutionOn_hopfLaxVal`); and `EuclideanSpace ℝ (Fin 1)` witnesses.

## Main declarations

- `hopfLaxConjugateObj`, `hopfLaxConjugateVal`, `hopfLaxRealObj`, `hopfLaxVal`,
  `hopfLaxConjugateVal_eq_coe_hopfLax`, `hopfLaxVal_eq_hopfLax`,
  `hopfLaxConjugateVal_eq_coe_hopfLax_of_lipschitz`, `hopfLaxVal_eq_hopfLax_of_lipschitz`,
  `hopfLaxVal_eq_hopfLaxEvo_of_lipschitz`.
- `picardHopfLaxOp`, `picardHopfLaxIter`, `picardHopfLaxResidual`, `picardHopfLaxLoop`,
  `picardHopfLaxLoop_zero`, `picardHopfLaxLoop_succ`, `picardHopfLaxAlg`,
  `picardHopfLaxAlg_eq_of_lt`, `exists_picardHopfLaxAlg_eq_of_exists_lt`,
  `picardHopfLaxAlg_eq_of_forall_le`.
- `hasLipschitzGrad_gradient_iff`, `dist_picardHopfLaxOp_le`, `contractingWith_picardHopfLaxOp`,
  `hopfLaxConjugateObj_lt_of_fixedPoint`, `hopfLaxMinimizer`, `fixedPoint_convergence_hopfLax`,
  `fixedPoint_convergence_hopfLax_real`.
- `optimalControl`, `optimalControl_eq_gradient`, `optimalControlCost`,
  `mul_add_le_optimalControlCost`, `isGLB_optimalControlCost_hopfLax`,
  `optimalControlCost_optimalControl_le`.
- `norm_hopfLaxMinimizer_sub_le`, `continuousAt_hopfLaxMinimizer_time`, `hasGradientAt_hopfLaxVal`,
  `gradient_hopfLaxVal`, `hasDerivAt_hopfLaxVal`, `hamiltonJacobi_pde_hopfLaxVal`,
  `tendsto_hopfLaxVal_nhdsGT_zero`, `isEvolutiveHJSolutionOn_hopfLaxVal`,
  `quadratic_witness_euclidean_fin_one`, `not_exists_tendsto_picardHopfLaxIter_boundary_one`.

## Source correspondence

- `main.tex`:
  - `\label{eq:hj}` (lines 103--110): `hasGradientAt_hopfLaxVal`, `gradient_hopfLaxVal`,
    `hasDerivAt_hopfLaxVal`, `hamiltonJacobi_pde_hopfLaxVal`, `tendsto_hopfLaxVal_nhdsGT_zero`,
    `isEvolutiveHJSolutionOn_hopfLaxVal`.
  - `\label{eq:hopf_lax}` (lines 110--115): `hopfLaxConjugateObj`, `hopfLaxConjugateVal`,
    `hopfLaxRealObj`, `hopfLaxVal`, `hopfLaxConjugateVal_eq_coe_hopfLax`, `hopfLaxVal_eq_hopfLax`,
    `hopfLaxConjugateVal_eq_coe_hopfLax_of_lipschitz`, `hopfLaxVal_eq_hopfLax_of_lipschitz`,
    `hopfLaxVal_eq_hopfLaxEvo_of_lipschitz`.
  - `\label{eq:fixed_pts}`, `\label{eq:fp_iter}`, `\label{alg:fixed_point}` (lines 116--145):
    `picardHopfLaxOp`, `picardHopfLaxIter`, `picardHopfLaxResidual`, `picardHopfLaxLoop`,
    `picardHopfLaxLoop_zero`, `picardHopfLaxLoop_succ`, `picardHopfLaxAlg`,
    `picardHopfLaxAlg_zero`, `picardHopfLaxAlg_eq_of_lt`, `exists_picardHopfLaxAlg_eq_of_exists_lt`,
    `picardHopfLaxAlg_eq_of_forall_le`.
  - `\label{eq:oc_value_ft}`, `\label{eq:control_from_y}` (lines 149--165): `optimalControl`,
    `optimalControl_eq_gradient`, `optimalControlCost`, `mul_add_le_optimalControlCost`,
    `isGLB_optimalControlCost_hopfLax`, `optimalControlCost_optimalControl_le`.
  - `\label{thm:fixed_pt}` (Theorem 2.1, lines 227--343): `dist_picardHopfLaxOp_le`,
    `dist_picardHopfLaxOp_le_max`, `contractingWith_picardHopfLaxOp`,
    `hopfLaxConjugateObj_lt_of_fixedPoint`, `hopfLaxMinimizer`, `picardHopfLaxOp_hopfLaxMinimizer`,
    `picardHopfLaxOp_eq_self_iff`, `tendsto_picardHopfLaxIter`,
    `hopfLaxConjugateObj_hopfLaxMinimizer_lt`, `forall_hopfLaxConjugateObj_le_iff`,
    `picardHopfLaxOp_eq_self_iff_forall_hopfLaxConjugateObj_le`, `fixedPoint_convergence_hopfLax`,
    `fixedPoint_convergence_hopfLax_real`.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_05124

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Extended-Real and Real Hopf--Lax Variational Functionals -/

section HopfLaxFunctional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real Hopf--Lax objective `(t : EReal) * H⋆(t⁻¹ • (x - y)) + g(y)` at `(x, t)`. -/
def hopfLaxConjugateObj (H g : E → ℝ) (t : ℝ) (x y : E) : EReal :=
  (t : EReal) * TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y)) +
    (g y : EReal)
theorem hopfLaxConjugateObj_def (H g : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxConjugateObj H g t x = fun y ↦ (t : EReal) *
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y)) +
        (g y : EReal) := by
  funext y; rw [hopfLaxConjugateObj]
@[simp, grind =] theorem hopfLaxConjugateObj_apply (H g : E → ℝ) (t : ℝ) (x y : E) :
    hopfLaxConjugateObj H g t x y = (t : EReal) *
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y)) +
        (g y : EReal) := by
  rw [hopfLaxConjugateObj]
/-- Extended-real Hopf--Lax value `⨅ y, hopfLaxConjugateObj H g t x y` at `(x, t)`. -/
def hopfLaxConjugateVal (H g : E → ℝ) (t : ℝ) (x : E) : EReal :=
  ⨅ y : E, hopfLaxConjugateObj H g t x y
theorem hopfLaxConjugateVal_def (H g : E → ℝ) (t : ℝ) :
    hopfLaxConjugateVal H g t = fun x ↦ ⨅ y : E, hopfLaxConjugateObj H g t x y := by
  funext x; rw [hopfLaxConjugateVal]
@[simp, grind =] theorem hopfLaxConjugateVal_apply (H g : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxConjugateVal H g t x = ⨅ y : E, hopfLaxConjugateObj H g t x y := by
  rw [hopfLaxConjugateVal]
/-- Real-valued Hopf--Lax objective `t * (H⋆(t⁻¹ • (x - y))).toReal + g(y)`. -/
def hopfLaxRealObj (H g : E → ℝ) (t : ℝ) (x y : E) : ℝ :=
  t * (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal + g y
theorem hopfLaxRealObj_def (H g : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxRealObj H g t x = fun y ↦ t *
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal +
        g y := by
  funext y; rw [hopfLaxRealObj]
@[simp, grind =] theorem hopfLaxRealObj_apply (H g : E → ℝ) (t : ℝ) (x y : E) :
    hopfLaxRealObj H g t x y = t *
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal +
        g y := by
  rw [hopfLaxRealObj]
/-- Real representative `(hopfLaxConjugateVal H g t x).toReal` of the Hopf--Lax value. -/
def hopfLaxVal (H g : E → ℝ) (t : ℝ) (x : E) : ℝ := (hopfLaxConjugateVal H g t x).toReal
theorem hopfLaxVal_def (H g : E → ℝ) (t : ℝ) :
    hopfLaxVal H g t = fun x ↦ (hopfLaxConjugateVal H g t x).toReal := by
  funext x; rw [hopfLaxVal]
@[simp, grind =] theorem hopfLaxVal_apply (H g : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxVal H g t x = (hopfLaxConjugateVal H g t x).toReal := by rw [hopfLaxVal]

/-- For `0 ≤ t`, the extended-real Hopf--Lax objective never takes the value `⊥`. -/
theorem hopfLaxConjugateObj_ne_bot (H g : E → ℝ) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    hopfLaxConjugateObj H g t x y ≠ ⊥ := by
  rw [hopfLaxConjugateObj_apply]
  have hmul := (EReal.mul_ne_bot (t : EReal)
    (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y)))).2
    ⟨.inl (EReal.coe_ne_bot t), .inr (TauCeti.fenchelConjugate_coe_ne_bot H _),
      .inl (EReal.coe_ne_top t), .inl (EReal.coe_nonneg.2 ht)⟩
  exact fun hsum ↦ (EReal.add_eq_bot_iff.1 hsum).elim hmul (EReal.coe_ne_bot (g y))
private lemma hopfLaxConjugateObj_eq_coe_hopfLaxRealObj {H g : E → ℝ} {t : ℝ} {x y : E}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y)) ≠ ⊤) :
    hopfLaxConjugateObj H g t x y = (hopfLaxRealObj H g t x y : EReal) := by
  rw [hopfLaxConjugateObj_apply, ← TauCeti.coe_toReal_fenchelConjugate_coe hfin,
    ← EReal.coe_mul, ← EReal.coe_add, hopfLaxRealObj_apply]
/-- The extended-real Hopf--Lax value is bounded above by the objective at every footpoint `y`. -/
theorem hopfLaxConjugateVal_le (H g : E → ℝ) (t : ℝ) (x y : E) :
    hopfLaxConjugateVal H g t x ≤ hopfLaxConjugateObj H g t x y :=
  iInf_le (hopfLaxConjugateObj H g t x) y
/-- Greatest-lower-bound characterization of `hopfLaxConjugateVal`. -/
theorem le_hopfLaxConjugateVal_iff {H g : E → ℝ} {t : ℝ} {x : E} {c : EReal} :
    c ≤ hopfLaxConjugateVal H g t x ↔ ∀ y : E, c ≤ hopfLaxConjugateObj H g t x y := le_iInf_iff

section HopfLaxBridge
private lemma hopfLaxConjugateVal_eq_coe_hopfLax_of_penalty {H g : E → ℝ} {t : ℝ} {x : E}
    (hfin : ∀ q : E, TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤)
    (hpen : BddBelow (range fun y : E ↦ g y + t *
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal)) :
    hopfLaxConjugateVal H g t x = (TauCeti.hopfLax
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal)
      g t x : EReal) := by
  let L : E → ℝ := fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal
  have hobj (y : E) : hopfLaxConjugateObj H g t x y =
      ((g y + t * L (t⁻¹ • (x - y)) : ℝ) : EReal) := by
    rw [hopfLaxConjugateObj_eq_coe_hopfLaxRealObj (hfin _), hopfLaxRealObj_apply, add_comm]
  have hle_val (y : E) : (TauCeti.hopfLax L g t x : EReal) ≤ hopfLaxConjugateObj H g t x y := by
    rw [hobj y, EReal.coe_le_coe_iff, TauCeti.hopfLax_def]; exact ciInf_le hpen y
  have hlo : (TauCeti.hopfLax L g t x : EReal) ≤ hopfLaxConjugateVal H g t x :=
    le_hopfLaxConjugateVal_iff.2 hle_val
  refine le_antisymm ?_ hlo
  have htop : hopfLaxConjugateVal H g t x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) ((hopfLaxConjugateVal_le H g t x 0).trans_eq (hobj 0))
  have hbot : hopfLaxConjugateVal H g t x ≠ ⊥ :=
    fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hb ▸ hlo))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact TauCeti.le_hopfLax fun y ↦ EReal.coe_le_coe_iff.1
    (by rw [EReal.coe_toReal htop hbot, ← hobj y]; exact hopfLaxConjugateVal_le H g t x y)

section BoundedBelowBridge
variable {H g : E → ℝ} {t : ℝ} (ht : 0 ≤ t)
  (hfin : ∀ q : E, TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤)
  (hg_bdd : BddBelow (range g))
  (hL_bdd : BddBelow (range fun q : E ↦
    (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal))
include ht hfin hg_bdd hL_bdd
/-- Extended-real bridge to `TauCeti.hopfLax` for `0 ≤ t`, finite `H⋆`, and bounded-below data. -/
theorem hopfLaxConjugateVal_eq_coe_hopfLax (x : E) :
    hopfLaxConjugateVal H g t x = (TauCeti.hopfLax
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal)
      g t x : EReal) := by
  obtain ⟨m, hm⟩ := hg_bdd; obtain ⟨l, hl⟩ := hL_bdd
  refine hopfLaxConjugateVal_eq_coe_hopfLax_of_penalty hfin ⟨m + t * l, forall_mem_range.2 fun y ↦
    add_le_add (hm (mem_range_self y)) (mul_le_mul_of_nonneg_left (hl (mem_range_self _)) ht)⟩
/-- Exact real-valued bridge from `hopfLaxVal` to `TauCeti.hopfLax`. -/
theorem hopfLaxVal_eq_hopfLax (x : E) :
    hopfLaxVal H g t x = TauCeti.hopfLax
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal) g t x := by
  rw [hopfLaxVal_apply, hopfLaxConjugateVal_eq_coe_hopfLax ht hfin hg_bdd hL_bdd x,
    EReal.toReal_coe]
end BoundedBelowBridge

section LipschitzBridge
variable [ProperSpace E] {H g : E → ℝ} {M : NNReal} {t : ℝ}
  (hHc : Continuous H) (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop)
  (hg_lip : LipschitzWith M g) (ht : 0 < t)
include hHc hH_sup hg_lip ht
/-- Extended-real bridge from `hopfLaxConjugateVal` to `TauCeti.hopfLax` for `0 < t`, continuous
superlinear `H`, and `M`-Lipschitz initial datum `g` (without requiring `BddBelow (range g)`). -/
theorem hopfLaxConjugateVal_eq_coe_hopfLax_of_lipschitz (x : E) :
    hopfLaxConjugateVal H g t x = (TauCeti.hopfLax
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal)
      g t x : EReal) := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  let L : E → ℝ := fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal
  have hfin : ∀ q : E, TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤ :=
    fun q ↦ let ⟨_, hp⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hHc hH_sup q
      hp ▸ EReal.coe_ne_top _
  have hLc := TauCeti.PDE.continuous_fenchelConjugate_toReal hHc hH_sup
  have hL_sup := TauCeti.PDE.superlinear_fenchelConjugate_toReal hHc hH_sup
  obtain ⟨_, _, hmin⟩ := TauCeti.PDE.exists_isMinOn_hopfLax hLc hL_sup M
  obtain ⟨y, hy_min, _, _⟩ := hmin hg_lip ht x
  exact hopfLaxConjugateVal_eq_coe_hopfLax_of_penalty hfin
    ⟨_, forall_mem_range.2 fun z ↦ hy_min (mem_univ z)⟩
/-- Real-valued bridge from `hopfLaxVal` to `TauCeti.hopfLax` for `0 < t`, continuous superlinear
`H`, and `M`-Lipschitz initial datum `g`. -/
theorem hopfLaxVal_eq_hopfLax_of_lipschitz (x : E) :
    hopfLaxVal H g t x = TauCeti.hopfLax
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal) g t x := by
  rw [hopfLaxVal_apply,
    hopfLaxConjugateVal_eq_coe_hopfLax_of_lipschitz hHc hH_sup hg_lip ht x, EReal.toReal_coe]
/-- Exact bridge from `hopfLaxVal` to `TauCeti.PDE.hopfLaxEvo` for `0 < t`, continuous superlinear
`H`, and `M`-Lipschitz initial datum `g`. -/
theorem hopfLaxVal_eq_hopfLaxEvo_of_lipschitz (x : E) :
    hopfLaxVal H g t x = TauCeti.PDE.hopfLaxEvo
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal) g t x := by
  rw [hopfLaxVal_eq_hopfLax_of_lipschitz hHc hH_sup hg_lip ht x, TauCeti.PDE.hopfLaxEvo_of_pos ht]
end LipschitzBridge
end HopfLaxBridge
end HopfLaxFunctional

section LipschitzConstHelpers
private lemma lipschitz_const_nonneg_of_nontrivial {E : Type*} [NormedAddCommGroup E] [Nontrivial E]
    {F : E → E} {L : ℝ} (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) : 0 ≤ L := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip u v)) (norm_sub_pos_iff.2 huv)
private lemma continuous_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] {F : E → E} {L : ℝ}
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
  exact (hlip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
end LipschitzConstHelpers

section OptimalControlCostDef
/-- Bolza optimal control cost `(∫ s in Set.Icc 0 t, L (q s)) + g y₀` over `[0, t]`. -/
def optimalControlCost {E : Type*} (L g : E → ℝ) (t : ℝ) (y₀ : E) (q : ℝ → E) : ℝ :=
  (∫ s in Icc 0 t, L (q s)) + g y₀
theorem optimalControlCost_def {E : Type*} (L g : E → ℝ) (t : ℝ) (y₀ : E) :
    optimalControlCost L g t y₀ = fun q ↦ (∫ s in Icc 0 t, L (q s)) + g y₀ := by
  funext q; rw [optimalControlCost]
@[simp, grind =] theorem optimalControlCost_apply {E : Type*} (L g : E → ℝ) (t : ℝ) (y₀ : E)
    (q : ℝ → E) : optimalControlCost L g t y₀ q = (∫ s in Icc 0 t, L (q s)) + g y₀ := by
  rw [optimalControlCost]
end OptimalControlCostDef

section HilbertTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### 2. Picard Fixed-Point Operator, Iterates, Residuals, and Tolerance-Stopping Solver -/

/-- Picard fixed-point operator `F(y) = x - t • gradient H (gradient g y)` at `(x, t)`. -/
def picardHopfLaxOp (H g : E → ℝ) (t : ℝ) (x y : E) : E := x - t • gradient H (gradient g y)
theorem picardHopfLaxOp_def (H g : E → ℝ) (t : ℝ) (x : E) :
    picardHopfLaxOp H g t x = fun y ↦ x - t • gradient H (gradient g y) := by
  funext y; rw [picardHopfLaxOp]
@[simp, grind =] theorem picardHopfLaxOp_apply (H g : E → ℝ) (t : ℝ) (x y : E) :
    picardHopfLaxOp H g t x y = x - t • gradient H (gradient g y) := by rw [picardHopfLaxOp]
/-- `k`-th Picard iterate `(picardHopfLaxOp H g t x)^[k] y₀` starting from `y₀`. -/
def picardHopfLaxIter (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) : E :=
  (picardHopfLaxOp H g t x)^[k] y₀
theorem picardHopfLaxIter_def (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    picardHopfLaxIter H g t x y₀ k = (picardHopfLaxOp H g t x)^[k] y₀ := by rw [picardHopfLaxIter]
@[simp, grind =] theorem picardHopfLaxIter_zero (H g : E → ℝ) (t : ℝ) (x y₀ : E) :
    picardHopfLaxIter H g t x y₀ 0 = y₀ := by rw [picardHopfLaxIter, Function.iterate_zero, id_eq]
@[simp, grind =] theorem picardHopfLaxIter_succ (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    picardHopfLaxIter H g t x y₀ (k + 1) =
      picardHopfLaxOp H g t x (picardHopfLaxIter H g t x y₀ k) := by
  rw [picardHopfLaxIter, picardHopfLaxIter, Function.iterate_succ_apply']
/-- Step residual `y^{(k + 1)} - y^{(k)}` of the Picard fixed-point iteration from `y₀`. -/
def picardHopfLaxResidual (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) : E :=
  picardHopfLaxIter H g t x y₀ (k + 1) - picardHopfLaxIter H g t x y₀ k
theorem picardHopfLaxResidual_def (H g : E → ℝ) (t : ℝ) (x y₀ : E) :
    picardHopfLaxResidual H g t x y₀ =
      fun k ↦ picardHopfLaxIter H g t x y₀ (k + 1) - picardHopfLaxIter H g t x y₀ k := by
  funext k; rw [picardHopfLaxResidual]
@[simp, grind =] theorem picardHopfLaxResidual_apply (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    picardHopfLaxResidual H g t x y₀ k =
      picardHopfLaxIter H g t x y₀ (k + 1) - picardHopfLaxIter H g t x y₀ k := by
  rw [picardHopfLaxResidual]
/-- Bounded-budget loop advancing `y ↦ F y` up to `m` steps, stopping if `‖F y - y‖ < ε`. -/
def picardHopfLaxLoop (F : E → E) (ε : ℝ) : ℕ → E → E
  | 0, y => y
  | m + 1, y => if ‖F y - y‖ < ε then F y else picardHopfLaxLoop F ε m (F y)
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
@[simp] theorem picardHopfLaxLoop_zero (F : E → E) (ε : ℝ) (y : E) :
    picardHopfLaxLoop F ε 0 y = y := by rw [picardHopfLaxLoop]
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
@[simp] theorem picardHopfLaxLoop_succ (F : E → E) (ε : ℝ) (m : ℕ) (y : E) :
    picardHopfLaxLoop F ε (m + 1) y =
      if ‖F y - y‖ < ε then F y else picardHopfLaxLoop F ε m (F y) := by rw [picardHopfLaxLoop]
/-- Fixed-point solver from `y^{(0)} = x` with budget `K_max` and tolerance `ε`, returning
`y^{(k + 1)}` at the first `k < K_max` with `‖y^{(k + 1)} - y^{(k)}‖ < ε` and `y^{(K_max)}` else. -/
def picardHopfLaxAlg (H g : E → ℝ) (t : ℝ) (x : E) (K_max : ℕ) (ε : ℝ) : E :=
  picardHopfLaxLoop (picardHopfLaxOp H g t x) ε K_max x
theorem picardHopfLaxAlg_def (H g : E → ℝ) (t : ℝ) (x : E) (K_max : ℕ) (ε : ℝ) :
    picardHopfLaxAlg H g t x K_max ε = picardHopfLaxLoop (picardHopfLaxOp H g t x) ε K_max x := by
  rw [picardHopfLaxAlg]
@[simp, grind =] theorem picardHopfLaxAlg_zero (H g : E → ℝ) (t : ℝ) (x : E) (ε : ℝ) :
    picardHopfLaxAlg H g t x 0 ε = x := by rw [picardHopfLaxAlg, picardHopfLaxLoop_zero]

private lemma op_sub_iter_eq_res (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    picardHopfLaxOp H g t x (picardHopfLaxIter H g t x y₀ k) - picardHopfLaxIter H g t x y₀ k =
      picardHopfLaxResidual H g t x y₀ k := by
  rw [← picardHopfLaxIter_succ, picardHopfLaxResidual_apply]
private lemma picardHopfLaxLoop_of_forall_le (H g : E → ℝ) (t : ℝ) (x y₀ : E) (ε : ℝ) :
    ∀ (m k : ℕ), (∀ j < m, ε ≤ ‖picardHopfLaxResidual H g t x y₀ (k + j)‖) →
      picardHopfLaxLoop (picardHopfLaxOp H g t x) ε m (picardHopfLaxIter H g t x y₀ k) =
        picardHopfLaxIter H g t x y₀ (k + m)
  | 0, _, _ => by simp [picardHopfLaxLoop]
  | m + 1, k, hge => by
    have h0 : ¬ ‖picardHopfLaxResidual H g t x y₀ k‖ < ε :=
      not_lt.2 (by simpa using hge 0 (Nat.zero_lt_succ m))
    have hrec := picardHopfLaxLoop_of_forall_le H g t x y₀ ε m (k + 1) fun j hj ↦ by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hge (j + 1) (Nat.succ_lt_succ hj)
    simp only [picardHopfLaxLoop, op_sub_iter_eq_res, h0, ↓reduceIte]
    rw [← picardHopfLaxIter_succ, hrec]; ac_rfl
private lemma picardHopfLaxLoop_of_lt (H g : E → ℝ) (t : ℝ) (x y₀ : E) (ε : ℝ) :
    ∀ (m k j : ℕ), j < m → ‖picardHopfLaxResidual H g t x y₀ (k + j)‖ < ε →
      (∀ i < j, ε ≤ ‖picardHopfLaxResidual H g t x y₀ (k + i)‖) →
      picardHopfLaxLoop (picardHopfLaxOp H g t x) ε m (picardHopfLaxIter H g t x y₀ k) =
        picardHopfLaxIter H g t x y₀ (k + j + 1)
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, k, 0, _, hlt, _ => by
    have h0 : ‖picardHopfLaxResidual H g t x y₀ k‖ < ε := by simpa using hlt
    simp only [picardHopfLaxLoop, op_sub_iter_eq_res, h0, ↓reduceIte]
    rw [Nat.add_zero, picardHopfLaxIter_succ]
  | m + 1, k, j + 1, hj, hlt, hprev => by
    have h0 : ¬ ‖picardHopfLaxResidual H g t x y₀ k‖ < ε :=
      not_lt.2 (by simpa using hprev 0 (Nat.zero_lt_succ j))
    have hrec := picardHopfLaxLoop_of_lt H g t x y₀ ε m (k + 1) j (Nat.lt_of_succ_lt_succ hj)
      (by simpa [Nat.add_right_comm, Nat.add_assoc] using hlt) fun r hr ↦ by
        simpa [Nat.add_right_comm, Nat.add_assoc] using hprev (r + 1) (Nat.succ_lt_succ hr)
    simp only [picardHopfLaxLoop, op_sub_iter_eq_res, h0, ↓reduceIte]
    rw [← picardHopfLaxIter_succ, hrec]; ac_rfl
/-- Full-budget specification of `picardHopfLaxAlg` when all step residuals have norm `≥ ε`. -/
theorem picardHopfLaxAlg_eq_of_forall_le {H g : E → ℝ} {t : ℝ} {x : E} {K_max : ℕ} {ε : ℝ}
    (hge : ∀ k < K_max, ε ≤ ‖picardHopfLaxResidual H g t x x k‖) :
    picardHopfLaxAlg H g t x K_max ε = picardHopfLaxIter H g t x x K_max := by
  simpa [picardHopfLaxAlg_def] using
    picardHopfLaxLoop_of_forall_le H g t x x ε K_max 0 (by simpa using hge)
/-- Deterministic early-stopping specification of `picardHopfLaxAlg` at `kStar < K_max`. -/
theorem picardHopfLaxAlg_eq_of_lt {H g : E → ℝ} {t : ℝ} {x : E} {K_max kStar : ℕ} {ε : ℝ}
    (hk : kStar < K_max) (hlt : ‖picardHopfLaxResidual H g t x x kStar‖ < ε)
    (hprev : ∀ j < kStar, ε ≤ ‖picardHopfLaxResidual H g t x x j‖) :
    picardHopfLaxAlg H g t x K_max ε = picardHopfLaxIter H g t x x (kStar + 1) := by
  simpa [picardHopfLaxAlg_def] using picardHopfLaxLoop_of_lt H g t x x ε K_max 0 kStar hk
    (by simpa using hlt) (by simpa using hprev)
/-- Existential early-stopping specification of `picardHopfLaxAlg` at the least index `kStar`. -/
theorem exists_picardHopfLaxAlg_eq_of_exists_lt {H g : E → ℝ} {t : ℝ} {x : E} {K_max : ℕ} {ε : ℝ}
    (hex : ∃ k < K_max, ‖picardHopfLaxResidual H g t x x k‖ < ε) :
    ∃ kStar < K_max, ‖picardHopfLaxResidual H g t x x kStar‖ < ε ∧
      (∀ j < kStar, ε ≤ ‖picardHopfLaxResidual H g t x x j‖) ∧
      picardHopfLaxAlg H g t x K_max ε = picardHopfLaxIter H g t x x (kStar + 1) := by
  classical
  obtain ⟨hk, hlt⟩ := Nat.find_spec hex
  have hprev : ∀ j < Nat.find hex, ε ≤ ‖picardHopfLaxResidual H g t x x j‖ := fun j hj ↦
    not_lt.1 fun hj_lt ↦ Nat.find_min hex hj ⟨hj.trans hk, hj_lt⟩
  exact ⟨Nat.find hex, hk, hlt, hprev, picardHopfLaxAlg_eq_of_lt hk hlt hprev⟩

/-! ### 3. Contraction, Strict Variational Optimality, and Fixed-Point Convergence -/

private lemma toDual_eq_innerSL (v : E) : toDual ℝ E v = innerSL ℝ v := by ext w; simp
/-- Bridge between `TauCeti.HasLipschitzGrad L f (gradient f)` and `L`-Lipschitz `gradient f`. -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} {f : E → ℝ} :
    TauCeti.HasLipschitzGrad L f (gradient f) ↔
      0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨fun ⟨hL, hfd, hlip⟩ ↦ ⟨hL, fun x ↦ (hfd x).differentiableAt, hlip⟩,
    fun ⟨hL, hdiff, hlip⟩ ↦ ⟨hL, fun x ↦ ?_, hlip⟩⟩
  rw [← toDual_eq_innerSL]; exact (hdiff x).hasGradientAt.hasFDerivAt
/-- On `[Nontrivial E]`, `Differentiable ℝ f` and `L`-Lipschitz `gradient f` yield `0 ≤ L`. -/
theorem hasLipschitzGrad_of_differentiable_of_nontrivial [Nontrivial E] {L : ℝ} {f : E → ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  hasLipschitzGrad_gradient_iff.2 ⟨lipschitz_const_nonneg_of_nontrivial hlip, hf, hlip⟩

section PicardLipschitz
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖) (ht : 0 ≤ t)
include hH_lip hg_lip ht
/-- Exact Lipschitz bound `dist (F y₁) (F y₂) ≤ (t * L_H * L_g) * dist y₁ y₂` for `0 ≤ t`. -/
theorem dist_picardHopfLaxOp_le (x y₁ y₂ : E) :
    dist (picardHopfLaxOp H g t x y₁) (picardHopfLaxOp H g t x y₂) ≤
      (t * L_H * L_g) * dist y₁ y₂ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [Subsingleton.elim y₁ y₂]
  · have hLH : 0 ≤ L_H := lipschitz_const_nonneg_of_nontrivial hH_lip
    rw [dist_eq_norm, dist_eq_norm, picardHopfLaxOp_apply, picardHopfLaxOp_apply,
      show x - t • gradient H (gradient g y₁) - (x - t • gradient H (gradient g y₂)) =
        -(t • (gradient H (gradient g y₁) - gradient H (gradient g y₂))) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left ((hH_lip _ _).trans
      (mul_le_mul_of_nonneg_left (hg_lip _ _) hLH)) ht).trans_eq (by ring)
/-- Nonnegative-constant Lipschitz bound for `picardHopfLaxOp H g t x` when `0 ≤ t`. -/
theorem dist_picardHopfLaxOp_le_max (x y₁ y₂ : E) :
    dist (picardHopfLaxOp H g t x y₁) (picardHopfLaxOp H g t x y₂) ≤
      max 0 (t * L_H * L_g) * dist y₁ y₂ :=
  (dist_picardHopfLaxOp_le hH_lip hg_lip ht x y₁ y₂).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) dist_nonneg)
/-- Banach contraction property of `picardHopfLaxOp` when `0 ≤ t` and `t * L_H * L_g < 1`. -/
theorem contractingWith_picardHopfLaxOp (hcontr : t * L_H * L_g < 1) (x : E) :
    ContractingWith (Real.toNNReal (t * L_H * L_g)) (picardHopfLaxOp H g t x) :=
  ⟨by rw [← NNReal.coe_lt_one, Real.coe_toNNReal']; exact max_lt hcontr zero_lt_one,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal', max_comm]; exact dist_picardHopfLaxOp_le_max hH_lip hg_lip ht x y₁ y₂⟩
end PicardLipschitz

private lemma sub_eq_smul_grad_of_fixedPoint {H g : E → ℝ} {t : ℝ} {x yStar : E}
    (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    x - yStar = t • gradient H (gradient g yStar) := by
  have hx : x = yStar + t • gradient H (gradient g yStar) :=
    sub_eq_iff_eq_add.1 (by simpa only [picardHopfLaxOp_apply] using hfix)
  rw [hx, add_sub_cancel_left]
private lemma grad_H_eq_of_fixedPoint {H g : E → ℝ} {t : ℝ} {x yStar : E} (ht : t ≠ 0)
    (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    gradient H (gradient g yStar) = t⁻¹ • (x - yStar) := by
  rw [sub_eq_smul_grad_of_fixedPoint hfix, inv_smul_smul₀ ht]

section FixedPointEval
variable {H g : E → ℝ} {t : ℝ} (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
include hH_diff hH_strict
private lemma hopfLaxRealObj_eq_of_fixedPoint {x yStar : E} (ht : 0 < t)
    (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    hopfLaxRealObj H g t x yStar =
      ⟪gradient g yStar, x - yStar⟫_ℝ - t * H (gradient g yStar) + g yStar := by
  have hconj := (hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff (gradient g yStar))).2
    (grad_H_eq_of_fixedPoint ht.ne' hfix)
  rw [hopfLaxRealObj_apply, hconj, EReal.toReal_coe, real_inner_smul_right]
  have ht_ne : t ≠ 0 := ht.ne'; field_simp
/-- Finite Legendre value of `hopfLaxConjugateObj` at any fixed point of `picardHopfLaxOp`. -/
theorem hopfLaxConjugateObj_eq_of_fixedPoint {x yStar : E} (ht : 0 < t)
    (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    hopfLaxConjugateObj H g t x yStar =
      ((⟪gradient g yStar, x - yStar⟫_ℝ - t * H (gradient g yStar) + g yStar : ℝ) : EReal) := by
  have hconj := (hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff (gradient g yStar))).2
    (grad_H_eq_of_fixedPoint ht.ne' hfix)
  rw [hopfLaxConjugateObj_eq_coe_hopfLaxRealObj (by rw [hconj]; exact EReal.coe_ne_top _),
    hopfLaxRealObj_eq_of_fixedPoint hH_diff hH_strict ht hfix]

section FixedPointGlobalMin
variable (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g) (ht : 0 < t)
include hg_diff hg_conv ht
/-- Any fixed point of `picardHopfLaxOp` strictly globally minimizes `hopfLaxConjugateObj`. -/
theorem hopfLaxConjugateObj_lt_of_fixedPoint {x yStar y : E}
    (hfix : picardHopfLaxOp H g t x yStar = yStar) (hy : y ≠ yStar) :
    hopfLaxConjugateObj H g t x yStar < hopfLaxConjugateObj H g t x y := by
  let pStar : E := gradient g yStar; let q : E := t⁻¹ • (x - y)
  have hq_ne : gradient H pStar ≠ q := by
    rw [grad_H_eq_of_fixedPoint ht.ne' hfix]; intro heq
    have hsub : x - yStar = x - y := by simpa [q, smul_inv_smul₀ ht.ne'] using congrArg (t • ·) heq
    exact hy (sub_right_inj.1 hsub.symm)
  have hfy_lt : ((⟪pStar, q⟫_ℝ - H pStar : ℝ) : EReal) <
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q :=
    lt_of_le_of_ne (by simpa only [innerₗ_apply_apply, EReal.coe_sub] using
      TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) pStar q) fun heq ↦
      hq_ne ((hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff pStar)).1 heq.symm)
  have hg_sub := hg_conv.inner_gradient_sub_le (hg_diff yStar) y
  have hlin :
      ⟪pStar, x - yStar⟫_ℝ - t * H pStar + g yStar ≤ t * (⟪pStar, q⟫_ℝ - H pStar) + g y := by
    have hq_in : t * ⟪pStar, q⟫_ℝ = ⟪pStar, x - y⟫_ℝ := by
      dsimp only [q]; rw [real_inner_smul_right, mul_inv_cancel_left₀ ht.ne']
    have hsp : ⟪pStar, x - yStar⟫_ℝ - ⟪pStar, x - y⟫_ℝ = ⟪pStar, y - yStar⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  rw [hopfLaxConjugateObj_eq_of_fixedPoint hH_diff hH_strict ht hfix, hopfLaxConjugateObj_apply]
  refine (EReal.coe_le_coe_iff.2 hlin).trans_lt ?_
  generalize TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q = z at hfy_lt
  induction z with
  | bot => exact absurd hfy_lt not_lt_bot
  | coe r => rw [EReal.coe_lt_coe_iff] at hfy_lt
             rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]; nlinarith
  | top => rw [EReal.coe_mul_top_of_pos ht, EReal.top_add_coe]; exact EReal.coe_lt_top _
/-- At any fixed point `yStar`, `hopfLaxConjugateVal` equals `hopfLaxConjugateObj H g t x yStar`. -/
theorem hopfLaxConjugateVal_eq_of_fixedPoint {x yStar : E}
    (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    hopfLaxConjugateVal H g t x = hopfLaxConjugateObj H g t x yStar :=
  le_antisymm (hopfLaxConjugateVal_le H g t x yStar) (le_hopfLaxConjugateVal_iff.2 fun y ↦
    (eq_or_ne y yStar).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
      (hopfLaxConjugateObj_lt_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix hne).le)
/-- At any fixed point `yStar`, `hopfLaxVal` equals `hopfLaxRealObj` and the Legendre formula. -/
theorem hopfLaxVal_eq_of_fixedPoint {x yStar : E} (hfix : picardHopfLaxOp H g t x yStar = yStar) :
    hopfLaxVal H g t x = hopfLaxRealObj H g t x yStar ∧ hopfLaxVal H g t x =
      ⟪gradient g yStar, x - yStar⟫_ℝ - t * H (gradient g yStar) + g yStar := by
  have hval : hopfLaxVal H g t x =
      ⟪gradient g yStar, x - yStar⟫_ℝ - t * H (gradient g yStar) + g yStar := by
    rw [hopfLaxVal_apply, hopfLaxConjugateVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv
      ht hfix, hopfLaxConjugateObj_eq_of_fixedPoint hH_diff hH_strict ht hfix, EReal.toReal_coe]
  exact ⟨hval.trans (hopfLaxRealObj_eq_of_fixedPoint hH_diff hH_strict ht hfix).symm, hval⟩
end FixedPointGlobalMin
end FixedPointEval

/-- Canonical Hopf--Lax minimizer at `(x, t)`, defaulting to `x` outside unique fixed points. -/
def hopfLaxMinimizer (H g : E → ℝ) (t : ℝ) (x : E) : E :=
  @dite E (∃! y : E, picardHopfLaxOp H g t x y = y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ x)
theorem hopfLaxMinimizer_def (H g : E → ℝ) (t : ℝ) (x : E) :
    hopfLaxMinimizer H g t x = @dite E (∃! y : E, picardHopfLaxOp H g t x y = y)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x) := by rw [hopfLaxMinimizer]

section ContractionMinimizer
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
  (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1)
include hH_lip hg_lip ht hcontr
private lemma existsUnique_fixedPoint_picardHopfLaxOp (x : E) :
    ∃! y : E, picardHopfLaxOp H g t x y = y := by
  have hc := contractingWith_picardHopfLaxOp hH_lip hg_lip ht hcontr x
  exact ⟨hc.fixedPoint (picardHopfLaxOp H g t x), hc.fixedPoint_isFixedPt,
    fun y hy ↦ hc.fixedPoint_unique hy⟩
/-- When `0 ≤ t` and `t * L_H * L_g < 1`, `hopfLaxMinimizer H g t x` fixes `picardHopfLaxOp`. -/
theorem picardHopfLaxOp_hopfLaxMinimizer (x : E) :
    picardHopfLaxOp H g t x (hopfLaxMinimizer H g t x) = hopfLaxMinimizer H g t x := by
  have hex := existsUnique_fixedPoint_picardHopfLaxOp hH_lip hg_lip ht hcontr x
  simp only [hopfLaxMinimizer_def, hex, ↓reduceDIte]; exact hex.choose_spec.1
/-- Uniqueness characterization of `hopfLaxMinimizer H g t x` as the fixed point of `F`. -/
theorem picardHopfLaxOp_eq_self_iff {x y : E} :
    picardHopfLaxOp H g t x y = y ↔ y = hopfLaxMinimizer H g t x := by
  have hex := existsUnique_fixedPoint_picardHopfLaxOp hH_lip hg_lip ht hcontr x
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x⟩
  simp only [hopfLaxMinimizer_def, hex, ↓reduceDIte]; exact hex.choose_spec.2 y hy
/-- Global convergence of `picardHopfLaxIter` from any `y₀ : E` to `hopfLaxMinimizer H g t x`. -/
theorem tendsto_picardHopfLaxIter (x y₀ : E) :
    Tendsto (fun k ↦ picardHopfLaxIter H g t x y₀ k) atTop (𝓝 (hopfLaxMinimizer H g t x)) := by
  have hc := contractingWith_picardHopfLaxOp hH_lip hg_lip ht hcontr x
  have heq := (picardHopfLaxOp_eq_self_iff hH_lip hg_lip ht hcontr).1 hc.fixedPoint_isFixedPt
  simpa only [picardHopfLaxIter_def, heq] using hc.tendsto_iterate_fixedPoint y₀
end ContractionMinimizer

section SmoothStrictMinimizer
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
  (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
include hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr
/-- Strict global optimality of `hopfLaxMinimizer H g t x` for `hopfLaxConjugateObj H g t x`. -/
theorem hopfLaxConjugateObj_hopfLaxMinimizer_lt {x y : E} (hy : y ≠ hopfLaxMinimizer H g t x) :
    hopfLaxConjugateObj H g t x (hopfLaxMinimizer H g t x) < hopfLaxConjugateObj H g t x y :=
  hopfLaxConjugateObj_lt_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x) hy
/-- `y₀` globally minimizes `hopfLaxConjugateObj H g t x` iff `y₀ = hopfLaxMinimizer H g t x`. -/
theorem forall_hopfLaxConjugateObj_le_iff {x y₀ : E} :
    (∀ y : E, hopfLaxConjugateObj H g t x y₀ ≤ hopfLaxConjugateObj H g t x y) ↔
      y₀ = hopfLaxMinimizer H g t x := by
  refine ⟨fun hmin ↦ ?_, fun h y ↦ h ▸ (eq_or_ne y _).elim (fun e ↦ e ▸ le_rfl) fun hne ↦
    (hopfLaxConjugateObj_hopfLaxMinimizer_lt hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr hne).le⟩
  by_contra hne; exact not_lt_of_ge (hmin (hopfLaxMinimizer H g t x))
    (hopfLaxConjugateObj_hopfLaxMinimizer_lt hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr hne)
/-- Equivalence between fixed points of `picardHopfLaxOp` and global Hopf--Lax minimizers. -/
theorem picardHopfLaxOp_eq_self_iff_forall_hopfLaxConjugateObj_le {x y₀ : E} :
    picardHopfLaxOp H g t x y₀ = y₀ ↔
      ∀ y : E, hopfLaxConjugateObj H g t x y₀ ≤ hopfLaxConjugateObj H g t x y :=
  (picardHopfLaxOp_eq_self_iff hH_lip hg_lip ht.le hcontr).trans
    (forall_hopfLaxConjugateObj_le_iff hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr).symm
/-- Picard iterates converge globally to the unique Hopf--Lax minimizer when `t * L_H * L_g < 1`. -/
theorem fixedPoint_convergence_hopfLax (x : E) :
    picardHopfLaxOp H g t x (hopfLaxMinimizer H g t x) = hopfLaxMinimizer H g t x ∧
      (∀ y₀ : E,
        Tendsto (fun k ↦ picardHopfLaxIter H g t x y₀ k) atTop (𝓝 (hopfLaxMinimizer H g t x))) ∧
      (∀ y : E, y ≠ hopfLaxMinimizer H g t x →
        hopfLaxConjugateObj H g t x (hopfLaxMinimizer H g t x) < hopfLaxConjugateObj H g t x y) ∧
      hopfLaxConjugateVal H g t x = hopfLaxConjugateObj H g t x (hopfLaxMinimizer H g t x) ∧
      hopfLaxVal H g t x =
        ⟪gradient g (hopfLaxMinimizer H g t x), x - hopfLaxMinimizer H g t x⟫_ℝ -
          t * H (gradient g (hopfLaxMinimizer H g t x)) + g (hopfLaxMinimizer H g t x) := by
  have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  exact ⟨hfix, tendsto_picardHopfLaxIter hH_lip hg_lip ht.le hcontr x,
    fun _ hy ↦ hopfLaxConjugateObj_hopfLaxMinimizer_lt hH_diff hH_strict hH_lip hg_diff hg_conv
      hg_lip ht hcontr hy,
    hopfLaxConjugateVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix,
    (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix).2⟩
/-- Real-valued corollary of fixed-point Hopf--Lax convergence when `H⋆` is everywhere finite. -/
theorem fixedPoint_convergence_hopfLax_real
    (hfin : ∀ q : E, TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) (x : E) :
    (∀ y : E, y ≠ hopfLaxMinimizer H g t x →
      hopfLaxRealObj H g t x (hopfLaxMinimizer H g t x) < hopfLaxRealObj H g t x y) ∧
      TauCeti.hopfLax
        (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal) g t x =
        hopfLaxRealObj H g t x (hopfLaxMinimizer H g t x) := by
  set yStar := hopfLaxMinimizer H g t x
  let L : E → ℝ := fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal
  have hstrict (y : E) (hy : y ≠ yStar) :
      hopfLaxRealObj H g t x yStar < hopfLaxRealObj H g t x y := by
    have hlt := hopfLaxConjugateObj_hopfLaxMinimizer_lt hH_diff hH_strict hH_lip hg_diff hg_conv
      hg_lip ht hcontr hy
    rwa [hopfLaxConjugateObj_eq_coe_hopfLaxRealObj (hfin _),
      hopfLaxConjugateObj_eq_coe_hopfLaxRealObj (hfin _), EReal.coe_lt_coe_iff] at hlt
  have hle (y : E) : hopfLaxRealObj H g t x yStar ≤ g y + t * L (t⁻¹ • (x - y)) := by
    rw [add_comm, ← hopfLaxRealObj_apply]
    exact (eq_or_ne y yStar).elim (fun h ↦ h ▸ le_rfl) fun hy ↦ (hstrict y hy).le
  refine ⟨hstrict, ?_⟩; rw [TauCeti.hopfLax_def]
  exact le_antisymm ((ciInf_le ⟨_, forall_mem_range.2 hle⟩ yStar).trans_eq
    (by rw [hopfLaxRealObj_apply, add_comm])) (le_ciInf hle)
end SmoothStrictMinimizer

/-! ### 4. Optimal Control Interpretation -/

/-- Optimal constant control velocity `q* = t⁻¹ • (x - hopfLaxMinimizer H g t x)` at `(x, t)`. -/
def optimalControl (H g : E → ℝ) (t : ℝ) (x : E) : E := t⁻¹ • (x - hopfLaxMinimizer H g t x)
theorem optimalControl_def (H g : E → ℝ) (t : ℝ) :
    optimalControl H g t = fun x ↦ t⁻¹ • (x - hopfLaxMinimizer H g t x) := by
  funext x; rw [optimalControl]
@[simp, grind =] theorem optimalControl_apply (H g : E → ℝ) (t : ℝ) (x : E) :
    optimalControl H g t x = t⁻¹ • (x - hopfLaxMinimizer H g t x) := by rw [optimalControl]
/-- When `0 < t` and `t * L_H * L_g < 1`, `optimalControl` equals `gradient H (gradient g y*)`. -/
theorem optimalControl_eq_gradient {H g : E → ℝ} {L_H L_g t : ℝ}
    (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
    (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    optimalControl H g t x = gradient H (gradient g (hopfLaxMinimizer H g t x)) :=
  (grad_H_eq_of_fixedPoint ht.ne'
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x)).symm
private lemma volume_Icc_zero_spec {t : ℝ} (ht : 0 ≤ t) :
    volume (Icc (0 : ℝ) t) ≠ ⊤ ∧ volume.real (Icc (0 : ℝ) t) = t :=
  ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top,
    by simpa using Real.volume_real_Icc_of_le ht⟩
/-- Constant control `fun _ ↦ t⁻¹ • (x - y₀)` steers `y₀` to `x` and attains `t * L(...) + g y₀`. -/
theorem constant_control_spec (L g : E → ℝ) {t : ℝ} (ht : 0 < t) (x y₀ : E) :
    IntegrableOn (fun _ : ℝ ↦ t⁻¹ • (x - y₀)) (Icc 0 t) ∧
      IntegrableOn (L ∘ fun _ : ℝ ↦ t⁻¹ • (x - y₀)) (Icc 0 t) ∧
      y₀ + (∫ _ in Icc 0 t, t⁻¹ • (x - y₀)) = x ∧
      optimalControlCost L g t y₀ (fun _ ↦ t⁻¹ • (x - y₀)) = t * L (t⁻¹ • (x - y₀)) + g y₀ := by
  obtain ⟨hfin, hv⟩ := volume_Icc_zero_spec ht.le
  exact ⟨integrableOn_const hfin, integrableOn_const hfin,
    by rw [setIntegral_const, hv, smul_inv_smul₀ ht.ne', add_sub_cancel],
    by rw [optimalControlCost_apply, setIntegral_const, hv, smul_eq_mul]⟩
/-- Jensen lower bound on `Set.Icc 0 t` reducing admissible controls to constant controls. -/
theorem mul_add_le_optimalControlCost {L g : E → ℝ} {t : ℝ} {x y₀ : E} {q : ℝ → E}
    (ht : 0 < t) (hL_conv : ConvexOn ℝ univ L) (hL_cont : Continuous L)
    (hq_int : IntegrableOn q (Icc 0 t)) (hLq_int : IntegrableOn (L ∘ q) (Icc 0 t))
    (hsteer : y₀ + (∫ s in Icc 0 t, q s) = x) :
    t * L (t⁻¹ • (x - y₀)) + g y₀ ≤ optimalControlCost L g t y₀ q := by
  obtain ⟨htop, hv⟩ := volume_Icc_zero_spec ht.le
  have h0 : volume (Icc (0 : ℝ) t) ≠ 0 := by
    rw [Real.volume_Icc, sub_zero]; exact (ENNReal.ofReal_pos.2 ht).ne'
  have hjensen := hL_conv.map_set_average_le hL_cont.continuousOn isClosed_univ h0 htop
    (Eventually.of_forall fun _ ↦ mem_univ _) hq_int hLq_int
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, hv, eq_sub_of_add_eq' hsteer,
    smul_eq_mul] at hjensen
  have hmul := (mul_le_mul_of_nonneg_left hjensen ht.le).trans_eq (mul_inv_cancel_left₀ ht.ne' _)
  rw [optimalControlCost_apply]; linarith
/-- `TauCeti.hopfLax L g t x` is the greatest lower bound of `optimalControlCost` on `[0, t]`. -/
theorem isGLB_optimalControlCost_hopfLax {L g : E → ℝ} {t : ℝ}
    (ht : 0 < t) (hL_conv : ConvexOn ℝ univ L) (hL_cont : Continuous L)
    (hg_bdd : BddBelow (range g)) (hL_bdd : BddBelow (range L)) (x : E) :
    IsGLB {c : ℝ | ∃ (y₀ : E) (q : ℝ → E),
      IntegrableOn q (Icc 0 t) ∧ IntegrableOn (L ∘ q) (Icc 0 t) ∧
        y₀ + (∫ s in Icc 0 t, q s) = x ∧ optimalControlCost L g t y₀ q = c}
      (TauCeti.hopfLax L g t x) := by
  refine ⟨fun _ ⟨y₀, q, hq_int, hLq_int, hsteer, hEq⟩ ↦ hEq ▸
    (TauCeti.hopfLax_le hg_bdd hL_bdd ht.le x y₀).trans ((add_comm (g y₀) _).trans_le
      (mul_add_le_optimalControlCost ht hL_conv hL_cont hq_int hLq_int hsteer)),
    fun b hb ↦ TauCeti.le_hopfLax fun y₀ ↦ ?_⟩
  obtain ⟨hq_int, hLq_int, hsteer, hcost⟩ := constant_control_spec L g ht x y₀
  exact (hb ⟨y₀, fun _ ↦ t⁻¹ • (x - y₀), hq_int, hLq_int, hsteer, hcost⟩).trans_eq (add_comm _ _)
/-- `(hopfLaxMinimizer H g t x, fun _ ↦ optimalControl H g t x)` minimizes `optimalControlCost`. -/
theorem optimalControlCost_optimalControl_le {H g : E → ℝ} {L_H L_g t : ℝ}
    (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
    (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
    (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hfin : ∀ q : E, TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤)
    (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    let L : E → ℝ :=
      fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal
    optimalControlCost L g t (hopfLaxMinimizer H g t x) (fun _ ↦ optimalControl H g t x) =
        hopfLaxVal H g t x ∧ hopfLaxVal H g t x = TauCeti.hopfLax L g t x ∧
      ∀ (y₀ : E) (q : ℝ → E), IntegrableOn q (Icc 0 t) → IntegrableOn (L ∘ q) (Icc 0 t) →
        y₀ + (∫ s in Icc 0 t, q s) = x →
        optimalControlCost L g t (hopfLaxMinimizer H g t x) (fun _ ↦ optimalControl H g t x) ≤
          optimalControlCost L g t y₀ q := by
  intro L; set yStar := hopfLaxMinimizer H g t x; let pStar := gradient g yStar
  have hval := hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x)
  have hreal := fixedPoint_convergence_hopfLax_real hH_diff hH_strict hH_lip hg_diff hg_conv
    hg_lip ht hcontr hfin x
  have hcost : optimalControlCost L g t yStar (fun _ ↦ optimalControl H g t x) =
      hopfLaxVal H g t x := by
    rw [optimalControl_apply, (constant_control_spec L g ht x yStar).2.2.2,
      ← hopfLaxRealObj_apply, hval.1]
  refine ⟨hcost, hval.1.trans hreal.2.symm, fun y₀ q hq_int hLq_int hsteer ↦ ?_⟩
  rw [hcost, hval.2, optimalControlCost_apply]
  obtain ⟨hfin_v, hv⟩ := volume_Icc_zero_spec ht.le
  have hlin_int : IntegrableOn (fun s ↦ ⟪pStar, q s⟫_ℝ) (Icc 0 t) :=
    (innerSL ℝ pStar).integrable_comp hq_int
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ H pStar) (Icc 0 t) := integrableOn_const hfin_v
  have hint_le : ∫ s in Icc 0 t, (⟪pStar, q s⟫_ℝ - H pStar) ≤ ∫ s in Icc 0 t, L (q s) :=
    integral_mono (hlin_int.sub hconst_int) hLq_int fun s ↦ by
      dsimp only [L]; linarith [TauCeti.inner_sub_toReal_fenchelConjugate_le (hfin (q s)) pStar]
  have hint_eval :
      ∫ s in Icc 0 t, (⟪pStar, q s⟫_ℝ - H pStar) = ⟪pStar, x - y₀⟫_ℝ - t * H pStar := by
    rw [integral_sub hlin_int hconst_int, setIntegral_const, hv, smul_eq_mul]
    simpa only [innerSL_apply_apply, eq_sub_of_add_eq' hsteer] using
      congrArg (· - t * H pStar) ((innerSL ℝ pStar).integral_comp_comm hq_int)
  have hg_sub := hg_conv.inner_gradient_sub_le (hg_diff yStar) y₀
  have hsp : ⟪pStar, x - yStar⟫_ℝ - ⟪pStar, x - y₀⟫_ℝ = ⟪pStar, y₀ - yStar⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  linarith

/-! ### 5. Envelope Differentiability and Classical Hamilton--Jacobi PDE -/

section MinimizerSensitivity
variable {H g : E → ℝ} {L_H L_g : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
include hH_lip hg_lip
private lemma norm_hopfLaxMinimizer_sub_le_of_contr {s : ℝ} (hs : 0 ≤ s)
    (hs_contr : s * L_H * L_g < 1) (x y : E) :
    ‖hopfLaxMinimizer H g s x - y‖ ≤
      ‖y - picardHopfLaxOp H g s x y‖ / (1 - max 0 (s * L_H * L_g)) := by
  have hc := contractingWith_picardHopfLaxOp hH_lip hg_lip hs hs_contr x
  have hd := hc.dist_le_of_fixedPoint y
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip hs hs_contr x)
  rwa [dist_comm, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal', max_comm] at hd
/-- Spatial `(1 / (1 - max 0 (t * L_H * L_g)))`-Lipschitz bound on `hopfLaxMinimizer H g t`. -/
theorem norm_hopfLaxMinimizer_sub_le {t : ℝ} (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1)
    (x₁ x₂ : E) :
    ‖hopfLaxMinimizer H g t x₁ - hopfLaxMinimizer H g t x₂‖ ≤
      (1 / (1 - max 0 (t * L_H * L_g))) * ‖x₁ - x₂‖ := by
  set y₂ := hopfLaxMinimizer H g t x₂
  have hfix₂ : picardHopfLaxOp H g t x₂ y₂ = y₂ :=
    picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x₂
  refine (norm_hopfLaxMinimizer_sub_le_of_contr hH_lip hg_lip ht hcontr x₁ y₂).trans_eq ?_
  conv_lhs => arg 1; arg 1; arg 1; rw [← hfix₂]
  rw [picardHopfLaxOp_apply, picardHopfLaxOp_apply,
    show x₂ - t • gradient H (gradient g y₂) - (x₁ - t • gradient H (gradient g y₂)) =
      -(x₁ - x₂) by abel, norm_neg, one_div_mul_eq_div]
/-- Continuity of `s ↦ hopfLaxMinimizer H g s x` at any `t > 0` satisfying `t * L_H * L_g < 1`. -/
theorem continuousAt_hopfLaxMinimizer_time {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
    (x : E) : ContinuousAt (fun s ↦ hopfLaxMinimizer H g s x) t := by
  let r : ℝ := (max 0 (t * L_H * L_g) + 1) / 2
  have hκ₀ : max 0 (t * L_H * L_g) < 1 := max_lt zero_lt_one hcontr
  have hr_gt : max 0 (t * L_H * L_g) < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  set y_t := hopfLaxMinimizer H g t x
  have hfix_t : picardHopfLaxOp H g t x y_t = y_t :=
    picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  have hev : ∀ᶠ s : ℝ in 𝓝 t, 0 < s ∧ max 0 (s * L_H * L_g) < r :=
    Filter.inter_mem (Ioi_mem_nhds ht) ((by fun_prop :
      Continuous fun s : ℝ ↦ max 0 (s * L_H * L_g)).continuousAt.eventually (gt_mem_nhds hr_gt))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Tendsto
      (fun s : ℝ ↦ (‖gradient H (gradient g y_t)‖ / (1 - r)) * ‖s - t‖) (𝓝 t) (𝓝 0) := by
    simpa using (by fun_prop :
      Continuous fun s : ℝ ↦ (‖gradient H (gradient g y_t)‖ / (1 - r)) * ‖s - t‖).tendsto t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hev] with s ⟨hs_pos, hs_r⟩
  have hs_contr : s * L_H * L_g < 1 := (le_max_right 0 _).trans_lt (hs_r.trans hr_lt)
  have hd := norm_hopfLaxMinimizer_sub_le_of_contr hH_lip hg_lip hs_pos.le hs_contr x y_t
  have hres : ‖y_t - picardHopfLaxOp H g s x y_t‖ = ‖s - t‖ * ‖gradient H (gradient g y_t)‖ := by
    conv_lhs => arg 1; arg 1; rw [← hfix_t]
    rw [picardHopfLaxOp_apply, picardHopfLaxOp_apply,
      show x - t • gradient H (gradient g y_t) - (x - s • gradient H (gradient g y_t)) =
        (s - t) • gradient H (gradient g y_t) by module, norm_smul]
  rw [hres] at hd
  exact hd.trans ((div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hr_lt)
    (sub_le_sub_left hs_r.le 1)).trans_eq (by ring))
end MinimizerSensitivity

section SmoothHJ
variable {H g : E → ℝ} {L_H L_g : ℝ}
  (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
include hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
private lemma hopfLaxVal_le_of_sub_eq_smul_grad {s : ℝ} (hs : 0 < s) (hs_contr : s * L_H * L_g < 1)
    {x' z p : E} (hsub : x' - z = s • gradient H p) :
    hopfLaxVal H g s x' ≤ s * (⟪p, gradient H p⟫_ℝ - H p) + g z := by
  have hfix' := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip hs.le hs_contr x'
  have hconj := (hH_strict.fenchelConjugate_eq_iff_gradient_eq (hH_diff p)).2 rfl
  have hobj : hopfLaxConjugateObj H g s x' z =
      ((s * (⟪p, gradient H p⟫_ℝ - H p) + g z : ℝ) : EReal) := by
    rw [hopfLaxConjugateObj_apply, hsub, inv_smul_smul₀ hs.ne', hconj, ← EReal.coe_mul,
      ← EReal.coe_add]
  have hval : hopfLaxConjugateVal H g s x' = (hopfLaxVal H g s x' : EReal) := by
    rw [hopfLaxConjugateVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv hs hfix',
      hopfLaxConjugateObj_eq_of_fixedPoint hH_diff hH_strict hs hfix',
      (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv hs hfix').2]
  rw [← EReal.coe_le_coe_iff, ← hval, ← hobj]; exact hopfLaxConjugateVal_le H g s x' z
private lemma hopfLaxVal_sub_le_spatial {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
    (x x' : E) :
    hopfLaxVal H g t x' - hopfLaxVal H g t x ≤
      ⟪gradient g (hopfLaxMinimizer H g t x + (x' - x)), x' - x⟫_ℝ := by
  let yStar := hopfLaxMinimizer H g t x; let pStar := gradient g yStar
  have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  have hxy : x - yStar = t • gradient H pStar := sub_eq_smul_grad_of_fixedPoint hfix
  have hle := hopfLaxVal_le_of_sub_eq_smul_grad hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
    ht hcontr (x' := x') (z := yStar + (x' - x)) (p := pStar) (by rw [← hxy]; abel)
  have hval := (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix).2
  change hopfLaxVal H g t x = ⟪pStar, x - yStar⟫_ℝ - t * H pStar + g yStar at hval
  rw [hxy, real_inner_smul_right] at hval
  have hg1 := hg_conv.inner_gradient_sub_le (hg_diff (yStar + (x' - x))) yStar
  rw [show yStar - (yStar + (x' - x)) = -(x' - x) by abel, inner_neg_right] at hg1; linarith
/-- Envelope spatial gradient of `hopfLaxVal H g t` at `x` when `0 < t` and `t * L_H * L_g < 1`. -/
theorem hasGradientAt_hopfLaxVal {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    HasGradientAt (fun x' ↦ hopfLaxVal H g t x') (gradient g (hopfLaxMinimizer H g t x)) x := by
  set yStar := hopfLaxMinimizer H g t x; let pStar := gradient g yStar
  have hy_cont :=
    continuous_of_norm_sub_le (norm_hopfLaxMinimizer_sub_le hH_lip hg_lip ht.le hcontr)
  have hg_cont := continuous_of_norm_sub_le hg_lip
  let E_sp : E → ℝ := fun x' ↦ max ‖gradient g (yStar + (x' - x)) - pStar‖
    ‖gradient g (hopfLaxMinimizer H g t x' + (x - x')) - pStar‖
  have hE_zero : Tendsto E_sp (𝓝 x) (𝓝 0) := by
    simpa [E_sp, pStar, yStar] using (by dsimp only [E_sp]; fun_prop : Continuous E_sp).tendsto x
  rw [hasGradientAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun x' ↦ ?_) hE_zero
  by_cases hx' : x' = x
  · subst hx'; simp [E_sp]
  · have hpos : 0 < ‖x' - x‖ := norm_sub_pos_iff.2 hx'
    have hupp := hopfLaxVal_sub_le_spatial hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr x x'
    have hlow := hopfLaxVal_sub_le_spatial hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr x' x
    have hcs1 : ⟪gradient g (yStar + (x' - x)), x' - x⟫_ℝ - ⟪pStar, x' - x⟫_ℝ ≤
        E_sp x' * ‖x' - x‖ := by
      rw [← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
    have hcs2 : ⟪pStar, x' - x⟫_ℝ + ⟪gradient g (hopfLaxMinimizer H g t x' + (x - x')), x - x'⟫_ℝ ≤
        E_sp x' * ‖x' - x‖ := by
      conv_lhs => arg 2; arg 3; rw [← neg_sub x' x]
      rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      exact (real_inner_le_norm _ _).trans (by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
    have habs : ‖hopfLaxVal H g t x' - hopfLaxVal H g t x - ⟪pStar, x' - x⟫_ℝ‖ ≤
        E_sp x' * ‖x' - x‖ := by
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [yStar, pStar] at hupp hlow hcs1 hcs2 ⊢; exact ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hpos.le)).trans_eq
      (by field_simp [hpos.ne'])
/-- Spatial gradient formula `gradient (hopfLaxVal H g t) x = gradient g y*` at `x`. -/
theorem gradient_hopfLaxVal {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    gradient (fun x' ↦ hopfLaxVal H g t x') x = gradient g (hopfLaxMinimizer H g t x) :=
  (hasGradientAt_hopfLaxVal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr x).gradient
private lemma hopfLaxVal_sub_le_temporal {s t : ℝ} (hs : 0 < s) (hs_contr : s * L_H * L_g < 1)
    (ht : 0 < t) (ht_contr : t * L_H * L_g < 1) (x : E) :
    hopfLaxVal H g s x - hopfLaxVal H g t x -
        (s - t) * (-H (gradient g (hopfLaxMinimizer H g t x))) ≤
      |s - t| * (‖gradient g (x - s • gradient H (gradient g (hopfLaxMinimizer H g t x))) -
          gradient g (hopfLaxMinimizer H g t x)‖ *
        ‖gradient H (gradient g (hopfLaxMinimizer H g t x))‖) := by
  let yStar := hopfLaxMinimizer H g t x; let pStar := gradient g yStar
  let vStar := gradient H pStar; let z_s : E := x - s • vStar
  have hfix_t := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le ht_contr x
  have hxy_t : x - yStar = t • vStar := sub_eq_smul_grad_of_fixedPoint hfix_t
  have hval_s_le := hopfLaxVal_le_of_sub_eq_smul_grad hH_diff hH_strict hH_lip hg_diff hg_conv
    hg_lip hs hs_contr (x' := x) (z := z_s) (p := pStar) (sub_sub_cancel x _)
  have hval_t : hopfLaxVal H g t x = t * (⟪pStar, vStar⟫_ℝ - H pStar) + g yStar := by
    rw [(hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix_t).2]
    change ⟪pStar, x - yStar⟫_ℝ - t * H pStar + g yStar = _; rw [hxy_t, real_inner_smul_right]; ring
  have h1 := hg_conv.inner_gradient_sub_le (hg_diff z_s) yStar
  rw [show yStar - z_s = (s - t) • vStar by
    calc yStar - z_s = s • vStar - (x - yStar) := by dsimp only [z_s]; abel
      _ = (s - t) • vStar := by rw [hxy_t, sub_smul], real_inner_smul_right] at h1
  have hsplit : -(s - t) * ⟪gradient g z_s, vStar⟫_ℝ =
      -(s - t) * ⟪pStar, vStar⟫_ℝ + ⟪gradient g z_s - pStar, -(s - t) • vStar⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right]; ring
  have hin : ⟪gradient g z_s - pStar, -(s - t) • vStar⟫_ℝ ≤
      |s - t| * (‖gradient g z_s - pStar‖ * ‖vStar‖) :=
    (real_inner_le_norm (gradient g z_s - pStar) (-(s - t) • vStar)).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_neg]; ring)
  linarith
/-- Envelope time derivative `-H (gradient g (hopfLaxMinimizer H g t x))` of `hopfLaxVal` at `t`. -/
theorem hasDerivAt_hopfLaxVal {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    HasDerivAt (fun s ↦ hopfLaxVal H g s x) (-H (gradient g (hopfLaxMinimizer H g t x))) t := by
  let p_s : ℝ → E := fun s ↦ gradient g (hopfLaxMinimizer H g s x)
  let v_s : ℝ → E := fun s ↦ gradient H (p_s s)
  have hy_cont := continuousAt_hopfLaxMinimizer_time hH_lip hg_lip ht hcontr x
  have hg_cont : Continuous (gradient g) := continuous_of_norm_sub_le hg_lip
  have hH_c : Continuous H := hH_diff.continuous
  have hp_cont : ContinuousAt p_s t := hg_cont.continuousAt.comp hy_cont
  have hv_cont : ContinuousAt v_s t :=
    (hH_strict.continuous_gradient hH_diff).continuousAt.comp hp_cont
  have hfix_t := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  let E_tm : ℝ → ℝ := fun s ↦ |H (p_s t) - H (p_s s)| +
    ‖gradient g (x - s • v_s t) - p_s t‖ * ‖v_s t‖ +
    ‖gradient g (x - t • v_s s) - p_s s‖ * ‖v_s s‖
  have hE_zero : Tendsto E_tm (𝓝 t) (𝓝 0) := by
    have hlim : ContinuousAt E_tm t := by dsimp only [E_tm]; fun_prop
    have h0 : E_tm t = 0 := by
      dsimp only [E_tm, p_s, v_s]
      rw [show x - t • gradient H (gradient g (hopfLaxMinimizer H g t x)) =
        hopfLaxMinimizer H g t x from hfix_t]; simp
    simpa only [h0] using hlim.tendsto
  have hev_open : ∀ᶠ s : ℝ in 𝓝 t, 0 < s ∧ s * L_H * L_g < 1 :=
    Filter.inter_mem (Ioi_mem_nhds ht) ((by fun_prop :
      Continuous fun s : ℝ ↦ s * L_H * L_g).continuousAt.eventually (gt_mem_nhds hcontr))
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_zero
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hev_open] with s ⟨hs_pos, hs_contr⟩
  by_cases hst : s = t
  · subst hst; simp only [sub_self, norm_zero, inv_zero, zero_mul]; dsimp only [E_tm]; positivity
  · have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
    have hupp := hopfLaxVal_sub_le_temporal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      hs_pos hs_contr ht hcontr x
    have hlow := hopfLaxVal_sub_le_temporal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
      ht hcontr hs_pos hs_contr x
    rw [abs_sub_comm t s] at hlow
    have hlin_lo : -(|s - t| * |H (p_s t) - H (p_s s)|) ≤ (s - t) * (H (p_s t) - H (p_s s)) := by
      rw [← abs_mul]; exact neg_abs_le _
    have hbound : |hopfLaxVal H g s x - hopfLaxVal H g t x - (s - t) * (-H (p_s t))| ≤
        |s - t| * E_tm s := by
      have ⟨hnn1, hnn2, hnn3⟩ : 0 ≤ |s - t| * |H (p_s t) - H (p_s s)| ∧
          0 ≤ |s - t| * (‖gradient g (x - s • v_s t) - p_s t‖ * ‖v_s t‖) ∧
          0 ≤ |s - t| * (‖gradient g (x - t • v_s s) - p_s s‖ * ‖v_s s‖) :=
        ⟨by positivity, by positivity, by positivity⟩
      dsimp only [E_tm, p_s, v_s] at hupp hlow hlin_lo hnn1 hnn2 hnn3 ⊢
      rw [mul_add, mul_add]; exact abs_le.2 ⟨by linarith, by linarith⟩
    simp only [Real.norm_eq_abs, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' _)
/-- Classical Hamilton--Jacobi PDE `u_t(x, t) + H(∇_x u(x, t)) = 0` for `hopfLaxVal H g`. -/
theorem hamiltonJacobi_pde_hopfLaxVal {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    deriv (fun s ↦ hopfLaxVal H g s x) t + H (gradient (fun x' ↦ hopfLaxVal H g t x') x) = 0 := by
  rw [(hasDerivAt_hopfLaxVal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr x).deriv,
    gradient_hopfLaxVal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr x, neg_add_cancel]
/-- Initial condition recovery `hopfLaxVal H g s x → g x` as `s → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_hopfLaxVal_nhdsGT_zero (x : E) :
    Tendsto (fun s ↦ hopfLaxVal H g s x) (𝓝[>] 0) (𝓝 (g x)) := by
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ max 0 (s * L_H * L_g) < 1 / 2 :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((by fun_prop :
      Continuous fun s : ℝ ↦ max 0 (s * L_H * L_g)).continuousAt.eventually
      (gt_mem_nhds (by norm_num))))
  have hy_lim : Tendsto (fun s ↦ hopfLaxMinimizer H g s x) (𝓝[>] 0) (𝓝 x) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun s : ℝ ↦ 2 * ‖gradient H (gradient g x)‖ * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun s : ℝ ↦ 2 * ‖gradient H (gradient g x)‖ * s
        ).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev] with s ⟨hs_pos, hs_half⟩
    have hs_contr : s * L_H * L_g < 1 := (le_max_right 0 _).trans_lt (hs_half.trans (by norm_num))
    have hd := norm_hopfLaxMinimizer_sub_le_of_contr hH_lip hg_lip hs_pos.le hs_contr x x
    rw [picardHopfLaxOp_apply, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs_pos.le] at hd
    exact hd.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith : (1 : ℝ) / 2 ≤ 1 - max 0 (s * L_H * L_g))).trans_eq (by ring))
  have hp_lim : Tendsto (fun s ↦ gradient g (hopfLaxMinimizer H g s x)) (𝓝[>] 0)
      (𝓝 (gradient g x)) := ((continuous_of_norm_sub_le hg_lip).tendsto x).comp hy_lim
  have h1 : Tendsto
      (fun s ↦ ⟪gradient g (hopfLaxMinimizer H g s x), x - hopfLaxMinimizer H g s x⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, inner_zero_right] using
      Tendsto.inner (𝕜 := ℝ) hp_lim ((tendsto_const_nhds (x := x)).sub hy_lim)
  have h2 : Tendsto (fun s ↦ s * H (gradient g (hopfLaxMinimizer H g s x))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto).mul
      ((hH_diff.continuous.tendsto _).comp hp_lim)
  have hrhs := (h1.sub h2).add ((hg_diff.continuous.tendsto x).comp hy_lim)
  rw [sub_zero, zero_add] at hrhs
  refine hrhs.congr' ?_
  filter_upwards [hev] with s ⟨hs_pos, hs_half⟩
  have hs_contr : s * L_H * L_g < 1 := (le_max_right 0 _).trans_lt (hs_half.trans (by norm_num))
  exact (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv hs_pos
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip hs_pos.le hs_contr x)).2.symm
end SmoothHJ
end HilbertTheory

section ViscositySolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Evolutionary viscosity solution property of `hopfLaxVal` (`eq:hj` & `eq:hopf_lax`)**: on a
finite-dimensional real inner product space `E`, for a continuous, convex, superlinear Hamiltonian
`H : E → ℝ` and `M`-Lipschitz initial datum `g : E → ℝ`, `(t, x) ↦ hopfLaxVal H g t x` is a
Crandall--Lions evolutionary viscosity solution of `u_t + H(∇u) = 0` on `(0, ∞) × E`. -/
theorem isEvolutiveHJSolutionOn_hopfLaxVal {H g : E → ℝ} {M : NNReal}
    (hHc : Continuous H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hH_sup : Tendsto (fun p : E ↦ H p / ‖p‖) (cocompact E) atTop)
    (hg_lip : LipschitzWith M g) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Set.Ioi 0) Set.univ
      (fun t x ↦ hopfLaxVal H g t x) :=
  (TauCeti.PDE.isEvolutiveHJSolutionOn_hopfLaxEvo hHc hH_conv hH_sup hg_lip).congr
    (fun _ _ _ ↦ rfl) fun _ ht x _ ↦
      (hopfLaxVal_eq_hopfLaxEvo_of_lipschitz hHc hH_sup hg_lip ht x).symm
end ViscositySolution

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses
private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (z : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z z := by
  have h := (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := E) (L := 1) zero_le_one).hasFDerivAt z
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]; simpa only [one_smul] using h
private lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (z : E) :
    gradient (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := (hasGradientAt_half_norm_sq z).gradient
private lemma strictConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrictConvexOn ℝ univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hstrong : StrongConvexOn (univ : Set E) 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    simpa only [sub_self] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E))
  exact hstrong.strictConvexOn zero_lt_one
/-- Quadratic convergence witness on `EuclideanSpace ℝ (Fin 1)` at `t = 1 / 2`. -/
theorem quadratic_witness_euclidean_fin_one :
    let E1 := EuclideanSpace ℝ (Fin 1); let q : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    Nontrivial E1 ∧ Differentiable ℝ q ∧ StrictConvexOn ℝ univ q ∧ ConvexOn ℝ univ q ∧
      (∀ z₁ z₂ : E1, ‖gradient q z₁ - gradient q z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * 1 * 1 < 1 ∧
      ∀ x : E1, hopfLaxMinimizer q q (1 / 2) x = (2 / 3 : ℝ) • x ∧
        (∀ y₀ : E1, Tendsto (fun k ↦ picardHopfLaxIter q q (1 / 2) x y₀ k)
          atTop (𝓝 ((2 / 3 : ℝ) • x))) ∧
        hopfLaxVal q q (1 / 2) x = (1 / 3 : ℝ) * ‖x‖ ^ 2 := by
  let E1 := EuclideanSpace ℝ (Fin 1); let q : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hdiff : Differentiable ℝ q := fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt
  have hstrict : StrictConvexOn ℝ univ q := strictConvexOn_half_norm_sq
  have hlip (z₁ z₂ : E1) : ‖gradient q z₁ - gradient q z₂‖ ≤ 1 * ‖z₁ - z₂‖ := by
    dsimp only [q]; rw [gradient_half_norm_sq, gradient_half_norm_sq, one_mul]
  refine ⟨inferInstance, hdiff, hstrict, hstrict.convexOn, hlip, by norm_num, by norm_num,
    fun x ↦ ?_⟩
  have hfix : picardHopfLaxOp q q (1 / 2) x ((2 / 3 : ℝ) • x) = (2 / 3 : ℝ) • x := by
    rw [picardHopfLaxOp_apply]; dsimp only [q]; rw [gradient_half_norm_sq, gradient_half_norm_sq]
    module
  have hmin_eq := ((picardHopfLaxOp_eq_self_iff hlip hlip (by norm_num) (by norm_num)).1 hfix).symm
  refine ⟨hmin_eq, fun y₀ ↦ hmin_eq ▸ tendsto_picardHopfLaxIter hlip hlip (by norm_num)
    (by norm_num) x y₀, ?_⟩
  rw [(hopfLaxVal_eq_of_fixedPoint hdiff hstrict hdiff hstrict.convexOn (by norm_num) hfix).2]
  dsimp only [q]; rw [gradient_half_norm_sq, show x - (2 / 3 : ℝ) • x = (1 / 3 : ℝ) • x by module,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_pow]; ring
/-- Boundary sharpness witness at `t = 1` (`t * L_H * L_g = 1`) with oscillating Picard iterates. -/
theorem not_exists_tendsto_picardHopfLaxIter_boundary_one :
    let E1 := EuclideanSpace ℝ (Fin 1); let q : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : E1 := EuclideanSpace.single 0 1
    (∀ k : ℕ, picardHopfLaxIter q q 1 e₀ e₀ (2 * k) = e₀ ∧
      picardHopfLaxIter q q 1 e₀ e₀ (2 * k + 1) = 0) ∧
      ¬ ∃ yLim : E1, Tendsto (fun k ↦ picardHopfLaxIter q q 1 e₀ e₀ k) atTop (𝓝 yLim) := by
  let E1 := EuclideanSpace ℝ (Fin 1); let q : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E1 := EuclideanSpace.single 0 1
  have hop (y : E1) : picardHopfLaxOp q q 1 e₀ y = e₀ - y := by
    rw [picardHopfLaxOp_apply, one_smul]; dsimp only [q]
    rw [gradient_half_norm_sq, gradient_half_norm_sq]
  have hosc (k : ℕ) : picardHopfLaxIter q q 1 e₀ e₀ (2 * k) = e₀ ∧
      picardHopfLaxIter q q 1 e₀ e₀ (2 * k + 1) = 0 := by
    induction k with
    | zero => exact ⟨rfl, by rw [Nat.mul_zero, zero_add, picardHopfLaxIter_succ,
        picardHopfLaxIter_zero, hop, sub_self]⟩
    | succ k ih =>
      have heven : picardHopfLaxIter q q 1 e₀ e₀ (2 * (k + 1)) = e₀ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, picardHopfLaxIter_succ, ih.2, hop,
          sub_zero]
      exact ⟨heven, by rw [picardHopfLaxIter_succ, heven, hop, sub_self]⟩
  refine ⟨hosc, fun ⟨yLim, hlim⟩ ↦ ?_⟩
  have heven_idx : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id
  have hodd_idx : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ by dsimp only [id_eq]; omega) tendsto_id
  have heq_e₀ := tendsto_nhds_unique (hlim.comp heven_idx)
    (tendsto_const_nhds.congr fun k ↦ (hosc k).1.symm)
  have heq_zero := tendsto_nhds_unique (hlim.comp hodd_idx)
    (tendsto_const_nhds.congr fun k ↦ (hosc k).2.symm)
  have he₀_zero : e₀ 0 = (0 : E1) 0 := congrArg (fun z : E1 ↦ z 0) (heq_e₀.symm.trans heq_zero)
  simp [e₀] at he₀_zero
end Witnesses

end Papers.arxiv_2602_05124
