module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.RobinPDE

import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Exponential $H^1(\mathbb{R}_+)$ and $H^2(\mathbb{R}_+)$ Modes for the Robin Operator

This module constructs damped complex-frequency exponential profiles
$x \mapsto \mathrm{Re}(d\,e^{-c x})$ ($\mathrm{Re}(c) > 0$) in the Sobolev spaces
$H^1(\mathbb{R}_+)$ and $H^2(\mathbb{R}_+)$, computes their boundary traces and Robin differential
action, and establishes exponential time evolution for real eigenvectors of $C_0$-semigroup
generators.

## Main declarations

- `Papers.arxiv_2602_11009.reExpFun`, `Papers.arxiv_2602_11009.memLp_reExpFun`,
  `Papers.arxiv_2602_11009.reExpH1`, `Papers.arxiv_2602_11009.reExpH2`: damped exponential modes
  in $L^2(\mathbb{R}_+)$, $H^1(\mathbb{R}_+)$, and $H^2(\mathbb{R}_+)$ with trace and derivative
  identities.
- `Papers.arxiv_2602_11009.reExpH2_mem_robinH2Submodule`,
  `Papers.arxiv_2602_11009.robinDiff_reExpH2`,
  `Papers.arxiv_2602_11009.robinDiff_reExpH2_real`,
  `Papers.arxiv_2602_11009.robinOperator_reExpH2_eq`: Robin boundary membership, differential
  action, and eigenvalue characterization on exponential modes.
- `Papers.arxiv_2602_11009.realOperator_eq_exp_smul_of_real_eigenvec`: exponential evolution
  $S(t) x = e^{\lambda t} x$ for real generator eigenvectors.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 8.2 (`ABDPDES`, lines 1365--1401) and Section 8.3 (lines 1403--1507): exponential
  eigenfunctions of the Robin reaction--diffusion--transport operator.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_11009

open TauCeti TauCeti.Semigroups

/-! ### Exponential modes in $H^1(\mathbb{R}_+)$ and $H^2(\mathbb{R}_+)$ -/

/-- Real exponential mode $x \mapsto \mathrm{Re}(d\,e^{-c x})$ on $\mathbb{R}$. -/
def reExpFun (d c : ℂ) (x : ℝ) : ℝ :=
  (d * Complex.exp (-c * (x : ℂ))).re

/-- Definitional equation for `reExpFun`. -/
theorem reExpFun_def (d c : ℂ) :
    reExpFun d c = fun x : ℝ ↦ (d * Complex.exp (-c * (x : ℂ))).re := by rfl

/-- Pointwise evaluation of `reExpFun`. -/
@[simp]
theorem reExpFun_apply (d c : ℂ) (x : ℝ) :
    reExpFun d c x = (d * Complex.exp (-c * (x : ℂ))).re := by rfl

private lemma hasDerivAt_reExpFun (d c : ℂ) (x : ℝ) :
    HasDerivAt (reExpFun d c) (reExpFun (-d * c) c x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -c * (y : ℂ)) (-c) x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-c)
  have h2 : HasDerivAt (fun y : ℝ ↦ d * Complex.exp (-c * (y : ℂ)))
      ((-d * c) * Complex.exp (-c * (x : ℂ))) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1.cexp.const_mul d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2

/-- When $\mathrm{Re}(c) > 0$, `reExpFun d c` belongs to $L^2(\mathbb{R}_+)$. -/
theorem memLp_reExpFun (d c : ℂ) (hc : 0 < c.re) :
    MemLp (reExpFun d c) 2 (volume.restrict (posHalfLine : Set ℝ)) := by
  have hcont : Continuous (reExpFun d c) := by rw [reExpFun_def]; fun_prop
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hexp_int : IntegrableOn (fun x : ℝ ↦ ‖d‖ ^ 2 * Real.exp (-(2 * c.re) * x))
      (posHalfLine : Set ℝ) volume := by
    have h0 := (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * c.re)).const_mul (‖d‖ ^ 2)
    rwa [← coe_posHalfLine] at h0
  refine Integrable.mono' hexp_int (hcont.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem posHalfLine.isOpen.measurableSet] with x _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |reExpFun d c x| ≤ ‖d‖ * Real.exp (-c.re * x) :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_exp]; simp)
  calc (reExpFun d c x) ^ 2
      = |reExpFun d c x| ^ 2 := (sq_abs _).symm
    _ ≤ (‖d‖ * Real.exp (-c.re * x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = ‖d‖ ^ 2 * Real.exp (-(2 * c.re) * x) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private lemma hasWeakLineDerivOn_h1_local (w : H1PosHalfLine) :
    HasWeakLineDerivOn volume posHalfLine (W1p.value w) (W1p.gradient w) 1 :=
  ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv
    (Filter.Eventually.of_forall fun _ ↦ by simp [innerSL_apply_apply])

private lemma hasWeakFDerivOn_of_lineDeriv_one_local {f g : L2PosHalfLine}
    (h : HasWeakLineDerivOn volume posHalfLine f g 1) :
    HasWeakFDerivOn volume posHalfLine f (fun x ↦ innerSL ℝ (g x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := h.smul_direction v
  rw [smul_eq_mul, mul_one] at hv
  exact hv.congr_ae_deriv (Filter.Eventually.of_forall fun _ ↦ by simp [innerSL_apply_apply])

private lemma exists_h2_of_gradient_h1_local (u w : H1PosHalfLine)
    (hw : W1p.value w = W1p.gradient u) :
    ∃ U : H2PosHalfLine, Wkp.firstOrder 1 U = u ∧ h2FirstDerivH1 U = w := by
  let b : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  have hb : b () = (1 : ℝ) := by simp [b]
  obtain ⟨U, hU⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u b fun i j ↦ by
    cases i; cases j
    refine ⟨W1p.gradient w, ?_⟩
    have hwk := hasWeakLineDerivOn_h1_local w
    rw [hb, ← hw]
    exact hwk.congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  refine ⟨U, (Wkp.firstOrder_one U).trans hU, W1p.ext_value ?_⟩
  rw [value_h2FirstDerivH1, Wkp.firstOrder_one, hU, hw]

/-- Exponential mode $x \mapsto \mathrm{Re}(d\,e^{-c x})$ bundled in $H^1(\mathbb{R}_+)$
for $\mathrm{Re}(c) > 0$. -/
def reExpH1 (d c : ℂ) (hc : 0 < c.re) : H1PosHalfLine :=
  let hv := memLp_reExpFun d c hc
  let hg := memLp_reExpFun (-d * c) c hc
  W1p.mk (hv.toLp _) (hg.toLp _) <| by
    have hloc_v : LocallyIntegrableOn (reExpFun d c) posHalfLine volume :=
      (Continuous.locallyIntegrable (by rw [reExpFun_def]; fun_prop)).locallyIntegrableOn _
    have hloc_g : LocallyIntegrableOn (reExpFun (-d * c) c) posHalfLine volume :=
      (Continuous.locallyIntegrable (by rw [reExpFun_def]; fun_prop)).locallyIntegrableOn _
    have hwk : HasWeakLineDerivOn volume posHalfLine (reExpFun d c) (reExpFun (-d * c) c) 1 :=
      hasWeakLineDerivOn_of_hasLineDerivAt hloc_v hloc_g fun x _ ↦ by
        simpa using (hasDerivAt_reExpFun d c x).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact hasWeakFDerivOn_of_lineDeriv_one_local
      ((hwk.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv hg.coeFn_toLp.symm)

/-- Value representative of `reExpH1 d c hc`. -/
theorem value_reExpH1 (d c : ℂ) (hc : 0 < c.re) :
    W1p.value (reExpH1 d c hc) = (memLp_reExpFun d c hc).toLp _ :=
  W1p.value_mk _ _ _

/-- Gradient representative of `reExpH1 d c hc`. -/
theorem gradient_reExpH1 (d c : ℂ) (hc : 0 < c.re) :
    W1p.gradient (reExpH1 d c hc) = (memLp_reExpFun (-d * c) c hc).toLp _ :=
  W1p.gradient_mk _ _ _

/-- Boundary trace at $x = 0$ of `reExpH1 d c hc`. -/
@[simp]
theorem halfLineTraceZero_reExpH1 (d c : ℂ) (hc : 0 < c.re) :
    halfLineTraceZero (reExpH1 d c hc) = d.re := by
  have hcont : Continuous (reExpFun d c) := by rw [reExpFun_def]; fun_prop
  have hae : (W1p.value (reExpH1 d c hc) : ℝ → ℝ) =ᵐ[volume.restrict (posHalfLine : Set ℝ)]
      reExpFun d c := by
    rw [value_reExpH1]; exact (memLp_reExpFun d c hc).coeFn_toLp
  rw [halfLineTraceZero_eq_of_continuousOn _ hcont.continuousOn hae]
  simp [reExpFun_apply]

private lemma reExpH1_value_eq_gradient (d c : ℂ) (hc : 0 < c.re) :
    W1p.value (reExpH1 (-d * c) c hc) = W1p.gradient (reExpH1 d c hc) :=
  (value_reExpH1 (-d * c) c hc).trans (gradient_reExpH1 d c hc).symm

/-- Exponential mode $x \mapsto \mathrm{Re}(d\,e^{-c x})$ bundled in $H^2(\mathbb{R}_+)$
for $\mathrm{Re}(c) > 0$. -/
def reExpH2 (d c : ℂ) (hc : 0 < c.re) : H2PosHalfLine :=
  Classical.choose (exists_h2_of_gradient_h1_local (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))

/-- First-order Sobolev lift of `reExpH2 d c hc`. -/
theorem firstOrder_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    Wkp.firstOrder 1 (reExpH2 d c hc) = reExpH1 d c hc :=
  (Classical.choose_spec (exists_h2_of_gradient_h1_local (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))).1

/-- First-derivative $H^1(\mathbb{R}_+)$ element of `reExpH2 d c hc`. -/
theorem h2FirstDerivH1_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2FirstDerivH1 (reExpH2 d c hc) = reExpH1 (-d * c) c hc :=
  (Classical.choose_spec (exists_h2_of_gradient_h1_local (reExpH1 d c hc) (reExpH1 (-d * c) c hc)
    (reExpH1_value_eq_gradient d c hc))).2

/-- $L^2(\mathbb{R}_+)$ value of `reExpH2 d c hc`. -/
theorem value_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    Wkp.value 2 (reExpH2 d c hc) = (memLp_reExpFun d c hc).toLp _ := by
  rw [← Wkp.value_firstOrder 1, firstOrder_reExpH2, value_reExpH1]

/-- First weak derivative of `reExpH2 d c hc`. -/
theorem gradient_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    W1p.gradient (Wkp.firstOrder 1 (reExpH2 d c hc)) = (memLp_reExpFun (-d * c) c hc).toLp _ := by
  rw [firstOrder_reExpH2, gradient_reExpH1]

/-- Second weak derivative of `reExpH2 d c hc`. -/
theorem secondDeriv_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2SecondDerivL2 (reExpH2 d c hc) = (memLp_reExpFun (d * c ^ 2) c hc).toLp _ := by
  rw [← gradient_h2FirstDerivH1, h2FirstDerivH1_reExpH2, gradient_reExpH1]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun (-(-d * c) * c) c hc).coeFn_toLp,
    (memLp_reExpFun (d * c ^ 2) c hc).coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, show -(-d * c) * c = d * c ^ 2 by ring]

/-- Boundary trace value $u(0)$ of `reExpH2 d c hc`. -/
theorem h2TraceVal_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2TraceVal (reExpH2 d c hc) = d.re := by
  rw [h2TraceVal_apply, firstOrder_reExpH2, halfLineTraceZero_reExpH1]

/-- Boundary trace derivative $u'(0)$ of `reExpH2 d c hc`. -/
theorem h2TraceDeriv_reExpH2 (d c : ℂ) (hc : 0 < c.re) :
    h2TraceDeriv (reExpH2 d c hc) = (-d * c).re := by
  rw [h2TraceDeriv_apply, h2FirstDerivH1_reExpH2, halfLineTraceZero_reExpH1]

/-- Membership of `reExpH2 d c hc` in `robinH2Submodule κ` under the Robin trace condition. -/
theorem reExpH2_mem_robinH2Submodule (κ : ℝ) (d c : ℂ) (hc : 0 < c.re)
    (hbc : (-d * c).re + κ * d.re = 0) :
    reExpH2 d c hc ∈ robinH2Submodule κ := by
  rw [mem_robinH2Submodule_iff, h2TraceDeriv_reExpH2, h2TraceVal_reExpH2]
  exact hbc

/-- Differential action $\alpha u'' + \beta u' + \gamma u$ on `reExpH2 d c hc`. -/
theorem robinDiff_reExpH2 (α β γ : ℝ) (d c : ℂ) (hc : 0 < c.re) :
    α • h2SecondDerivL2 (reExpH2 d c hc) +
      β • W1p.gradient (Wkp.firstOrder 1 (reExpH2 d c hc)) +
      γ • Wkp.value 2 (reExpH2 d c hc) =
      Wkp.value 2 (reExpH2 (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * d) c hc) := by
  rw [secondDeriv_reExpH2, gradient_reExpH2, value_reExpH2, value_reExpH2]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun (d * c ^ 2) c hc).coeFn_toLp,
    (memLp_reExpFun (-d * c) c hc).coeFn_toLp,
    (memLp_reExpFun d c hc).coeFn_toLp,
    (memLp_reExpFun (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * d) c hc).coeFn_toLp,
    Lp.coeFn_add (α • (memLp_reExpFun (d * c ^ 2) c hc).toLp _)
      (β • (memLp_reExpFun (-d * c) c hc).toLp _),
    Lp.coeFn_add (α • (memLp_reExpFun (d * c ^ 2) c hc).toLp _ +
      β • (memLp_reExpFun (-d * c) c hc).toLp _) (γ • (memLp_reExpFun d c hc).toLp _),
    Lp.coeFn_smul α ((memLp_reExpFun (d * c ^ 2) c hc).toLp _),
    Lp.coeFn_smul β ((memLp_reExpFun (-d * c) c hc).toLp _),
    Lp.coeFn_smul γ ((memLp_reExpFun d c hc).toLp _)] with
    x h2 h1 h0 hr hadd1 hadd2 hsmα hsmβ hsmγ
  rw [hadd2, Pi.add_apply, hadd1, Pi.add_apply, hsmα, hsmβ, hsmγ,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h2, h1, h0, hr]
  simp only [reExpFun_apply]
  have halg : (α : ℂ) * (d * c ^ 2 * Complex.exp (-c * (x : ℂ))) +
      (β : ℂ) * (-d * c * Complex.exp (-c * (x : ℂ))) +
      (γ : ℂ) * (d * Complex.exp (-c * (x : ℂ))) =
      (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * d) * Complex.exp (-c * (x : ℂ)) := by ring
  have hre_ofReal : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re :=
    fun r z ↦ by simp [Complex.mul_re]
  have hre := congrArg Complex.re halg
  rwa [Complex.add_re, Complex.add_re, hre_ofReal, hre_ofReal, hre_ofReal] at hre

/-- Differential action $\alpha u'' + \beta u' + \gamma u$ on a real exponential mode
`reExpH2 1 (r : ℂ) hr` for $r > 0$. -/
theorem robinDiff_reExpH2_real (α β γ r : ℝ) (hr : 0 < r) :
    let c : ℂ := (r : ℂ)
    let hc : 0 < c.re := hr
    let u := reExpH2 1 c hc
    α • h2SecondDerivL2 u + β • W1p.gradient (Wkp.firstOrder 1 u) + γ • Wkp.value 2 u =
      (α * r ^ 2 - β * r + γ) • Wkp.value 2 u := by
  intro c hc u
  dsimp only [u]
  rw [robinDiff_reExpH2, value_reExpH2, value_reExpH2]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * 1) c hc).coeFn_toLp,
    (memLp_reExpFun 1 c hc).coeFn_toLp,
    Lp.coeFn_smul (α * r ^ 2 - β * r + γ) ((memLp_reExpFun 1 c hc).toLp _)] with x hr1 h0 hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul, hr1, h0]
  simp only [reExpFun_apply]
  have halg : (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * 1) * Complex.exp (-c * (x : ℂ)) =
      ((α * r ^ 2 - β * r + γ : ℝ) : ℂ) * (1 * Complex.exp (-c * (x : ℂ))) := by
    dsimp [c]
    push_cast
    ring
  have hre := congrArg Complex.re halg
  simpa [Complex.mul_re, sq] using hre

/-- Action of `robinOperator α β γ κ` on an exponential mode `reExpH2 d c hc` satisfying the
Robin boundary condition and characteristic equation $\alpha c^2 - \beta c + \gamma = \lambda$. -/
theorem robinOperator_reExpH2_eq (α β γ κ : ℝ) (d c : ℂ) (hc : 0 < c.re)
    (hbc : (-d * c).re + κ * d.re = 0) (lam : ℝ)
    (hchar : (α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ) = (lam : ℂ)) :
    ∃ hmem : Wkp.value 2 (reExpH2 d c hc) ∈ (robinOperator α β γ κ).domain,
      robinOperator α β γ κ ⟨Wkp.value 2 (reExpH2 d c hc), hmem⟩ =
        lam • Wkp.value 2 (reExpH2 d c hc) := by
  have hdom : Wkp.value 2 (reExpH2 d c hc) ∈ (robinOperator α β γ κ).domain := by
    rw [robinOperator_domain, mem_robinDomain_iff]
    exact ⟨reExpH2 d c hc, by rw [h2TraceDeriv_reExpH2, h2TraceVal_reExpH2]; exact hbc, rfl⟩
  refine ⟨hdom, ?_⟩
  rw [robinOperator_apply_of_value_eq α β γ κ ⟨Wkp.value 2 (reExpH2 d c hc), hdom⟩ rfl,
    robinDiff_reExpH2, value_reExpH2, value_reExpH2]
  apply Lp.ext
  filter_upwards [(memLp_reExpFun (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * d) c hc).coeFn_toLp,
    (memLp_reExpFun d c hc).coeFn_toLp,
    Lp.coeFn_smul lam ((memLp_reExpFun d c hc).toLp _)] with x hr h0 hsmlam
  rw [hsmlam, Pi.smul_apply, smul_eq_mul, hr, h0]
  simp only [reExpFun_apply]
  have halg : (((α : ℂ) * c ^ 2 - (β : ℂ) * c + (γ : ℂ)) * d) * Complex.exp (-c * (x : ℂ)) =
      (lam : ℂ) * (d * Complex.exp (-c * (x : ℂ))) := by rw [hchar]; ring
  have hre := congrArg Complex.re halg
  simpa [Complex.mul_re] using hre

/-- Any real eigenvector $A x = \lambda x$ of the generator of a $C_0$-semigroup $S$ evolves via
$S(t) x = e^{\lambda t} x$ for all $t \ge 0$. -/
theorem realOperator_eq_exp_smul_of_real_eigenvec {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) {x : X}
    (hx : x ∈ S.domain) (lam : ℝ)
    (hAx : S.generator ⟨x, by simpa [S.generator_domain] using hx⟩ = lam • x) :
    ∀ t : ℝ, 0 ≤ t → S.realOperator t x = Real.exp (lam * t) • x := by
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let u : ℝ → X := fun t ↦ Real.exp (lam * t) • x
  have hderiv : ∀ t : ℝ, HasDerivAt u ((Real.exp (lam * t) * lam) • x) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).exp
    exact L.hasFDerivAt.comp_hasDerivAt t hexp
  have hclass : IsClassicalSolution S.generator x u := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [u], fun t ↦ (Real.exp (lam * t) * lam) • x,
      (by fun_prop : Continuous fun t : ℝ ↦ (Real.exp (lam * t) * lam) • x).continuousOn,
      fun t _ ↦ ?_⟩
    have hut_dom : u t ∈ S.domain := S.domain.smul_mem _ hx
    have hut : u t ∈ S.generator.domain := by rwa [S.generator_domain]
    refine ⟨hut, (hderiv t).hasDerivWithinAt, ?_⟩
    have hsub : (⟨u t, hut⟩ : S.generator.domain) =
        Real.exp (lam * t) • ⟨x, by simpa [S.generator_domain] using hx⟩ := rfl
    rw [hsub, S.generator.map_smul, hAx, smul_smul]
  intro t ht
  exact (hclass.eq_realOperator ht).symm

end Papers.arxiv_2602_11009

end
