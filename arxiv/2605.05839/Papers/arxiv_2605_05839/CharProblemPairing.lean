module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.CharCoordinates
public import TauCeti.Analysis.Fourier.L2Multiplier

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.DualEquiv
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Characteristic Multiplier, Slice Pairing, and Distribution Lift

This module constructs the unitary Fourier multiplier `charProblemSol` for the characteristic
ultrahyperbolic equation, proves $L^2$-norm conservation and continuity in $t$, constructs the
Schwartz and test-function slice pairings and classical distribution lift `curveCharDist`, and
establishes $L^2$ Plancherel pairing identities from `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.charMultiplier`, `Papers.arxiv_2605_05839.charProblemSol`,
  `Papers.arxiv_2605_05839.norm_charProblemSol`: unitary propagator $e^{2\pi i t
  (|\overline{\eta}|^2 - |\overline{\xi}|^2)/\lambda}$, solution trajectory $v(t)$, and
  $\|v(t)\|_{L^2} = \|v_0\|_{L^2}$.
- `Papers.arxiv_2605_05839.toSchwartzComplexCLM`, `Papers.arxiv_2605_05839.sliceCharCLM`,
  `Papers.arxiv_2605_05839.curveCharDist`: continuous embeddings from $\mathcal{D}$ to
  $\mathcal{S}$, fixed-$t$ slice restriction, and classical distribution $\mathcal{D}'$ lift.
- `Papers.arxiv_2605_05839.integral_schwartz_mul_Lp`,
  `Papers.arxiv_2605_05839.integral_schwartz_mul_charProblemSol`: Plancherel pairing formulas
  against Schwartz functions.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Characteristic problem `\label{eqn-psi}`, and $L^2$-norm conservation
    (lines 63–85, 103–106).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### Characteristic Fourier multiplier and $L^2$-norm conservation -/

/-- Unimodular Fourier multiplier
$e^{2\pi i t (|\overline{\eta}|^2 - |\overline{\xi}|^2)/\lambda}$
propagating $L^2(\mathbb{R}^{N+1})$ initial data along $t \in \mathbb{R}$. -/
def charMultiplier {d n : ℕ} (t : ℝ) (w : InitSpace d n) : ℂ :=
  if initS w = 0 then 1
  else Complex.exp (Complex.I *
    ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ))

theorem charMultiplier_def {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charMultiplier t w =
      if initS w = 0 then 1
      else Complex.exp (Complex.I *
        ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ)) :=
  by rfl

theorem norm_charMultiplier {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    ‖charMultiplier t w‖ = 1 := by
  rw [charMultiplier_def]; split_ifs with h
  · simp
  · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

theorem charMultiplier_neg_mul {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charMultiplier (-t) w * charMultiplier t w = 1 := by
  rw [charMultiplier_def, charMultiplier_def]; split_ifs with h
  · simp
  · rw [← Complex.exp_add]
    have hsum : Complex.I *
        ((2 * Real.pi * (-t) * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ) +
      Complex.I *
        ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hsum, Complex.exp_zero]

theorem measurable_charMultiplier {d n : ℕ} (t : ℝ) :
    Measurable (charMultiplier (d := d) (n := n) t) := by
  rw [show charMultiplier (d := d) (n := n) t = fun w ↦ if initS w = 0 then 1
    else Complex.exp (Complex.I *
      ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ)) from
    funext (charMultiplier_def t)]
  refine Measurable.ite ((measurableSet_singleton 0).preimage continuous_initS.measurable)
    measurable_const ?_
  have hcont_bar : Continuous (fun w : InitSpace d n ↦
      2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2)) :=
    continuous_const.mul ((continuous_initBarY.norm.pow 2).sub (continuous_initBarX.norm.pow 2))
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (hcont_bar.measurable.div continuous_initS.measurable)))

/-- Boundedness and measurability of `charMultiplier t` in $L^\infty(\mathbb{R}^{N+1})$. -/
theorem memLp_charMultiplier {d n : ℕ} (t : ℝ) :
    MemLp (charMultiplier (d := d) (n := n) t) ∞ volume :=
  memLp_top_of_bound (measurable_charMultiplier t).aestronglyMeasurable 1
    (Eventually.of_forall fun w ↦ (norm_charMultiplier t w).le)

theorem norm_toLp_charMultiplier_le {d n : ℕ} (t : ℝ) :
    ‖(memLp_charMultiplier (d := d) (n := n) t).toLp (charMultiplier t)‖ ≤ 1 := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, eLpNorm_congr_ae (memLp_charMultiplier t).coeFn_toLp,
    eLpNorm_exponent_top (measurable_charMultiplier t).aestronglyMeasurable]
  simpa using eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall fun w ↦ (norm_charMultiplier t w).le)

/-- Fourier-multiplier solution $v(t) \in L^2(\mathbb{R}^{N+1})$ of Problem (1.1)–(1.2). -/
def charProblemSol {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (t : ℝ) :
    Lp ℂ 2 (volume : Measure (InitSpace d n)) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ ((memLp_charMultiplier t).toLp (charMultiplier t)) v₀

theorem charProblemSol_def {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (t : ℝ) :
    charProblemSol v₀ t =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_charMultiplier t).toLp (charMultiplier t)) v₀ := by rfl

theorem charProblemSol_neg_apply {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (t : ℝ) :
    charProblemSol (charProblemSol v₀ t) (-t) = v₀ := by
  let m₁ := (memLp_charMultiplier (d := d) (n := n) (-t)).toLp (charMultiplier (-t))
  let m₂ := (memLp_charMultiplier (d := d) (n := n) t).toLp (charMultiplier t)
  rw [charProblemSol_def, charProblemSol_def,
    MeasureTheory.Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  have hae : (m₁ • m₂ : Lp ℂ ∞ (volume : Measure (InitSpace d n))) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) m₁ m₂,
      (memLp_charMultiplier (-t)).coeFn_toLp, (memLp_charMultiplier t).coeFn_toLp]
      with w hw1 hw2 hw3
    have hmul : (m₁ • m₂ : Lp ℂ ∞ (volume : Measure (InitSpace d n))) w = m₁ w * m₂ w := hw1
    rw [hmul, hw2, hw3, charMultiplier_neg_mul]
  rw [MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const hae, one_smul,
    ContinuousLinearMap.id_apply]

/-- $L^2$-norm conservation for `charProblemSol`. -/
theorem norm_charProblemSol {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (t : ℝ) :
    ‖charProblemSol v₀ t‖ = ‖v₀‖ := by
  have hle : ∀ (u : Lp ℂ 2 (volume : Measure (InitSpace d n))) (s : ℝ),
      ‖charProblemSol u s‖ ≤ ‖u‖ := fun u s ↦
    (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg u) (norm_toLp_charMultiplier_le s))
  refine le_antisymm (hle v₀ t) ?_
  calc ‖v₀‖ = ‖charProblemSol (charProblemSol v₀ t) (-t)‖ :=
        congrArg norm (charProblemSol_neg_apply v₀ t).symm
    _ ≤ ‖charProblemSol v₀ t‖ := hle (charProblemSol v₀ t) (-t)

theorem charProblemSol_zero {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    charProblemSol v₀ 0 = v₀ := by
  have hae : ((memLp_charMultiplier (d := d) (n := n) 0).toLp (charMultiplier 0)) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [(memLp_charMultiplier 0).coeFn_toLp] with w hw
    simp [hw, charMultiplier_def]
  rw [charProblemSol_def, MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const hae, one_smul,
    ContinuousLinearMap.id_apply]

theorem continuous_charProblemSol {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    Continuous (charProblemSol v₀) := by
  rw [continuous_iff_seqContinuous]
  intro s t₀ hs
  refine MeasureTheory.Lp.tendsto_fourierMultiplierCLM_apply (C := 1)
    (Eventually.of_forall fun k ↦ norm_toLp_charMultiplier_le (s k)) ?_ v₀
  filter_upwards [ae_all_iff.2 fun k ↦ (memLp_charMultiplier (s k)).coeFn_toLp,
    (memLp_charMultiplier t₀).coeFn_toLp] with w hwk hw0
  simp_rw [hwk, hw0]
  by_cases hw : initS w = 0
  · simp [charMultiplier_def, hw]
  · simp only [charMultiplier_def, hw, ↓reduceIte]
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I *
        ((2 * Real.pi * t * (‖initBarY w‖ ^ 2 - ‖initBarX w‖ ^ 2) / initS w : ℝ) : ℂ))) := by
      fun_prop
    exact (hcont.tendsto t₀).comp hs

/-! ### Test-function to Schwartz embedding, slice CLM, and distribution lift -/

private def toSchwartzMapRealCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓢(E, ℝ) :=
  TestFunction.mkCLM ℝ
    (fun φ ↦ φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    (fun _ _ ↦ by ext x; simp [HasCompactSupport.toSchwartzMap_toFun])
    (fun _ _ ↦ by ext x; simp [HasCompactSupport.toSchwartzMap_toFun])
    (fun K hK ↦ by
      let P : 𝓓^{⊤}_{K}(E, ℝ) →ₗ[ℝ] 𝓢(E, ℝ) :=
        { toFun f := (TestFunction.ofSupportedIn hK f).hasCompactSupport.toSchwartzMap
            (TestFunction.ofSupportedIn hK f).contDiff
          map_add' _ _ := by ext x; simp [HasCompactSupport.toSchwartzMap_toFun]
          map_smul' _ _ := by ext x; simp [HasCompactSupport.toSchwartzMap_toFun] }
      change Continuous P
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
        (schwartz_withSeminorms ℝ E ℝ) P (.of_real fun ⟨k, n⟩ ↦ ?_)
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
      let R' : ℝ := max 0 R
      refine ⟨{n}, R' ^ k, fun f ↦ ?_⟩
      rw [Finset.sup_singleton]
      refine SchwartzMap.seminorm_le_bound ℝ k n (P f) (by positivity) fun x ↦ ?_
      have hcoe : (P f : E → ℝ) = (f : E → ℝ) := funext fun y ↦
        HasCompactSupport.toSchwartzMap_toFun
          (TestFunction.ofSupportedIn hK f).hasCompactSupport
          (TestFunction.ofSupportedIn hK f).contDiff y
      rw [hcoe]
      by_cases hx : x ∈ (K : Set E)
      · have hxR : ‖x‖ ≤ R' :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
            (le_max_right _ _)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hxR k)
          (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp))
          (norm_nonneg _) (by positivity)
      · have hzero : iteratedFDeriv ℝ n (f : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦
            hx (f.tsupport_subset (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n hmem))
        rw [hzero, norm_zero, mul_zero]; positivity)

/-- Continuous embedding $\mathcal{D}(\mathbb{R}^m, \mathbb{R}) \to
\mathcal{S}(\mathbb{R}^m, \mathbb{C})$. -/
def toSchwartzComplexCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓢(E, ℂ) :=
  (SchwartzMap.postcompCLM Complex.ofRealCLM).comp toSchwartzMapRealCLM

@[simp]
theorem toSchwartzComplexCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    toSchwartzComplexCLM φ x = (φ x : ℂ) :=
  congrArg Complex.ofReal
    (HasCompactSupport.toSchwartzMap_toFun φ.hasCompactSupport φ.contDiff x)

theorem toSchwartzComplexCLM_lineDerivOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∂_{u} (toSchwartzComplexCLM ψ) = toSchwartzComplexCLM (∂_{u} ψ) := by
  ext q
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, toSchwartzComplexCLM_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  have hcomp : (toSchwartzComplexCLM ψ : E → ℂ) = Complex.ofRealCLM ∘ ψ :=
    funext (toSchwartzComplexCLM_apply ψ)
  rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp q
    (ψ.contDiff.differentiable (by simp) q).hasFDerivAt).fderiv]
  rfl

/-- Continuous linear inclusion $w \mapsto (0, w)$ from `InitSpace d n` into
`CharSpacetime d n`. -/
def mkCharRightCLM (d n : ℕ) : InitSpace d n →L[ℝ] CharSpacetime d n :=
  (mkCharLIE d n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ (InitSpace d n)))

@[simp]
theorem mkCharRightCLM_apply {d n : ℕ} (w : InitSpace d n) :
    mkCharRightCLM d n w = mkChar 0 w := by
  dsimp [mkCharRightCLM]
  rw [mkCharLIE_apply]

/-- Continuous linear map restricting a Schwartz function on `CharSpacetime d n` to the fixed-$t$
slice `w ↦ Φ (mkChar t w)`. -/
def sliceCharCLM (d n : ℕ) (t : ℝ) :
    𝓢(CharSpacetime d n, ℂ) →L[ℂ] 𝓢(InitSpace d n, ℂ) :=
  SchwartzMap.mkCLM
    (fun Φ w ↦ Φ (mkChar t w))
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun Φ ↦ by
      have hm : ContDiff ℝ ∞ (fun w : InitSpace d n ↦ mkChar t w) := by
        have heq : (fun w : InitSpace d n ↦ mkChar t w) =
            fun w ↦ mkChar t 0 + mkCharRightCLM d n w := by
          ext w j; rw [mkCharRightCLM_apply, ← mkChar_add, add_zero, zero_add]
        rw [heq]; exact contDiff_const.add (mkCharRightCLM d n).contDiff
      exact Φ.smooth'.comp hm)
    (fun ⟨k, m⟩ ↦ by
      let L := mkCharRightCLM d n
      have haff : (fun w : InitSpace d n ↦ mkChar t w) = fun w ↦ mkChar t 0 + L w := by
        ext w j; rw [mkCharRightCLM_apply, ← mkChar_add, add_zero, zero_add]
      refine ⟨{(k, m)}, ‖L‖ ^ m, by positivity, fun Φ w ↦ ?_⟩
      rw [Finset.sup_singleton]
      have h1 : ‖w‖ ≤ ‖mkChar t w‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq]
        simp only [charT_mkChar, charSlice_mkChar]; linarith [sq_nonneg t]
      have hiter : iteratedFDeriv ℝ m (fun u ↦ Φ (mkChar t u)) w =
          (iteratedFDeriv ℝ m Φ (mkChar t w)).compContinuousLinearMap fun _ ↦ L := by
        have htr : (fun u : InitSpace d n ↦ Φ (mkChar t u)) =
            (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q)) ∘ L :=
          funext fun u ↦ congrArg Φ (congrFun haff u)
        have hs' : ContDiff ℝ m (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q)) :=
          (Φ.smooth'.comp (contDiff_const.add contDiff_id)).of_le (by simp)
        rw [htr, L.iteratedFDeriv_comp_right hs' w le_rfl]
        have hadd : iteratedFDeriv ℝ m (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q))
            (L w) = iteratedFDeriv ℝ m Φ (mkChar t 0 + L w) :=
          iteratedFDeriv_comp_add_left (n := m) (f := (Φ : CharSpacetime d n → ℂ)) (mkChar t 0)
            (L w)
        rw [hadd, ← congrFun haff w]
      calc ‖w‖ ^ k * ‖iteratedFDeriv ℝ m (fun u ↦ Φ (mkChar t u)) w‖
          ≤ ‖mkChar t w‖ ^ k *
              (‖iteratedFDeriv ℝ m Φ (mkChar t w)‖ * ∏ _ : Fin m, ‖L‖) := by
            rw [hiter]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k)
              (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
              (norm_nonneg _) (by positivity)
        _ = ‖L‖ ^ m * (‖mkChar t w‖ ^ k * ‖iteratedFDeriv ℝ m Φ (mkChar t w)‖) := by
            simp [Finset.prod_const]; ring
        _ ≤ ‖L‖ ^ m * SchwartzMap.seminorm ℂ k m Φ :=
            mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k m Φ (mkChar t w))
              (by positivity))

@[simp]
theorem sliceCharCLM_apply {d n : ℕ} (t : ℝ) (Φ : 𝓢(CharSpacetime d n, ℂ))
    (w : InitSpace d n) :
    sliceCharCLM d n t Φ w = Φ (mkChar t w) := by rfl

theorem continuous_sliceCharCLM_toLp {d n : ℕ} (Φ : 𝓢(CharSpacetime d n, ℂ)) :
    Continuous (fun t : ℝ ↦ (sliceCharCLM d n t Φ).toLp 2) := by
  rw [continuous_iff_seqContinuous]
  intro s t₀ hs
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  let K : ℕ := d + n + 2
  let M : ℝ :=
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * SchwartzMap.seminorm ℂ (2 * j) 0 Φ
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  let bound : InitSpace d n → ℝ := fun w ↦ ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(K : ℝ))
  have hbound_lp : MemLp bound 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have hsq : (fun w : InitSpace d n ↦ ‖bound w‖ ^ 2) =
        fun w ↦ ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(4 * (K : ℝ)) / 2) := by
      ext w
      have hpos : 0 < (1 : ℝ) + ‖w‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le]
      congr 1; ring
    rw [hsq]
    refine integrable_rpow_neg_one_add_norm_sq ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast [K]; linarith
  have hpt : ∀ (t : ℝ) (w : InitSpace d n), ‖Φ (mkChar t w)‖ ≤ M * bound w := by
    intro t w
    have hpos : 0 < (1 : ℝ) + ‖w‖ ^ 2 := by positivity
    have h1 : (1 : ℝ) + ‖w‖ ^ 2 ≤ 1 + ‖mkChar t w‖ ^ 2 := by
      rw [norm_sq_charSpacetime_eq, charT_mkChar, charSlice_mkChar]
      linarith [sq_nonneg t]
    have h2 : ((1 : ℝ) + ‖w‖ ^ 2) ^ K * ‖Φ (mkChar t w)‖ ≤ M := by
      calc ((1 : ℝ) + ‖w‖ ^ 2) ^ K * ‖Φ (mkChar t w)‖
          ≤ (‖mkChar t w‖ ^ 2 + 1) ^ K * ‖Φ (mkChar t w)‖ := by
            have h1' : (1 : ℝ) + ‖w‖ ^ 2 ≤ ‖mkChar t w‖ ^ 2 + 1 := by linarith
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le h1' K) (norm_nonneg _)
        _ = ∑ j ∈ Finset.range (K + 1),
              (K.choose j : ℝ) * (‖mkChar t w‖ ^ (2 * j) * ‖Φ (mkChar t w)‖) := by
            rw [add_pow, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← pow_mul]; simp [one_pow]; ring
        _ ≤ M := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (SchwartzMap.norm_pow_mul_le_seminorm ℂ Φ (2 * j) (mkChar t w))
              (Nat.cast_nonneg _)
    calc ‖Φ (mkChar t w)‖
        = (((1 : ℝ) + ‖w‖ ^ 2) ^ K * ‖Φ (mkChar t w)‖) *
            ((1 : ℝ) + ‖w‖ ^ 2) ^ (-(K : ℝ)) := by
          rw [mul_assoc, mul_comm ‖Φ _‖, ← mul_assoc, ← Real.rpow_natCast,
            ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ M * bound w := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hpos.le _)
  let Cnn : ℝ≥0 := ⟨2 * M, by positivity⟩
  have hsub : Tendsto (fun k ↦ eLpNorm
      (((fun k w ↦ Φ (mkChar (s k) w)) k) - (fun w ↦ Φ (mkChar t₀ w))) 2 volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
      (Eventually.of_forall fun k ↦
        (sliceCharCLM d n (s k) Φ).continuous.aestronglyMeasurable) hbound_lp (C := Cnn)
      (Eventually.of_forall fun k ↦ ?_) ?_
    · refine Eventually.of_forall fun w ↦ ?_
      have hpos : 0 ≤ bound w := Real.rpow_nonneg (by positivity) _
      have hle : ‖Φ (mkChar (s k) w) - Φ (mkChar t₀ w)‖ ≤ (Cnn : ℝ) * ‖bound w‖ := by
        rw [Real.norm_of_nonneg hpos]
        calc ‖Φ (mkChar (s k) w) - Φ (mkChar t₀ w)‖
            ≤ ‖Φ (mkChar (s k) w)‖ + ‖Φ (mkChar t₀ w)‖ := norm_sub_le _ _
          _ ≤ M * bound w + M * bound w := add_le_add (hpt (s k) w) (hpt t₀ w)
          _ = (Cnn : ℝ) * bound w := by
            change M * bound w + M * bound w = (2 * M) * bound w; ring
      simpa [← ofReal_norm, ENNReal.ofReal_mul (NNReal.coe_nonneg Cnn),
        ENNReal.ofReal_eq_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
    · refine Eventually.of_forall fun w ↦ ?_
      have heq_t : (fun t : ℝ ↦ mkChar t w) = fun t ↦ mkCharLIE d n
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm (t, w)) :=
        funext fun t ↦ by rw [mkCharLIE_apply]; rfl
      have hcont : Continuous (fun t : ℝ ↦ Φ (mkChar t w)) := by
        change Continuous (Φ ∘ fun t : ℝ ↦ mkChar t w)
        rw [heq_t]
        exact Φ.continuous.comp ((mkCharLIE d n).continuous.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm.continuous.comp
            (continuous_id.prodMk continuous_const)))
      exact (hcont.tendsto t₀).comp hs
  refine hsub.congr fun k ↦ eLpNorm_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (sliceCharCLM d n (s k) Φ) 2 (μ := volume),
    SchwartzMap.coeFn_toLp (sliceCharCLM d n t₀ Φ) 2 (μ := volume)] with w hw1 hw2
  change Φ (mkChar (s k) w) - Φ (mkChar t₀ w) =
    (sliceCharCLM d n (s k) Φ).toLp 2 (volume : Measure (InitSpace d n)) w -
      (sliceCharCLM d n t₀ Φ).toLp 2 (volume : Measure (InitSpace d n)) w
  rw [hw1, hw2, sliceCharCLM_apply, sliceCharCLM_apply]

theorem lineDerivOp_sliceCharCLM {d n : ℕ} (t : ℝ) (v₀ : InitSpace d n)
    (Φ : 𝓢(CharSpacetime d n, ℂ)) :
    ∂_{v₀} (sliceCharCLM d n t Φ) = sliceCharCLM d n t (∂_{mkChar 0 v₀} Φ) := by
  ext w
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sliceCharCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have haff : (fun u : InitSpace d n ↦ Φ (mkChar t u)) =
      (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q)) ∘ mkCharRightCLM d n := by
    ext u
    simp only [Function.comp_apply, mkCharRightCLM_apply, ← mkChar_add, add_zero, zero_add]
  have hf : DifferentiableAt ℝ (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q))
      (mkCharRightCLM d n w) :=
    (Φ.differentiableAt.comp _ (differentiableAt_const _ |>.add differentiableAt_id))
  have hch : fderiv ℝ (sliceCharCLM d n t Φ) w v₀ =
      fderiv ℝ (fun q ↦ (Φ : CharSpacetime d n → ℂ) (mkChar t 0 + q))
        (mkCharRightCLM d n w) (mkCharRightCLM d n v₀) := by
    change fderiv ℝ (fun u ↦ Φ (mkChar t u)) w v₀ = _
    rw [haff, fderiv_comp w hf (mkCharRightCLM d n).differentiableAt,
      ContinuousLinearMap.comp_apply, (mkCharRightCLM d n).fderiv]
  rw [hch, fderiv_comp_add_left]
  simp [mkCharRightCLM_apply, ← mkChar_add]

/-- Plancherel pairing identity
$\int \eta(w) g(w)\,dw = \int \mathcal{F}^{-1}\eta(w) \hat{g}(w)\,dw$
for $\eta \in \mathcal{S}$ and $g \in L^2$. -/
theorem integral_schwartz_mul_Lp {d n : ℕ}
    (η : 𝓢(InitSpace d n, ℂ)) (g : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    ∫ w : InitSpace d n, η w * g w =
      ∫ w : InitSpace d n, 𝓕⁻ η w * (𝓕 g : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
  let conjCLM : 𝓢(InitSpace d n, ℂ) →L[ℝ] 𝓢(InitSpace d n, ℂ) :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hL : ∫ w : InitSpace d n, η w * g w = ⟪(conjCLM η).toLp 2, g⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (conjCLM η) 2 (μ := volume)] with w hw
    have hw' : ((conjCLM η).toLp 2 (volume : Measure (InitSpace d n))) w =
        starRingEnd ℂ (η w) := hw
    rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
  have hR : ∫ w : InitSpace d n,
        𝓕⁻ η w * (𝓕 g : Lp ℂ 2 (volume : Measure (InitSpace d n))) w =
      ⟪(𝓕 (conjCLM η)).toLp 2, 𝓕 g⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 (conjCLM η)) 2 (μ := volume)] with w hw
    have hw' : ((𝓕 (conjCLM η)).toLp 2 (volume : Measure (InitSpace d n))) w =
        𝓕 (conjCLM η) w := hw
    have hconj : starRingEnd ℂ (𝓕 (conjCLM η) w) = 𝓕⁻ η w := by
      have h1 : 𝓕 (conjCLM η) w =
          ∫ x : InitSpace d n, (𝐞 (-⟪x, w⟫_ℝ) : ℂ) * starRingEnd ℂ (η x) := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        simp [Circle.smul_def, conjCLM]
      have h2 : 𝓕⁻ η w = ∫ x : InitSpace d n, (𝐞 (⟪x, w⟫_ℝ) : ℂ) * η x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        simp [Circle.smul_def]
      rw [h1, h2, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_mul, Complex.conj_conj, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
        Complex.conj_conj]
    rw [hw', RCLike.inner_apply, hconj, mul_comm]
  rw [hL, hR, ← SchwartzMap.toLp_fourier_eq (conjCLM η), MeasureTheory.Lp.inner_fourier_eq]

/-- Pairing identity against `charProblemSol v₀ t`. -/
theorem integral_schwartz_mul_charProblemSol {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (η : 𝓢(InitSpace d n, ℂ)) (t : ℝ) :
    ∫ w : InitSpace d n, η w * charProblemSol v₀ t w =
      ∫ w : InitSpace d n, charMultiplier t w * 𝓕⁻ η w *
        (𝓕 v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) w := by
  rw [integral_schwartz_mul_Lp]
  refine integral_congr_ae ?_
  let fv₀ : Lp ℂ 2 (volume : Measure (InitSpace d n)) := 𝓕 v₀
  let m : Lp ℂ ∞ (volume : Measure (InitSpace d n)) :=
    (memLp_charMultiplier t).toLp (charMultiplier t)
  have hmul : (𝓕 (charProblemSol v₀ t) : Lp ℂ 2 (volume : Measure (InitSpace d n))) =
      (m • fv₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) := by
    rw [charProblemSol_def, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) m fv₀,
    (memLp_charMultiplier t).coeFn_toLp] with w hw1 hw2
  rw [hmul, hw1, Pi.smul_apply', smul_eq_mul, hw2]
  dsimp only [m, fv₀]
  ring

theorem integrable_charT_slice_mul_Lp {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))) (hv : Continuous v)
    (Φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    Integrable (fun t : ℝ ↦ ∫ w : InitSpace d n, (Φ (mkChar t w) : ℂ) * v t w) := by
  let Φc : 𝓢(CharSpacetime d n, ℂ) := toSchwartzComplexCLM Φ
  have hcont : Continuous (fun t : ℝ ↦
      ∫ w : InitSpace d n, (Φ (mkChar t w) : ℂ) * v t w) := by
    let conjOp := Complex.conjCLE.toContinuousLinearMap
    let F : ℝ → ℂ := fun t ↦ ⟪((sliceCharCLM d n t Φc).postcompCLM conjOp).toLp 2, v t⟫_ℂ
    have hF_eq : (fun t : ℝ ↦ ∫ w : InitSpace d n, (Φ (mkChar t w) : ℂ) * v t w) = F := by
      ext t
      simp only [F, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp
        ((sliceCharCLM d n t Φc).postcompCLM conjOp) 2 (μ := volume)] with w hw
      have hw' : (((sliceCharCLM d n t Φc).postcompCLM conjOp).toLp 2
          (volume : Measure (InitSpace d n))) w = starRingEnd ℂ (Φ (mkChar t w) : ℂ) := by
        simpa [Φc, conjOp, sliceCharCLM_apply, toSchwartzComplexCLM_apply] using hw
      rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rw [hF_eq]
    have h1 : Continuous (fun t : ℝ ↦
        ((sliceCharCLM d n t Φc).postcompCLM conjOp).toLp 2) := by
      let L := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := InitSpace d n) conjOp
      have hsub : (fun t : ℝ ↦ (L (sliceCharCLM d n t Φc)).toLp 2) =
          fun t ↦ (sliceCharCLM d n t (Φc.postcompCLM conjOp)).toLp 2 := by
        refine funext fun t ↦ congrArg
          (fun g : 𝓢(InitSpace d n, ℂ) ↦ g.toLp 2 (volume : Measure (InitSpace d n)))
          (SchwartzMap.ext fun w ↦ ?_)
        simp [L, sliceCharCLM_apply]
      rw [hsub]
      exact continuous_sliceCharCLM_toLp _
    exact h1.inner hv
  obtain ⟨R, hR⟩ :=
    Φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : CharSpacetime d n)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun t ht ↦ ?_)
  have htR : R < |t| := by
    rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at ht
    exact ht
  have hzero : ∀ w : InitSpace d n, (Φ (mkChar t w) : ℂ) * v t w = 0 := by
    intro w
    have hnotin : mkChar t w ∉ tsupport (Φ : CharSpacetime d n → ℝ) := by
      intro hmem
      have hnorm : ‖mkChar t w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
      have htnorm : |t| ≤ ‖mkChar t w‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
          charT_mkChar, sq_abs]
        linarith [sq_nonneg ‖charSlice (mkChar t w)‖]
      linarith
    simp [image_eq_zero_of_notMem_tsupport hnotin]
  simp [hzero]

theorem integrable_slice_test_mul_Lp {d n : ℕ}
    (f : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ))
    (g : Lp ℂ 2 (volume : Measure (InitSpace d n))) (t : ℝ) :
    Integrable (fun w : InitSpace d n ↦ (f (mkChar t w) : ℂ) * g w) := by
  let Φf : 𝓢(InitSpace d n, ℂ) := sliceCharCLM d n t (toSchwartzComplexCLM f)
  have hmem : MemLp (fun w : InitSpace d n ↦ (f (mkChar t w) : ℂ)) 2 volume := by
    refine (Φf.memLp 2 volume).ae_eq (Eventually.of_forall fun w ↦ ?_)
    simp [Φf, sliceCharCLM_apply, toSchwartzComplexCLM_apply]
  exact hmem.integrable_mul (Lp.memLp g)

theorem curveCharPairing_add {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))) (hv : Continuous v)
    (φ ψ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    curveCharPairing v (φ + ψ) = curveCharPairing v φ + curveCharPairing v ψ := by
  simp only [curveCharPairing_def]
  have hinner (t : ℝ) :
      ∫ w : InitSpace d n, ((φ + ψ) (mkChar t w) : ℂ) * v t w =
        (∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w) +
          (∫ w : InitSpace d n, (ψ (mkChar t w) : ℂ) * v t w) := by
    simp_rw [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add, add_mul]
    exact integral_add (integrable_slice_test_mul_Lp φ (v t) t)
      (integrable_slice_test_mul_Lp ψ (v t) t)
  simp_rw [hinner]
  exact integral_add (integrable_charT_slice_mul_Lp v hv φ)
    (integrable_charT_slice_mul_Lp v hv ψ)

theorem curveCharPairing_smul {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)))
    (c : ℝ) (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    curveCharPairing v (c • φ) = c • curveCharPairing v φ := by
  simp only [curveCharPairing_def]
  have hinner (t : ℝ) :
      ∫ w : InitSpace d n, ((c • φ) (mkChar t w) : ℂ) * v t w =
        c • ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w := by
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
      integral_const_mul, Complex.real_smul]
  simp_rw [hinner, integral_smul]

/-- Distribution $\mathcal{D}'(\mathbb{R}^{N+2}, \mathbb{C})$ determined by a continuous
$L^2(\mathbb{R}^{N+1})$-valued trajectory $v$. -/
def curveCharDist {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))) (hv : Continuous v) :
    𝓓'((⊤ : Opens (CharSpacetime d n)), ℂ) :=
  TestFunction.mkCLM ℝ (curveCharPairing v)
    (curveCharPairing_add v hv)
    (curveCharPairing_smul v)
    (fun K hK ↦ by
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : CharSpacetime d n)
      let R' : ℝ := max 1 R
      have hR' : 0 < R' := by positivity
      have hcomp : IsCompact (Icc (-R') R') := isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
        (continuous_norm.comp hv).continuousOn
      let M' : ℝ := max 0 M
      have hcont_charSlice : Continuous (charSlice (d := d) (n := n)) := by
        have heq : (charSlice (d := d) (n := n)) =
            fun q ↦ ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n))
              ((mkCharLIE d n).symm q)).2 := by
          ext q; simp only [mkCharLIE_symm_apply]; rfl
        rw [heq]
        exact continuous_snd.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).continuous.comp
            (mkCharLIE d n).symm.continuous)
      let K_slice : Set (InitSpace d n) :=
        (charSlice (d := d) (n := n)) '' (K : Set (CharSpacetime d n))
      have hK_init : IsCompact K_slice := K.isCompact.image hcont_charSlice
      have hvolK : volume K_slice ≠ ⊤ := hK_init.measure_ne_top
      let C_slice : ℝ := (volume K_slice).toReal ^ (1 / 2 : ℝ)
      let P : 𝓓^{⊤}_{K}(CharSpacetime d n, ℝ) →ₗ[ℝ] ℂ :=
        { toFun f := curveCharPairing v (TestFunction.ofSupportedIn hK f)
          map_add' f g := by
            simp only [curveCharPairing_def]
            have hinner (t : ℝ) :
                ∫ w : InitSpace d n,
                    ((TestFunction.ofSupportedIn hK (f + g) (mkChar t w) : ℝ) : ℂ) * v t w =
                  (∫ w : InitSpace d n,
                    ((TestFunction.ofSupportedIn hK f (mkChar t w) : ℝ) : ℂ) * v t w) +
                  (∫ w : InitSpace d n,
                    ((TestFunction.ofSupportedIn hK g (mkChar t w) : ℝ) : ℂ) * v t w) := by
              have hcoe (w : InitSpace d n) :
                  (TestFunction.ofSupportedIn hK (f + g) (mkChar t w) : ℝ) =
                    TestFunction.ofSupportedIn hK f (mkChar t w) +
                      TestFunction.ofSupportedIn hK g (mkChar t w) := rfl
              simp_rw [hcoe, Complex.ofReal_add, add_mul]
              exact integral_add
                (integrable_slice_test_mul_Lp (TestFunction.ofSupportedIn hK f) (v t) t)
                (integrable_slice_test_mul_Lp (TestFunction.ofSupportedIn hK g) (v t) t)
            simp_rw [hinner]
            exact integral_add
              (integrable_charT_slice_mul_Lp v hv (TestFunction.ofSupportedIn hK f))
              (integrable_charT_slice_mul_Lp v hv (TestFunction.ofSupportedIn hK g))
          map_smul' c f := by
            simp only [curveCharPairing_def, RingHom.id_apply]
            have hinner (t : ℝ) :
                ∫ w : InitSpace d n,
                    ((TestFunction.ofSupportedIn hK (c • f) (mkChar t w) : ℝ) : ℂ) * v t w =
                  c • ∫ w : InitSpace d n,
                    ((TestFunction.ofSupportedIn hK f (mkChar t w) : ℝ) : ℂ) * v t w := by
              have hcoe (w : InitSpace d n) :
                  (TestFunction.ofSupportedIn hK (c • f) (mkChar t w) : ℝ) =
                    c * TestFunction.ofSupportedIn hK f (mkChar t w) := rfl
              simp_rw [hcoe, Complex.ofReal_mul, mul_assoc, integral_const_mul, Complex.real_smul]
            simp_rw [hinner, integral_smul] }
      change Continuous P
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℝ (CharSpacetime d n) ℝ ⊤ K)
        (norm_withSeminorms ℝ ℂ) P (.of_real fun _ ↦ ?_)
      refine ⟨{0}, 2 * R' * C_slice * M', fun f ↦ ?_⟩
      rw [Finset.sup_singleton]
      let φ := TestFunction.ofSupportedIn hK f
      let sn0 := ContDiffMapSupportedIn.seminorm ℝ (CharSpacetime d n) ℝ ⊤ K 0 f
      have hsupp_t : ∀ t : ℝ, R' < |t| →
          ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w = 0 := by
        intro t ht
        have hzero : ∀ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w = 0 := by
          intro w
          have hnotin : mkChar t w ∉ (K : Set (CharSpacetime d n)) := by
            intro hmem
            have hnorm : ‖mkChar t w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hmem)
            have htnorm : |t| ≤ ‖mkChar t w‖ := by
              rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
                charT_mkChar, sq_abs]
              linarith [sq_nonneg ‖charSlice (mkChar t w)‖]
            linarith [le_max_right (1 : ℝ) R]
          have hzero_f : φ (mkChar t w) = 0 := ContDiffMapSupportedIn.zero_on_compl f hnotin
          simp [hzero_f]
        simp [hzero]
      have hslice_bound : ∀ t ∈ Icc (-R') R',
          ‖∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w‖ ≤ C_slice * M' * sn0 := by
        intro t ht
        have hK_s_meas : MeasurableSet K_slice := hK_init.measurableSet
        let η_fun : InitSpace d n → ℂ := fun w ↦ (φ (mkChar t w) : ℂ)
        have hη_mem : MemLp η_fun 2 volume := by
          let Φφ : 𝓢(InitSpace d n, ℂ) := sliceCharCLM d n t (toSchwartzComplexCLM φ)
          refine (Φφ.memLp 2 volume).ae_eq (Eventually.of_forall fun w ↦ ?_)
          simp [Φφ, η_fun, sliceCharCLM_apply, toSchwartzComplexCLM_apply]
        let ηLp : Lp ℂ 2 (volume : Measure (InitSpace d n)) := hη_mem.toLp η_fun
        let conjOp := Complex.conjCLE.toContinuousLinearMap
        let conjLp : Lp ℂ 2 (volume : Measure (InitSpace d n)) := conjOp.compLp ηLp
        have h_eq_L2 : ∫ w : InitSpace d n, η_fun w * v t w = ⟪conjLp, v t⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hη_mem.coeFn_toLp,
            ContinuousLinearMap.coeFn_compLp' conjOp ηLp] with w hw1 hw2
          have hw3 : conjLp w = starRingEnd ℂ (η_fun w) := by
            rw [hw2]; change starRingEnd ℂ (ηLp w) = _; rw [hw1]
          rw [hw3, RCLike.inner_apply, Complex.conj_conj, mul_comm]
        have hCS : ‖∫ w : InitSpace d n, η_fun w * v t w‖ ≤ ‖ηLp‖ * ‖v t‖ := by
          rw [h_eq_L2]
          have hconj_norm : ‖conjLp‖ ≤ ‖ηLp‖ := by
            refine Lp.norm_le_norm_of_ae_le ?_
            filter_upwards [ContinuousLinearMap.coeFn_compLp' conjOp ηLp] with w hw
            rw [hw]; simp [conjOp]
          calc ‖⟪conjLp, v t⟫_ℂ‖ ≤ ‖conjLp‖ * ‖v t‖ := norm_inner_le_norm _ _
            _ ≤ ‖ηLp‖ * ‖v t‖ := mul_le_mul_of_nonneg_right hconj_norm (norm_nonneg _)
        have hη_L2 : ‖ηLp‖ ≤ C_slice * sn0 := by
          have hsupp_w : ∀ w : InitSpace d n, w ∉ K_slice → η_fun w = 0 := by
            intro w hw
            have hnotin : mkChar t w ∉ (K : Set (CharSpacetime d n)) := fun hmem ↦
              hw ⟨mkChar t w, hmem, charSlice_mkChar t w⟩
            change (f (mkChar t w) : ℂ) = 0
            simp [ContDiffMapSupportedIn.zero_on_compl f hnotin]
          have hpt_w : ∀ w : InitSpace d n, ‖η_fun w‖ ≤ sn0 := by
            intro w
            change ‖(f (mkChar t w) : ℂ)‖ ≤ _
            rw [Complex.norm_real]
            simpa [sn0] using ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ
              (i := 0) (f := f) (x := mkChar t w) le_top
          have hsq : ∫ w : InitSpace d n, ‖η_fun w‖ ^ 2 ≤ (volume K_slice).toReal * sn0 ^ 2 := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K_slice)
              fun w hw ↦ by simp [hsupp_w w hw]]
            refine (setIntegral_mono_on
              (hη_mem.integrable_norm_pow two_ne_zero).integrableOn
              (integrableOn_const (hs := hvolK)) hK_s_meas
              fun w _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt_w w) 2).trans ?_
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          have hnorm_sq : ‖ηLp‖ ^ 2 = ∫ w : InitSpace d n, ‖η_fun w‖ ^ 2 := by
            rw [Lp.norm_def, ← ENNReal.toReal_pow, eLpNorm_congr_ae hη_mem.coeFn_toLp,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
                hη_mem.aestronglyMeasurable]
            have hint_sq : Integrable (fun w : InitSpace d n ↦ ‖η_fun w‖ ^ 2) :=
              hη_mem.integrable_norm_pow two_ne_zero
            simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
              show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 from by norm_num, ENNReal.rpow_one,
              integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
                hint_sq.aestronglyMeasurable]
            congr 1
            refine lintegral_congr fun w ↦ ?_
            rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
              ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
          rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
          refine (Real.sqrt_le_sqrt hsq).trans ?_
          rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (apply_nonneg
              (ContDiffMapSupportedIn.seminorm ℝ (CharSpacetime d n) ℝ ⊤ K 0) f),
            Real.sqrt_eq_rpow]
        have hvt : ‖v t‖ ≤ M' :=
          (by simpa [Real.norm_eq_abs] using hM t ht : ‖v t‖ ≤ M).trans (le_max_right _ _)
        calc ‖∫ w : InitSpace d n, η_fun w * v t w‖ ≤ ‖ηLp‖ * ‖v t‖ := hCS
          _ ≤ (C_slice * sn0) * M' := mul_le_mul hη_L2 hvt (norm_nonneg _) (by positivity)
          _ = C_slice * M' * sn0 := by ring
      simp only [P, coe_normSeminorm, LinearMap.coe_mk, AddHom.coe_mk, curveCharPairing_def]
      change ‖∫ t : ℝ, ∫ w : InitSpace d n, (φ (mkChar t w) : ℂ) * v t w‖ ≤
        2 * R' * C_slice * M' * sn0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R') R') fun t ht ↦
        hsupp_t t (by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hgt)]
      refine (norm_setIntegral_le_of_norm_le_const (by simp) fun t ht ↦
        hslice_bound t ht).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]
      have hlen : (R' - -R') = 2 * R' := by ring
      rw [hlen]
      nlinarith [apply_nonneg (ContDiffMapSupportedIn.seminorm ℝ (CharSpacetime d n) ℝ ⊤ K 0) f])

@[simp]
theorem curveCharDist_apply {d n : ℕ}
    (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))) (hv : Continuous v)
    (φ : 𝓓((⊤ : Opens (CharSpacetime d n)), ℝ)) :
    curveCharDist v hv φ = curveCharPairing v φ := by rfl

theorem mkChar_zero_eq_smul_basisCharT {d n : ℕ} (s : ℝ) :
    mkChar s (0 : InitSpace d n) = s • basisCharT d n := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a
    · simp [mkChar_def, basisCharT_def]
    · simp [mkChar_def, basisCharT_def, initS_def, Fin.ext_iff]
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) b
    · simp only [mkChar_def, basisCharT_def, PiLp.smul_apply, PiLp.toLp_apply,
        PiLp.single_apply, smul_eq_mul, Fin.append_right, Fin.append_left]
      have hne : Fin.natAdd 2 (Fin.castAdd n i₁) ≠ Fin.castAdd (d + n) 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hne, initBarX_def]
    · simp only [mkChar_def, basisCharT_def, PiLp.smul_apply, PiLp.toLp_apply,
        PiLp.single_apply, smul_eq_mul, Fin.append_right]
      have hne : Fin.natAdd 2 (Fin.natAdd d j₁) ≠ Fin.castAdd (d + n) 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hne, initBarY_def]

theorem mkChar_aff_basisCharT {d n : ℕ} (s : ℝ) (w : InitSpace d n) :
    mkChar s w = mkChar 0 w + s • basisCharT d n := by
  have heq1 : mkChar s w = mkChar (0 + s) (w + 0) := by simp
  rw [heq1, mkChar_add, mkChar_zero_eq_smul_basisCharT]

theorem basisCharS_eq_mkChar {d n : ℕ} :
    basisCharS d n = mkChar 0 (mkInit 1 (0 : BarX d) (0 : BarY n)) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a
    · simp [basisCharS_def, mkChar_def, Fin.ext_iff]
    · simp [basisCharS_def, mkChar_def]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
    · simp only [basisCharS_def, mkChar_def, initBarX_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right, Fin.append_left]
      have hne : Fin.natAdd 2 (Fin.castAdd n i) ≠ Fin.castAdd (d + n) 1 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp only [basisCharS_def, mkChar_def, initBarY_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right]
      have hne : Fin.natAdd 2 (Fin.natAdd d j) ≠ Fin.castAdd (d + n) 1 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]

theorem basisCharBarX_eq_mkChar {d n : ℕ} (i : Fin d) :
    basisCharBarX n i = mkChar 0 (mkInit 0 (EuclideanSpace.single i 1) (0 : BarY n)) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a <;>
    · simp only [basisCharBarX_def, mkChar_def, initS_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_left]
      simp [Fin.ext_iff]; omega
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) b
    · simp only [basisCharBarX_def, mkChar_def, initBarX_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right, Fin.append_left]
      have hiff : Fin.natAdd 2 (Fin.castAdd n i₁) = Fin.natAdd 2 (Fin.castAdd n i) ↔
          i₁ = i := by simp [Fin.ext_iff]
      simp only [hiff, eq_comm]
    · simp only [basisCharBarX_def, mkChar_def, initBarY_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right]
      have hne : Fin.natAdd 2 (Fin.natAdd d j₁) ≠ Fin.natAdd 2 (Fin.castAdd n i) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]

theorem basisCharBarY_eq_mkChar {d n : ℕ} (j : Fin n) :
    basisCharBarY d j = mkChar 0 (mkInit 0 (0 : BarX d) (EuclideanSpace.single j 1)) := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a <;>
    · simp only [basisCharBarY_def, mkChar_def, initS_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_left]
      simp [Fin.ext_iff]; omega
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) b
    · simp only [basisCharBarY_def, mkChar_def, initBarX_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right, Fin.append_left]
      have hne : Fin.natAdd 2 (Fin.castAdd n i₁) ≠ Fin.natAdd 2 (Fin.natAdd d j) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp only [basisCharBarY_def, mkChar_def, initBarY_mkInit, PiLp.toLp_apply,
        PiLp.single_apply, Fin.append_right]
      have hiff : Fin.natAdd 2 (Fin.natAdd d j₁) = Fin.natAdd 2 (Fin.natAdd d j) ↔
          j₁ = j := by simp [Fin.ext_iff]
      simp only [hiff, eq_comm]

end Papers.arxiv_2605_05839

end
