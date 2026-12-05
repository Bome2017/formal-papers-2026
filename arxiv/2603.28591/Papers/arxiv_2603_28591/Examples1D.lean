module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2603_28591.FeedForwardCritical
public import Papers.arxiv_2603_28591.FeedForwardError
public import Papers.arxiv_2603_28591.NeuralODE
public import Papers.arxiv_2603_28591.TunnelEffect

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# One-Dimensional ResNet Case Studies and Source Counterexamples

Formalization of Section 5.1 of `arXiv:2603.28591v1` under standard Lean axioms, analyzing
one-dimensional one-layer, multi-layer, and two-layer `tanh` ResNets across all channel-ratio
regimes (`δ = 0`, `ε = 0`, `0 < α ≪ 1`, `α ≫ 1`, and `α = 1`), together with compile-time
verified counterexamples for source discrepancies.

## Main declarations

- `tanhDeriv_ge_of_abs_le`, `sInf_tanhDeriv_Ioo_eq`: exact infimum of `deriv Real.tanh` on
  `(-1, 1)` for `W₁ x + b₁`, repaired to `deriv Real.tanh (|W₁| + |b₁|)`.
- `oneLayerTanhResNet`, `oneLayerTanhResNet_eval`, `oneLayerTanhResNet_hasNonSingularIO`,
  `oneLayerTanhResNet_delta_zero`, `oneLayerTanhResNet_eps_zero`, `deriv_oneLayerTanhResNet`,
  `inputGrad_oneLayerTanhResNet_ne_zero_iff`: one-layer 1D `tanh` ResNet architecture,
  limiting cases (`δ = 0` affine and `ε = 0` MLP), and exact derivative criterion.
- `oneLayerTanhResNet_no_crit_alpha_small`, `oneLayerTanhResNet_no_crit_alpha_large`,
  `oneLayerTanhResNet_exists_crit_alpha_one`, `omega_mul_tanhDeriv_lt_one`: parameter-regime
  exclusions (`α ≪ 1` and `α ≫ 1` via `canonical_resnet_no_critical_points_alpha_large`),
  explicit critical-point construction at `α = 1`, and non-triggering of the `α ≫ 1` bound for
  `α = 1, W̃₁ = 1, b̃₁ = 0`.
- `multiLayerTanhResNet1D`, `multiLayerTanhResNet1D_critical_point_iff`,
  `twoLayerTanhResNet1D_eval`, `twoLayerTanhResNet1D_crit_example`: multi-layer 1D `tanh`
  ResNets, exact critical-point characterization (Lemma 5.1), two-layer expansion via
  `resnet_hiddenAt_eq_sum`, and a concrete `ε = δ = 1` critical-point example.
- `blowupResNet`, `erratum_prop_resnet_neuralODE_b_counterexample`,
  `erratum_tanhDeriv_inf_counterexample`, `erratum_critcond_bias_counterexample`: Lean
  counterexamples for Proposition 3.4(b), Section 5.1.1 (`α ≫ 1` infimum), and Section 5.1.1
  (`α = 1` bias formula).

## Source correspondence

- `\label{eq:onelayermodel}`, `\label{eq:directcrit}`:
  `oneLayerTanhResNet`, `oneLayerTanhResNet_eval`, `oneLayerTanhResNet_delta_zero`,
  `oneLayerTanhResNet_eps_zero`, `deriv_oneLayerTanhResNet`,
  `inputGrad_oneLayerTanhResNet_ne_zero_iff`.
- `\label{eq:thetaalphasmall}`, `\label{eq:thetaalphaone}`:
  `oneLayerTanhResNet_no_crit_alpha_small`, `sInf_tanhDeriv_Ioo_eq`,
  `oneLayerTanhResNet_no_crit_alpha_large`, `oneLayerTanhResNet_exists_crit_alpha_one`,
  `omega_mul_tanhDeriv_lt_one`.
- `\label{eq:ResNetGeneral1D}`,
  `\label{eq:resnet1d2l}`: `multiLayerTanhResNet1D`,
  `multiLayerTanhResNet1D_critical_point_iff`, `twoLayerTanhResNet1D_eval`,
  `twoLayerTanhResNet1D_crit_example`.

## Formalization Notes

- Proposition 3.4(b): assuming only `f_RN ∈ C^{k,0}` does not
  guarantee existence of a well-posed neural ODE solution on `[0, Lδ]`;
  `erratum_prop_resnet_neuralODE_b_counterexample` exhibits `f_RN(h, _) = h₀²`, `ε = 1, δ = 2`
  blowing up before `t = 1 < 2`.
- Section 5.1.1 (`α ≫ 1` infimum): `inf_{x ∈ (-1,1)} tanh'(W₁ x + b₁) = tanh'(|W₁| + b₁)`
  fails for `b₁ < 0` (`erratum_tanhDeriv_inf_counterexample` at `W₁ = 1, b₁ = -2, x = -1/2`);
  the sharp infimum is `tanh'(|W₁| + |b₁|)` (`sInf_tanhDeriv_Ioo_eq`).
- Section 5.1.1 (`α = 1` bias choice): choosing `W₁ = -1 / W̃₁` and `b₁ = -1 / (W̃₁ x)` fails
  `-W̃₁ W₁ tanh'(W₁ x + b₁) = 1` (`erratum_critcond_bias_counterexample` at `x = 1/2, W̃₁ = 1`);
  the sharp choice is `b₁ = -W₁ x` (`oneLayerTanhResNet_exists_crit_alpha_one`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2603_28591

/-! ### Hyperbolic Tangent Derivative Bounds and One-Dimensional Matrix Helpers -/

private lemma deriv_tanh_abs (z : ℝ) : deriv Real.tanh |z| = deriv Real.tanh z := by
  rw [deriv_tanh, deriv_tanh, Real.cosh_abs]

/-- Since `deriv Real.tanh y = 1 / cosh(y)^2` and `cosh` increases with `|y|`, `|y| ≤ M`
implies `deriv Real.tanh M ≤ deriv Real.tanh y`. -/
theorem tanhDeriv_ge_of_abs_le {y M : ℝ} (h : |y| ≤ M) :
    deriv Real.tanh M ≤ deriv Real.tanh y := by
  rw [deriv_tanh, deriv_tanh]
  have hM : |y| ≤ |M| := h.trans (le_abs_self M)
  have hcosh : Real.cosh y ≤ Real.cosh M := Real.cosh_le_cosh.mpr hM
  have hsq : Real.cosh y ^ 2 ≤ Real.cosh M ^ 2 := by
    nlinarith [Real.cosh_pos y, Real.cosh_pos M]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (Real.cosh_pos y)) hsq

/-- Exact infimum `inf_{x ∈ (-1, 1)} tanh'(W₁ x + b₁) = tanh'(|W₁| + |b₁|)`. -/
theorem sInf_tanhDeriv_Ioo_eq (W1 b1 : ℝ) :
    sInf ((fun x ↦ deriv Real.tanh (W1 * x + b1)) '' Set.Ioo (-1) 1) =
      deriv Real.tanh (|W1| + |b1|) := by
  let S : Set ℝ := (fun x ↦ deriv Real.tanh (W1 * x + b1)) '' Set.Ioo (-1) 1
  have hne : S.Nonempty := ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact (deriv_tanh_pos _).le⟩
  apply le_antisymm
  · obtain ⟨s, hs_abs, hs_val⟩ : ∃ s : ℝ, |s| = 1 ∧
        deriv Real.tanh (W1 * s + b1) = deriv Real.tanh (|W1| + |b1|) := by
      rcases le_or_gt 0 W1 with hW | hW <;> rcases le_or_gt 0 b1 with hb | hb
      · refine ⟨1, by norm_num, ?_⟩
        rw [mul_one, ← deriv_tanh_abs (W1 + b1)]
        congr 1
        rw [abs_of_nonneg hW, abs_of_nonneg hb, abs_of_nonneg (add_nonneg hW hb)]
      · refine ⟨-1, by norm_num, ?_⟩
        rw [mul_neg_one, ← deriv_tanh_abs (-W1 + b1)]
        congr 1
        rw [abs_of_nonneg hW, abs_of_neg hb, abs_of_neg (by linarith)]
        ring
      · refine ⟨-1, by norm_num, ?_⟩
        rw [mul_neg_one, ← deriv_tanh_abs (-W1 + b1)]
        congr 1
        rw [abs_of_neg hW, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
      · refine ⟨1, by norm_num, ?_⟩
        rw [mul_one, ← deriv_tanh_abs (W1 + b1)]
        congr 1
        rw [abs_of_neg hW, abs_of_neg hb, abs_of_neg (by linarith)]
        ring
    let u : ℕ → ℝ := fun n ↦ s * (1 - 1 / ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (-1) 1 := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos (by linarith)
      have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn
      have hfrac : |1 - 1 / ((n : ℝ) + 2)| < 1 := by
        rw [abs_of_pos (by linarith)]
        linarith
      have habs : |u n| < 1 := by
        dsimp only [u]
        rw [abs_mul, hs_abs, one_mul]
        exact hfrac
      exact abs_lt.mp habs
    have hu_tend : Tendsto u atTop (𝓝 s) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        simpa only [one_div] using tendsto_const_nhds.sub hinv
      simpa only [sub_zero, mul_one] using tendsto_const_nhds.mul hsub
    have hcont : Continuous fun x : ℝ ↦ deriv Real.tanh (W1 * x + b1) := by
      have heq : (fun x : ℝ ↦ deriv Real.tanh (W1 * x + b1)) =
          fun x : ℝ ↦ 1 / Real.cosh (W1 * x + b1) ^ 2 := by
        ext x
        exact deriv_tanh _
      rw [heq]
      refine Continuous.div continuous_const ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
        fun x ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    have htend := (hcont.continuousAt.tendsto).comp hu_tend
    have hle : sInf S ≤ deriv Real.tanh (W1 * s + b1) :=
      ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ csInf_le hbdd ⟨u n, hu_mem n, rfl⟩)
    exact hle.trans_eq hs_val
  · refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_abs : |x| ≤ 1 := (abs_lt.mpr hx).le
    have hbd : |W1 * x + b1| ≤ |W1| + |b1| := by
      calc |W1 * x + b1| ≤ |W1 * x| + |b1| := abs_add_le _ _
        _ = |W1| * |x| + |b1| := by rw [abs_mul]
        _ ≤ |W1| * 1 + |b1| := add_le_add (mul_le_mul_of_nonneg_left hx_abs (abs_nonneg _)) le_rfl
        _ = |W1| + |b1| := by ring
    exact tanhDeriv_ge_of_abs_le hbd

private lemma euclidNorm_fin_one (v : Fin 1 → ℝ) : euclidNorm v = |v 0| := by
  have hsq : euclidNorm v ^ 2 = |v 0| ^ 2 := by
    rw [euclidNorm_sq_eq_sum, Fin.sum_univ_one, sq_abs]
  have h1 : 0 ≤ euclidNorm v := euclidNorm_nonneg v
  have h2 : 0 ≤ |v 0| := abs_nonneg (v 0)
  nlinarith

private lemma sigmaMin_singleton (c : ℝ) : sigmaMin !![c] = |c| := by
  rw [sigmaMin_eq_sInf_div one_pos]
  let e1 : Fin 1 → ℝ := fun _ ↦ 1
  have he1_ne : e1 ≠ 0 := fun h ↦ by simpa [e1] using congr_fun h 0
  have hset : ((fun v : Fin 1 → ℝ ↦ euclidNorm (!![c] *ᵥ v) / euclidNorm v) '' {v | v ≠ 0}) =
      {|c|} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      have hmul : !![c] *ᵥ v = fun _ ↦ c * v 0 := by
        ext i
        fin_cases i
        simp [Matrix.mulVec, dotProduct]
      dsimp only
      rw [hmul, euclidNorm_fin_one, euclidNorm_fin_one, abs_mul]
      field_simp [abs_ne_zero.mpr hv0]
      exact Set.mem_singleton _
    · rintro rfl
      refine ⟨e1, he1_ne, ?_⟩
      have hmul : !![c] *ᵥ e1 = fun _ ↦ c := by
        ext i
        fin_cases i
        simp [e1, Matrix.mulVec, dotProduct]
      dsimp only
      rw [hmul, euclidNorm_fin_one, euclidNorm_fin_one]
      simp [e1]
  rw [hset, csInf_singleton]

private lemma fullRank_singleton {c : ℝ} (hc : c ≠ 0) : IsFullRank !![c] := by
  rw [isFullRank_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  simpa [Matrix.det_fin_one] using hc.isUnit

private lemma canonicalLayer_fin1_eval (a b c : ℝ) (d : Fin 1 → ℝ) (σ : ℝ → ℝ) (x : Fin 1 → ℝ) :
    (CanonicalLayer.mk !![a] !![b] (fun _ ↦ c) d).eval σ x 0 =
      b * σ (a * x 0 + c) + d 0 := by
  rw [CanonicalLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    NeuralNetwork.multidimAct_apply, CanonicalLayer.preAct_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one]
  simp

private lemma canonicalLayer_mk_const_eval {a c : ℕ} (ha : a = 1) (hc : c = 1)
    (w wt b bt : ℝ) (σ : ℝ → ℝ) (x : Fin a → ℝ) (i : Fin a) (j : Fin c) :
    CanonicalLayer.eval σ
      ({ W := fun _ _ ↦ w, Wtilde := fun _ _ ↦ wt, b := fun _ ↦ b, btilde := fun _ ↦ bt } :
        CanonicalLayer a 1 c) x j = wt * σ (w * x i + b) + bt := by
  subst ha hc
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [CanonicalLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    NeuralNetwork.multidimAct_apply, CanonicalLayer.preAct_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one]

/-! ### Section 5.1.1: One-Layer 1D `tanh` ResNets -/

/-- Canonical one-layer 1D `tanh` ResNet `Φ` with parameters `(W̃₂, W̃₁, W₁, b₁, b̃₁, b̃₂)`,
identity input transformation, and affine output `y ↦ W̃₂ y₀ + b̃₂`. -/
noncomputable def oneLayerTanhResNet (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    CanonicalResNetArch 1 1 1 1 where
  skipParam := ε
  resParam := δ
  interDim _ := 1
  inputMap := id
  outputMap := fun y _ ↦ Wtilde2 * y 0 + btilde2
  act _ := Real.tanh
  layerParams _ := CanonicalLayer.mk !![W1] !![Wtilde1] (fun _ ↦ b1) (fun _ ↦ btilde1)

lemma oneLayerTanhResNet_def (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 =
      { skipParam := ε
        resParam := δ
        interDim := fun _ ↦ 1
        inputMap := id
        outputMap := fun y _ ↦ Wtilde2 * y 0 + btilde2
        act := fun _ ↦ Real.tanh
        layerParams := fun _ ↦
          CanonicalLayer.mk !![W1] !![Wtilde1] (fun _ ↦ b1) (fun _ ↦ btilde1) } := rfl

@[simp, grind =] lemma oneLayerTanhResNet_skipParam
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).skipParam = ε := rfl
@[simp, grind =] lemma oneLayerTanhResNet_resParam
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).resParam = δ := rfl
@[simp, grind =] lemma oneLayerTanhResNet_interDim
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) (l : Fin 1) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).interDim l = 1 := rfl
@[simp, grind =] lemma oneLayerTanhResNet_inputMap
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).inputMap = id := rfl
@[simp, grind =] lemma oneLayerTanhResNet_outputMap
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).outputMap =
      fun y _ ↦ Wtilde2 * y 0 + btilde2 := rfl
@[simp, grind =] lemma oneLayerTanhResNet_act
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) (l : Fin 1) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).act l = Real.tanh := rfl
@[simp, grind =] lemma oneLayerTanhResNet_layerParams
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) (l : Fin 1) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).layerParams l =
      CanonicalLayer.mk !![W1] !![Wtilde1] (fun _ ↦ b1) (fun _ ↦ btilde1) := rfl

lemma oneLayerTanhResNet_isRegular (k : ℕ)
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).IsRegular k := by
  rw [CanonicalResNetArch.isRegular_def]
  refine ⟨contDiff_id, contDiff_pi.mpr fun _ ↦ ?_, fun _ ↦ contDiff_tanh⟩
  exact (contDiff_const.mul (contDiff_apply ℝ _ 0)).add contDiff_const

lemma oneLayerTanhResNet_isWellFormed (k : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).IsWellFormed k := by
  rw [CanonicalResNetArch.isWellFormed_def]
  exact ⟨hε, hδ, one_pos, oneLayerTanhResNet_isRegular k ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2⟩

/-- Non-singularity `(C1)` of the input and output maps of `oneLayerTanhResNet` when
`Wtilde2 ≠ 0`. -/
theorem oneLayerTanhResNet_hasNonSingularIO
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) (hW2 : Wtilde2 ≠ 0) :
    HasNonSingularIO
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).inputMap
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).outputMap := by
  rw [hasNonSingularIO_def, oneLayerTanhResNet_inputMap, oneLayerTanhResNet_outputMap]
  refine ⟨le_rfl, contDiff_id, contDiff_pi.mpr fun _ ↦
      (contDiff_const.mul (contDiff_apply ℝ _ 0)).add contDiff_const, fun x ↦ ?_, fun y ↦ ?_⟩
  · change (jacobianMatrix (fun z : Fin 1 → ℝ ↦ z) x).rank = 1
    rw [jacobianMatrix_id]
    simp
  · let L : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ Wtilde2 • ContinuousLinearMap.proj 0
    have hfd : HasFDerivAt (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ Wtilde2 * z 0 + btilde2) L y := by
      have hpi : HasFDerivAt (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ Wtilde2 * z 0) L y := by
        simpa only [L, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using
          (hasFDerivAt_pi.mpr fun _ ↦
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.const_mul
              Wtilde2))
      exact hpi.add_const (fun _ : Fin 1 ↦ btilde2)
    have hjac : jacobianMatrix (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ Wtilde2 * z 0 + btilde2) y =
        !![Wtilde2] := by
      ext i j
      fin_cases i; fin_cases j
      rw [jacobianMatrix_apply, hfd.fderiv]
      simp [L]
    rw [hjac]
    have hfr := fullRank_singleton hW2
    rw [isFullRank_iff, min_self] at hfr
    simpa [min_self] using hfr

/-- Explicit input-output formula for `oneLayerTanhResNet` (note that `btilde1` is scaled by `δ`
under the canonical update rule `h₁ = ε h₀ + δ (W̃₁ tanh(W₁ h₀ + b₁) + b̃₁)`). -/
theorem oneLayerTanhResNet_eval (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ)
    (x : Fin 1 → ℝ) :
    (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval x 0 =
      Wtilde2 * (ε * x 0 + δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1)) + btilde2 := by
  let cnet := oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2
  rw [CanonicalResNetArch.eval_def, ResNetArch.eval_def]
  change cnet.toResNetArch.outputMap (cnet.toResNetArch.hiddenAt (0 : Fin 1).succ x) 0 = _
  rw [ResNetArch.hiddenAt_succ, show (0 : Fin 1).castSucc = 0 from rfl, ResNetArch.hiddenAt_zero,
    CanonicalResNetArch.toResNetArch_inputMap, CanonicalResNetArch.toResNetArch_outputMap,
    CanonicalResNetArch.toResNetArch_skipParam, CanonicalResNetArch.toResNetArch_resParam,
    CanonicalResNetArch.toResNetArch_resFunc_params]
  rw [oneLayerTanhResNet_inputMap, oneLayerTanhResNet_outputMap,
    oneLayerTanhResNet_skipParam, oneLayerTanhResNet_resParam, oneLayerTanhResNet_act]
  dsimp only [cnet, oneLayerTanhResNet]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    canonicalLayer_fin1_eval]
  simp

/-- Scalar derivative formula for `oneLayerTanhResNet`, valid for all `ε, δ ∈ ℝ`. -/
theorem deriv_oneLayerTanhResNet (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 x : ℝ) :
    deriv (fun t : ℝ ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval (fun _ ↦ t) 0) x =
      Wtilde2 * (ε + δ * Wtilde1 * deriv Real.tanh (W1 * x + b1) * W1) := by
  have heq : (fun t : ℝ ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval (fun _ ↦ t) 0) =
      fun t : ℝ ↦ Wtilde2 * (ε * t + δ * (Wtilde1 * Real.tanh (W1 * t + b1) + btilde1)) +
        btilde2 := by
    ext t
    exact oneLayerTanhResNet_eval ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 (fun _ ↦ t)
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ W1 * t + b1) W1 x := by
    convert ((hasDerivAt_id' x).const_mul W1).add_const b1 using 1
    simp
  have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (W1 * t + b1))
      (deriv Real.tanh (W1 * x + b1) * W1) x := by
    have ht : HasDerivAt Real.tanh (deriv Real.tanh (W1 * x + b1)) (W1 * x + b1) :=
      ((contDiff_tanh.differentiable one_ne_zero) (W1 * x + b1)).hasDerivAt
    exact ht.comp x hlin
  have hmid : HasDerivAt (fun t : ℝ ↦ ε * t + δ * (Wtilde1 * Real.tanh (W1 * t + b1) + btilde1))
      (ε + δ * (Wtilde1 * (deriv Real.tanh (W1 * x + b1) * W1))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ε * t) ε x := by
      convert (hasDerivAt_id' x).const_mul ε using 1
      simp
    have h2 : HasDerivAt (fun t : ℝ ↦ δ * (Wtilde1 * Real.tanh (W1 * t + b1) + btilde1))
        (δ * (Wtilde1 * (deriv Real.tanh (W1 * x + b1) * W1))) x :=
      ((htanh.const_mul Wtilde1).add_const btilde1).const_mul δ
    convert h1.add h2 using 1
  have hfull := (((hmid.const_mul Wtilde2).add_const btilde2).deriv)
  convert hfull using 1
  ring

/-- Channel-ratio factored derivative formula for `oneLayerTanhResNet` when `δ ≠ 0`. -/
theorem deriv_oneLayerTanhResNet_alpha (ε : ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 x : ℝ) :
    deriv (fun t : ℝ ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval (fun _ ↦ t) 0) x =
      Wtilde2 * δ * (1 / (δ / ε) + Wtilde1 * deriv Real.tanh (W1 * x + b1) * W1) := by
  rw [deriv_oneLayerTanhResNet, one_div_div]
  field_simp [hδ]

/-- Limiting case `α = 0, δ = 0`: `oneLayerTanhResNet` reduces to the affine map
`x ↦ W̃₂ ε x₀ + b̃₂`, its second derivative vanishes identically (no non-degenerate critical
points), and either `W̃₂ ε ≠ 0` (no critical points) or `W̃₂ ε = 0` (constant map, every point
degenerate). -/
theorem oneLayerTanhResNet_delta_zero (ε Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (∀ x : Fin 1 → ℝ,
      (oneLayerTanhResNet ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval x 0 =
        Wtilde2 * (ε * x 0) + btilde2) ∧
    (∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (oneLayerTanhResNet ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x =
          fun _ ↦ Wtilde2 * ε) ∧
    (∀ t : ℝ, deriv (deriv (fun s : ℝ ↦
      (oneLayerTanhResNet ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval (fun _ ↦ s) 0)) t =
        0) ∧
    (∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (oneLayerTanhResNet ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x = 0 ↔
          Wtilde2 * ε = 0) := by
  let cnet := oneLayerTanhResNet ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2
  have heval : ∀ x : Fin 1 → ℝ, cnet.eval x 0 = Wtilde2 * (ε * x 0) + btilde2 := fun x ↦ by
    simpa [cnet] using oneLayerTanhResNet_eval ε 0 Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 x
  have hgrad : ∀ x : Fin 1 → ℝ, inputGrad (fun y ↦ cnet.eval y 0) x = fun _ ↦ Wtilde2 * ε := by
    intro x
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [inputGrad_fin_one_apply, deriv_oneLayerTanhResNet]
    ring
  have hd2 : ∀ t : ℝ,
      deriv (deriv (fun s : ℝ ↦ cnet.eval (fun _ ↦ s) 0)) t = 0 := fun t ↦ by
    have hfn : deriv (fun s : ℝ ↦ cnet.eval (fun _ ↦ s) 0) = fun _ : ℝ ↦ Wtilde2 * ε := by
      ext s
      rw [deriv_oneLayerTanhResNet]
      ring
    rw [hfn, deriv_const']
  have hiff : ∀ x : Fin 1 → ℝ, inputGrad (fun y ↦ cnet.eval y 0) x = 0 ↔ Wtilde2 * ε = 0 := by
    intro x
    rw [hgrad x]
    exact ⟨fun h ↦ congr_fun h 0, fun h ↦ funext fun _ ↦ h⟩
  exact ⟨heval, hgrad, hd2, hiff⟩

/-- Limiting case `α = ∞, ε = 0`: `oneLayerTanhResNet` reduces to a 1-hidden-layer MLP (belonging
to `nonAugmentedMlpClass 1 δ 1 1` when `0 < δ`), has derivative `W̃₂ δ W̃₁ tanh'(W₁ x + b₁) W₁`, and
has a critical point iff `W̃₂ δ W̃₁ W₁ = 0` (in which case the map is constant and every critical
point is degenerate). -/
theorem oneLayerTanhResNet_eps_zero (δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 : ℝ) :
    (∀ x : Fin 1 → ℝ,
      (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval x 0 =
        Wtilde2 * (δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1)) + btilde2) ∧
    (∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x =
          fun _ ↦ Wtilde2 * δ * Wtilde1 * deriv Real.tanh (W1 * x 0 + b1) * W1) ∧
    (∀ x : Fin 1 → ℝ,
      (inputGrad (fun y ↦
        (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x = 0 ↔
          Wtilde2 * δ * Wtilde1 * W1 = 0)) ∧
    (∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x = 0 →
          deriv (deriv (fun s : ℝ ↦
            (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval (fun _ ↦ s) 0))
            (x 0) = 0) ∧
    (0 < δ → (oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval ∈
      nonAugmentedMlpClass 1 δ 1 1) := by
  let cnet := oneLayerTanhResNet 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2
  have heval : ∀ x : Fin 1 → ℝ, cnet.eval x 0 =
      Wtilde2 * (δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1)) + btilde2 := fun x ↦ by
    simpa [cnet] using oneLayerTanhResNet_eval 0 δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 x
  have hgrad : ∀ x : Fin 1 → ℝ, inputGrad (fun y ↦ cnet.eval y 0) x =
      fun _ ↦ Wtilde2 * δ * Wtilde1 * deriv Real.tanh (W1 * x 0 + b1) * W1 := by
    intro x
    ext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [inputGrad_fin_one_apply, deriv_oneLayerTanhResNet]
    ring
  have hiff : ∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦ cnet.eval y 0) x = 0 ↔ Wtilde2 * δ * Wtilde1 * W1 = 0 := by
    intro x
    rw [hgrad x]
    have hpos : deriv Real.tanh (W1 * x 0 + b1) ≠ 0 := (deriv_tanh_pos _).ne'
    constructor
    · intro h
      have h0 : Wtilde2 * δ * Wtilde1 * deriv Real.tanh (W1 * x 0 + b1) * W1 = 0 := congr_fun h 0
      have h0' : (Wtilde2 * δ * Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) = 0 := by
        linarith
      exact (mul_eq_zero.mp h0').resolve_right hpos
    · intro h
      ext _
      calc Wtilde2 * δ * Wtilde1 * deriv Real.tanh (W1 * x 0 + b1) * W1
        _ = (Wtilde2 * δ * Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) := by ring
        _ = 0 := by rw [h, zero_mul]
  have hd2 : ∀ x : Fin 1 → ℝ, inputGrad (fun y ↦ cnet.eval y 0) x = 0 →
      deriv (deriv (fun s : ℝ ↦ cnet.eval (fun _ ↦ s) 0)) (x 0) = 0 := by
    intro x hx
    have hW0 : Wtilde2 * δ * Wtilde1 * W1 = 0 := (hiff x).mp hx
    have hfn : deriv (fun s : ℝ ↦ cnet.eval (fun _ ↦ s) 0) = fun _ : ℝ ↦ 0 := by
      ext s
      rw [deriv_oneLayerTanhResNet]
      calc Wtilde2 * (0 + δ * Wtilde1 * deriv Real.tanh (W1 * s + b1) * W1)
        _ = (Wtilde2 * δ * Wtilde1 * W1) * deriv Real.tanh (W1 * s + b1) := by ring
        _ = 0 := by rw [hW0, zero_mul]
    rw [hfn, deriv_const']
  refine ⟨heval, hgrad, hiff, hd2, fun hδ ↦ ?_⟩
  let mkL (a c : ℕ) (w wt b bt : ℝ) : CanonicalLayer a 1 c :=
    { W := fun _ _ ↦ w, Wtilde := fun _ _ ↦ wt, b := fun _ ↦ b, btilde := fun _ ↦ bt }
  let mlp : MLPArch 1 1 1 :=
    { stepParam := δ
      hiddenWidth := fun _ ↦ 1
      interDim := fun _ ↦ 1
      act := Fin.cases id (Fin.cases Real.tanh (fun _ ↦ id))
      layerParams := Fin.cases (mkL _ _ 1 δ⁻¹ 0 0) (Fin.cases (mkL _ _ W1 Wtilde1 b1 btilde1)
        (fun _ ↦ mkL _ _ 1 (δ⁻¹ * Wtilde2) 0 (δ⁻¹ * btilde2))) }
  refine ⟨1, mlp, ?_, rfl, ?_, ?_⟩
  · rw [MLPArch.isNonAugmented_iff]
    intro l
    cases l using Fin.cases with
    | zero =>
      change mlp.hiddenWidth 0 ≤ mlp.interDim 0 ∧ mlp.interDim 0 ≤ inDim 1 mlp.hiddenWidth 0
      rw [inDim_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ l =>
      cases l using Fin.cases with
      | zero =>
        change outDim 1 mlp.hiddenWidth (1 : Fin 2).castSucc ≤ mlp.interDim 1 ∧
          mlp.interDim 1 ≤ inDim 1 mlp.hiddenWidth (0 : Fin 2).succ
        rw [outDim_castSucc, inDim_succ]
        exact ⟨le_rfl, le_rfl⟩
      | succ l =>
        obtain rfl : l = 0 := Fin.eq_zero l
        change outDim 1 mlp.hiddenWidth (Fin.last 2) ≤ mlp.interDim 2 ∧
          mlp.interDim 2 ≤ inDim 1 mlp.hiddenWidth (1 : Fin 2).succ
        rw [outDim_last, inDim_succ]
        exact ⟨le_rfl, le_rfl⟩
  · rw [MLPArch.isRegular_def]
    intro l
    cases l using Fin.cases with
    | zero => exact contDiff_id
    | succ l =>
      cases l using Fin.cases with
      | zero => exact contDiff_tanh
      | succ l => exact contDiff_id
  · ext x i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [MLPArch.eval_def, FNNArch.eval_def, heval x, NeuralNetwork.castVec_apply]
    have hdim0 : outDim 1 mlp.toFNNArch.hiddenWidth 0 = 1 := by
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, outDim_castSucc,
        MLPArch.toFNNArch_hiddenWidth]
    have hdim1 : outDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ = 1 := by
      rw [show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, outDim_castSucc,
        MLPArch.toFNNArch_hiddenWidth]
    have hdim2 : outDim 1 mlp.toFNNArch.hiddenWidth (Fin.last (1 + 1)) = 1 := outDim_last _ _
    have hst0 : ∀ j : Fin (outDim 1 mlp.toFNNArch.hiddenWidth 0),
        mlp.toFNNArch.stateAt 0 x j = x 0 := fun j ↦ by
      have hin0 : inDim 1 mlp.toFNNArch.hiddenWidth 0 = 1 := inDim_zero _ _
      have h0 : mlp.toFNNArch.stateAt 0 x j =
          δ * (mkL (inDim 1 mlp.toFNNArch.hiddenWidth 0) (outDim 1 mlp.toFNNArch.hiddenWidth 0)
            1 δ⁻¹ 0 0).eval id (NeuralNetwork.castVec hin0 x) j := by
        rw [FNNArch.stateAt_zero, MLPArch.toFNNArch_stepParam, Pi.smul_apply, smul_eq_mul]
        exact congrArg (fun v ↦ δ * v j)
          (mlp.toFNNArch_layerFunc_params 0 (NeuralNetwork.castVec hin0 x))
      rw [h0, canonicalLayer_mk_const_eval hin0 hdim0 _ _ _ _ _ _ (Fin.cast hin0.symm 0) j,
        NeuralNetwork.castVec_apply, Fin.eq_zero (Fin.cast _ _), id_eq]
      field_simp [hδ.ne']
      ring
    have hst1 : ∀ j : Fin (outDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ),
        mlp.toFNNArch.stateAt (0 : Fin 2).succ x j =
          δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1) := fun j ↦ by
      have hin1 : inDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ = 1 := inDim_succ _ _ _
      let z0 : Fin (inDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ) → ℝ :=
        NeuralNetwork.castVec (inDim_succ_eq_outDim_castSucc 1 1 mlp.toFNNArch.hiddenWidth 0)
          (mlp.toFNNArch.stateAt 0 x)
      have h1 : mlp.toFNNArch.stateAt (0 : Fin 2).succ x j =
          δ * (mkL (inDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ)
            (outDim 1 mlp.toFNNArch.hiddenWidth (0 : Fin 2).succ) W1 Wtilde1 b1 btilde1).eval
            Real.tanh z0 j := by
        rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam, Pi.smul_apply, smul_eq_mul]
        exact congrArg (fun v ↦ δ * v j) (mlp.toFNNArch_layerFunc_params (0 : Fin 2).succ z0)
      rw [h1, canonicalLayer_mk_const_eval hin1 hdim1 _ _ _ _ _ _ (Fin.cast hin1.symm 0) j]
      dsimp only [z0]
      rw [NeuralNetwork.castVec_apply, hst0 _]
    have hst2 : ∀ j : Fin (outDim 1 mlp.toFNNArch.hiddenWidth (Fin.last (1 + 1))),
        mlp.toFNNArch.stateAt (Fin.last (1 + 1)) x j =
          Wtilde2 * (δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1)) + btilde2 := fun j ↦ by
      have hin2 : inDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).succ = 1 := inDim_succ _ _ _
      let z1 : Fin (inDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).succ) → ℝ :=
        NeuralNetwork.castVec
          (inDim_succ_eq_outDim_castSucc 1 1 mlp.toFNNArch.hiddenWidth (Fin.last 1))
          (mlp.toFNNArch.stateAt (Fin.last 1).castSucc x)
      have h2 : mlp.toFNNArch.stateAt (Fin.last 1).succ x j =
          δ * (mkL (inDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).succ)
            (outDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).succ)
            1 (δ⁻¹ * Wtilde2) 0 (δ⁻¹ * btilde2)).eval id z1 j := by
        rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam, Pi.smul_apply, smul_eq_mul]
        exact congrArg (fun v ↦ δ * v j) (mlp.toFNNArch_layerFunc_params (Fin.last 1).succ z1)
      have hdim2' : outDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).succ = 1 := hdim2
      change mlp.toFNNArch.stateAt (Fin.last 1).succ x j = _
      rw [h2, canonicalLayer_mk_const_eval hin2 hdim2' _ _ _ _ _ _ (Fin.cast hin2.symm 0) j, id_eq]
      have hst1' : ∀ k : Fin (outDim 1 mlp.toFNNArch.hiddenWidth (Fin.last 1).castSucc),
          mlp.toFNNArch.stateAt (Fin.last 1).castSucc x k =
            δ * (Wtilde1 * Real.tanh (W1 * x 0 + b1) + btilde1) := hst1
      dsimp only [z1]
      rw [NeuralNetwork.castVec_apply, hst1' _]
      field_simp [hδ.ne']
      ring
    rw [hst2]

/-- Direct characterization of non-critical points for `oneLayerTanhResNet` when `ε, δ > 0` and
`W̃₂, W̃₁, W₁ ≠ 0`. -/
theorem inputGrad_oneLayerTanhResNet_ne_zero_iff {ε δ Wtilde2 Wtilde1 W1 : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hW2 : Wtilde2 ≠ 0) (hW1t : Wtilde1 ≠ 0) (hW1 : W1 ≠ 0)
    (b1 btilde1 btilde2 : ℝ) (x : Fin 1 → ℝ) :
    inputGrad (fun y ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x ≠ 0 ↔
      δ / ε ≠ 1 / (-(Wtilde1 * W1 * deriv Real.tanh (W1 * x 0 + b1))) := by
  have hgrad0 : inputGrad (fun y ↦
        (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x ≠ 0 ↔
      inputGrad (fun y ↦
        (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x 0 ≠ 0 :=
    ⟨fun h h0 ↦ h (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact h0),
      fun h0 h ↦ h0 (congr_fun h 0)⟩
  rw [hgrad0, inputGrad_fin_one_apply, deriv_oneLayerTanhResNet_alpha ε hδ.ne']
  have hd_pos : 0 < deriv Real.tanh (W1 * x 0 + b1) := deriv_tanh_pos _
  have hden : -(Wtilde1 * W1 * deriv Real.tanh (W1 * x 0 + b1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hW1t hW1) hd_pos.ne')
  have hW2δ : Wtilde2 * δ ≠ 0 := mul_ne_zero hW2 hδ.ne'
  rw [not_iff_not, mul_eq_zero, or_iff_right hW2δ]
  constructor <;> intro h <;> { field_simp [hε.ne', hδ.ne', hden] at h ⊢; linarith }

/-- Small-ratio critical-point exclusion (`Θ^{α ≪ 1}`): if `0 < ε`, `0 < δ`, `W̃₂ ≠ 0`, and
`W̃₁ W₁ > -ε / δ`, then `oneLayerTanhResNet` has no critical points anywhere on `ℝ`. -/
theorem oneLayerTanhResNet_no_crit_alpha_small {ε δ Wtilde2 Wtilde1 W1 : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hW2 : Wtilde2 ≠ 0) (hparam : -(ε / δ) < Wtilde1 * W1)
    (b1 btilde1 btilde2 : ℝ) :
    ∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x ≠ 0 := by
  intro x hzero
  have h0 : inputGrad (fun y ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x 0 = 0 :=
    congr_fun hzero 0
  rw [inputGrad_fin_one_apply, deriv_oneLayerTanhResNet] at h0
  have hfac : ε + δ * Wtilde1 * deriv Real.tanh (W1 * x 0 + b1) * W1 = 0 :=
    (mul_eq_zero.mp h0).resolve_left hW2
  have hd_pos : 0 < deriv Real.tanh (W1 * x 0 + b1) := deriv_tanh_pos _
  have hd_le : deriv Real.tanh (W1 * x 0 + b1) ≤ 1 := by
    have h1 := deriv_tanh_le_one (W1 * x 0 + b1)
    rwa [Real.norm_eq_abs, abs_of_pos hd_pos] at h1
  rcases le_or_gt 0 (Wtilde1 * W1) with hnn | hneg
  · have hpos : 0 < ε + δ * (Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) := by
      have : 0 ≤ δ * (Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) := by positivity
      linarith
    linarith
  · have hpos_neg : 0 < -(Wtilde1 * W1) := neg_pos.mpr hneg
    have hmul_le : -(Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) ≤ -(Wtilde1 * W1) :=
      mul_le_of_le_one_right hpos_neg.le hd_le
    have hlt_eps_div : -(Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1) < ε / δ :=
      hmul_le.trans_lt (by linarith)
    have hlt_eps : δ * (-(Wtilde1 * W1) * deriv Real.tanh (W1 * x 0 + b1)) < ε := by
      have h1 := mul_lt_mul_of_pos_left hlt_eps_div hδ
      rwa [mul_div_cancel₀ _ hδ.ne'] at h1
    linarith

/-- Large-ratio critical-point exclusion (`Θ^{α ≫ 1}`): if `0 < ε`, `0 < δ`, `W̃₂ ≠ 0`,
`|W₁| ≤ ω_∞`, `|b₁| ≤ β_∞`, and either `W̃₁ W₁ < -(1 / (α · tanh'(ω_∞ + β_∞)))` or `0 < W̃₁ W₁`,
then `oneLayerTanhResNet` has no critical points on `(-1, 1)` (connecting directly to
`canonical_resnet_no_critical_points_alpha_large` on the negative branch). -/
theorem oneLayerTanhResNet_no_crit_alpha_large {ε δ Wtilde2 Wtilde1 W1 b1 ωInf βInf : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hW2 : Wtilde2 ≠ 0)
    (hW1_bdd : |W1| ≤ ωInf) (hb1_bdd : |b1| ≤ βInf)
    (hbranch : Wtilde1 * W1 < -(1 / ((δ / ε) * deriv Real.tanh (ωInf + βInf))) ∨
      0 < Wtilde1 * W1)
    (btilde1 btilde2 : ℝ) :
    ∀ x : Fin 1 → ℝ, x 0 ∈ Set.Ioo (-1 : ℝ) 1 →
      inputGrad (fun y ↦
        (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0) x ≠ 0 := by
  rcases hbranch with hneg | hpos
  · let cnet := oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2
    let X : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (-1 : ℝ) 1
    let k_σ : ℝ := deriv Real.tanh (ωInf + βInf)
    let ν_min : ℝ := |Wtilde1 * W1|
    have hk_pos : 0 < k_σ := deriv_tanh_pos _
    have hα_pos : 0 < δ / ε := div_pos hδ hε
    have hW1tW1_neg : Wtilde1 * W1 < 0 :=
      hneg.trans (neg_lt_zero.mpr (one_div_pos.mpr (mul_pos hα_pos hk_pos)))
    have hν_pos : 0 < ν_min := abs_pos.mpr hW1tW1_neg.ne
    have hk_act : ∀ x ∈ X, ∀ (l : Fin 1) (i : Fin (cnet.interDim l)),
        k_σ ≤ |deriv (cnet.act l)
          ((cnet.layerParams l).preAct (cnet.toResNetArch.hiddenAt l.castSucc x) i)| := by
      intro x hx l i
      obtain rfl : l = 0 := Fin.eq_zero l
      have hi0 : (i : ℕ) = 0 := by
        have hdim : cnet.interDim 0 = 1 := oneLayerTanhResNet_interDim _ _ _ _ _ _ _ _ 0
        exact Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt hdim)
      have hx0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1 := hx 0 (Set.mem_univ 0)
      have hx_abs : |x 0| ≤ 1 := (abs_lt.mpr hx0).le
      have hpre_eq : (cnet.layerParams 0).preAct
          (cnet.toResNetArch.hiddenAt (0 : Fin 1).castSucc x) i = W1 * x 0 + b1 := by
        rw [show (0 : Fin 1).castSucc = 0 from rfl, ResNetArch.hiddenAt_zero,
          CanonicalResNetArch.toResNetArch_inputMap, CanonicalLayer.preAct_apply]
        dsimp only [cnet, oneLayerTanhResNet] at i ⊢
        have hi : i = 0 := Fin.ext hi0
        subst hi
        simp [Matrix.mulVec, dotProduct]
      have hpre_bdd : |W1 * x 0 + b1| ≤ ωInf + βInf := by
        calc |W1 * x 0 + b1| ≤ |W1 * x 0| + |b1| := abs_add_le _ _
          _ = |W1| * |x 0| + |b1| := by rw [abs_mul]
          _ ≤ ωInf * 1 + βInf :=
              add_le_add
                (mul_le_mul hW1_bdd hx_abs (abs_nonneg _) (le_trans (abs_nonneg _) hW1_bdd))
                hb1_bdd
          _ = ωInf + βInf := by ring
      have hd := tanhDeriv_ge_of_abs_le hpre_bdd
      rw [hpre_eq, oneLayerTanhResNet_act, abs_of_pos (deriv_tanh_pos _)]
      exact hd
    have hW_sing : ∀ l : Fin 1,
        ν_min ≤ sigmaMin ((cnet.layerParams l).W * (cnet.layerParams l).Wtilde) := by
      intro l
      obtain rfl : l = 0 := Fin.eq_zero l
      change ν_min ≤ sigmaMin ((!![W1] : Matrix (Fin 1) (Fin 1) ℝ) * !![Wtilde1])
      have hprod : (!![W1] : Matrix (Fin 1) (Fin 1) ℝ) * !![Wtilde1] = !![W1 * Wtilde1] := by
        ext i j
        obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [Matrix.mul_apply, Fin.sum_univ_one]
        simp
      rw [hprod, sigmaMin_singleton, mul_comm W1 Wtilde1]
    have hα_gt : 1 / (ν_min * k_σ) < cnet.toResNetArch.channelRatio := by
      have hν_eq : ν_min = -(Wtilde1 * W1) := abs_of_neg hW1tW1_neg
      have hneg_lt : 1 / ((δ / ε) * k_σ) < -(Wtilde1 * W1) := by linarith
      have hmul_gt : 1 < (δ / ε) * (ν_min * k_σ) := by
        rw [hν_eq]
        have h1 := mul_lt_mul_of_pos_left hneg_lt (mul_pos hα_pos hk_pos)
        rw [mul_one_div_cancel (mul_pos hα_pos hk_pos).ne'] at h1
        linarith
      rw [CanonicalResNetArch.toResNetArch_channelRatio, oneLayerTanhResNet_resParam,
        oneLayerTanhResNet_skipParam]
      exact (div_lt_iff₀ (mul_pos hν_pos hk_pos)).mpr (by linarith)
    have hmain := canonical_resnet_no_critical_points_alpha_large
      (oneLayerTanhResNet_isWellFormed 1 hε hδ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2)
      (oneLayerTanhResNet_hasNonSingularIO ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 hW2)
      hk_pos hν_pos hk_act hW_sing hα_gt
    intro x hx0
    exact hmain x fun i _ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact hx0
  · intro x _
    exact oneLayerTanhResNet_no_crit_alpha_small hε hδ hW2 (by linarith [div_pos hε hδ])
      b1 btilde1 btilde2 x

/-- Critical-point construction at `α = 1` (`δ = ε`): when `W̃₁ ≠ 0`, choosing
`W₁ = -1 / W̃₁` and `b₁ = -W₁ x₀` produces an exact critical point at `x₀`. -/
theorem oneLayerTanhResNet_exists_crit_alpha_one
    (ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2 x₀ : ℝ)
    (hα : δ = ε) (hW1t : Wtilde1 ≠ 0) (hW1 : W1 = -1 / Wtilde1) (hb1 : b1 = -W1 * x₀) :
    inputGrad (fun y ↦
      (oneLayerTanhResNet ε δ Wtilde2 Wtilde1 W1 b1 btilde1 btilde2).eval y 0)
      (fun _ ↦ x₀) = 0 := by
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rw [inputGrad_fin_one_apply, deriv_oneLayerTanhResNet, Pi.zero_apply]
  have hpre : W1 * x₀ + b1 = 0 := by rw [hb1]; ring
  rw [hpre, deriv_tanh, Real.cosh_zero, one_pow, div_one, hα, hW1]
  field_simp [hW1t]
  ring

/-- Uniform bound `ω tanh'(ω + β) < 1` for all `ω ≥ 0` and `β ≥ 0` (using
`cosh(ω)^2 = 1 + sinh(ω)^2 ≥ 1 + ω^2 > ω`), showing why the `α ≫ 1` criterion
`1 / (ν_min * k_σ) < 1` in `canonical_resnet_no_critical_points_alpha_large` never triggers for
`α = 1, W̃₁ = 1, b̃₁ = 0`. -/
theorem omega_mul_tanhDeriv_lt_one {ω β : ℝ} (hω : 0 ≤ ω) (hβ : 0 ≤ β) :
    ω * deriv Real.tanh (ω + β) < 1 := by
  rw [deriv_tanh]
  have hω_le : |ω| ≤ |ω + β| := by
    rw [abs_of_nonneg hω, abs_of_nonneg (add_nonneg hω hβ)]
    linarith
  have hcosh_le : Real.cosh ω ≤ Real.cosh (ω + β) := Real.cosh_le_cosh.mpr hω_le
  have hsinh : ω ≤ Real.sinh ω := Real.self_le_sinh_iff.mpr hω
  have hcosh_sq : ω < Real.cosh ω ^ 2 := by
    have hsq : ω ^ 2 ≤ Real.sinh ω ^ 2 := by nlinarith
    have hid : Real.cosh ω ^ 2 - Real.sinh ω ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ω
    have hpoly : ω < ω ^ 2 + 1 := by nlinarith [sq_nonneg (ω - 1 / 2)]
    linarith
  have hdenom_pos : 0 < Real.cosh (ω + β) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
  have hlt_sq : ω < Real.cosh (ω + β) ^ 2 := by
    have hsq_le : Real.cosh ω ^ 2 ≤ Real.cosh (ω + β) ^ 2 := by
      nlinarith [Real.cosh_pos ω, Real.cosh_pos (ω + β)]
    linarith
  calc ω * (1 / Real.cosh (ω + β) ^ 2) = ω / Real.cosh (ω + β) ^ 2 := by ring
    _ < 1 := (div_lt_one hdenom_pos).mpr hlt_sq

/-- Explicit non-triggering corollary at `α = 1, W̃₁ = 1, b̃₁ = 0`: whenever `0 < ν_min ≤ ω_∞` and
`0 ≤ β_∞`, `¬ (1 / (ν_min * deriv Real.tanh (ω_∞ + β_∞)) < 1)`. -/
theorem oneLayerTanhResNet_alpha_one_threshold_unattainable {ν_min ωInf βInf : ℝ}
    (hν : 0 < ν_min) (hν_le : ν_min ≤ ωInf) (hβ : 0 ≤ βInf) :
    ¬ (1 / (ν_min * deriv Real.tanh (ωInf + βInf)) < 1) := by
  have hk_pos : 0 < deriv Real.tanh (ωInf + βInf) := deriv_tanh_pos _
  have hmul : ν_min * deriv Real.tanh (ωInf + βInf) < 1 := by
    calc ν_min * deriv Real.tanh (ωInf + βInf)
      _ ≤ ωInf * deriv Real.tanh (ωInf + βInf) :=
          mul_le_mul_of_nonneg_right hν_le hk_pos.le
      _ < 1 := omega_mul_tanhDeriv_lt_one (hν.le.trans hν_le) hβ
  rw [not_lt, one_le_div (mul_pos hν hk_pos)]
  exact hmul.le

/-! ### Section 5.1.2–5.1.3: Multi-Layer and Two-Layer 1D `tanh` ResNets -/

/-- Canonical multi-layer 1D `tanh` ResNet of depth `L` with outer nonlinearities
`h_l = ε h_{l-1} + δ tanh(W_l h_{l-1} + b_l)` and affine output `W̃_{L+1} h_L + b̃_{L+1}`. -/
noncomputable def multiLayerTanhResNet1D (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) : CanonicalResNetArch 1 1 1 L where
  skipParam := ε
  resParam := δ
  interDim _ := 1
  inputMap := id
  outputMap := fun y _ ↦ WtildeOut * y 0 + btildeOut
  act _ := Real.tanh
  layerParams l := CanonicalLayer.mk !![W l] !![1] (fun _ ↦ b l) 0

lemma multiLayerTanhResNet1D_def (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut =
      { skipParam := ε
        resParam := δ
        interDim := fun _ ↦ 1
        inputMap := id
        outputMap := fun y _ ↦ WtildeOut * y 0 + btildeOut
        act := fun _ ↦ Real.tanh
        layerParams := fun l ↦ CanonicalLayer.mk !![W l] !![1] (fun _ ↦ b l) 0 } := rfl

@[simp, grind =] lemma multiLayerTanhResNet1D_skipParam (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).skipParam = ε := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_resParam (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).resParam = δ := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_interDim (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) (l : Fin L) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).interDim l = 1 := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_inputMap (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).inputMap = id := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_outputMap (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).outputMap =
      fun y _ ↦ WtildeOut * y 0 + btildeOut := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_act (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) (l : Fin L) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).act l = Real.tanh := rfl
@[simp, grind =] lemma multiLayerTanhResNet1D_layerParams (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) (l : Fin L) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).layerParams l =
      CanonicalLayer.mk !![W l] !![1] (fun _ ↦ b l) 0 := rfl

lemma multiLayerTanhResNet1D_isRegular (k : ℕ) (ε δ : ℝ) {L : ℕ} (W b : Fin L → ℝ)
    (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).IsRegular k := by
  rw [CanonicalResNetArch.isRegular_def]
  refine ⟨contDiff_id, contDiff_pi.mpr fun _ ↦ ?_, fun _ ↦ contDiff_tanh⟩
  exact (contDiff_const.mul (contDiff_apply ℝ _ 0)).add contDiff_const

lemma multiLayerTanhResNet1D_isWellFormed (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {L : ℕ} (W b : Fin L → ℝ) (WtildeOut btildeOut : ℝ) :
    (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).IsWellFormed k := by
  rw [CanonicalResNetArch.isWellFormed_def]
  exact ⟨hε, hδ, one_pos, multiLayerTanhResNet1D_isRegular k ε δ W b WtildeOut btildeOut⟩

private lemma multiLayerTanhResNet1D_layerStepJacobian_entry (ε δ : ℝ) {L : ℕ}
    (W b : Fin L → ℝ) (WtildeOut btildeOut : ℝ) (l : Fin L) (h : Fin 1 → ℝ) :
    ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.layerStepJacobian l h) 0 0 =
      ε + δ * W l * deriv Real.tanh (W l * h 0 + b l) := by
  rw [ResNetArch.layerStepJacobian_def, CanonicalResNetArch.toResNetArch_skipParam,
    CanonicalResNetArch.toResNetArch_resParam,
    jacobianMatrix_canonicalResNet_resFunc (multiLayerTanhResNet1D_isRegular 1 ε δ W b WtildeOut
      btildeOut) l h]
  let A : Matrix (Fin 1) (Fin 1) ℝ :=
    !![1] * Matrix.diagonal (fun i : Fin 1 ↦ deriv Real.tanh
      ((CanonicalLayer.mk !![W l] !![1] (fun _ ↦ b l) 0).preAct h i)) * !![W l]
  change (ε • (1 : Matrix (Fin 1) (Fin 1) ℝ) + δ • A) 0 0 = _
  dsimp only [A]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, smul_eq_mul, mul_one,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.diagonal_apply_eq, CanonicalLayer.preAct_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, one_mul, Matrix.mulVec, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  ring

private lemma multiLayerTanhResNet1D_hiddenChainJacobianUpTo_zero_iff (ε δ : ℝ) {L : ℕ}
    (W b : Fin L → ℝ) (WtildeOut btildeOut : ℝ) (x : Fin 1 → ℝ) (m : Fin (L + 1)) :
    ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenChainJacobianUpTo
        x m) 0 0 = 0 ↔
      ∃ l : Fin L, (l : ℕ) < (m : ℕ) ∧
        ε + δ * W l * deriv Real.tanh (W l *
          ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenAt
            l.castSucc x 0) + b l) = 0 := by
  induction m using Fin.induction with
  | zero =>
    rw [ResNetArch.hiddenChainJacobianUpTo_zero]
    simp
  | succ j ih =>
    rw [ResNetArch.hiddenChainJacobianUpTo_succ]
    have hmul :
        ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.layerStepJacobian j
            ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenAt
              j.castSucc x) *
          (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenChainJacobianUpTo
            x j.castSucc) 0 0 =
        ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.layerStepJacobian j
            ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenAt
              j.castSucc x)) 0 0 *
          ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenChainJacobianUpTo
            x j.castSucc) 0 0 := by
      simp [Matrix.mul_apply]
    rw [hmul, mul_eq_zero, multiLayerTanhResNet1D_layerStepJacobian_entry, ih]
    constructor
    · rintro (hj | ⟨l, hl_lt, hl_eq⟩)
      · exact ⟨j, Nat.lt_succ_self (j : ℕ), hj⟩
      · exact ⟨l, Nat.lt_succ_of_lt hl_lt, hl_eq⟩
    · rintro ⟨l, hl_lt, hl_eq⟩
      have hl_lt' : (l : ℕ) < (j : ℕ) + 1 := by
        rw [← Fin.val_succ]
        exact hl_lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl_lt' with hlt | heq
      · exact Or.inr ⟨l, hlt, hl_eq⟩
      · have hlj : l = j := Fin.ext heq
        subst hlj
        exact Or.inl hl_eq

private lemma layer_crit_eq_iff_arcosh {ε δ Wl bl hl : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ε + δ * Wl * deriv Real.tanh (Wl * hl + bl) = 0 ↔
      Wl ≤ -(ε / δ) ∧
        (bl = Real.arcosh (Real.sqrt (-(δ / ε * Wl))) - Wl * hl ∨
          bl = -Real.arcosh (Real.sqrt (-(δ / ε * Wl))) - Wl * hl) := by
  let a : ℝ := Wl * hl + bl
  rw [deriv_tanh]
  have hc_pos : 0 < Real.cosh a := Real.cosh_pos a
  have hc_sq_pos : 0 < Real.cosh a ^ 2 := sq_pos_of_pos hc_pos
  constructor
  · intro hzero
    have hsq : Real.cosh a ^ 2 = -(δ / ε * Wl) := by
      field_simp [hε.ne', hc_sq_pos.ne'] at hzero ⊢
      linarith
    have h1_le_sq : 1 ≤ -(δ / ε * Wl) := by
      rw [← hsq]
      nlinarith [Real.one_le_cosh a]
    have hW_le : Wl ≤ -(ε / δ) := by
      have h1 := mul_le_mul_of_nonneg_left h1_le_sq (div_pos hε hδ).le
      have halg : (ε / δ) * (-(δ / ε * Wl)) = -Wl := by field_simp [hε.ne', hδ.ne']
      linarith
    have hc_eq : Real.cosh a = Real.sqrt (-(δ / ε * Wl)) := by
      rw [← hsq, Real.sqrt_sq hc_pos.le]
    have habs : |a| = Real.arcosh (Real.sqrt (-(δ / ε * Wl))) := by
      rw [← hc_eq, ← Real.cosh_abs a, Real.arcosh_cosh (abs_nonneg a)]
    refine ⟨hW_le, ?_⟩
    rcases abs_eq (Real.arcosh_nonneg (by
        rw [← hc_eq]; exact Real.one_le_cosh a)) |>.mp habs with ha | ha
    · exact Or.inl (by dsimp only [a] at ha; linarith)
    · exact Or.inr (by dsimp only [a] at ha; linarith)
  · rintro ⟨hW_le, hb⟩
    have h1_le_sq : 1 ≤ -(δ / ε * Wl) := by
      have h1 := mul_le_mul_of_nonneg_left (show ε / δ ≤ -Wl by linarith) (div_pos hδ hε).le
      have halg : (δ / ε) * (ε / δ) = 1 := by field_simp [hε.ne', hδ.ne']
      linarith
    have h1_le_sqrt : 1 ≤ Real.sqrt (-(δ / ε * Wl)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1_le_sq
    have hcosh_eq : Real.cosh (Wl * hl + bl) = Real.sqrt (-(δ / ε * Wl)) := by
      rcases hb with rfl | rfl
      · rw [show Wl * hl + (Real.arcosh (Real.sqrt (-(δ / ε * Wl))) - Wl * hl) =
            Real.arcosh (Real.sqrt (-(δ / ε * Wl))) by ring]
        exact Real.cosh_arcosh h1_le_sqrt
      · rw [show Wl * hl + (-Real.arcosh (Real.sqrt (-(δ / ε * Wl))) - Wl * hl) =
            -Real.arcosh (Real.sqrt (-(δ / ε * Wl))) by ring, Real.cosh_neg]
        exact Real.cosh_arcosh h1_le_sqrt
    have hcosh_sq : Real.cosh (Wl * hl + bl) ^ 2 = -(δ / ε * Wl) := by
      rw [hcosh_eq, Real.sq_sqrt (by linarith)]
    rw [hcosh_sq]
    have hW_ne : Wl ≠ 0 := by linarith [div_pos hε hδ]
    have hnz : -(δ / ε * Wl) ≠ 0 := by linarith
    field_simp [hε.ne', hW_ne, hnz]
    ring

/-- Exact multi-layer critical-point characterization: for `ε, δ > 0` and `W̃_{L+1} ≠ 0`,
an input `x : Fin 1 → ℝ` is a critical point of `multiLayerTanhResNet1D` iff some layer `l`
satisfies `W_l ≤ -ε / δ` and `b_l = ± arcosh(√(-(δ / ε) W_l)) - W_l h_{l-1}(x)`. -/
theorem multiLayerTanhResNet1D_critical_point_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {L : ℕ} (W b : Fin L → ℝ) {WtildeOut : ℝ} (hWout : WtildeOut ≠ 0) (btildeOut : ℝ)
    (x : Fin 1 → ℝ) :
    inputGrad (fun y ↦
      (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).eval y 0) x = 0 ↔
      ∃ l : Fin L, W l ≤ -(ε / δ) ∧
        (b l = Real.arcosh (Real.sqrt (-(δ / ε * W l))) -
            W l * ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenAt
              l.castSucc x 0) ∨
          b l = -Real.arcosh (Real.sqrt (-(δ / ε * W l))) -
            W l * ((multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).toResNetArch.hiddenAt
              l.castSucc x 0)) := by
  let cnet := multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut
  have hreg : cnet.IsRegular 1 :=
    multiLayerTanhResNet1D_isRegular 1 ε δ W b WtildeOut btildeOut
  have hgrad : inputGrad (fun y ↦ cnet.eval y 0) x 0 =
      WtildeOut * (cnet.toResNetArch.hiddenChainJacobian x) 0 0 := by
    rw [CanonicalResNetArch.eval_eq_toResNetArch_eval,
      inputGrad_resnet_eval hreg.toResNetArch x]
    have hjac_in : jacobianMatrix cnet.toResNetArch.inputMap x = 1 := by
      rw [CanonicalResNetArch.toResNetArch_inputMap, multiLayerTanhResNet1D_inputMap]
      exact jacobianMatrix_id x
    have hjac_out : jacobianMatrix cnet.toResNetArch.outputMap
        (cnet.toResNetArch.hiddenAt (Fin.last L) x) = !![WtildeOut] := by
      rw [CanonicalResNetArch.toResNetArch_outputMap, multiLayerTanhResNet1D_outputMap]
      let Lmap : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
        ContinuousLinearMap.pi fun _ ↦ WtildeOut • ContinuousLinearMap.proj 0
      have hfd : HasFDerivAt (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ WtildeOut * z 0 + btildeOut)
          Lmap (cnet.toResNetArch.hiddenAt (Fin.last L) x) := by
        have hpi : HasFDerivAt (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ WtildeOut * z 0) Lmap
            (cnet.toResNetArch.hiddenAt (Fin.last L) x) := by
          simpa only [Lmap, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using
            (hasFDerivAt_pi.mpr fun _ ↦
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.const_mul
                WtildeOut))
        exact hpi.add_const (fun _ : Fin 1 ↦ btildeOut)
      ext i j
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      rw [jacobianMatrix_apply, hfd.fderiv]
      simp [Lmap]
    rw [hjac_in, hjac_out, Matrix.mul_one]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.of_apply, Matrix.cons_val_zero, mul_one]
  have hzero_iff : inputGrad (fun y ↦ cnet.eval y 0) x = 0 ↔
      (cnet.toResNetArch.hiddenChainJacobian x) 0 0 = 0 := by
    constructor
    · intro h
      have h0 : inputGrad (fun y ↦ cnet.eval y 0) x 0 = 0 := congr_fun h 0
      rw [hgrad, mul_eq_zero] at h0
      exact h0.resolve_left hWout
    · intro h
      ext i
      obtain rfl : i = 0 := Fin.eq_zero i
      rw [hgrad, h, mul_zero]
      rfl
  rw [hzero_iff, ResNetArch.hiddenChainJacobian_def,
    multiLayerTanhResNet1D_hiddenChainJacobianUpTo_zero_iff]
  refine exists_congr fun l ↦ ?_
  have hlt : (l : ℕ) < ((Fin.last L : Fin (L + 1)) : ℕ) := by
    simpa only [Fin.val_last] using l.isLt
  rw [and_iff_right hlt]
  exact layer_crit_eq_iff_arcosh hε hδ

/-- Sufficient condition for absence of critical points: if `-(ε / δ) < W l` for every layer `l`,
then `multiLayerTanhResNet1D` has no critical points anywhere on `ℝ`. -/
theorem multiLayerTanhResNet1D_no_crit_of_gt {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {L : ℕ} (W b : Fin L → ℝ) {WtildeOut : ℝ} (hWout : WtildeOut ≠ 0) (btildeOut : ℝ)
    (hW : ∀ l : Fin L, -(ε / δ) < W l) :
    ∀ x : Fin 1 → ℝ,
      inputGrad (fun y ↦
        (multiLayerTanhResNet1D ε δ W b WtildeOut btildeOut).eval y 0) x ≠ 0 := by
  intro x hx
  obtain ⟨l, hl, _⟩ :=
    (multiLayerTanhResNet1D_critical_point_iff hε hδ W b hWout btildeOut x).mp hx
  exact not_le_of_gt (hW l) hl

/-- Closed-form two-layer 1D `tanh` ResNet evaluation formula, derived via the layer-sum
expansion `resnet_hiddenAt_eq_sum`. -/
theorem twoLayerTanhResNet1D_eval (ε δ W1 W2 b1 b2 Wtilde3 btilde3 : ℝ) (x : Fin 1 → ℝ) :
    (multiLayerTanhResNet1D ε δ ![W1, W2] ![b1, b2] Wtilde3 btilde3).eval x 0 =
      Wtilde3 * (ε ^ 2 * x 0 + ε * δ * Real.tanh (W1 * x 0 + b1) +
        δ * Real.tanh (W2 * (ε * x 0 + δ * Real.tanh (W1 * x 0 + b1)) + b2)) + btilde3 := by
  let cnet := multiLayerTanhResNet1D ε δ ![W1, W2] ![b1, b2] Wtilde3 btilde3
  have hsum := resnet_hiddenAt_eq_sum cnet.toResNetArch (Fin.last 2) x
  have hh0 : cnet.toResNetArch.hiddenAt ⟨0, by omega⟩ x 0 = x 0 := by
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, ResNetArch.hiddenAt_zero,
      CanonicalResNetArch.toResNetArch_inputMap]
    rfl
  have hh1 : cnet.toResNetArch.hiddenAt ⟨1, by omega⟩ x 0 =
      ε * x 0 + δ * Real.tanh (W1 * x 0 + b1) := by
    rw [show (⟨1, by omega⟩ : Fin 3) = (0 : Fin 2).succ from rfl, ResNetArch.hiddenAt_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, ResNetArch.hiddenAt_zero,
      CanonicalResNetArch.toResNetArch_inputMap, CanonicalResNetArch.toResNetArch_skipParam,
      CanonicalResNetArch.toResNetArch_resParam, CanonicalResNetArch.toResNetArch_resFunc_params]
    dsimp only [cnet, multiLayerTanhResNet1D]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      canonicalLayer_fin1_eval]
    simp
  have hlast0 : cnet.toResNetArch.hiddenAt (Fin.last 2) x 0 =
      ε ^ 2 * x 0 + ε * δ * Real.tanh (W1 * x 0 + b1) +
        δ * Real.tanh (W2 * (ε * x 0 + δ * Real.tanh (W1 * x 0 + b1)) + b2) := by
    have h0 := congr_fun hsum 0
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Finset.sum_apply] at h0
    simp only [Fin.val_last] at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, Nat.sub_zero, pow_one, pow_zero,
      Pi.smul_apply, smul_eq_mul, one_mul, CanonicalResNetArch.toResNetArch_skipParam,
      CanonicalResNetArch.toResNetArch_resParam, CanonicalResNetArch.toResNetArch_inputMap,
      CanonicalResNetArch.toResNetArch_resFunc_params] at h0
    have hr0 : (cnet.layerParams ⟨0, by omega⟩).eval (cnet.act ⟨0, by omega⟩)
        (cnet.toResNetArch.hiddenAt ⟨0, by omega⟩ x) 0 = Real.tanh (W1 * x 0 + b1) := by
      have hh0' := hh0
      dsimp only [cnet, multiLayerTanhResNet1D] at hh0' ⊢
      rw [canonicalLayer_fin1_eval, hh0']
      simp [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
    have hr1 : (cnet.layerParams ⟨1, by omega⟩).eval (cnet.act ⟨1, by omega⟩)
        (cnet.toResNetArch.hiddenAt ⟨1, by omega⟩ x) 0 =
        Real.tanh (W2 * (ε * x 0 + δ * Real.tanh (W1 * x 0 + b1)) + b2) := by
      have hh1' := hh1
      dsimp only [cnet, multiLayerTanhResNet1D] at hh1' ⊢
      rw [canonicalLayer_fin1_eval, hh1']
      simp [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
    rw [hr0, hr1, multiLayerTanhResNet1D_skipParam, multiLayerTanhResNet1D_resParam,
      multiLayerTanhResNet1D_inputMap] at h0
    dsimp only [id] at h0
    rw [h0]
    ring
  rw [CanonicalResNetArch.eval_def, ResNetArch.eval_def,
    CanonicalResNetArch.toResNetArch_outputMap, multiLayerTanhResNet1D_outputMap]
  dsimp only
  rw [hlast0]

/-- Concrete `ε = δ = 1` two-layer 1D `tanh` ResNet (`W₁ = -1/2, W₂ = -2, b₁ = 0,
b₂ = arcosh(√2), W̃₃ = 1, b̃₃ = 0`) embedding a unique critical point `0 ∈ (-1, 1)` generated by
the second layer while a second layer-2 critical point lies in `(1, 4)`. -/
theorem twoLayerTanhResNet1D_crit_example :
    let W : Fin 2 → ℝ := ![-1 / 2, -2]
    let b : Fin 2 → ℝ := ![0, Real.arcosh (Real.sqrt 2)]
    let cnet := multiLayerTanhResNet1D 1 1 W b 1 0
    inputGrad (fun y ↦ cnet.eval y 0) (fun _ ↦ 0) = 0 ∧
    (∀ x : Fin 1 → ℝ, x 0 ∈ Set.Ioo (-1 : ℝ) 1 →
      inputGrad (fun y ↦ cnet.eval y 0) x = 0 → x = fun _ ↦ 0) ∧
    (∃ x₂ : Fin 1 → ℝ, 1 < x₂ 0 ∧ inputGrad (fun y ↦ cnet.eval y 0) x₂ = 0) := by
  let W : Fin 2 → ℝ := ![-1 / 2, -2]
  let b : Fin 2 → ℝ := ![0, Real.arcosh (Real.sqrt 2)]
  let cnet := multiLayerTanhResNet1D 1 1 W b 1 0
  let h1 : ℝ → ℝ := fun t ↦ t + Real.tanh ((-1 / 2) * t)
  have hh1_eq : ∀ x : Fin 1 → ℝ,
      cnet.toResNetArch.hiddenAt (1 : Fin 2).castSucc x 0 = h1 (x 0) := fun x ↦ by
    change cnet.toResNetArch.hiddenAt (0 : Fin 2).succ x 0 = h1 (x 0)
    rw [ResNetArch.hiddenAt_succ, show (0 : Fin 2).castSucc = 0 from rfl,
      ResNetArch.hiddenAt_zero, CanonicalResNetArch.toResNetArch_inputMap,
      CanonicalResNetArch.toResNetArch_skipParam, CanonicalResNetArch.toResNetArch_resParam,
      CanonicalResNetArch.toResNetArch_resFunc_params]
    dsimp only [cnet, multiLayerTanhResNet1D]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      canonicalLayer_fin1_eval]
    simp [W, b, h1]
  have h1_0 : h1 0 = 0 := by simp [h1]
  have hsq2 : Real.sqrt (-(1 / 1 * W 1)) = Real.sqrt 2 := by
    have h2 : -(1 / 1 * W 1) = 2 := by norm_num [W]
    rw [h2]
  have h_crit0 : inputGrad (fun y ↦ cnet.eval y 0) (fun _ ↦ 0) = 0 := by
    dsimp only [cnet]
    rw [multiLayerTanhResNet1D_critical_point_iff one_pos one_pos W b one_ne_zero 0 (fun _ ↦ 0)]
    refine ⟨1, by norm_num [W], Or.inl ?_⟩
    rw [hsq2]
    change b 1 = Real.arcosh (Real.sqrt 2) - W 1 * (cnet.toResNetArch.hiddenAt
      (1 : Fin 2).castSucc (fun _ ↦ 0) 0)
    rw [hh1_eq (fun _ ↦ 0), h1_0]
    norm_num [W, b]
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h23_lt_arc : (2 / 3 : ℝ) < Real.arcosh (Real.sqrt 2) := by
    have h16 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
      linarith [Real.add_one_lt_exp (x := -1 / 6) (by norm_num)]
    have hexp16 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
      have hinv : Real.exp (-1 / 6) = (Real.exp (1 / 6))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hinv] at h16
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
    have hexp23 : Real.exp (2 / 3 : ℝ) < 1296 / 625 := by
      rw [show (2 / 3 : ℝ) = ↑(4 : ℕ) * (1 / 6) by norm_num, Real.exp_nat_mul]
      calc (Real.exp (1 / 6)) ^ 4 < (6 / 5 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ hexp16 (Real.exp_pos _).le (by norm_num)
        _ = 1296 / 625 := by norm_num
    have hexpm23 : Real.exp (-2 / 3 : ℝ) < 3 / 5 := by
      have hgt : (5 / 3 : ℝ) < Real.exp (2 / 3) := by
        linarith [Real.add_one_lt_exp (x := 2 / 3) (by norm_num)]
      have hinv : Real.exp (-2 / 3 : ℝ) = (Real.exp (2 / 3))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hlt := (inv_lt_inv₀ (Real.exp_pos (2 / 3 : ℝ)) (by norm_num)).mpr hgt
      linarith
    have hcosh23 : Real.cosh (2 / 3 : ℝ) < 1671 / 1250 := by rw [Real.cosh_eq]; linarith
    have hcosh23_lt : Real.cosh (2 / 3 : ℝ) < Real.sqrt 2 := by
      have hsq : Real.cosh (2 / 3 : ℝ) ^ 2 < 2 := by nlinarith [Real.cosh_pos (2 / 3 : ℝ)]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by
        rw [Real.sq_sqrt (by norm_num)]; exact hsq)
    have hc_lt : Real.cosh (2 / 3 : ℝ) < Real.cosh (Real.arcosh (Real.sqrt 2)) := by
      rwa [Real.cosh_arcosh h1_le_sqrt2]
    rw [Real.cosh_lt_cosh, abs_of_pos (by norm_num),
      abs_of_nonneg (Real.arcosh_nonneg h1_le_sqrt2)] at hc_lt
    exact hc_lt
  have harc_lt_2 : Real.arcosh (Real.sqrt 2) < 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = ↑(2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
    have hcosh2 : (2 : ℝ) < Real.cosh 2 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-2 : ℝ)]
    have hsqrt2_lt : Real.sqrt 2 < 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hc_lt : Real.cosh (Real.arcosh (Real.sqrt 2)) < Real.cosh 2 := by
      rw [Real.cosh_arcosh h1_le_sqrt2]; exact hsqrt2_lt.trans hcosh2
    rw [Real.cosh_lt_cosh, abs_of_nonneg (Real.arcosh_nonneg h1_le_sqrt2),
      abs_of_pos (by norm_num)] at hc_lt
    exact hc_lt
  have hh1_1_lt_23 : h1 1 < 2 / 3 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hmul_exp : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul_inv : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hdiff : 1 - Real.tanh (1 / 2 : ℝ) = 2 / (Real.exp 1 + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hdenom_ne : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) / 2 ≠ 0 := by positivity
      have hdenom_ne2 : Real.exp 1 + 1 ≠ 0 := by positivity
      field_simp [hdenom_ne, hdenom_ne2]
      rw [← hmul_exp]
      calc (Real.exp (1 / 2) + Real.exp (-(1 / 2)) -
              (Real.exp (1 / 2) - Real.exp (-(1 / 2)))) *
            (Real.exp (1 / 2) * Real.exp (1 / 2) + 1)
        _ = 2 * ((Real.exp (1 / 2) * Real.exp (-(1 / 2))) * Real.exp (1 / 2) +
              Real.exp (-(1 / 2))) := by ring
        _ = 2 * (Real.exp (1 / 2) + Real.exp (-(1 / 2))) := by rw [hmul_inv]; ring
    have hlt23 : 2 / (Real.exp 1 + 1) < 2 / 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have hh1_eq_sub : h1 1 = 1 - Real.tanh (1 / 2 : ℝ) := by
      dsimp only [h1]; rw [show (-1 / 2 : ℝ) * 1 = -(1 / 2 : ℝ) by ring, Real.tanh_neg]; ring
    linarith
  have h1_strictMono : StrictMono h1 := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ (-1 / 2) * s) (-1 / 2) t := by
      convert (hasDerivAt_id' t).const_mul (-1 / 2 : ℝ) using 1
      simp
    have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh ((-1 / 2) * s))
        (deriv Real.tanh ((-1 / 2) * t) * (-1 / 2)) t :=
      (((contDiff_tanh.differentiable one_ne_zero) _).hasDerivAt).comp t hlin
    have hd : deriv h1 t = 1 + deriv Real.tanh ((-1 / 2) * t) * (-1 / 2) :=
      ((hasDerivAt_id' t).add htanh).deriv
    have hle : deriv Real.tanh ((-1 / 2) * t) ≤ 1 := by
      have h := deriv_tanh_le_one ((-1 / 2) * t)
      rwa [Real.norm_eq_abs, abs_of_pos (deriv_tanh_pos _)] at h
    linarith
  have h_uniq : ∀ x : Fin 1 → ℝ, x 0 ∈ Set.Ioo (-1 : ℝ) 1 →
      inputGrad (fun y ↦ cnet.eval y 0) x = 0 → x = fun _ ↦ 0 := by
    intro x hx hcrit
    dsimp only [cnet] at hcrit
    rw [multiLayerTanhResNet1D_critical_point_iff one_pos one_pos W b one_ne_zero 0 x]
      at hcrit
    rcases hcrit with ⟨l, hlW, hlb⟩
    fin_cases l <;> dsimp only at hlW hlb
    · exfalso; norm_num [W] at hlW
    · change b 1 = Real.arcosh (Real.sqrt (-(1 / 1 * W 1))) -
          W 1 * (cnet.toResNetArch.hiddenAt (1 : Fin 2).castSucc x 0) ∨
        b 1 = -Real.arcosh (Real.sqrt (-(1 / 1 * W 1))) -
          W 1 * (cnet.toResNetArch.hiddenAt (1 : Fin 2).castSucc x 0) at hlb
      rw [hsq2, hh1_eq x] at hlb
      dsimp only [W, b, Matrix.cons_val_one, Matrix.cons_val_zero] at hlb
      rcases hlb with hpos | hneg
      · have hh1_0 : h1 (x 0) = 0 := by linarith
        have hx0_0 : x 0 = 0 := h1_strictMono.injective (hh1_0.trans h1_0.symm)
        ext i; obtain rfl : i = 0 := Fin.eq_zero i; exact hx0_0
      · exfalso
        have hh1_eq_arc : h1 (x 0) = Real.arcosh (Real.sqrt 2) := by linarith
        have hh1_lt_arc : h1 (x 0) < Real.arcosh (Real.sqrt 2) :=
          (h1_strictMono hx.2).trans (hh1_1_lt_23.trans h23_lt_arc)
        linarith
  have h_second : ∃ x₂ : Fin 1 → ℝ, 1 < x₂ 0 ∧ inputGrad (fun y ↦ cnet.eval y 0) x₂ = 0 := by
    have hh1_1_lt : h1 1 < Real.arcosh (Real.sqrt 2) := hh1_1_lt_23.trans h23_lt_arc
    have hh1_4_gt : Real.arcosh (Real.sqrt 2) < h1 4 := by
      have hgt : -1 < Real.tanh ((-1 / 2) * (4 : ℝ)) := (abs_lt.mp (Real.abs_tanh_lt_one _)).1
      dsimp only [h1]
      linarith
    have hcont : ContinuousOn h1 (Set.Icc 1 4) :=
      (continuous_id.add ((contDiff_tanh (k := 1)).continuous.comp
        (continuous_const.mul continuous_id))).continuousOn
    obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont
      ⟨hh1_1_lt.le, hh1_4_gt.le⟩
    have ht₂_gt : 1 < t₂ := lt_of_le_of_ne ht₂.1 fun h1eq ↦ by
      rw [← h1eq] at ht₂_eq
      linarith
    refine ⟨fun _ ↦ t₂, ht₂_gt, ?_⟩
    dsimp only [cnet]
    rw [multiLayerTanhResNet1D_critical_point_iff one_pos one_pos W b one_ne_zero 0 (fun _ ↦ t₂)]
    refine ⟨1, by norm_num [W], Or.inr ?_⟩
    change b 1 = -Real.arcosh (Real.sqrt (-(1 / 1 * W 1))) -
      W 1 * (cnet.toResNetArch.hiddenAt (1 : Fin 2).castSucc (fun _ ↦ t₂) 0)
    rw [hsq2, hh1_eq (fun _ ↦ t₂), ht₂_eq]
    norm_num [W, b]
    ring
  exact ⟨h_crit0, h_uniq, h_second⟩

/-! ### Compile-Time Verified Counterexamples for Source Discrepancies -/

/-- Well-formed `C^1` ResNet with `ε = 1, δ = 2, L = 1` and quadratic residual
`f_RN(h, _) = h₀² ∈ C^{1,0}` whose associated ODE `u' = u²` blows up before `t = 1 < 2 = L δ`. -/
def blowupResNet : ResNetArch 1 1 1 1 where
  skipParam := 1
  resParam := 2
  paramDim _ := 1
  inputMap := id
  outputMap := id
  resFunc _ h _ _ := (h 0) ^ 2
  params _ := 0

lemma blowupResNet_def :
    blowupResNet =
      { skipParam := 1
        resParam := 2
        paramDim := fun _ ↦ 1
        inputMap := id
        outputMap := id
        resFunc := fun _ h _ _ ↦ (h 0) ^ 2
        params := fun _ ↦ 0 } := rfl

/-- Finite-time blow-up counterexample on the open bounded domain
`X = {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo 0 2}`: `blowupResNet` is a well-formed `C^1` ResNet with
`ε = 1, δ = 2`, constant parameter dimension `p = 1`, and shared `f_RN ∈ C^{1,0}`, yet no
`node : NeuralODEArch 1 1 1 1` satisfies `eulerDiscretize node 1 = blowupResNet` and
`node.IsWellPosedOn 1 X` (nor does `u' = u²` admit solutions on `[0, 2]`). -/
theorem erratum_prop_resnet_neuralODE_b_counterexample :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo 0 2}
    IsOpen X ∧
    blowupResNet.IsWellFormed 1 ∧
    blowupResNet.skipParam = 1 ∧ blowupResNet.resParam = 2 ∧
    blowupResNet.inputMap = id ∧ blowupResNet.outputMap = id ∧
    (∀ l : Fin 1, blowupResNet.paramDim l = 1) ∧
    (∀ (l : Fin 1) (h v : Fin 1 → ℝ), blowupResNet.resFunc l h v = fun _ ↦ (h 0) ^ 2) ∧
    IsContDiffMixed 1 0 (fun (h _ : Fin 1 → ℝ) (_ : Fin 1) ↦ (h 0) ^ 2) ∧
    (¬ ∃ node : NeuralODEArch 1 1 1 1,
      eulerDiscretize node 1 = blowupResNet ∧ node.IsWellPosedOn 1 X) ∧
    (¬ ∃ node : NeuralODEArch 1 1 1 1,
      node.timeHorizon = 2 ∧ node.inputMap = id ∧
      node.vecField = (fun (h _ : Fin 1 → ℝ) (_ : Fin 1) ↦ (h 0) ^ 2) ∧
      node.IsWellPosedOn 1 X) := by
  intro X
  let f_RN : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun h _ _ ↦ (h 0) ^ 2
  have hX_open : IsOpen X := isOpen_Ioo.preimage (continuous_apply 0)
  have hreg : blowupResNet.IsRegular 1 := by
    rw [ResNetArch.isRegular_def]
    refine ⟨contDiff_id, contDiff_id, fun _ ↦ contDiff_pi.mpr fun _ ↦ ?_⟩
    exact ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2)
  have hwf : blowupResNet.IsWellFormed 1 := by
    rw [ResNetArch.isWellFormed_def]
    exact ⟨one_pos, two_pos, one_pos, hreg⟩
  have hmixed : IsContDiffMixed 1 0 f_RN := by
    have hcd : ContDiff ℝ 1 (Function.uncurry f_RN) := by
      refine contDiff_pi.mpr fun _ ↦ ?_
      change ContDiff ℝ 1 fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0) ^ 2
      exact (((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst).pow 2)
    exact isContDiffMixed_of_contDiff hcd le_rfl (by simp)
  have hno_ode : ¬ ∃ node : NeuralODEArch 1 1 1 1,
      node.timeHorizon = 2 ∧ node.inputMap = id ∧
      node.vecField = f_RN ∧ node.IsWellPosedOn 1 X := by
    rintro ⟨node, hT, hin, hvf, hwp⟩
    rw [NeuralODEArch.isWellPosedOn_def] at hwp
    rcases hwp with ⟨_, _, _, _, _, _, _, hsol⟩
    let a : Fin 1 → ℝ := fun _ ↦ 1
    have ha_mem : a ∈ node.inputMap '' X := ⟨a, by norm_num [X, a], by rw [hin]; rfl⟩
    obtain ⟨hflow_cont, hflow_init, hflow_deriv⟩ := hsol a ha_mem
    rw [hT] at hflow_cont hflow_deriv
    let u : ℝ → ℝ := fun t ↦ node.flowAt a t 0
    have hu_cont : ContinuousOn u (Set.Icc 0 2) :=
      (continuous_apply 0).comp_continuousOn hflow_cont
    have hu_init : u 0 = 1 := by simp [u, hflow_init, a]
    have hu_deriv : ∀ t ∈ Set.Ioo 0 2, HasDerivAt u ((u t) ^ 2) t := fun t ht ↦ by
      have hhd := hflow_deriv t ht
      rw [hvf] at hhd
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
        |>.comp_hasDerivAt t hhd
    have hu_mono : MonotoneOn u (Set.Icc 0 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) hu_cont ?_ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hu_deriv t ht).deriv]
        exact sq_nonneg _
    have hu_ge_one : ∀ t ∈ Set.Icc 0 2, 1 ≤ u t := fun t ht ↦ by
      rw [← hu_init]
      exact hu_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    let g : ℝ → ℝ := fun t ↦ (u t)⁻¹ + t
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 2 :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      refine ((hu_cont.mono hIcc_sub).inv₀ fun t ht ↦ ?_).add continuousOn_id
      exact (lt_of_lt_of_le one_pos (hu_ge_one t (hIcc_sub ht))).ne'
    have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt g 0 t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht2 : t ∈ Set.Ioo 0 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hu_ne : u t ≠ 0 :=
        (lt_of_lt_of_le one_pos (hu_ge_one t (Ioo_subset_Icc_self ht2))).ne'
      have hinv := (hu_deriv t ht2).inv hu_ne
      have hsum := hinv.add (hasDerivAt_id t)
      have hzero : -((u t) ^ 2) / (u t) ^ 2 + 1 = 0 := by
        have hsq_ne : (u t) ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
        field_simp [hsq_ne]
        ring
      rw [hzero] at hsum
      convert hsum using 1
      ext s
      rfl
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
      (hg_deriv t ht).differentiableAt.differentiableWithinAt
    have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont hg_diff fun t ht ↦ by
        rw [(hg_deriv t ht).deriv]
    have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont hg_diff fun t ht ↦ by
        rw [(hg_deriv t ht).deriv]
    have hg_eq : g 1 = g 0 :=
      le_antisymm (hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
        (hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
    have hg0 : g 0 = 1 := by simp [g, hu_init]
    have hu1_inv : (u 1)⁻¹ = 0 := by
      dsimp only [g] at hg_eq hg0
      linarith
    have hu1_pos : 0 < u 1 := lt_of_lt_of_le one_pos (hu_ge_one 1 ⟨zero_le_one, by norm_num⟩)
    exact (inv_pos.mpr hu1_pos).ne' hu1_inv
  refine ⟨hX_open, hwf, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, hmixed, ?_, hno_ode⟩
  rintro ⟨node, heq, hwp⟩
  have hT : node.timeHorizon = 2 := by
    simpa [eulerDiscretize_resParam, blowupResNet] using congr_arg ResNetArch.resParam heq
  have hin : node.inputMap = id := congr_arg ResNetArch.inputMap heq
  have hvf : node.vecField = f_RN :=
    eq_of_heq (show HEq ((eulerDiscretize node 1).resFunc 0) (blowupResNet.resFunc 0) by rw [heq])
  exact hno_ode ⟨node, hT, hin, hvf, hwp⟩

/-- Counterexample showing that at `W₁ = 1, b₁ = -2` and `x = -1/2 ∈ (-1, 1)`,
`tanh'(W₁ x + b₁) = tanh'(-5/2) < tanh'(-1) = tanh'(|W₁| + b₁)`, refuting the un-absoluted
formula `inf_{x ∈ (-1, 1)} tanh'(W₁ x + b₁) = tanh'(|W₁| + b₁)`. -/
theorem erratum_tanhDeriv_inf_counterexample :
    let W1 : ℝ := 1
    let b1 : ℝ := -2
    let x : ℝ := -1 / 2
    x ∈ Set.Ioo (-1 : ℝ) 1 ∧
      deriv Real.tanh (W1 * x + b1) < deriv Real.tanh (|W1| + b1) ∧
      sInf ((fun y ↦ deriv Real.tanh (W1 * y + b1)) '' Set.Ioo (-1 : ℝ) 1) ≠
        deriv Real.tanh (|W1| + b1) := by
  intro W1 b1 x
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num [x]
  have hlt : deriv Real.tanh (W1 * x + b1) < deriv Real.tanh (|W1| + b1) := by
    rw [deriv_tanh, deriv_tanh]
    have hcosh : Real.cosh (|W1| + b1) < Real.cosh (W1 * x + b1) := by
      rw [Real.cosh_lt_cosh]
      norm_num [W1, b1, x]
    have hsq : Real.cosh (|W1| + b1) ^ 2 < Real.cosh (W1 * x + b1) ^ 2 := by
      nlinarith [Real.cosh_pos (|W1| + b1), Real.cosh_pos (W1 * x + b1)]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos (Real.cosh_pos _)) hsq
  have hne : sInf ((fun y ↦ deriv Real.tanh (W1 * y + b1)) '' Set.Ioo (-1 : ℝ) 1) ≠
      deriv Real.tanh (|W1| + b1) := by
    have hbdd : BddBelow ((fun y ↦ deriv Real.tanh (W1 * y + b1)) '' Set.Ioo (-1 : ℝ) 1) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (deriv_tanh_pos _).le⟩
    have hle : sInf ((fun y ↦ deriv Real.tanh (W1 * y + b1)) '' Set.Ioo (-1 : ℝ) 1) ≤
        deriv Real.tanh (W1 * x + b1) := csInf_le hbdd ⟨x, hx_mem, rfl⟩
    exact (hle.trans_lt hlt).ne
  exact ⟨hx_mem, hlt, hne⟩

/-- Counterexample showing that at `x₀ = 1/2 ∈ (-1, 1)` and `W̃₁ = 1`, setting
`W₁ = -1 / W̃₁ = -1` and `b₁ = -1 / (W̃₁ x₀) = -2` gives `W₁ x₀ + b₁ = -5/2 ≠ 0`, so
`-W̃₁ W₁ tanh'(W₁ x₀ + b₁) ≠ 1` and `x₀` is not a critical point for `ε = δ = 1`. -/
theorem erratum_critcond_bias_counterexample :
    let x₀ : ℝ := 1 / 2
    let Wtilde1 : ℝ := 1
    let W1 : ℝ := -1 / Wtilde1
    let b1 : ℝ := -1 / (Wtilde1 * x₀)
    x₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧
      -(Wtilde1 * W1 * deriv Real.tanh (W1 * x₀ + b1)) ≠ 1 ∧
      inputGrad (fun y ↦ (oneLayerTanhResNet 1 1 1 Wtilde1 W1 b1 0 0).eval y 0)
        (fun _ ↦ x₀) ≠ 0 := by
  intro x₀ Wtilde1 W1 b1
  have hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num [x₀]
  have hpre : W1 * x₀ + b1 = -5 / 2 := by norm_num [x₀, Wtilde1, W1, b1]
  have hne : -(Wtilde1 * W1 * deriv Real.tanh (W1 * x₀ + b1)) ≠ 1 := by
    rw [hpre, deriv_tanh]
    have hc : 1 < Real.cosh (-5 / 2 : ℝ) := Real.one_lt_cosh.mpr (by norm_num)
    have hsq : 1 < Real.cosh (-5 / 2 : ℝ) ^ 2 := by nlinarith
    have hdiv : 1 / Real.cosh (-5 / 2 : ℝ) ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos (Real.cosh_pos _))).mpr hsq
    have heq : -(Wtilde1 * W1 * (1 / Real.cosh (-5 / 2 : ℝ) ^ 2)) =
        1 / Real.cosh (-5 / 2 : ℝ) ^ 2 := by
      norm_num [Wtilde1, W1]
    rw [heq]
    exact hdiv.ne
  have hgrad_ne :
      inputGrad (fun y ↦ (oneLayerTanhResNet 1 1 1 Wtilde1 W1 b1 0 0).eval y 0)
        (fun _ ↦ x₀) ≠ 0 := by
    intro hzero
    have h0 : inputGrad (fun y ↦ (oneLayerTanhResNet 1 1 1 Wtilde1 W1 b1 0 0).eval y 0)
        (fun _ ↦ x₀) 0 = 0 := congr_fun hzero 0
    rw [inputGrad_fin_one_apply, deriv_oneLayerTanhResNet] at h0
    apply hne
    linarith
  exact ⟨hx₀, hne, hgrad_ne⟩

end Papers.arxiv_2603_28591
