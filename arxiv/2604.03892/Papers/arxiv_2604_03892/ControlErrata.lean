module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03892.NeuralOperatorStabilization

/-!
# Compiling Counterexamples for Reduced-ODE and Stabilization Statement Discrepancies

This module proves compiling counterexamples on the genuine intended-domain age-structured
predator-prey carriers (`PredatorPreyModel`, `PredatorPreyController`, `LotkaSharpeNeuralOperator`)
for the four reduced-ODE and closed-loop stabilization statement discrepancies in Krstic,
Karafyllis, Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control of Population PDEs*
(`arXiv:2604.03892v1`, Sections 4, 6, and 7.2):

## Main declarations

- `erratum_eq_eta_sys_equilibrium`: verifies on `concretePredatorPreyController` (`\zeta_2 <
  \zeta_1`) that the printed reduced ODE `(\zeta_2 - a e^{\eta_2} - u, \zeta_1 - a e^{-\eta_1} - u)`
  does not vanish at the equilibrium `\eta = 0`, `u = u_{\mathrm{nom}}(0) = u^*` and disagrees with
  `\dot\eta^{\mathrm{nom}}`.
- `erratum_QMatrix_offDiag_sign`: verifies on `concretePredatorPreyController` inside
  `\Omega_{c_0^* / 2} \subseteq \mathcal{D}_*` that the printed off-diagonal entry
  `(\varepsilon - 2\beta(1+\varepsilon))/2` of `Q` violates
  `\dot V_1^{\mathrm{nom}}(\eta) = -\phi(\eta)^T Q \phi(\eta)`.
- `erratum_thm_spas_quantifier_order`: constructs a genuine `PredatorPreyController 2` on
  `concretePredatorPreyModel`, `\delta > 0` with `c_\delta^* > 0`, `lv \in (0, c_\delta^*)`, and a
  single-hidden-layer `LotkaSharpeNeuralOperator 2 1` (`Real.sigmoid`) within `< \delta / 2` on both
  species whose unique global forward closed-loop solution starts in `\Omega_{lv}` yet strictly
  exits `\Omega_{lv}` when the sublevel invariance threshold is omitted.
- `erratum_MC_div_mC_majorization`: constructs a genuine `PredatorPreyController 2` on
  `concretePredatorPreyModel` (`\zeta_2 < \zeta_1`), `\delta > 0`, and
  `lv \in (0, \min\{c_0^*, c_\delta^*\})` where
  `e^{3(B_1(lv)+B_2(lv))}(q + q^{-1}) < M_{lv} / m_{lv}`.

## Source correspondence

- `\label{eq-eta-sys}` (`main.tex:603–609`): `erratum_eq_eta_sys_equilibrium`.
- Section 4.1 matrix `Q` (`main.tex:673–686`): `erratum_QMatrix_offDiag_sign`.
- `\label{thm-spas}` (`main.tex:1915–1926`) and `\label{cor-main}` (`main.tex:1952–1960`):
  `erratum_thm_spas_quantifier_order`.
- Section 7.2 ratio display (`main.tex:2395–2411`): `erratum_MC_div_mC_majorization`.
-/

public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Set Topology
open scoped Matrix NNReal

section ErrataCounterexamples

/-- Counterexample on `concretePredatorPreyController` (`\zeta_2 < \zeta_1`) showing that the
printed reduced ODE `(\zeta_2 - a e^{\eta_2} - u, \zeta_1 - a e^{-\eta_1} - u)` does not vanish at
the equilibrium `\eta = 0`, `u = u_{\mathrm{nom}}(0) = u^*` and disagrees with
`\dot\eta^{\mathrm{nom}}`. -/
theorem erratum_eq_eta_sys_equilibrium :
    let c := concretePredatorPreyController
    let paperRHS : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u η ↦ WithLp.toLp 2
        ![c.model.ζ₂ - c.aParam * Real.exp (η 1) - u,
          c.model.ζ₁ - c.aParam * Real.exp (-η 0) - u]
    c.model.ζ₂ < c.model.ζ₁ ∧
      0 < c.uStar ∧
      c.uNom 0 = c.uStar ∧
      paperRHS (c.uNom 0) 0 1 = c.model.ζ₁ - c.model.ζ₂ ∧
      0 < paperRHS (c.uNom 0) 0 1 ∧
      paperRHS (c.uNom 0) 0 ≠ 0 ∧
      paperRHS (c.uNom 0) 0 ≠ c.dotEtaNom 0 := by
  let c := concretePredatorPreyController
  let paperRHS : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u η ↦ WithLp.toLp 2
      ![c.model.ζ₂ - c.aParam * Real.exp (η 1) - u,
        c.model.ζ₁ - c.aParam * Real.exp (-η 0) - u]
  have hlt : c.model.ζ₂ < c.model.ζ₁ :=
    concretePredatorPreyController_model.symm ▸ concretePredatorPreyModel_ζ₂_lt_ζ₁
  have hval : paperRHS (c.uNom 0) 0 1 = c.model.ζ₁ - c.model.ζ₂ := by
    simp only [paperRHS, c.uNom_zero, c.uStar_eq_ζ₂_sub_aParam]
    change c.model.ζ₁ - c.aParam * Real.exp (-(0 : ℝ)) - (c.model.ζ₂ - c.aParam) =
      c.model.ζ₁ - c.model.ζ₂
    rw [neg_zero, Real.exp_zero, mul_one]; ring
  have hpos : 0 < paperRHS (c.uNom 0) 0 1 := by linarith
  have hne0 : paperRHS (c.uNom 0) 0 ≠ 0 := fun h ↦
    hpos.ne' (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)
  have hnom0 : c.dotEtaNom 0 = 0 := by
    rw [← c.closedLoopRHS_zero_err, c.closedLoopRHS_zero_eq]
  exact ⟨hlt, c.uStar_pos, c.uNom_zero, hval, hpos, hne0, hnom0.symm ▸ hne0⟩

/-- Counterexample on `concretePredatorPreyController` inside `\Omega_{c_0^* / 2} \subseteq
\mathcal{D}_*` showing that the off-diagonal entry `(\varepsilon - 2\beta(1+\varepsilon))/2`
violates the nominal Lyapunov derivative identity
`\dot V_1^{\mathrm{nom}}(\eta) = -\phi(\eta)^T Q \phi(\eta)`. -/
theorem erratum_QMatrix_offDiag_sign :
    let c := concretePredatorPreyController
    let paperQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then c.β else (c.ε - 2 * c.β * (1 + c.ε)) / 2)
      else (if j = 0 then (c.ε - 2 * c.β * (1 + c.ε)) / 2 else c.β * (1 + c.ε) ^ 2)
    ∃ η ∈ c.Omega (c.cZeroStar / 2),
      η ∈ c.dStarDomain ∧
      c.φ₁ (η 0) * c.dotEta₁Nom η + (1 + c.ε) * c.φ₂ (η 1) * c.dotEta₂Nom η ≠
        -(c.phiVec η ⬝ᵥ (paperQ *ᵥ c.phiVec η)) := by
  let c := concretePredatorPreyController
  let paperQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then c.β else (c.ε - 2 * c.β * (1 + c.ε)) / 2)
    else (if j = 0 then (c.ε - 2 * c.β * (1 + c.ε)) / 2 else c.β * (1 + c.ε) ^ 2)
  let lv := c.cZeroStar / 2
  have hlv : lv ∈ Ioo 0 c.cZeroStar := ⟨half_pos c.cZeroStar_pos, half_lt_self c.cZeroStar_pos⟩
  have hsub := (c.mem_Ioo_cZeroStar_spec hlv).1
  let diagPt : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ s • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hcont : Continuous (fun s : ℝ ↦ c.V₁ (diagPt s)) :=
    c.continuous_V₁.comp (continuous_id.smul continuous_const)
  have h0 : c.V₁ (diagPt 0) = 0 := by simp [diagPt]
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) lv hlv.1
  let s : ℝ := ρ / 2
  have hs_pos : 0 < s := half_pos hρ_pos
  have hdist : dist s 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact half_lt_self hρ_pos
  have hV_lt : c.V₁ (diagPt s) < lv := by
    linarith [(abs_lt.mp (by simpa [Real.dist_eq, h0] using hρ hdist)).2]
  let η := diagPt s
  have hη_mem : η ∈ c.Omega lv := c.mem_Omega_iff.mpr hV_lt.le
  refine ⟨η, hη_mem, hsub hη_mem, ?_⟩
  have hη0 : η 0 = s := by simp [η, diagPt]
  have hη1 : η 1 = s := by simp [η, diagPt]
  have hφ₁_pos : 0 < c.φ₁ (η 0) := by
    rw [c.φ₁_def, hη0]
    exact mul_pos c.aParam_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hφ₂_pos : 0 < c.φ₂ (η 1) := by
    rw [c.φ₂_def, hη1]
    exact mul_pos c.bParam_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs_pos))
  have hε : c.ε = 1 := concretePredatorPreyController_ε
  have hβ : c.β = 1 := concretePredatorPreyController_β
  have hlhs : c.φ₁ (η 0) * c.dotEta₁Nom η + (1 + c.ε) * c.φ₂ (η 1) * c.dotEta₂Nom η =
      -c.φ₁ (η 0) ^ 2 - 3 * c.φ₁ (η 0) * c.φ₂ (η 1) - 4 * c.φ₂ (η 1) ^ 2 := by
    rw [c.dotEta₁Nom_def, c.dotEta₂Nom_def, hε, hβ]; ring
  have hrhs : -(c.phiVec η ⬝ᵥ (paperQ *ᵥ c.phiVec η)) =
      -c.φ₁ (η 0) ^ 2 + 3 * c.φ₁ (η 0) * c.φ₂ (η 1) - 4 * c.φ₂ (η 1) ^ 2 := by
    rw [c.phiVec_def]
    simp only [paperQ, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hε, hβ]; ring
  rw [hlhs, hrhs]
  intro heq
  nlinarith [mul_pos hφ₁_pos hφ₂_pos]

private noncomputable def quantifierErratumCtrl (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    PredatorPreyController 2 where
  model := concretePredatorPreyController.model
  x₁StarZero := concretePredatorPreyController.x₁StarZero
  ε := ε₀
  β := ε₀
  ε_pos := hε₀
  β_gt := (div_lt_iff₀ (by positivity : 0 < 4 * (1 + ε₀))).mpr (by nlinarith)
  x₁StarZero_gt := concretePredatorPreyController.x₁StarZero_gt
  x₂StarZero_pos_cond := concretePredatorPreyController.x₂StarZero_pos_cond

private lemma quantifierErratumCtrl_model (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    (quantifierErratumCtrl ε₀ hε₀).model = concretePredatorPreyModel :=
  concretePredatorPreyController_model

private lemma quantifierErratumCtrl_x₁StarZero (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    (quantifierErratumCtrl ε₀ hε₀).x₁StarZero = concretePredatorPreyController.x₁StarZero := rfl

private lemma quantifierErratumCtrl_ε (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    (quantifierErratumCtrl ε₀ hε₀).ε = ε₀ := rfl

private lemma quantifierErratumCtrl_β (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    (quantifierErratumCtrl ε₀ hε₀).β = ε₀ := rfl

private lemma quantifierErratumCtrl_m₂Hat (ε₀ : ℝ) (hε₀ : 0 < ε₀) (e₂ : ℝ) :
    (quantifierErratumCtrl ε₀ hε₀).m₂Hat e₂ = concretePredatorPreyController.m₂Hat e₂ := rfl

private lemma quantifierErratumCtrl_m₂Const (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    (quantifierErratumCtrl ε₀ hε₀).m₂Const = concretePredatorPreyController.m₂Const := rfl

/-- Counterexample on `concretePredatorPreyModel` showing that under the unguarded quantifier order
`\forall \delta > 0, \forall lv \in (0, c_\delta^*)`, there exist a genuine
`PredatorPreyController 2`, `\delta > 0` with `c_\delta^* > 0`, a small sublevel
`lv \in (0, c_\delta^*)`, a single-hidden-layer `LotkaSharpeNeuralOperator 2 1` achieving
`< \delta / 2` accuracy on both species, and an initial state `\eta_0 \in \Omega_{lv}` whose unique
global forward closed-loop trajectory strictly exits `\Omega_{lv}`. -/
theorem erratum_thm_spas_quantifier_order :
    ∃ (ctrl : PredatorPreyController 2) (δ lv : ℝ) (op : LotkaSharpeNeuralOperator 2 1)
      (η₀ : EuclideanSpace ℝ (Fin 2)) (η : ℝ → EuclideanSpace ℝ (Fin 2)),
      ctrl.model = concretePredatorPreyModel ∧
      0 < δ ∧
      0 < ctrl.cDeltaStar δ ∧
      lv ∈ Ioo 0 (ctrl.cDeltaStar δ) ∧
      |lotkaSharpeOp 2 ctrl.model.agePos.le ctrl.model.k₁ ctrl.model.μ₁ -
        op.eval Real.sigmoid ctrl.model.k₁ ctrl.model.μ₁| < δ / 2 ∧
      |lotkaSharpeOp 2 ctrl.model.agePos.le ctrl.model.k₂ ctrl.model.μ₂ -
        op.eval Real.sigmoid ctrl.model.k₂ ctrl.model.μ₂| < δ / 2 ∧
      let e₁ := ctrl.model.ζ₁ - op.eval Real.sigmoid ctrl.model.k₁ ctrl.model.μ₁
      let e₂ := ctrl.model.ζ₂ - op.eval Real.sigmoid ctrl.model.k₂ ctrl.model.μ₂
      |e₁| + |e₂| < δ ∧
        η₀ ∈ ctrl.Omega lv ∧
        ODE.IsGlobalForwardODESol (ctrl.closedLoopRHS e₁ e₂) univ η₀ η ∧
        ∃ t > 0, η t ∉ ctrl.Omega lv := by
  let cBase := concretePredatorPreyController
  let R₀ : ℝ := (1 / 2) * min cBase.aParam cBase.bParam
  have hmin_pos : 0 < min cBase.aParam cBase.bParam := lt_min cBase.aParam_pos cBase.bParam_pos
  have hR₀_mem : R₀ ∈ Ioo 0 (min cBase.aParam cBase.bParam) :=
    ⟨by positivity, by dsimp [R₀]; linarith⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := cBase.deltaU_bound zero_lt_one hR₀_mem
  let L₀ : ℝ := (C₁ + 3) / 2
  have hL₀_pos : 0 < L₀ := by positivity
  have hm₂_lip : ∀ e₂ : ℝ, |e₂| ≤ 1 → |cBase.m₂Hat e₂ - cBase.m₂Const| ≤ L₀ * |e₂| := by
    intro e₂ he₂
    have hdu := hC₁ 0 (by rw [cBase.rNorm_zero]; exact hR₀_mem.1.le) 0 e₂ (by simpa using he₂)
    have hdu_eq : cBase.deltaU 0 e₂ 0 = -3 * e₂ + 2 * (cBase.m₂Hat e₂ - cBase.m₂Const) := by
      rw [cBase.deltaU_eq 0 e₂ 0, cBase.SApprox_sub_SExact 0 e₂ 0, cBase.aHat_zero,
        cBase.m₁Hat_zero]
      have hε : cBase.ε = 1 := concretePredatorPreyController_ε
      have hβ : cBase.β = 1 := concretePredatorPreyController_β
      have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
      have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
      rw [h00, h01, neg_zero, Real.exp_zero, hε, hβ]; ring
    rw [hdu_eq, abs_zero, zero_add] at hdu
    have htri : 2 * |cBase.m₂Hat e₂ - cBase.m₂Const| ≤
        |-3 * e₂ + 2 * (cBase.m₂Hat e₂ - cBase.m₂Const)| + 3 * |e₂| := by
      have h1 := abs_add_le (-3 * e₂ + 2 * (cBase.m₂Hat e₂ - cBase.m₂Const)) (3 * e₂)
      have h2 : (-3 * e₂ + 2 * (cBase.m₂Hat e₂ - cBase.m₂Const)) + 3 * e₂ =
          2 * (cBase.m₂Hat e₂ - cBase.m₂Const) := by ring
      rw [h2, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        show |(3 : ℝ)| = 3 by norm_num] at h1
      exact h1
    dsimp [L₀]; linarith
  let ε₀ : ℝ := min 1 (1 / (8 * (L₀ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hε₀_small : ε₀ * (1 + ε₀) * (L₀ + 1) ≤ 1 / 4 := by
    have h1 : ε₀ ≤ 1 / (8 * (L₀ + 1)) := min_le_right _ _
    have h2 : 1 + ε₀ ≤ 2 := by linarith [min_le_left 1 (1 / (8 * (L₀ + 1)))]
    calc ε₀ * (1 + ε₀) * (L₀ + 1)
        ≤ (1 / (8 * (L₀ + 1))) * 2 * (L₀ + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
            (by positivity)
      _ = 1 / 4 := by field_simp [show L₀ + 1 ≠ 0 by positivity]; norm_num
  set ctrl := quantifierErratumCtrl ε₀ hε₀_pos
  let lvBig : ℝ := ctrl.cZeroStar / 2
  have hlvBig : lvBig ∈ Ioo 0 ctrl.cZeroStar :=
    ⟨half_pos ctrl.cZeroStar_pos, half_lt_self ctrl.cZeroStar_pos⟩
  obtain ⟨δStarBig, hδStarBig_pos, _, _, _, _, _, hspasBig⟩ :=
    ctrl.spas_under_parameter_errors hlvBig
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := ctrl.exists_pos_cDeltaStar_pos
  let δ : ℝ := (1 / 2) * min 1 (min δStarBig δ₀)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min zero_lt_one (lt_min hδStarBig_pos hδ₀_pos))
  have hδ_le_one : δ ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (min_le_left _ _)
  have hδ_le_big : δ ≤ δStarBig :=
    (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_δ₀ : δ < δ₀ := by
    have hle : min 1 (min δStarBig δ₀) ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hpos_m : 0 < min 1 (min δStarBig δ₀) := lt_min zero_lt_one (lt_min hδStarBig_pos hδ₀_pos)
    dsimp [δ]; linarith
  have hcDelta_pos : 0 < ctrl.cDeltaStar δ := hδ₀_spec δ ⟨hδ_pos, hδ_lt_δ₀⟩
  have hsig_ne : Real.sigmoid 2 - Real.sigmoid 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.sigmoid_strictMono (by norm_num : (1 : ℝ) < 2)).ne'
  let wVal : ℝ := (ctrl.model.ζ₁ - (ctrl.model.ζ₂ - δ / 3)) / (Real.sigmoid 2 - Real.sigmoid 1)
  let bVal : ℝ := ctrl.model.ζ₁ - wVal * Real.sigmoid 2
  let W₁ : Matrix (Fin 1) (Fin (2 * (1 + 1))) ℝ :=
    Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  let op : LotkaSharpeNeuralOperator 2 1 :=
    LotkaSharpeNeuralOperator.singleHiddenLayer ctrl.model.agePos.le W₁ (fun _ ↦ 0)
      (fun _ ↦ wVal) bVal
  have hop_eval : ∀ k μ : AgeProfile 2,
      op.eval Real.sigmoid k μ =
        wVal * Real.sigmoid (k ⟨0, ⟨le_rfl, by norm_num⟩⟩) + bVal := by
    intro k μ
    simp only [op, LotkaSharpeNeuralOperator.eval_singleHiddenLayer, Fin.sum_univ_one, add_zero]
    congr 2
    have hmul : (W₁.mulVec (sensorEncodePair ctrl.model.agePos.le 1 (k, μ)).ofLp) 0 =
        (sensorEncodePair ctrl.model.agePos.le 1 (k, μ)).ofLp ⟨0, by omega⟩ := by
      simp [W₁, Matrix.mulVec, dotProduct]
    rw [hmul, sensorEncodePair_left ctrl.model.agePos.le 1 (k, μ) ⟨0, by omega⟩]
    apply congrArg Real.sigmoid
    apply congrArg k
    ext
    simp [coe_sensorGridNode, sensorGridRatio_of_pos]
  have hop₁ : op.eval Real.sigmoid ctrl.model.k₁ ctrl.model.μ₁ = ctrl.model.ζ₁ := by
    rw [hop_eval]
    have hk₁0 : ctrl.model.k₁ ⟨0, ⟨le_rfl, by norm_num⟩⟩ = 2 := by
      rw [quantifierErratumCtrl_model, concretePredatorPreyModel_k₁, concreteKMax_apply]
      norm_num
    rw [hk₁0]; dsimp [bVal]; ring
  have hop₂ : op.eval Real.sigmoid ctrl.model.k₂ ctrl.model.μ₂ = ctrl.model.ζ₂ - δ / 3 := by
    rw [hop_eval]
    have hk₂0 : ctrl.model.k₂ ⟨0, ⟨le_rfl, by norm_num⟩⟩ = 1 := by
      rw [quantifierErratumCtrl_model, concretePredatorPreyModel_k₂, concreteKMin_apply]
      norm_num
    rw [hk₂0]
    dsimp [bVal, wVal]
    have hrew : (ctrl.model.ζ₁ - (ctrl.model.ζ₂ - δ / 3)) / (Real.sigmoid 2 - Real.sigmoid 1) *
        Real.sigmoid 1 +
        (ctrl.model.ζ₁ - (ctrl.model.ζ₁ - (ctrl.model.ζ₂ - δ / 3)) /
          (Real.sigmoid 2 - Real.sigmoid 1) * Real.sigmoid 2) =
        ctrl.model.ζ₁ - ((ctrl.model.ζ₁ - (ctrl.model.ζ₂ - δ / 3)) /
          (Real.sigmoid 2 - Real.sigmoid 1)) * (Real.sigmoid 2 - Real.sigmoid 1) := by ring
    rw [hrew, div_mul_cancel₀ _ hsig_ne]; ring
  let e₁ : ℝ := ctrl.model.ζ₁ - op.eval Real.sigmoid ctrl.model.k₁ ctrl.model.μ₁
  let e₂ : ℝ := ctrl.model.ζ₂ - op.eval Real.sigmoid ctrl.model.k₂ ctrl.model.μ₂
  have he₁_eq : e₁ = 0 := by dsimp [e₁]; rw [hop₁, sub_self]
  have he₂_eq : e₂ = δ / 3 := by dsimp [e₂]; rw [hop₂]; ring
  have he₂_pos : 0 < e₂ := by rw [he₂_eq]; positivity
  have he₂_le_one : |e₂| ≤ 1 := by rw [he₂_eq, abs_of_pos (by positivity)]; linarith
  let axisPt : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hdu_neg : ∀ s : ℝ, ctrl.deltaU e₁ e₂ (axisPt s) ≤ -e₂ / 2 := fun s ↦ by
    rw [he₁_eq, ctrl.deltaU_eq 0 e₂ (axisPt s), ctrl.SApprox_sub_SExact 0 e₂ (axisPt s),
      ctrl.aHat_zero, ctrl.m₁Hat_zero]
    have haxis1 : axisPt s 1 = 0 := by simp [axisPt]
    rw [haxis1, Real.exp_zero]
    have hm₂_eq : ctrl.m₂Hat e₂ - ctrl.m₂Const = cBase.m₂Hat e₂ - cBase.m₂Const := by
      rw [quantifierErratumCtrl_m₂Hat, quantifierErratumCtrl_m₂Const]
    have hm₂_b : |ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂| ≤ (L₀ + 1) * e₂ := by
      calc |ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂|
          ≤ |ctrl.m₂Hat e₂ - ctrl.m₂Const| + |e₂| := abs_sub _ _
        _ ≤ L₀ * |e₂| + |e₂| := add_le_add (hm₂_eq ▸ hm₂_lip e₂ he₂_le_one) le_rfl
        _ = (L₀ + 1) * e₂ := by rw [abs_of_pos he₂_pos]; ring
    have hβ_eq : ctrl.β = ε₀ := quantifierErratumCtrl_β ε₀ hε₀_pos
    have hε_eq : ctrl.ε = ε₀ := quantifierErratumCtrl_ε ε₀ hε₀_pos
    have hprod_b : ctrl.β * (1 + ctrl.ε) * (ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂) ≤ e₂ / 4 := by
      calc ctrl.β * (1 + ctrl.ε) * (ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂)
          ≤ ctrl.β * (1 + ctrl.ε) * |ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂| :=
            mul_le_mul_of_nonneg_left (le_abs_self _)
              (mul_nonneg ctrl.β_pos.le ctrl.one_add_ε_pos.le)
        _ = ε₀ * (1 + ε₀) * |ctrl.m₂Hat e₂ - ctrl.m₂Const - e₂| := by rw [hβ_eq, hε_eq]
        _ ≤ ε₀ * (1 + ε₀) * ((L₀ + 1) * e₂) :=
            mul_le_mul_of_nonneg_left hm₂_b (mul_nonneg hε₀_pos.le (by linarith))
        _ = (ε₀ * (1 + ε₀) * (L₀ + 1)) * e₂ := by ring
        _ ≤ (1 / 4) * e₂ := mul_le_mul_of_nonneg_right hε₀_small he₂_pos.le
        _ = e₂ / 4 := by ring
    linarith
  let lvCap : ℝ := min lvBig (ctrl.cDeltaStar δ)
  have hlvCap_pos : 0 < lvCap := lt_min hlvBig.1 hcDelta_pos
  have hV_cont : Continuous (fun s : ℝ ↦ ctrl.V₁ (axisPt s)) :=
    ctrl.continuous_V₁.comp (continuous_id.smul continuous_const)
  have hφ_cont : Continuous (fun s : ℝ ↦ ctrl.β * ctrl.φ₁ s) := by
    have heq : (fun s : ℝ ↦ ctrl.β * ctrl.φ₁ s) =
        fun s : ℝ ↦ ctrl.β * (ctrl.aParam * (1 - Real.exp (-s))) := by
      ext s; rw [ctrl.φ₁_def]
    rw [heq]; fun_prop
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ :=
    Metric.continuousAt_iff.mp (hV_cont.continuousAt (x := 0)) lvCap hlvCap_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0)) (e₂ / 4) (by positivity)
  let s₀ : ℝ := (1 / 2) * min ρ₁ ρ₂
  have hs₀_pos : 0 < s₀ := mul_pos (by norm_num) (lt_min hρ₁_pos hρ₂_pos)
  have hd₁ : dist s₀ 0 < ρ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
    have := min_le_left ρ₁ ρ₂; dsimp [s₀]; linarith
  have hd₂ : dist s₀ 0 < ρ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
    have := min_le_right ρ₁ ρ₂; dsimp [s₀]; linarith
  let η₀ := axisPt s₀
  let lv := ctrl.V₁ η₀
  have hη₀_ne : η₀ ≠ 0 := fun h ↦
    hs₀_pos.ne' (by simpa [η₀, axisPt] using congrArg (fun v ↦ v 0) h)
  have hlv_pos : 0 < lv :=
    lt_of_le_of_ne (ctrl.V₁_nonneg η₀) (Ne.symm ((not_congr (ctrl.V₁_eq_zero_iff η₀)).mpr hη₀_ne))
  have hlv_lt_cap : lv < lvCap := by
    have hV0 : ctrl.V₁ (axisPt 0) = 0 := by simp [axisPt]
    have h := hρ₁ hd₁; rw [Real.dist_eq, hV0, sub_zero] at h
    exact (abs_lt.mp h).2
  have hβφ_lt : ctrl.β * ctrl.φ₁ s₀ < e₂ / 4 := by
    have h := hρ₂ hd₂; rw [Real.dist_eq, ctrl.φ₁_zero, mul_zero, sub_zero] at h
    exact (abs_lt.mp h).2
  have hlv_mem : lv ∈ Ioo 0 (ctrl.cDeltaStar δ) :=
    ⟨hlv_pos, hlv_lt_cap.trans_le (min_le_right _ _)⟩
  have hη₀_Omega : η₀ ∈ ctrl.Omega lv := ctrl.mem_Omega_iff.mpr le_rfl
  have hη₀_Big : η₀ ∈ ctrl.Omega lvBig :=
    ctrl.mem_Omega_iff.mpr (hlv_lt_cap.le.trans (min_le_left _ _))
  have herr₁ : |lotkaSharpeOp 2 ctrl.model.agePos.le ctrl.model.k₁ ctrl.model.μ₁ -
      op.eval Real.sigmoid ctrl.model.k₁ ctrl.model.μ₁| < δ / 2 := by
    change |e₁| < δ / 2; rw [he₁_eq, abs_zero]; positivity
  have herr₂ : |lotkaSharpeOp 2 ctrl.model.agePos.le ctrl.model.k₂ ctrl.model.μ₂ -
      op.eval Real.sigmoid ctrl.model.k₂ ctrl.model.μ₂| < δ / 2 := by
    change |e₂| < δ / 2; rw [he₂_eq, abs_of_pos (by positivity)]; linarith
  have hsum_lt : |e₁| + |e₂| < δ := by
    rw [he₁_eq, he₂_eq, abs_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨η, hη_sol, _, _⟩ :=
    hspasBig δ ⟨hδ_pos.le, hδ_le_big⟩ e₁ e₂ hsum_lt.le η₀ hη₀_Big
  refine ⟨ctrl, δ, lv, op, η₀, η, quantifierErratumCtrl_model ε₀ hε₀_pos,
    hδ_pos, hcDelta_pos, hlv_mem, herr₁, herr₂, hsum_lt, hη₀_Omega, hη_sol, ?_⟩
  have hdV := ctrl.hasDerivWithinAt_V₁_comp (hη_sol.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0))
  rw [hη_sol.apply_zero] at hdV
  set d0 := -(ctrl.phiVec η₀ ⬝ᵥ (ctrl.QMatrix *ᵥ ctrl.phiVec η₀)) -
    ctrl.dFun η₀ * ctrl.deltaU e₁ e₂ η₀
  have hd0_pos : 0 < d0 := by
    have hη₀0 : η₀ 0 = s₀ := by simp [η₀, axisPt]
    have hη₀1 : η₀ 1 = 0 := by simp [η₀, axisPt]
    have hquad : ctrl.phiVec η₀ ⬝ᵥ (ctrl.QMatrix *ᵥ ctrl.phiVec η₀) =
        ctrl.β * ctrl.φ₁ s₀ ^ 2 := by
      rw [ctrl.phiVec_quadForm_eq, hη₀0, hη₀1, ctrl.φ₂_zero]; ring
    have hdfun : ctrl.dFun η₀ = ctrl.φ₁ s₀ := by
      rw [ctrl.dFun_def, hη₀0, hη₀1, ctrl.φ₂_zero]; ring
    have hφ₁_pos : 0 < ctrl.φ₁ s₀ := by
      rw [ctrl.φ₁_def]
      exact mul_pos ctrl.aParam_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hdu0 := hdu_neg s₀
    have hd0_eq : d0 = ctrl.φ₁ s₀ * (-ctrl.β * ctrl.φ₁ s₀ - ctrl.deltaU e₁ e₂ η₀) := by
      dsimp [d0, η₀]; rw [hquad, hdfun]; ring
    rw [hd0_eq]
    exact mul_pos hφ₁_pos (by linarith)
  have hslope : Tendsto (slope (fun τ ↦ ctrl.V₁ (η τ)) 0) (𝓝[Ioi 0] 0) (𝓝 d0) := by
    simpa [hasDerivWithinAt_iff_tendsto_slope] using hdV.mono Ioi_subset_Ici_self
  have hev₁ : ∀ᶠ t in 𝓝[Ioi 0] 0, 0 < slope (fun τ ↦ ctrl.V₁ (η τ)) 0 t :=
    hslope.eventually (Ioi_mem_nhds hd0_pos)
  have hev₂ : ∀ᶠ t in 𝓝[Ioi 0] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_slope, ht_pos⟩ := (hev₁.and hev₂).exists
  rw [slope_def_field, sub_zero, hη_sol.apply_zero, div_pos_iff_of_pos_right ht_pos] at ht_slope
  refine ⟨t, ht_pos, fun ht_mem ↦ ?_⟩
  have hle := ctrl.mem_Omega_iff.mp ht_mem
  dsimp [lv] at ht_slope hle
  linarith

private lemma exp_sub_quad_upper {u : ℝ} (hu_sub : Real.exp u - u - 1 ≤ 1) :
    (Real.exp u - 1) ^ 2 ≤ 2 * Real.exp 6 * (Real.exp u - u - 1) := by
  have hu_abs : |u| ≤ 2 := by
    rcases le_total u 0 with hneg | hpos
    · rw [abs_of_nonpos hneg]; linarith [Real.exp_pos u]
    · rw [abs_of_nonneg hpos]
      have hquad : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
        let g : ℝ → ℝ := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2)
        have hg_d : ∀ x : ℝ, HasDerivAt g (Real.exp x - (1 + x)) x := fun x ↦
          ((Real.hasDerivAt_exp x).sub (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add
            (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)))).congr_deriv (by ring)
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hg_d x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hg_d x).differentiableAt.differentiableWithinAt)
          (fun x _ ↦ by rw [(hg_d x).deriv]; linarith [Real.add_one_le_exp x])
          (le_rfl : (0 : ℝ) ∈ Ici 0) hpos hpos
        dsimp [g] at hm; linarith [Real.exp_zero]
      exact le_of_sq_le_sq (by nlinarith : u ^ 2 ≤ 2 ^ 2) (by norm_num)
  obtain ⟨_, hu_hi⟩ := abs_le.mp hu_abs
  let f : ℝ → ℝ := fun x ↦ (Real.exp x - x - 1) - (1 / 2) * Real.exp (-2) * (Real.exp x - 1) ^ 2
  have hf_d : ∀ x : ℝ, HasDerivAt f ((Real.exp x - 1) * (1 - Real.exp (x - 2))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - y - 1) (Real.exp x - 1) x :=
      (((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x)).sub_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Real.exp (-2) * (Real.exp y - 1) ^ 2)
        (Real.exp (-2) * Real.exp x * (Real.exp x - 1)) x := by
      have heq : (fun y : ℝ ↦ (1 / 2) * Real.exp (-2) * (Real.exp y - 1) ^ 2) =
          fun y : ℝ ↦ (1 / 2) * Real.exp (-2) * (Real.exp (2 * y) - 2 * Real.exp y + 1) := by
        ext y; rw [show 2 * y = y + y by ring, Real.exp_add]; ring
      rw [heq]
      exact (((((hasDerivAt_id' x).const_mul 2).exp.sub
        ((Real.hasDerivAt_exp x).const_mul 2)).add_const 1).const_mul
        ((1 / 2) * Real.exp (-2))).congr_deriv
        (by rw [show 2 * x = x + x by ring, Real.exp_add]; ring)
    exact (h1.sub h2).congr_deriv (by rw [sub_eq_add_neg x 2, Real.exp_add]; ring)
  have hf0 : 0 ≤ f u := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    rcases le_total u 0 with hneg | hpos
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        hneg (le_rfl : (0 : ℝ) ∈ Iic 0) hneg
      rw [interior_Iic, mem_Iio] at hx; rw [(hf_d x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_one_iff.mpr hx.le])
        (by linarith [Real.exp_le_one_iff.mpr (by linarith : x - 2 ≤ 0)])
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        ⟨le_rfl, by norm_num⟩ ⟨hpos, hu_hi⟩ hpos
      rw [interior_Icc] at hx; rw [(hf_d x).deriv]
      exact mul_nonneg (by linarith [Real.one_le_exp hx.1.le])
        (by linarith [Real.exp_le_one_iff.mpr (by linarith [hx.2] : x - 2 ≤ 0)])
  have hlow : (1 / 2) * Real.exp (-6) * (Real.exp u - 1) ^ 2 ≤ Real.exp u - u - 1 := by
    dsimp [f] at hf0
    have hexp_le : Real.exp (-6) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [sq_nonneg (Real.exp u - 1)]
  have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * Real.exp 6)
  have hid : 2 * Real.exp 6 * ((1 / 2) * Real.exp (-6) * (Real.exp u - 1) ^ 2) =
      (Real.exp u - 1) ^ 2 := by
    rw [show 2 * Real.exp 6 * ((1 / 2) * Real.exp (-6) * (Real.exp u - 1) ^ 2) =
      (Real.exp 6 * Real.exp (-6)) * (Real.exp u - 1) ^ 2 by ring, ← Real.exp_add]; simp
  linarith

private noncomputable def majorizationErratumCtrl (ε : ℝ) (hε : 2 ≤ ε) :
    PredatorPreyController 2 where
  model := concretePredatorPreyController.model
  x₁StarZero := concretePredatorPreyController.x₁StarZero
  ε := ε
  β := 1 / 3
  ε_pos := by linarith
  β_gt := (div_lt_iff₀ (by linarith : 0 < 4 * (1 + ε))).mpr (by linarith)
  x₁StarZero_gt := concretePredatorPreyController.x₁StarZero_gt
  x₂StarZero_pos_cond := concretePredatorPreyController.x₂StarZero_pos_cond

private lemma majorizationErratumCtrl_model (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).model = concretePredatorPreyModel :=
  concretePredatorPreyController_model

private lemma majorizationErratumCtrl_aParam (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).aParam = concretePredatorPreyController.aParam := rfl

private lemma majorizationErratumCtrl_bParam (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).bParam = concretePredatorPreyController.bParam := rfl

private lemma majorizationErratumCtrl_qZero (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).qZero = concretePredatorPreyController.qZero := rfl

private lemma majorizationErratumCtrl_uStar (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).uStar = concretePredatorPreyController.uStar := rfl

private lemma majorizationErratumCtrl_ε (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).ε = ε := rfl

private lemma majorizationErratumCtrl_β (ε : ℝ) (hε : 2 ≤ ε) :
    (majorizationErratumCtrl ε hε).β = 1 / 3 := rfl

private lemma majorizationErratumCtrl_phi_bounds {ε κ₀ : ℝ} (hε : 2 ≤ ε) (hκ₀_pos : 0 < κ₀)
    (hκ₀_le_a16 : κ₀ ≤ concretePredatorPreyController.aParam / 16)
    (hκ₀_le_quad : κ₀ ≤ concretePredatorPreyController.aParam ^ 2 /
      (64 * Real.exp 6 *
        (concretePredatorPreyController.aParam + concretePredatorPreyController.bParam)))
    {η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ (majorizationErratumCtrl ε hε).Omega (2 * (κ₀ / (1 + ε)))) :
    let ctrl := majorizationErratumCtrl ε hε
    let a := concretePredatorPreyController.aParam
    ctrl.φ₁ (η 0) ^ 2 ≤ (a / 4) ^ 2 ∧
      ((1 + ctrl.ε) * ctrl.φ₂ (η 1)) ^ 2 ≤ (a / 4) ^ 2 ∧
      ctrl.φ₂ (η 1) ^ 2 ≤ (a / 4) ^ 2 := by
  set ctrl := majorizationErratumCtrl ε hε
  set a := concretePredatorPreyController.aParam
  set b := concretePredatorPreyController.bParam
  set c' := 2 * (κ₀ / (1 + ε))
  have ha_pos : 0 < a := concretePredatorPreyController.aParam_pos
  have hb_pos : 0 < b := concretePredatorPreyController.bParam_pos
  have ha_lt_b : a < b := by
    dsimp [a, b]
    rw [concretePredatorPreyController.bParam_def, concretePredatorPreyController_model]
    linarith [concretePredatorPreyModel_ζ₂_lt_ζ₁]
  have ha_eq : ctrl.aParam = a := majorizationErratumCtrl_aParam ε hε
  have hb_eq : ctrl.bParam = b := majorizationErratumCtrl_bParam ε hε
  have hε_eq : ctrl.ε = ε := majorizationErratumCtrl_ε ε hε
  have hc'_pos : 0 < c' := by positivity
  have hc'_le_2κ₀ : c' ≤ 2 * κ₀ := by
    dsimp [c']; rw [mul_div_assoc']
    exact div_le_self (by positivity) (by linarith)
  have hk_quad : 64 * Real.exp 6 * (a + b) * κ₀ ≤ a ^ 2 := by
    have hden : 0 < 64 * Real.exp 6 * (a + b) := by positivity
    have h := (le_div_iff₀ hden).mp hκ₀_le_quad
    linarith
  have hV := ctrl.mem_Omega_iff.mp hη
  rw [ctrl.V₁_def, ha_eq, hb_eq, hε_eq] at hV
  have ht₁_nn : 0 ≤ a * (Real.exp (-η 0) + η 0 - 1) :=
    mul_nonneg ha_pos.le (by linarith [Real.add_one_le_exp (-η 0)])
  have ht₂_nn : 0 ≤ (1 + ε) * b * (Real.exp (η 1) - η 1 - 1) :=
    mul_nonneg (by positivity) (by linarith [Real.add_one_le_exp (η 1)])
  have hu₁ : Real.exp (-η 0) - (-η 0) - 1 ≤ c' / a :=
    (le_div_iff₀ ha_pos).mpr (by linarith)
  have hc'a_le : c' / a ≤ 1 :=
    (div_le_one ha_pos).mpr (by linarith [hc'_le_2κ₀, hκ₀_le_a16])
  have hφ₁_sq : ctrl.φ₁ (η 0) ^ 2 ≤ (a / 4) ^ 2 := by
    have hq := exp_sub_quad_upper (hu₁.trans hc'a_le)
    have h1 : ctrl.φ₁ (η 0) ^ 2 = a ^ 2 * (Real.exp (-η 0) - 1) ^ 2 := by
      rw [ctrl.φ₁_def, ha_eq]; ring
    have h2 : a ^ 2 * (Real.exp (-η 0) - 1) ^ 2 ≤ 2 * Real.exp 6 * a * c' := by
      calc a ^ 2 * (Real.exp (-η 0) - 1) ^ 2
          ≤ a ^ 2 * (2 * Real.exp 6 * (c' / a)) :=
            mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hu₁ (by positivity)))
              (sq_nonneg a)
        _ = 2 * Real.exp 6 * a * c' := by field_simp [ha_pos.ne']
    have h3 : 2 * Real.exp 6 * a * c' ≤ 4 * Real.exp 6 * a * κ₀ := by
      calc 2 * Real.exp 6 * a * c'
          ≤ 2 * Real.exp 6 * a * (2 * κ₀) := mul_le_mul_of_nonneg_left hc'_le_2κ₀ (by positivity)
        _ = 4 * Real.exp 6 * a * κ₀ := by ring
    have h4 : 4 * Real.exp 6 * a * κ₀ ≤ 4 * Real.exp 6 * (a + b) * κ₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hκ₀_pos.le
    have hquarter : (a / 4) ^ 2 = a ^ 2 / 16 := by ring
    linarith
  have hden₂_pos : 0 < (1 + ε) * b := by positivity
  have hu₂ : Real.exp (η 1) - η 1 - 1 ≤ c' / ((1 + ε) * b) :=
    (le_div_iff₀ hden₂_pos).mpr (by linarith)
  have hc'b_le : c' / ((1 + ε) * b) ≤ 1 := by
    have h1 : c' ≤ a / 8 := by linarith [hc'_le_2κ₀, hκ₀_le_a16]
    have h2 : a / 8 ≤ 3 * b := by linarith
    have h3 : 3 * b ≤ (1 + ε) * b := mul_le_mul_of_nonneg_right (by linarith) hb_pos.le
    exact (div_le_one hden₂_pos).mpr (by linarith)
  have hφ₂_scaled_sq : ((1 + ctrl.ε) * ctrl.φ₂ (η 1)) ^ 2 ≤ (a / 4) ^ 2 := by
    have hq := exp_sub_quad_upper (hu₂.trans hc'b_le)
    have h1 : ((1 + ctrl.ε) * ctrl.φ₂ (η 1)) ^ 2 =
        ((1 + ε) * b) ^ 2 * (Real.exp (η 1) - 1) ^ 2 := by
      rw [ctrl.φ₂_def, hb_eq, hε_eq]; ring
    have h2 : ((1 + ε) * b) ^ 2 * (Real.exp (η 1) - 1) ^ 2 ≤ 4 * Real.exp 6 * b * κ₀ := by
      calc ((1 + ε) * b) ^ 2 * (Real.exp (η 1) - 1) ^ 2
          ≤ ((1 + ε) * b) ^ 2 * (2 * Real.exp 6 * (c' / ((1 + ε) * b))) :=
            mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hu₂ (by positivity)))
              (sq_nonneg _)
        _ = 2 * Real.exp 6 * (1 + ε) * b * c' := by field_simp [hden₂_pos.ne']
        _ = 4 * Real.exp 6 * b * κ₀ := by
            dsimp [c']; field_simp [show (1 : ℝ) + ε ≠ 0 by positivity]; norm_num
    have h3 : 4 * Real.exp 6 * b * κ₀ ≤ 4 * Real.exp 6 * (a + b) * κ₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hκ₀_pos.le
    have hquarter : (a / 4) ^ 2 = a ^ 2 / 16 := by ring
    linarith
  have hφ₂_sq : ctrl.φ₂ (η 1) ^ 2 ≤ (a / 4) ^ 2 := by
    have hscale : 1 ≤ (1 + ctrl.ε) ^ 2 := by
      rw [hε_eq]
      exact one_le_pow₀ (by linarith)
    have hle : ctrl.φ₂ (η 1) ^ 2 ≤ ((1 + ctrl.ε) * ctrl.φ₂ (η 1)) ^ 2 := by
      rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hscale
    exact hle.trans hφ₂_scaled_sq
  exact ⟨hφ₁_sq, hφ₂_scaled_sq, hφ₂_sq⟩

private lemma bddAbove_sublevel_dStar (ctrl : PredatorPreyController 2)
    {P : ℝ → Prop}
    (hsub : ∀ r, P r → ctrl.Omega r ⊆ ctrl.dStarDomain) :
    BddAbove {r : ℝ | P r} := by
  let η₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨ctrl.V₁ η₁, fun r hr ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hd := ctrl.mem_dStarDomain_iff.mp (hsub r hr (ctrl.mem_Omega_iff.mpr hgt.le))
  have hφ₂ : ctrl.bParam ≤ ctrl.φ₂ (η₁ 1) := by
    rw [ctrl.φ₂_def, show η₁ 1 = 1 by simp [η₁]]
    have h1 : (1 : ℝ) ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_mul_of_one_le_right ctrl.bParam_pos.le h1
  have hrn : ctrl.bParam ≤ ctrl.rNorm η₁ := le_of_sq_le_sq
    (by rw [ctrl.rNorm_sq, show η₁ 0 = 0 by simp [η₁], ctrl.φ₁_zero, zero_pow two_ne_zero, zero_add]
        exact pow_le_pow_left₀ ctrl.bParam_pos.le hφ₂ 2)
    (ctrl.rNorm_nonneg η₁)
  linarith [min_le_right ctrl.aParam ctrl.bParam]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.one_sub_le_exp_neg (1 / 2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (1 / 2 : ℝ)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

/-- Counterexample on `concretePredatorPreyModel` (`\zeta_2 < \zeta_1`) showing that the two-term
majorization `M_{lv} / m_{lv} \le e^{3(B_1(lv)+B_2(lv))} (q + q^{-1})` fails at an admissible
sublevel `lv \in (0, \min\{c_0^*, c_\delta^*\})`. -/
theorem erratum_MC_div_mC_majorization :
    ∃ (ctrl : PredatorPreyController 2) (δ lv : ℝ),
      ctrl.model = concretePredatorPreyModel ∧
      ctrl.model.ζ₂ < ctrl.model.ζ₁ ∧
      0 < δ ∧
      lv ∈ Ioo 0 ctrl.cZeroStar ∧
      lv ∈ Ioo 0 (ctrl.cDeltaStar δ) ∧
      Real.exp (3 * (ctrl.B₁ lv + ctrl.B₂ lv)) *
          (ctrl.qParam lv + (ctrl.qParam lv)⁻¹) <
        ctrl.MC lv / ctrl.mC lv := by
  let cBase := concretePredatorPreyController
  let a := cBase.aParam
  let b := cBase.bParam
  let q₀ := cBase.qZero
  have ha_pos : 0 < a := cBase.aParam_pos
  have hb_pos : 0 < b := cBase.bParam_pos
  have ha_lt_b : a < b := by
    dsimp [a, b, cBase]
    rw [concretePredatorPreyController.bParam_def, concretePredatorPreyController_model]
    linarith [concretePredatorPreyModel_ζ₂_lt_ζ₁]
  have hq₀_pos : 0 < q₀ := cBase.qZero_pos
  have hq₀_lt_one : q₀ < 1 := by
    dsimp [q₀]; rw [cBase.qZero_eq_aParam_div_bParam]; exact (div_lt_one hb_pos).mpr ha_lt_b
  let κ₀ : ℝ := min (a / 16) (a ^ 2 / (64 * Real.exp 6 * (a + b)))
  have hκ₀_pos : 0 < κ₀ := lt_min (by positivity) (by positivity)
  have hκ₀_le_a16 : κ₀ ≤ a / 16 := min_le_left _ _
  have hκ₀_le_quad : κ₀ ≤ a ^ 2 / (64 * Real.exp 6 * (a + b)) := min_le_right _ _
  let rate : ℝ := 3 * q₀ ^ 2 * κ₀ / (2 * a)
  have hrate_pos : 0 < rate := by positivity
  let ε : ℝ := max 2 (5 / rate)
  have hε_ge_two : 2 ≤ ε := le_max_left 2 (5 / rate)
  set ctrl := majorizationErratumCtrl ε hε_ge_two
  have ha_eq : ctrl.aParam = a := majorizationErratumCtrl_aParam ε hε_ge_two
  have hb_eq : ctrl.bParam = b := majorizationErratumCtrl_bParam ε hε_ge_two
  have hq₀_eq : ctrl.qZero = q₀ := majorizationErratumCtrl_qZero ε hε_ge_two
  have huStar_eq : ctrl.uStar = a :=
    (majorizationErratumCtrl_uStar ε hε_ge_two).trans concretePredatorPreyController_uStar_eq_aParam
  let lv : ℝ := κ₀ / (1 + ε)
  have hlv_pos : 0 < lv := div_pos hκ₀_pos (by positivity)
  let c' : ℝ := 2 * lv
  have hc'_pos : 0 < c' := by positivity
  have hc'_in_S₀ : c' ∈ {r : ℝ | 0 < r ∧ ctrl.Omega r ⊆ ctrl.dStarDomain ∧
      ∀ η ∈ ctrl.Omega r, 0 < ctrl.uNom η} := by
    refine ⟨hc'_pos, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
    · obtain ⟨hφ₁_sq, _, hφ₂_sq⟩ :=
        majorizationErratumCtrl_phi_bounds hε_ge_two hκ₀_pos hκ₀_le_a16 hκ₀_le_quad hη
      rw [ctrl.mem_dStarDomain_iff, ha_eq, hb_eq, min_eq_left ha_lt_b.le]
      have hquarter : (a / 4) ^ 2 + (a / 4) ^ 2 = a ^ 2 / 8 := by ring
      have hr2 : ctrl.rNorm η ^ 2 < a ^ 2 := by
        rw [ctrl.rNorm_sq]
        linarith [sq_pos_of_pos ha_pos]
      exact (Real.sqrt_lt' ha_pos).mpr (by rw [← ctrl.rNorm_sq]; exact hr2)
    · obtain ⟨hφ₁_sq, hφ₂_scaled_sq, _⟩ :=
        majorizationErratumCtrl_phi_bounds hε_ge_two hκ₀_pos hκ₀_le_a16 hκ₀_le_quad hη
      have hφ₁_abs : -(a / 4) ≤ ctrl.φ₁ (η 0) :=
        (abs_le_of_sq_le_sq' hφ₁_sq (by positivity)).1
      have hφ₂_abs : -(a / 4) ≤ (1 + ctrl.ε) * ctrl.φ₂ (η 1) :=
        (abs_le_of_sq_le_sq' hφ₂_scaled_sq (by positivity)).1
      rw [ctrl.uNom_eq_phi, ← ctrl.uStar_eq_ζ₂_sub_aParam, huStar_eq,
        majorizationErratumCtrl_β ε hε_ge_two]
      linarith
  have hc'_le_c0 : c' ≤ ctrl.cZeroStar := by
    rw [ctrl.cZeroStar_def]
    exact le_csSup (bddAbove_sublevel_dStar ctrl fun _ hr ↦ hr.2.1) hc'_in_S₀
  have hlv_c0 : lv ∈ Ioo 0 ctrl.cZeroStar := ⟨hlv_pos, by dsimp [c'] at hc'_le_c0; linarith⟩
  let lvMid : ℝ := (3 / 2) * lv
  have hlvMid_c0 : lvMid ∈ Ioo 0 ctrl.cZeroStar :=
    ⟨by positivity, by dsimp [lvMid]; dsimp [c'] at hc'_le_c0; linarith⟩
  obtain ⟨hsubMid, uMin, huMin_pos, huMin⟩ := ctrl.mem_Ioo_cZeroStar_spec hlvMid_c0
  have hRMid := ctrl.rMax_mem_Ioo hlvMid_c0.1 hsubMid
  obtain ⟨CR, hCR_pos, hCR⟩ := ctrl.deltaU_bound zero_lt_one ⟨hRMid.1, hRMid.2⟩
  let δ : ℝ := (1 / 2) * min 1 (uMin / CR)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min zero_lt_one (div_pos huMin_pos hCR_pos))
  have hlvMid_Sδ : lvMid ∈ {r : ℝ | 0 < r ∧ ctrl.Omega r ⊆ ctrl.dStarDomain ∧
      ∀ η ∈ ctrl.Omega r, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ ctrl.uApprox e₁ e₂ η} := by
    refine ⟨hlvMid_c0.1, hsubMid, fun η hη e₁ e₂ he ↦ ?_⟩
    have hδ1 : δ ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (min_le_left _ _)
    have hδu : CR * δ ≤ uMin := by
      have h1 : δ ≤ uMin / CR :=
        (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (min_le_right _ _)
      have := (le_div_iff₀ hCR_pos).mp h1; linarith
    have hdu := hCR η (ctrl.rNorm_le_rMax hη) e₁ e₂ (he.trans hδ1)
    have hdecomp : ctrl.uApprox e₁ e₂ η = ctrl.uNom η + ctrl.deltaU e₁ e₂ η := by
      rw [ctrl.deltaU_def, ctrl.uNom_def]; ring
    linarith [(abs_le.mp hdu).1, mul_le_mul_of_nonneg_left he hCR_pos.le, huMin η hη]
  have hlvMid_le_cDelta : lvMid ≤ ctrl.cDeltaStar δ := by
    rw [ctrl.cDeltaStar_def]
    exact le_csSup (bddAbove_sublevel_dStar ctrl fun _ hr ↦ hr.2.1) hlvMid_Sδ
  have hlv_cDelta : lv ∈ Ioo 0 (ctrl.cDeltaStar δ) :=
    ⟨hlv_pos, by dsimp [lvMid] at hlvMid_le_cDelta; linarith⟩
  have hmod_eq := majorizationErratumCtrl_model ε hε_ge_two
  refine ⟨ctrl, δ, lv, hmod_eq, hmod_eq.symm ▸ concretePredatorPreyModel_ζ₂_lt_ζ₁,
    hδ_pos, hlv_c0, hlv_cDelta, ?_⟩
  rw [ctrl.MC_div_mC_eq lv, ctrl.qParam_eq lv]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  let X : ℝ := ctrl.B₁ lv - ctrl.B₂ lv
  let y : ℝ := Real.exp (3 * X)
  let p : ℝ := (1 + ctrl.ε) * ctrl.qZero
  have hy_pos : 0 < y := Real.exp_pos _
  have hp_pos : 0 < p := mul_pos ctrl.one_add_ε_pos ctrl.qZero_pos
  have hX_eq : X = (lv / a) * (1 - q₀ / (1 + ε)) := by
    dsimp [X]; rw [ctrl.B₁_def, ctrl.B₂_def, ha_eq, hb_eq, majorizationErratumCtrl_ε ε hε_ge_two]
    have hq0_ab : q₀ = a / b := cBase.qZero_eq_aParam_div_bParam
    rw [hq0_ab]
    field_simp [ha_pos.ne', hb_pos.ne', show (1 : ℝ) + ε ≠ 0 by positivity]; ring
  have h1_sub_gt : 1 / 2 < 1 - q₀ / (1 + ε) := by
    have : q₀ / (1 + ε) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1_sub_lt : 1 - q₀ / (1 + ε) < 1 := by
    have : 0 < q₀ / (1 + ε) := by positivity
    linarith
  have h3X_upper : 3 * X < 1 / 2 := by
    rw [hX_eq]
    have hlva : lv / a ≤ 1 / 16 := by
      dsimp [lv]
      have h1 : κ₀ / (1 + ε) ≤ κ₀ := div_le_self hκ₀_pos.le (by linarith)
      have h2 : κ₀ / a ≤ 1 / 16 := (div_le_iff₀ ha_pos).mpr (by linarith [hκ₀_le_a16])
      exact (div_le_div_of_nonneg_right h1 ha_pos.le).trans h2
    have hlva_pos : 0 < lv / a := div_pos hlv_pos ha_pos
    have hmul : (lv / a) * (1 - q₀ / (1 + ε)) < (lv / a) * 1 :=
      mul_lt_mul_of_pos_left h1_sub_lt hlva_pos
    linarith
  have hy_lt_two : y < 2 := (Real.exp_lt_exp.mpr h3X_upper).trans_le exp_half_le_two
  have hy_sub_gt : 3 * κ₀ / (2 * a * (1 + ε)) < y - 1 := by
    have hlin : 3 * X ≤ y - 1 := by dsimp [y]; linarith [Real.add_one_le_exp (3 * X)]
    have hgt : 3 * κ₀ / (2 * a * (1 + ε)) < 3 * X := by
      rw [hX_eq]; dsimp [lv]
      have hpos_lva : 0 < κ₀ / (1 + ε) / a := by positivity
      have hmul : 3 * ((κ₀ / (1 + ε) / a) * (1 / 2)) <
          3 * ((κ₀ / (1 + ε) / a) * (1 - q₀ / (1 + ε))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1_sub_gt hpos_lva) (by norm_num)
      calc 3 * κ₀ / (2 * a * (1 + ε))
          = 3 * ((κ₀ / (1 + ε) / a) * (1 / 2)) := by
            field_simp [ha_pos.ne', show (1 : ℝ) + ε ≠ 0 by positivity]
        _ < 3 * ((κ₀ / (1 + ε) / a) * (1 - q₀ / (1 + ε))) := hmul
    linarith
  have hp2_gt : y ^ 2 < p ^ 2 * (y - 1) := by
    have hy2_lt : y ^ 2 < (2 : ℝ) ^ 2 := pow_lt_pow_left₀ hy_lt_two hy_pos.le (by norm_num)
    have hp_eq : p = (1 + ε) * q₀ := by
      dsimp [p]; rw [majorizationErratumCtrl_ε, hq₀_eq]
    have hε_ge : 5 / rate ≤ ε := le_max_right 2 (5 / rate)
    have h1ε_rate : 5 < (1 + ε) * rate := by
      have h1 : 5 ≤ ε * rate := (div_le_iff₀ hrate_pos).mp hε_ge
      linarith
    have hprod : (1 + ε) * rate < p ^ 2 * (y - 1) := by
      calc (1 + ε) * rate
          = ((1 + ε) * q₀) ^ 2 * (3 * κ₀ / (2 * a * (1 + ε))) := by
            dsimp [rate]; field_simp [ha_pos.ne', show (1 : ℝ) + ε ≠ 0 by positivity]
        _ < ((1 + ε) * q₀) ^ 2 * (y - 1) :=
            mul_lt_mul_of_pos_left hy_sub_gt (sq_pos_of_pos (mul_pos (by linarith) hq₀_pos))
        _ = p ^ 2 * (y - 1) := by rw [hp_eq]
    norm_num at hy2_lt
    linarith
  have hsum_lt_p : p * y⁻¹ + (p * y⁻¹)⁻¹ < p := by
    have hinv : (p * y⁻¹)⁻¹ = y / p := by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rw [hinv, ← div_eq_mul_inv]
    have hden_pos : 0 < y * p := mul_pos hy_pos hp_pos
    have h1 : p / y + y / p = (p ^ 2 + y ^ 2) / (y * p) := by
      field_simp [hy_pos.ne', hp_pos.ne']
    rw [h1, div_lt_iff₀ hden_pos]
    have hdiff : 0 < p * (y * p) - (p ^ 2 + y ^ 2) := by
      rw [show p * (y * p) - (p ^ 2 + y ^ 2) = p ^ 2 * (y - 1) - y ^ 2 by ring]
      exact sub_pos.mpr hp2_gt
    exact sub_pos.mp hdiff
  have hq_rew : p * Real.exp (-3 * (ctrl.B₁ lv - ctrl.B₂ lv)) = p * y⁻¹ := by
    dsimp [y, X]; rw [← Real.exp_neg, show -(3 * (ctrl.B₁ lv - ctrl.B₂ lv)) =
      -3 * (ctrl.B₁ lv - ctrl.B₂ lv) by ring]
  change p * Real.exp (-3 * (ctrl.B₁ lv - ctrl.B₂ lv)) +
      (p * Real.exp (-3 * (ctrl.B₁ lv - ctrl.B₂ lv)))⁻¹ <
    max (max (Real.exp (3 * (ctrl.B₁ lv - ctrl.B₂ lv)))
      (Real.exp (-3 * (ctrl.B₁ lv - ctrl.B₂ lv)))) (max p p⁻¹)
  rw [hq_rew]
  exact hsum_lt_p.trans_le ((le_max_left p p⁻¹).trans (le_max_right _ _))

end ErrataCounterexamples

end Papers.arxiv_2604_03892

end
