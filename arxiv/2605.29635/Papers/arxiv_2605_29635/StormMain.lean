module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635 (v1), https://arxiv.org/abs/2605.29635.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.StormComplexity
public import Papers.arxiv_2605_29635.StormSchedule

/-!
# Main Convergence Rates and Oracle Complexity of MoSSP-R (`arXiv:2605.29635v1`)

Formalizes Theorem 3.2 (`O(ε⁻³)` oracle complexity with initial approximate feasibility) and
Corollary 3.2 (`O(ε⁻⁴)` oracle complexity without initial feasibility) from Section 3.3 and
Appendix C.5 of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop
Stochastic Penalty Method for Nonconvex Constrained DC-Regularized Optimization"*
(`arXiv:2605.29635v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.storm_rate_with_init_feasibility`,
  `Papers.arxiv_2605_29635.storm_oracle_complexity_eps_stationary`,
  `Papers.arxiv_2605_29635.storm_oracle_complexity_eps_kkt`: Theorem 3.2 (`O(ε⁻³)`).
- `Papers.arxiv_2605_29635.storm_rate_without_init_feasibility`,
  `Papers.arxiv_2605_29635.storm_corollary37_eps_stationary`,
  `Papers.arxiv_2605_29635.storm_corollary37_eps_kkt`: Corollary 3.2 (`O(ε⁻⁴)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 3. Theorem 3.2 and Corollary 3.2: Convergence Rates & Oracle Complexity -/

section Theorem32AndCorollary32

section PrivateHelpers

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

private lemma primalObj_toReal_eq (hprop : TauCeti.IsProper h) {x : PrimalSpace n}
    (hx : h x ≠ ⊤) : (primalObj f h g x).toReal = f x + (h x).toReal - g x := by
  have hx_coe : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx (hprop.ne_bot x)).symm
  conv_lhs => rw [primalObj_apply, hx_coe, ← EReal.coe_add, EReal.toReal_coe]
  ring

private lemma storm_rate_of_schedule {b₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ μ₀ α₀ β l τ scale a b : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 2 * l) (hρ₀ : 0 < ρ₀)
    (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1) (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    {K : ℕ} (hK : 0 < K) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) (hscale : 1 ≤ scale)
    (he1 : l - 1 + a ≤ -τ) (he2 : τ - 1 + b ≤ -τ) (he3 : -l - 1 + a ≤ -τ)
    (he4 : -2 * l + τ - 1 + b ≤ -τ)
    (hA : potentialVal f c h g (stormRho ρ₀ l K) (stormMu ρ₀ L_f G C L_c μ₀ l K) w₀ -
        potentialLowerBound f h g G (stormMu ρ₀ L_f G C L_c μ₀ l K) + 1 ≤ scale * (K : ℝ) ^ a)
    (hB : ∫ ω, ‖mosspRError f tf c h g (fun _ ↦ stormRho ρ₀ l K)
        (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K)
        (fun _ ↦ stormAlpha α₀ μ₀ τ K) β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P ≤ scale * (K : ℝ) ^ b) :
    let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ l K
    let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K
    let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ τ K
    stormCritLHS P f tf c h g ρ μ α β w₀ ξ₀ ξ K ≤
      (stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale) * (K : ℝ) ^ (-τ) ∧
    stormAdjLHS P tf c h g ρ μ α β w₀ ξ₀ ξ K ≤
      (stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale) * (K : ℝ) ^ (-τ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hrate := storm_rate_explicit P hAss hOracle hMSS hIID (l := l) (τ := τ) hτ_pos hτ_le
    hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos hα₀_lb hα₀_ub hβ_pos hβ_le hK w₀ hw₀
  have hbnd : ∀ {X s e : ℝ}, X ≤ scale * (K : ℝ) ^ s → e + s ≤ -τ →
      (K : ℝ) ^ e * X ≤ scale * (K : ℝ) ^ (-τ) := fun {X s e} hX hes ↦ calc
    (K : ℝ) ^ e * X ≤ (K : ℝ) ^ e * (scale * (K : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = scale * (K : ℝ) ^ (e + s) := by rw [mul_left_comm, Real.rpow_add hK_pos]
    _ ≤ scale * (K : ℝ) ^ (-τ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK_ge hes) (by linarith)
  have h3 : (K : ℝ) ^ (-τ) ≤ scale * (K : ℝ) ^ (-τ) := le_mul_of_one_le_left (by positivity) hscale
  refine ⟨hrate.1.trans ((mul_le_mul_of_nonneg_left (max_le (hbnd hA he1) (max_le (hbnd hB he2) h3))
      (stormC1_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos).le).trans_eq (by ring)),
    hrate.2.trans ((mul_le_mul_of_nonneg_left (max_le (hbnd hA he3) (max_le (hbnd hB he4) h3))
      (stormC2_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos).le).trans_eq (by ring))⟩

private lemma storm_kkt_bundle {b₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K) :
    IsProbabilityMeasure (randomizedOutputMeasure P K) ∧
      Integrable (fun p : Ω × Fin K ↦
        ‖randomizedStep (mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ) p‖ ^ 2)
        (randomizedOutputMeasure P K) ∧
      Integrable (fun p : Ω × Fin K ↦
        ‖randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) p -
          randomizedStep (fun k ω ↦ proxOp (μ k) (realToEReal g)
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd) p‖ ^ 2)
        (randomizedOutputMeasure P K) ∧
      ∀ᵐ p ∂(randomizedOutputMeasure P K),
        InKKTInclusionAt f c h g
          (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) p)
          (randomizedStep (fun k ω ↦ proxOp (μ k) (realToEReal g)
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd) p)
          (randomizedStep (mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ) p)
          (randomizedStep (fun k ω ↦ ρ k • c
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst) p) := by
  simp only [randomizedStep_apply, randomizedOutput_apply]
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  refine ⟨isProbabilityMeasure_randomizedOutputMeasure P hK,
    integrable_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.1 k),
    integrable_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.2.1 k),
    ae_randomizedOutputMeasure (fun k _ ↦
      ae_mosspRResidual_inKKTInclusionAt (tf := tf) (ρ := ρ) (α := α)
        hAss hb.pos_mu β w₀ ξ₀ ξ k)⟩

private lemma isStochasticEpsStationary_of_storm_bounds {b₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hμ_const : ∀ k, μ k = μ 0) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K)
    {ε : ℝ}
    (hcrit : max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
          proxOp (μ 0) (realToEReal g)
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤ ε ^ 2)
    (hinf : ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤ ε ^ 2) :
    IsStochasticEpsStationary (randomizedOutputMeasure P K) f c h g ε
      (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst)) := by
  obtain ⟨hProb, hI1, hI2, hae⟩ := storm_kkt_bundle P hAss hOracle hIID hb w₀ hw₀ hK
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  rw [isStochasticEpsStationary_def]
  refine ⟨hProb, _, _, _, hI1, hI2, ?_, hae, ?_, ?_⟩
  · simp only [randomizedOutput_apply]
    exact integrable_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.2.2.2 k)
  · simpa only [randomizedStep_apply, randomizedOutput_apply, hμ_const] using hcrit
  · simpa only [randomizedOutput_apply] using hinf

private lemma isStochasticEpsKKT_of_storm_bounds {b₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (hμ_const : ∀ k, μ k = μ 0) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K)
    {ε : ℝ}
    (hcrit : max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
          proxOp (μ 0) (realToEReal g)
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤ ε ^ 2)
    (hfeas : ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤ ε ^ 2) :
    IsStochasticEpsKKT (randomizedOutputMeasure P K) f c h g ε
      (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst)) := by
  obtain ⟨hProb, hI1, hI2, hae⟩ := storm_kkt_bundle P hAss hOracle hIID hb w₀ hw₀ hK
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  rw [isStochasticEpsKKT_def]
  refine ⟨hProb, _, _, _, hI1, hI2, ?_, hae, ?_, ?_⟩
  · simp only [randomizedOutput_apply]
    exact integrable_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.2.2.1 k)
  · simpa only [randomizedStep_apply, randomizedOutput_apply, hμ_const] using hcrit
  · simpa only [randomizedOutput_apply] using hfeas

private lemma storm_rate_with_init_feasibility_main
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ρ₀ μ₀ α₀ β c_b c₀ F₀ : ℝ} (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀) (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hc_b : 0 < c_b)
    (K b₀ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hK : 0 < K) (hb₀_ge : c_b * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (b₀ : ℝ)) (w₀ : JointSpace n)
    (hw₀_eq : w₀.fst = w₀.snd) (hw₀_dom : h w₀.fst ≠ ⊤)
    (hc₀_le : ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 3 : ℝ)))
    (hF₀_le : (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀) :
    let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
    let scale := max (max F₀ 0 + ρ₀ * max c₀ 0 / 2 + G ^ 2 * μ₀ / Lbar + 1) (max (σ ^ 2 / c_b) 1)
    let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 3) K
    let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K
    let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K
    stormCritLHS P f tf c h g ρ μ α β w₀ ξ₀ ξ K ≤
      (stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale) * (K : ℝ) ^ (-(2 / 3 : ℝ)) ∧
    stormAdjLHS P tf c h g ρ μ α β w₀ ξ₀ ξ K ≤
      (stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale) * (K : ℝ) ^ (-(2 / 3 : ℝ)) := by
  dsimp only
  set Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  have hLbar_pos := lbar_pos_of_ass hAss hρ₀
  let A_bd := max F₀ 0 + ρ₀ * max c₀ 0 / 2 + G ^ 2 * μ₀ / Lbar + 1
  let scale := max A_bd (max (σ ^ 2 / c_b) 1)
  have hscale_ge1 : 1 ≤ scale := (le_max_right _ _).trans (le_max_right _ _)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK13_ge : 1 ≤ (K : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hK) (by norm_num)
  have hb₀_pos : 0 < b₀ := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hc_b (by positivity)) hb₀_ge)
  set ρConst := stormRho ρ₀ (1 / 3) K; set μConst := stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K
  set αConst := stormAlpha α₀ μ₀ (2 / 3) K
  have hμ_pos : 0 < μConst := by dsimp [μConst]; rw [stormMu_def]; positivity
  have hμ_le : μConst ≤ μ₀ / Lbar := by
    dsimp [μConst]; rw [stormMu_def]
    exact div_le_div_of_nonneg_left hμ₀_pos.le hLbar_pos
      (le_mul_of_one_le_left hLbar_pos.le hK13_ge)
  have hpot_eq : potentialVal f c h g ρConst μConst w₀ =
      potentialVal f c h g ρConst μConst (mkJoint w₀.fst w₀.fst) := by
    simp only [potentialVal_def, mkJoint_fst, mkJoint_snd, hw₀_eq]
  have hA_le : potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst + 1 ≤
      scale * (K : ℝ) ^ (0 : ℝ) := by
    have hp := potentialVal_w0_sub_lowerBound_le hAss hμ_pos w₀.fst (ρ := ρConst) (μBar := μConst)
    rw [← hpot_eq, ← primalObj_toReal_eq hAss.proper_h hw₀_dom] at hp
    have hρc : ρConst / 2 * ‖c w₀.fst‖ ^ 2 ≤ ρ₀ * max c₀ 0 / 2 := calc
      ρConst / 2 * ‖c w₀.fst‖ ^ 2 ≤ ρConst / 2 * (max c₀ 0 * (K : ℝ) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hc₀_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity))) (by dsimp [ρConst]; rw [stormRho_def]; positivity)
      _ = ρ₀ / 2 * max c₀ 0 * ((K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (-(1 / 3 : ℝ))) := by
          dsimp [ρConst]; rw [stormRho_def]; ring
      _ = ρ₀ * max c₀ 0 / 2 := by rw [← Real.rpow_add hK_pos]; norm_num; ring
    have hGμ : G ^ 2 * (μConst + μConst) / 2 ≤ G ^ 2 * μ₀ / Lbar := calc
      G ^ 2 * (μConst + μConst) / 2 = G ^ 2 * μConst := by ring
      _ ≤ G ^ 2 * (μ₀ / Lbar) := by gcongr
      _ = G ^ 2 * μ₀ / Lbar := by ring
    rw [Real.rpow_zero, mul_one]
    have hA_bd : potentialVal f c h g ρConst μConst w₀ -
        potentialLowerBound f h g G μConst + 1 ≤ A_bd := by
      dsimp [A_bd]; linarith [le_max_left F₀ 0]
    exact hA_bd.trans (le_max_left _ _)
  have hB_le : ∫ ω, ‖mosspRError f tf c h g (fun _ ↦ ρConst) (fun _ ↦ μConst)
      (fun _ ↦ αConst) β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P ≤ scale * (K : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hb0 := expected_norm_mosspRError_zero_le (P := P) (h := h) (g := g)
      hAss.diff_f hAss.diff_c hOracle hIID (fun _ ↦ ρConst) (fun _ ↦ μConst) (fun _ ↦ αConst)
      β w₀ hb₀_pos
    have hdiv : σ ^ 2 / (b₀ : ℝ) ≤ (σ ^ 2 / c_b) * (K : ℝ) ^ (-(1 / 3 : ℝ)) := by
      refine (div_le_div_of_nonneg_left (sq_nonneg σ)
        (mul_pos hc_b (by positivity)) hb₀_ge).trans_eq ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg hK_pos.le]
    exact hb0.trans (hdiv.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
  exact storm_rate_of_schedule P hAss hOracle hMSS hIID (l := 1 / 3) (τ := 2 / 3) (a := 0)
    (b := -(1 / 3)) (by norm_num) (by norm_num) hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos hα₀_lb hα₀_ub hβ_pos
    hβ_le hK w₀ hw₀_dom hscale_ge1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hA_le hB_le

end PrivateHelpers

private lemma rpow_neg_le_sq_of_ge {M ε p q : ℝ} {K : ℕ} (hM : 0 < M) (hε : 0 < ε)
    (hp : 0 < p) (hpq : p * q = 1) (hK_ge : M ^ q * ε ^ (-(2 * q)) ≤ (K : ℝ)) :
    M * (K : ℝ) ^ (-p) ≤ ε ^ 2 := by
  have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hK_ge (neg_nonpos.mpr hp.le)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hε.le, show q * -p = -(p * q) by ring, hpq, Real.rpow_neg_one,
    show -(2 * q) * -p = 2 * (p * q) by ring, hpq, mul_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrp
  exact (mul_le_mul_of_nonneg_left hrp hM.le).trans_eq (by field_simp)

private lemma one_le_rpow_neg_nat {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : ℕ) :
    (1 : ℝ) ≤ ε ^ (-(p : ℝ)) := by
  rw [Real.rpow_neg hε.le, one_le_inv₀ (Real.rpow_pos_of_pos hε p)]
  exact Real.rpow_le_one hε.le hε1 (Nat.cast_nonneg p)

/-- **Theorem 3.2** (`sections/algorithm.tex:263-283`, convergence rate part): with `l = 1/3`,
`τ = 2/3`, initial approximate feasibility `‖c(x⁰)‖² ≤ c₀ K^{-1/3}`, and initial batch
`b₀ ≥ c_b K^{1/3}`, **MoSSP-R** attains `O(K^{-2/3})` criticality, infeasible stationarity,
and (under `IsNonsingularAlongIterates`) constraint violation bounds. -/
theorem storm_rate_with_init_feasibility.{u, v} {n m : ℕ} {Ξ : Type u} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β c_b c₀ F₀ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hc_b : 0 < c_b) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (K b₀ : ℕ) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ),
        IsIIDStormSampleSeq P ν ξ₀ ξ → 0 < K → c_b * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (b₀ : ℝ) →
        ∀ w₀ : JointSpace n, w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ →
          ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 3 : ℝ)) →
          (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
          let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 3) K
          let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K
          let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K
          max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
                ∂(randomizedOutputMeasure P K))
              (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g)
                  (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
                ∂(randomizedOutputMeasure P K)) ≤ C₁ * (K : ℝ) ^ (-(2 / 3 : ℝ)) ∧
          ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
              (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
              ∂(randomizedOutputMeasure P K) ≤ C₂ * (K : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      (∀ (δ : ℝ), 0 < δ → ∃ C₃ > 0, ∀ (K b₀ : ℕ) {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ),
        IsIIDStormSampleSeq P ν ξ₀ ξ → 0 < K → c_b * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (b₀ : ℝ) →
        ∀ w₀ : JointSpace n, w₀.fst = w₀.snd → h w₀.fst ≠ ⊤ →
          ‖c w₀.fst‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 3 : ℝ)) →
          (primalObj f h g w₀.fst).toReal - primalInf f h g ≤ F₀ →
          let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 3) K
          let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K
          let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K
          IsNonsingularAlongIterates P c
            (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) δ →
          ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
              ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-(2 / 3 : ℝ))) := by
  let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  let scale := max (max F₀ 0 + ρ₀ * max c₀ 0 / 2 + G ^ 2 * μ₀ / Lbar + 1) (max (σ ^ 2 / c_b) 1)
  have hscale_ge1 : 1 ≤ scale := (le_max_right _ _).trans (le_max_right _ _)
  let C₁ := stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale
  let C₂ := stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale
  have hC₁_pos : 0 < C₁ :=
    mul_pos (stormC1_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos) (by linarith)
  have hC₂_pos : 0 < C₂ :=
    mul_pos (stormC2_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos) (by linarith)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos,
    fun K b₀ Ω _ P _ ξ₀ ξ hIID hK hb₀ w₀ hw₀_eq hw₀_dom hc₀_le hF₀_le ↦ by
      have hm := storm_rate_with_init_feasibility_main hAss hOracle hMSS hρ₀ hμ₀_pos hμ₀_ρ₀
        hα₀_pos hα₀_lb hα₀_ub hβ_pos hβ_le hc_b K b₀ P ξ₀ ξ hIID hK hb₀ w₀ hw₀_eq hw₀_dom
        hc₀_le hF₀_le
      dsimp only at hm; rw [stormCritLHS_def, stormAdjLHS_def] at hm; exact hm,
    fun δ hδ ↦ ⟨C₂ / δ ^ 2, by positivity,
      fun K b₀ Ω _ P _ ξ₀ ξ hIID hK hb₀ w₀ hw₀_eq hw₀_dom hc₀_le hF₀_le hns ↦ ?_⟩⟩
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 3) (by norm_num) hρ₀ hμ₀_pos
    hμ₀_ρ₀ hβ_pos hβ_le
  have hinf := (storm_rate_with_init_feasibility_main hAss hOracle hMSS hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos
    hα₀_lb hα₀_ub hβ_pos hβ_le hc_b K b₀ P ξ₀ ξ hIID hK hb₀ w₀ hw₀_eq hw₀_dom hc₀_le hF₀_le).2
  rw [stormAdjLHS_def] at hinf
  exact (randomizedOutput_c_sq_le_of_adjoint (B_adj := C₂ * (K : ℝ) ^ (-(2 / 3 : ℝ)))
    hAss hOracle hIID hb w₀ hw₀_dom hK hns hinf).trans_eq (by ring)

private lemma storm_thm36_calls_le {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    let K : ℕ := Nat.ceil (M ^ (3 / 2 : ℝ) * ε ^ (-3 : ℝ))
    let b₀ : ℕ := Nat.ceil ((K : ℝ) ^ (1 / 3 : ℝ))
    0 < K ∧ 0 < b₀ ∧ 1 * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (b₀ : ℝ) ∧ M * (K : ℝ) ^ (-(2 / 3 : ℝ)) ≤ ε ^ 2 ∧
      (stormOracleCalls b₀ K : ℝ) ≤ (3 * M ^ (3 / 2 : ℝ)) * ε ^ (-3 : ℝ) + 4 ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (3 * M ^ (3 / 2 : ℝ) + 4) * ε ^ (-3 : ℝ)) := by
  dsimp only
  set A_K := M ^ (3 / 2 : ℝ); set K := Nat.ceil (A_K * ε ^ (-3 : ℝ))
  set b₀ := Nat.ceil ((K : ℝ) ^ (1 / 3 : ℝ))
  have hA_K : 0 < A_K := Real.rpow_pos_of_pos hM _
  have hK : 0 < K := Nat.ceil_pos.mpr (mul_pos hA_K (Real.rpow_pos_of_pos hε _))
  have hK13_pos : 0 < (K : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK) _
  have hb₀ : 0 < b₀ := Nat.ceil_pos.mpr hK13_pos
  have hb₀_ge : 1 * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (b₀ : ℝ) := by rw [one_mul]; exact Nat.le_ceil _
  have hK_ge : M ^ (3 / 2 : ℝ) * ε ^ (-(2 * (3 / 2 : ℝ))) ≤ (K : ℝ) := by
    rw [show -(2 * (3 / 2 : ℝ)) = (-3 : ℝ) by norm_num]; exact Nat.le_ceil _
  have hK_bound := rpow_neg_le_sq_of_ge hM hε (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) hK_ge
  have hcalls : (stormOracleCalls b₀ K : ℝ) ≤ 3 * A_K * ε ^ (-3 : ℝ) + 4 := by
    have hb₀_lt : (b₀ : ℝ) < (K : ℝ) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one hK13_pos.le
    have hK13_le : (K : ℝ) ^ (1 / 3 : ℝ) ≤ (K : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (K : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hK) (by norm_num)
    have hK_lt : (K : ℝ) < A_K * ε ^ (-3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [stormOracleCalls_eq]; push_cast; linarith
  refine ⟨hK, hb₀, hb₀_ge, hK_bound, hcalls, fun hε1 ↦ ?_⟩
  have h1_le := one_le_rpow_neg_nat hε hε1 3; rw [Nat.cast_ofNat] at h1_le; linarith

/-- **Theorem 3.2** (`sections/algorithm.tex:263-283`, `O(ε⁻³)` oracle complexity for a stochastic
`ε`-stationary point): under initial approximate feasibility `‖c(x₀(K))‖² ≤ c₀ K^{-1/3}` and
`b₀ = ⌈K^{1/3}⌉`, **MoSSP-R** returns a stochastic `ε`-stationary point using at most
`C_ord ε⁻³ + C_1` oracle calls. -/
theorem storm_oracle_complexity_eps_stationary {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ c₀ F₀ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {Ω : ℕ → Type*} [∀ b₀, MeasurableSpace (Ω b₀)]
    (P : ∀ b₀, Measure (Ω b₀)) [∀ b₀, IsProbabilityMeasure (P b₀)]
    (ξ₀ : ∀ b₀, Fin b₀ → Ω b₀ → Ξ) (ξ : ∀ b₀, ℕ → Ω b₀ → Ξ)
    (hIID : ∀ b₀, IsIIDStormSampleSeq (P b₀) ν (ξ₀ b₀) (ξ b₀))
    (x₀ : ℕ → PrimalSpace n) (hx₀_dom : ∀ K, 0 < K → h (x₀ K) ≠ ⊤)
    (hx₀_feas : ∀ K, 0 < K → ‖c (x₀ K)‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 3 : ℝ)))
    (hx₀_gap : ∀ K, 0 < K → (primalObj f h g (x₀ K)).toReal - primalInf f h g ≤ F₀) :
    ∃ C_ord > 0, ∃ C_1 > 0, ∀ ε > 0, ∃ (K b₀ : ℕ) (ρ μ α : ℕ → ℝ) (β : ℝ),
      0 < K ∧ 0 < b₀ ∧ 0 < β ∧ β ≤ 1 ∧
      HasMonotoneStepBounds ρ μ 1 L_f G C L_c β ∧ HasStormCoupling μ α L_f ∧
      IsStochasticEpsStationary (randomizedOutputMeasure (P b₀) K) f c h g ε
        (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β
          (mkJoint (x₀ K) (x₀ K)) (ξ₀ b₀) (ξ b₀) k ω).fst)) ∧
      (stormOracleCalls b₀ K : ℝ) ≤ C_ord * ε ^ (-3 : ℝ) + C_1 ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (C_ord + C_1) * ε ^ (-3 : ℝ)) := by
  obtain ⟨μ₀, α₀, hμ₀_pos, hμ₀_ρ₀, _, hα₀_pos, hα₀_lb, hα₀_ub⟩ :=
    exists_admissible_stormConstants hAss (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C₁, hC₁, C₂, _, hrate, _⟩ := storm_rate_with_init_feasibility (c₀ := c₀)
    (F₀ := F₀) (ν := ν) (tf := tf) hAss hOracle hMSS (by norm_num) hμ₀_pos hμ₀_ρ₀
    hα₀_pos hα₀_lb hα₀_ub zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 1)
  let M := max C₁ C₂
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨3 * M ^ (3 / 2 : ℝ), by positivity, 4, by norm_num, fun ε hε ↦ ?_⟩
  let K : ℕ := Nat.ceil (M ^ (3 / 2 : ℝ) * ε ^ (-3 : ℝ))
  let b₀ : ℕ := Nat.ceil ((K : ℝ) ^ (1 / 3 : ℝ))
  obtain ⟨hK, hb₀, hb₀_ge, hK_bound, hcalls, hcalls1⟩ := storm_thm36_calls_le hM hε
  let ρ : ℕ → ℝ := fun _ ↦ stormRho 1 (1 / 3) K
  let μ : ℕ → ℝ := fun _ ↦ stormMu 1 L_f G C L_c μ₀ (1 / 3) K
  let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K
  have hbd := hrate K b₀ (P b₀) (ξ₀ b₀) (ξ b₀) (hIID b₀) hK hb₀_ge (mkJoint (x₀ K) (x₀ K))
    (by simp) (by simpa using hx₀_dom K hK) (by simpa using hx₀_feas K hK)
    (by simpa using hx₀_gap K hK)
  have hcrit : _ ≤ ε ^ 2 := hbd.1.trans ((mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
    (by positivity)).trans hK_bound)
  have hinf : _ ≤ ε ^ 2 := hbd.2.trans ((mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
    (by positivity)).trans hK_bound)
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 3) (by norm_num) one_pos
    hμ₀_pos hμ₀_ρ₀ one_pos le_rfl
  have hs := hasStormCoupling_stormSchedule hAss hK (l := 1 / 3) (τ := 2 / 3) (by norm_num)
    (by norm_num) one_pos hμ₀_pos hα₀_pos hα₀_lb hα₀_ub
  exact ⟨K, b₀, ρ, μ, α, 1, hK, hb₀, zero_lt_one, le_rfl, hb, hs,
    isStochasticEpsStationary_of_storm_bounds (P b₀) hAss hOracle (hIID b₀) hb (fun _ ↦ rfl)
      (mkJoint (x₀ K) (x₀ K)) (by simpa only [mkJoint_fst] using hx₀_dom K hK) hK hcrit hinf,
    hcalls, hcalls1⟩

/-- **Theorem 3.2** (`sections/algorithm.tex:263-283`, `O(ε⁻³)` oracle complexity for a stochastic
`ε`-KKT point): under uniform `δ > 0` constraint nonsingularity `IsNonsingularAlongIterates`
along the `K^{1/3}` STORM schedule and initial approximate feasibility
`‖c(x₀(K))‖² ≤ c₀ K^{-1/3}`, **MoSSP-R** returns a stochastic `ε`-KKT point using at most
`C_ord ε⁻³ + C_1` oracle calls. -/
theorem storm_oracle_complexity_eps_kkt {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β c₀ F₀ δ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    {Ω : ℕ → Type*} [∀ b₀, MeasurableSpace (Ω b₀)]
    (P : ∀ b₀, Measure (Ω b₀)) [∀ b₀, IsProbabilityMeasure (P b₀)]
    (ξ₀ : ∀ b₀, Fin b₀ → Ω b₀ → Ξ) (ξ : ∀ b₀, ℕ → Ω b₀ → Ξ)
    (hIID : ∀ b₀, IsIIDStormSampleSeq (P b₀) ν (ξ₀ b₀) (ξ b₀))
    (x₀ : ℕ → PrimalSpace n) (hx₀_dom : ∀ K, 0 < K → h (x₀ K) ≠ ⊤)
    (hx₀_feas : ∀ K, 0 < K → ‖c (x₀ K)‖ ^ 2 ≤ c₀ * (K : ℝ) ^ (-(1 / 3 : ℝ)))
    (hx₀_gap : ∀ K, 0 < K → (primalObj f h g (x₀ K)).toReal - primalInf f h g ≤ F₀)
    (hns : ∀ K : ℕ, 0 < K →
      let b₀ : ℕ := Nat.ceil ((K : ℝ) ^ (1 / 3 : ℝ))
      IsNonsingularAlongIterates (P b₀) c (fun k ω ↦
        (mosspRIter tf c h g (fun _ ↦ stormRho ρ₀ (1 / 3) K)
          (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K)
          (fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K) β
          (mkJoint (x₀ K) (x₀ K)) (ξ₀ b₀) (ξ b₀) k ω).fst) δ) :
    ∃ C_ord > 0, ∃ C_1 > 0, ∀ ε > 0, ∃ (K b₀ : ℕ) (ρ μ α : ℕ → ℝ),
      0 < K ∧ 0 < b₀ ∧
      HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧ HasStormCoupling μ α L_f ∧
      IsStochasticEpsKKT (randomizedOutputMeasure (P b₀) K) f c h g ε
        (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β
          (mkJoint (x₀ K) (x₀ K)) (ξ₀ b₀) (ξ b₀) k ω).fst)) ∧
      (stormOracleCalls b₀ K : ℝ) ≤ C_ord * ε ^ (-3 : ℝ) + C_1 ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (C_ord + C_1) * ε ^ (-3 : ℝ)) := by
  have hδ : 0 < δ := ((isNonsingularAlongIterates_def _ c _ δ).mp (hns 1 zero_lt_one)).1
  obtain ⟨C₁, hC₁, _, _, hrate, hrate_ns⟩ := storm_rate_with_init_feasibility (c₀ := c₀) (F₀ := F₀)
    (ν := ν) (tf := tf) hAss hOracle hMSS hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos hα₀_lb
    hα₀_ub hβ_pos hβ_le (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C₃, _, hfeas_rate⟩ := hrate_ns δ hδ
  let M := max C₁ C₃
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨3 * M ^ (3 / 2 : ℝ), by positivity, 4, by norm_num, fun ε hε ↦ ?_⟩
  let K : ℕ := Nat.ceil (M ^ (3 / 2 : ℝ) * ε ^ (-3 : ℝ))
  let b₀ : ℕ := Nat.ceil ((K : ℝ) ^ (1 / 3 : ℝ))
  obtain ⟨hK, hb₀, hb₀_ge, hK_bound, hcalls, hcalls1⟩ := storm_thm36_calls_le hM hε
  let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 3) K
  let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 3) K
  let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (2 / 3) K
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 3) (by norm_num) hρ₀
    hμ₀_pos hμ₀_ρ₀ hβ_pos hβ_le
  have hs := hasStormCoupling_stormSchedule hAss hK (l := 1 / 3) (τ := 2 / 3) (by norm_num)
    (by norm_num) hρ₀ hμ₀_pos hα₀_pos hα₀_lb hα₀_ub
  have hcrit_bd := (hrate K b₀ (P b₀) (ξ₀ b₀) (ξ b₀) (hIID b₀) hK hb₀_ge (mkJoint (x₀ K) (x₀ K))
    (by simp) (by simpa using hx₀_dom K hK) (by simpa using hx₀_feas K hK)
    (by simpa using hx₀_gap K hK)).1
  have hfeas_bd := hfeas_rate K b₀ (P b₀) (ξ₀ b₀) (ξ b₀) (hIID b₀) hK hb₀_ge
    (mkJoint (x₀ K) (x₀ K)) (by simp) (by simpa using hx₀_dom K hK)
    (by simpa using hx₀_feas K hK) (by simpa using hx₀_gap K hK) (hns K hK)
  have hcrit : _ ≤ ε ^ 2 := hcrit_bd.trans ((mul_le_mul_of_nonneg_right (le_max_left C₁ C₃)
    (by positivity)).trans hK_bound)
  have hfeas : _ ≤ ε ^ 2 := hfeas_bd.trans ((mul_le_mul_of_nonneg_right (le_max_right C₁ C₃)
    (by positivity)).trans hK_bound)
  exact ⟨K, b₀, ρ, μ, α, hK, hb₀, hb, hs,
    isStochasticEpsKKT_of_storm_bounds (P b₀) hAss hOracle (hIID b₀) hb (fun _ ↦ rfl)
      (mkJoint (x₀ K) (x₀ K)) (by simpa only [mkJoint_fst] using hx₀_dom K hK) hK hcrit hfeas,
    hcalls, hcalls1⟩

/-- **Corollary 3.2** (`sections/algorithm.tex:288-291`, convergence rate without initial
feasibility): for fixed `x₀` in `dom h`, fixed `b₀ > 0`, `l = 1/4`, and `τ = 1/2`, **MoSSP-R**
attains `O(K^{-1/2})` criticality, infeasible stationarity, and (under
`IsNonsingularAlongIterates`) constraint violation bounds. -/
theorem storm_rate_without_init_feasibility {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1) (hb₀ : 0 < b₀)
    (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ K : ℕ, 0 < K →
        let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 4) K
        let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K
        let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K
        let w₀ := mkJoint x₀ x₀
        max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
              ∂(randomizedOutputMeasure P K))
            (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
              proxOp (μ 0) (realToEReal g)
                (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
              ∂(randomizedOutputMeasure P K)) ≤ C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
            (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
            ∂(randomizedOutputMeasure P K) ≤ C₂ * (K : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ δ > 0, ∃ C₃ > 0, ∀ K : ℕ, 0 < K →
        let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 4) K
        let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K
        let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K
        let w₀ := mkJoint x₀ x₀
        IsNonsingularAlongIterates P c
          (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) δ →
        ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
            ∂(randomizedOutputMeasure P K) ≤ C₃ * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
  set Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  have hLbar_pos := lbar_pos_of_ass hAss hρ₀
  let gap₀ := max (f x₀ + (h x₀).toReal - g x₀ - primalInf f h g) 0 + G ^ 2 * μ₀ / Lbar + 1 +
    ρ₀ * C ^ 2 / 2
  let scale := max gap₀ (max (σ ^ 2 / (b₀ : ℝ)) 1)
  have hscale_ge1 : 1 ≤ scale := (le_max_right _ _).trans (le_max_right _ _)
  let C₁ := stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale
  let C₂ := stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β * scale
  have hC₁_pos : 0 < C₁ :=
    mul_pos (stormC1_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos) (by linarith)
  have hC₂_pos : 0 < C₂ :=
    mul_pos (stormC2_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos) (by linarith)
  have hmain : ∀ K : ℕ, 0 < K →
      let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 4) K
      let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K
      let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K
      let w₀ := mkJoint x₀ x₀
      max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
            ∂(randomizedOutputMeasure P K))
          (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
            proxOp (μ 0) (realToEReal g)
              (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
            ∂(randomizedOutputMeasure P K)) ≤ C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
          ∂(randomizedOutputMeasure P K) ≤ C₂ * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro K hK; dsimp only
    have hK14_ge : 1 ≤ (K : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hK) (by norm_num)
    set ρConst := stormRho ρ₀ (1 / 4) K; set μConst := stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K
    set αConst := stormAlpha α₀ μ₀ (1 / 2) K; set w₀ := mkJoint x₀ x₀
    have hμ_pos : 0 < μConst := by dsimp [μConst]; rw [stormMu_def]; positivity
    have hμ_le : μConst ≤ μ₀ / Lbar := by
      dsimp [μConst]; rw [stormMu_def]
      exact div_le_div_of_nonneg_left hμ₀_pos.le hLbar_pos
        (le_mul_of_one_le_left hLbar_pos.le hK14_ge)
    have hA_le : potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst + 1 ≤
        scale * (K : ℝ) ^ (1 / 4 : ℝ) := by
      have hp := potentialVal_w0_sub_lowerBound_le hAss hμ_pos x₀ (ρ := ρConst) (μBar := μConst)
      have hρc : ρConst / 2 * ‖c x₀‖ ^ 2 ≤ (ρ₀ * C ^ 2 / 2) * (K : ℝ) ^ (1 / 4 : ℝ) := calc
        ρConst / 2 * ‖c x₀‖ ^ 2 ≤ ρConst / 2 * C ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hAss.bound_c x₀) 2)
            (by dsimp [ρConst]; rw [stormRho_def]; positivity)
        _ = (ρ₀ * C ^ 2 / 2) * (K : ℝ) ^ (1 / 4 : ℝ) := by
            dsimp [ρConst]; rw [stormRho_def]; ring
      have hGμ : G ^ 2 * (μConst + μConst) / 2 ≤ G ^ 2 * μ₀ / Lbar := calc
        G ^ 2 * (μConst + μConst) / 2 = G ^ 2 * μConst := by ring
        _ ≤ G ^ 2 * (μ₀ / Lbar) := by gcongr
        _ = G ^ 2 * μ₀ / Lbar := by ring
      have hconst : max (f x₀ + (h x₀).toReal - g x₀ - primalInf f h g) 0 + G ^ 2 * μ₀ / Lbar + 1 ≤
          (max (f x₀ + (h x₀).toReal - g x₀ - primalInf f h g) 0 + G ^ 2 * μ₀ / Lbar + 1) *
            (K : ℝ) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right (by positivity) hK14_ge
      have hgap : potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst + 1 ≤
          gap₀ * (K : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp [gap₀, w₀]; linarith [le_max_left (f x₀ + (h x₀).toReal - g x₀ - primalInf f h g) 0]
      exact hgap.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hB_le : ∫ ω, ‖mosspRError f tf c h g (fun _ ↦ ρConst) (fun _ ↦ μConst)
        (fun _ ↦ αConst) β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P ≤ scale * (K : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      exact (expected_norm_mosspRError_zero_le (P := P) hAss.diff_f hAss.diff_c hOracle hIID
        (fun _ ↦ ρConst) (fun _ ↦ μConst) (fun _ ↦ αConst) β w₀ hb₀).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hr := storm_rate_of_schedule P hAss hOracle hMSS hIID (l := 1 / 4) (τ := 1 / 2)
      (a := 1 / 4) (b := 0) (by norm_num) (by norm_num) hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos hα₀_lb hα₀_ub
      hβ_pos hβ_le hK w₀ (by simpa [w₀] using hx₀) hscale_ge1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA_le hB_le
    dsimp only at hr; rw [stormCritLHS_def, stormAdjLHS_def] at hr; exact hr
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, hmain, fun δ hδ ↦ ⟨C₂ / δ ^ 2, by positivity, ?_⟩⟩
  intro K hK; dsimp only; intro hns
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 4) (by norm_num) hρ₀ hμ₀_pos
    hμ₀_ρ₀ hβ_pos hβ_le
  exact (randomizedOutput_c_sq_le_of_adjoint hAss hOracle hIID hb (mkJoint x₀ x₀)
    (by simpa using hx₀) hK hns (hmain K hK).2).trans_eq (by ring)

private lemma storm_cor37_calls_le {M ε : ℝ} (b₀ : ℕ) (hM : 0 < M) (hε : 0 < ε) :
    let K : ℕ := Nat.ceil (M ^ 2 * ε ^ (-4 : ℝ))
    0 < K ∧ M * (K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 2 ∧
      (stormOracleCalls b₀ K : ℝ) ≤ (2 * M ^ 2) * ε ^ (-4 : ℝ) + (b₀ + 2 : ℝ) ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (2 * M ^ 2 + b₀ + 2) * ε ^ (-4 : ℝ)) := by
  dsimp only
  set K := Nat.ceil (M ^ 2 * ε ^ (-4 : ℝ))
  have hK : 0 < K := Nat.ceil_pos.mpr (mul_pos (sq_pos_of_pos hM) (Real.rpow_pos_of_pos hε _))
  have hK_ge : M ^ (2 : ℝ) * ε ^ (-(2 * (2 : ℝ))) ≤ (K : ℝ) := by
    rw [Real.rpow_two, show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num]; exact Nat.le_ceil _
  have hK_bound := rpow_neg_le_sq_of_ge hM hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hK_ge
  have hcalls : (stormOracleCalls b₀ K : ℝ) ≤ 2 * M ^ 2 * ε ^ (-4 : ℝ) + (b₀ + 2 : ℝ) := by
    have hK_lt : (K : ℝ) < M ^ 2 * ε ^ (-4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [stormOracleCalls_eq]; push_cast; linarith
  refine ⟨hK, hK_bound, hcalls, fun hε1 ↦ ?_⟩
  have h1_le := one_le_rpow_neg_nat hε hε1 4; rw [Nat.cast_ofNat] at h1_le
  nlinarith [show (0 : ℝ) ≤ (b₀ : ℝ) + 2 by positivity]

/-- **Corollary 3.2** (`sections/algorithm.tex:288-291`, `O(ε⁻⁴)` oracle complexity for a
stochastic `ε`-stationary point without initial approximate feasibility). -/
theorem storm_corollary37_eps_stationary {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hb₀ : 0 < b₀) (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ) (β : ℝ),
      0 < K ∧ 0 < β ∧ β ≤ 1 ∧
      HasMonotoneStepBounds ρ μ 1 L_f G C L_c β ∧ HasStormCoupling μ α L_f ∧
      IsStochasticEpsStationary (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β
          (mkJoint x₀ x₀) ξ₀ ξ k ω).fst)) ∧
      (stormOracleCalls b₀ K : ℝ) ≤ C_ord * ε ^ (-4 : ℝ) + (b₀ + 2 : ℝ) ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (C_ord + b₀ + 2) * ε ^ (-4 : ℝ)) := by
  obtain ⟨μ₀, α₀, hμ₀_pos, hμ₀_ρ₀, _, hα₀_pos, hα₀_lb, hα₀_ub⟩ :=
    exists_admissible_stormConstants hAss (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C₁, hC₁, C₂, _, hrate, _⟩ :=
    storm_rate_without_init_feasibility P hAss hOracle hMSS hIID one_pos hμ₀_pos hμ₀_ρ₀
      hα₀_pos hα₀_lb hα₀_ub one_pos le_rfl hb₀ x₀ hx₀
  let M := max C₁ C₂
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨2 * M ^ 2, by positivity, fun ε hε ↦ ?_⟩
  let K : ℕ := Nat.ceil (M ^ 2 * ε ^ (-4 : ℝ))
  obtain ⟨hK, hK_bound, hcalls, hcalls1⟩ := storm_cor37_calls_le b₀ hM hε
  let ρ : ℕ → ℝ := fun _ ↦ stormRho 1 (1 / 4) K
  let μ : ℕ → ℝ := fun _ ↦ stormMu 1 L_f G C L_c μ₀ (1 / 4) K
  let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K
  have hbd := hrate K hK
  have hcrit : _ ≤ ε ^ 2 := hbd.1.trans ((mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
    (by positivity)).trans hK_bound)
  have hinf : _ ≤ ε ^ 2 := hbd.2.trans ((mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
    (by positivity)).trans hK_bound)
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 4) (by norm_num) one_pos
    hμ₀_pos hμ₀_ρ₀ one_pos le_rfl
  have hs := hasStormCoupling_stormSchedule hAss hK (l := 1 / 4) (τ := 1 / 2) (by norm_num)
    (by norm_num) one_pos hμ₀_pos hα₀_pos hα₀_lb hα₀_ub
  exact ⟨K, ρ, μ, α, 1, hK, zero_lt_one, le_rfl, hb, hs,
    isStochasticEpsStationary_of_storm_bounds P hAss hOracle hIID hb (fun _ ↦ rfl)
      (mkJoint x₀ x₀) (by simpa only [mkJoint_fst] using hx₀) hK hcrit hinf,
    hcalls, hcalls1⟩

/-- **Corollary 3.2** (`sections/algorithm.tex:288-291`, `O(ε⁻⁴)` oracle complexity for a
stochastic `ε`-KKT point under uniform `δ > 0` constraint nonsingularity along the `K^{1/4}` STORM
schedule). -/
theorem storm_corollary37_eps_kkt {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β δ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hb₀ : 0 < b₀) (x₀ : PrimalSpace n) (hx₀ : h x₀ ≠ ⊤)
    (hns : ∀ K : ℕ, 0 < K →
      IsNonsingularAlongIterates P c (fun k ω ↦
        (mosspRIter tf c h g (fun _ ↦ stormRho ρ₀ (1 / 4) K)
          (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K)
          (fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K) β (mkJoint x₀ x₀) ξ₀ ξ k ω).fst) δ) :
    ∃ C_ord > 0, ∀ ε > 0, ∃ (K : ℕ) (ρ μ α : ℕ → ℝ),
      0 < K ∧ HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧ HasStormCoupling μ α L_f ∧
      IsStochasticEpsKKT (randomizedOutputMeasure P K) f c h g ε
        (randomizedOutput (fun k ω ↦ (mosspRIter tf c h g ρ μ α β
          (mkJoint x₀ x₀) ξ₀ ξ k ω).fst)) ∧
      (stormOracleCalls b₀ K : ℝ) ≤ C_ord * ε ^ (-4 : ℝ) + (b₀ + 2 : ℝ) ∧
      (ε ≤ 1 → (stormOracleCalls b₀ K : ℝ) ≤ (C_ord + b₀ + 2) * ε ^ (-4 : ℝ)) := by
  have hδ : 0 < δ := ((isNonsingularAlongIterates_def P c _ δ).mp (hns 1 zero_lt_one)).1
  obtain ⟨C₁, hC₁, _, _, hrate, hrate_ns⟩ :=
    storm_rate_without_init_feasibility P hAss hOracle hMSS hIID hρ₀ hμ₀_pos hμ₀_ρ₀
      hα₀_pos hα₀_lb hα₀_ub hβ_pos hβ_le hb₀ x₀ hx₀
  obtain ⟨C₃, _, hfeas_rate⟩ := hrate_ns δ hδ
  let M := max C₁ C₃
  have hM : 0 < M := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨2 * M ^ 2, by positivity, fun ε hε ↦ ?_⟩
  let K : ℕ := Nat.ceil (M ^ 2 * ε ^ (-4 : ℝ))
  obtain ⟨hK, hK_bound, hcalls, hcalls1⟩ := storm_cor37_calls_le b₀ hM hε
  let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ (1 / 4) K
  let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ (1 / 4) K
  let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ (1 / 2) K
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK (l := 1 / 4) (by norm_num) hρ₀
    hμ₀_pos hμ₀_ρ₀ hβ_pos hβ_le
  have hs := hasStormCoupling_stormSchedule hAss hK (l := 1 / 4) (τ := 1 / 2) (by norm_num)
    (by norm_num) hρ₀ hμ₀_pos hα₀_pos hα₀_lb hα₀_ub
  have hcrit : _ ≤ ε ^ 2 := (hrate K hK).1.trans ((mul_le_mul_of_nonneg_right (le_max_left C₁ C₃)
    (by positivity)).trans hK_bound)
  have hfeas : _ ≤ ε ^ 2 := (hfeas_rate K hK (hns K hK)).trans
    ((mul_le_mul_of_nonneg_right (le_max_right C₁ C₃) (by positivity)).trans hK_bound)
  exact ⟨K, ρ, μ, α, hK, hb, hs,
    isStochasticEpsKKT_of_storm_bounds P hAss hOracle hIID hb (fun _ ↦ rfl)
      (mkJoint x₀ x₀) (by simpa only [mkJoint_fst] using hx₀) hK hcrit hfeas,
    hcalls, hcalls1⟩

end Theorem32AndCorollary32

end Papers.arxiv_2605_29635

end
