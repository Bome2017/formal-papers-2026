module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.GradientVariance
public import Papers.arxiv_2604_25467.ClientDrift

/-!
# Control-Variate Contraction for SSF

Formalizes the control-variate error `ctrlError` ($\mathcal{C}_t$), $L^2$ integrability
propagation across one round of Algorithm 1, and Lemma 4 of
Zhu–Huang–Xu–Li under standard Lean axioms.

## Main declarations

* `ctrlError`, `ctrlError_def`, `ctrlError_nonneg`, `integral_ctrlError_next_eq`:
  tracking error $\mathcal{C}_t = \frac{1}{N} \sum_{i=1}^N \|c_i^t - \nabla F_i(x^t)\|^2$.
* `memLp_nextX`, `memLp_nextClientCtrl`, `memLp_nextGlobCtrl`, `memLp_grad_nextX`:
  $L^2$ integrability of updated models, control variates, and next-round gradients.
* `integral_norm_nextClientCtrl_sub_grad_sq`: Steps 1--4 (`eq:ci-vstar-recursion-tight`).
* `modelMovement_bound`: Step 6 bound on $\mathbb{E}\|x^{t+1} - x^t\|^2$.
* `controlVariate_before_movement`, `controlVariate_contraction`: Steps 5 and 7
  (`eq:Ct-plus1-before-movement-tight`, `eq:control_variate_recursion`).

## Source correspondence & errata

`theory.tex` (`sec:theory`): Lemma `\label{lemma:control_variate}` (`L667--L1016`). Errata: None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

/-! ### 1. Control-variate error definition -/

section CtrlError

/-- Control-variate tracking error `𝒞_t = (1 / N) ∑_i ‖c_i^t - ∇F_i(x^t)‖ ^ 2`. -/
def ctrlError {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖cClient i - gradF i x‖ ^ 2

/-- Definitional expansion of `ctrlError`. -/
theorem ctrlError_def {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) :
    ctrlError gradF x cClient = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖cClient i - gradF i x‖ ^ 2 := by rfl

/-- Nonnegativity of `ctrlError`. -/
theorem ctrlError_nonneg {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ctrlError gradF x cClient := by
  rw [ctrlError_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end CtrlError

/-! ### 2. `MemLp _ 2` propagation across one round -/

section RoundMemLp

variable {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Fin N → Measure Ωs}
  [∀ i, IsProbabilityMeasure (μ i)] {L σ : ℝ}
  {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}

private lemma memLp_sum_fun {ι Ω' E : Type*} [MeasurableSpace Ω'] [Fintype ι]
    [NormedAddCommGroup E] {m : Measure Ω'} {f : ι → Ω' → E}
    (hf : ∀ i, MemLp (f i) 2 m) :
    MemLp (fun ω ↦ ∑ i : ι, f i ω) 2 m := by
  have hsum : (fun ω ↦ ∑ i : ι, f i ω) = ∑ i ∈ (Finset.univ : Finset ι), f i :=
    funext fun ω ↦ by simp
  rw [hsum]
  exact memLp_finsetSum' Finset.univ fun i _ ↦ hf i

private lemma memLp_xRes_const {P : Ω → Matrix (Fin r) (Fin d) ℝ}
    (hP_m : Measurable P) (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω ↦ xRes (P ω) v) 2 prob := by
  rw [show (fun ω ↦ xRes (P ω) v) = fun ω ↦ (1 - projMat (P ω)).toEuclideanLin v from
    funext fun ω ↦ xRes_eq_one_sub_projMat (P ω) v]
  exact memLp_one_sub_projMat_apply hP_m hP_orth (memLp_const v)

private lemma memLp_grad_comp {Fi : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFi : TauCeti.HasLipschitzGrad L Fi gradFi)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hYL2 : MemLp Y 2 prob) :
    MemLp (fun ω ↦ gradFi (Y ω)) 2 prob := by
  have hbd : MemLp (fun ω ↦ ‖gradFi 0‖ + L * ‖Y ω‖) 2 prob :=
    (memLp_const ‖gradFi 0‖).add (hYL2.norm.const_mul L)
  refine hbd.mono' (hFi.continuous_grad.comp_aestronglyMeasurable hYL2.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have h0 := hFi.lipschitz (Y ω) 0; rw [sub_zero] at h0
  linarith [show ‖gradFi (Y ω)‖ ≤ ‖gradFi (Y ω) - gradFi 0‖ + ‖gradFi 0‖ by
    simpa only [sub_add_cancel] using norm_add_le (gradFi (Y ω) - gradFi 0) (gradFi 0)]

private lemma memLp_avgLocalNoise {P : Ω → Matrix (Fin r) (Fin d) ℝ}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    MemLp (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)) 2 prob := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  rw [show (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
      fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k from
    funext fun ω ↦ avgLocalNoise_def _ _ _ _ _ _ _ _]
  exact (memLp_sum_fun fun i ↦ memLp_sum_fun fun k ↦ hL2.2.2.2 i k).const_smul
    ((N : ℝ) * K)⁻¹

/-- Square-integrability (`MemLp _ 2`) of the updated global model `nextX`. -/
theorem memLp_nextX
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    MemLp (fun ω ↦ nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) 2 prob := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hxProj_L2 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols (memLp_const (μ := prob) x)
  have hsum_L2 := memLp_sum_fun fun i ↦ hxProj_L2.sub (hL2.1 i K)
  have hnextXProj : MemLp (fun ω ↦ nextXProj g ηg ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)) 2 prob := by
    rw [show (fun ω ↦ nextXProj g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
        fun ω ↦ xProj (P ω) x - (ηg / N) • ∑ i : Fin N, (xProj (P ω) x -
          localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i K) from
      funext fun ω ↦ nextXProj_def _ _ _ _ _ _ _ _]
    exact hxProj_L2.sub (hsum_L2.const_smul (ηg / N))
  rw [show (fun ω ↦ nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin
        (nextXProj g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) + xRes (P ω) x from
    funext fun ω ↦ nextX_def _ _ _ _ _ _ _ _]
  exact (memLp_transpose_apply hP.measurable hP.isOrthonormalCols hnextXProj).add
    (memLp_xRes_const hP.measurable hP.isOrthonormalCols x)

/-- Square-integrability (`MemLp _ 2`) of the updated client control variate `nextClientCtrl`. -/
theorem memLp_nextClientCtrl
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    MemLp (fun ω ↦ nextClientCtrl g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i) 2 prob := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hgrad_sum := memLp_sum_fun fun k ↦ hL2.2.2.1 i k
  rw [show (fun ω ↦ nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i) =
      fun ω ↦ (1 - projMat (P ω)).toEuclideanLin (cClient i) +
        (K : ℝ)⁻¹ • (projMat (P ω)).toEuclideanLin
          (∑ k : Fin K, localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) from
    funext fun ω ↦ nextClientCtrl_def _ _ _ _ _ _ _ _]
  exact (memLp_one_sub_projMat_apply hP.measurable hP.isOrthonormalCols
      (memLp_const (cClient i))).add
    ((memLp_projMat_apply hP.measurable hP.isOrthonormalCols hgrad_sum).const_smul (K : ℝ)⁻¹)

/-- Square-integrability (`MemLp _ 2`) of the updated global control variate `nextGlobCtrl`. -/
theorem memLp_nextGlobCtrl
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    MemLp (fun ω ↦ nextGlobCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) 2 prob := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hgrad_sum := memLp_sum_fun fun i ↦ memLp_sum_fun fun k ↦ hL2.2.2.1 i k
  rw [show (fun ω ↦ nextGlobCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
      fun ω ↦ ((N : ℝ) * K)⁻¹ • (projMat (P ω)).toEuclideanLin
          (∑ i : Fin N, ∑ k : Fin K,
            localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) +
        xRes (P ω) cGlob from funext fun ω ↦ nextGlobCtrl_def _ _ _ _ _ _ _]
  exact ((memLp_projMat_apply hP.measurable hP.isOrthonormalCols hgrad_sum).const_smul
      ((N : ℝ) * K)⁻¹).add
    (memLp_xRes_const hP.measurable hP.isOrthonormalCols cGlob)

/-- Square-integrability (`MemLp _ 2`) of `ω ↦ gradF i (nextX ... ω)` from `L`-Lipschitz
gradients. -/
theorem memLp_grad_nextX
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    MemLp (fun ω ↦ gradF i (nextX g ηg ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω))) 2 prob :=
  memLp_grad_comp ((hasClientLipschitzGrad_iff.1 hA1) i)
    (memLp_nextX hA1 hA2 hP ηg ηl x cClient cGlob hξ_m hξ_map hIndep)

/-- Expectation of next-round `ctrlError` expressed as the average per-client squared error. -/
theorem integral_ctrlError_next_eq
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, ctrlError gradF (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))
        (nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob := by
  have hint : ∀ i : Fin N, Integrable (fun ω ↦
      ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
        gradF i (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2) prob :=
    fun i ↦ ((memLp_nextClientCtrl hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep i).sub
      (memLp_grad_nextX hA1 hA2 hP ηg ηl x cClient cGlob hξ_m hξ_map hIndep i)).integrable_norm_pow
      (by norm_num)
  simp_rw [ctrlError_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]

end RoundMemLp

/-! ### 3. Algebraic helper inequalities -/

section Helpers

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] (a b : E)
    {β : ℝ} (hβ : 0 < β) :
    ‖a + b‖ ^ 2 ≤ (1 + β) * ‖a‖ ^ 2 + (1 + β⁻¹) * ‖b‖ ^ 2 := by
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,
    mul_nonneg (inv_nonneg.2 hβ.le) (sq_nonneg (β * ‖a‖ - ‖b‖)),
    show (1 + β) * ‖a‖ ^ 2 + (1 + β⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
      β⁻¹ * (β * ‖a‖ - ‖b‖) ^ 2 by field_simp [hβ.ne']; ring]

private lemma norm_inv_card_smul_sum_sq_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (hcard : 0 < Fintype.card ι) (a : ι → E) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, a j‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ‖a j‖ ^ 2 := by
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hcard
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ a) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖a j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), mul_pow]
  exact (mul_le_mul_of_nonneg_left (hsq.trans hcs) (sq_nonneg _)).trans_eq
    (by field_simp [hc_pos.ne'])

private lemma young_contraction_coeffs {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    (1 + ρ / 2) * (1 - ρ) ≤ 1 - ρ / 2 ∧ 1 + ρ / 2 ≤ 3 / 2 ∧ 1 + (ρ / 2)⁻¹ ≤ 3 / ρ := by
  refine ⟨by nlinarith [sq_nonneg ρ, show (1 + ρ / 2) * (1 - ρ) = 1 - ρ / 2 - ρ ^ 2 / 2 by ring],
    by linarith, ?_⟩
  rw [show 1 + (ρ / 2)⁻¹ = (ρ + 2) / ρ by field_simp [hρ_pos.ne']]
  exact div_le_div_of_nonneg_right (by linarith) hρ_pos.le

end Helpers

/-! ### 4. Lemma 4 (`lemma:control_variate`) -/

section ControlVariate

variable {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Fin N → Measure Ωs}
  [∀ i, IsProbabilityMeasure (μ i)] {L σ : ℝ}
  {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}

/-- Steps 1--4 (`eq:ci-vstar-recursion-tight`): one-round control-variate recursion relative to
the frozen reference gradient `∇F_i(x^t)`. -/
theorem integral_norm_nextClientCtrl_sub_grad_sq (hK : 0 < K)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) (i : Fin N) :
    ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
        gradF i x‖ ^ 2 ∂prob ≤
      (1 - subspaceRatio r d) * ‖cClient i - gradF i x‖ ^ 2 + 2 * σ ^ 2 / K +
        2 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hAi := (hasClientLipschitzGrad_iff.1 hA1) i
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  let yFull := fun ω (k : Fin K) ↦
    localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (1 - projMat (P ω)).toEuclideanLin (cClient i - gradF i x)
  let B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (projMat (P ω)).toEuclideanLin ((K : ℝ)⁻¹ • ∑ k : Fin K,
      localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k - gradF i x)
  let barXi : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (K : ℝ)⁻¹ • ∑ k : Fin K, localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k
  let barDelta : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (K : ℝ)⁻¹ • ∑ k : Fin K, (gradF i (yFull ω k) - gradF i x)
  have hA_L2 : MemLp A 2 prob := memLp_one_sub_projMat_apply hP.measurable hP.isOrthonormalCols
    (memLp_const (cClient i - gradF i x))
  have hB_L2 : MemLp B 2 prob := memLp_projMat_apply hP.measurable hP.isOrthonormalCols
    (((memLp_sum_fun fun k ↦ hL2.2.2.1 i k).const_smul (K : ℝ)⁻¹).sub
      (memLp_const (gradF i x)))
  have hsplit : (fun ω ↦ ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
        gradF i x‖ ^ 2) = fun ω ↦ ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2 :=
    funext fun ω ↦ norm_nextClientCtrl_sub_sq_eq g ηl (hP.isOrthonormalCols ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i (gradF i x)
  have hB_eq : ∀ ω, B ω = (projMat (P ω)).toEuclideanLin (barXi ω) +
      (projMat (P ω)).toEuclideanLin (barDelta ω) := fun ω ↦ by
    have hc_eq : (K : ℝ)⁻¹ • ∑ _k : Fin K, gradF i x = gradF i x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
    have havg : ((K : ℝ)⁻¹ • ∑ k : Fin K, localGrad g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k) - gradF i x = barXi ω + barDelta ω := by
      dsimp only [barXi, barDelta, yFull]; conv_lhs => rhs; rw [← hc_eq]
      rw [← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [localNoise_def]; abel
    dsimp only [B]; rw [havg, map_add]
  have hB_pt : ∀ ω, ‖B ω‖ ^ 2 ≤ 2 * ‖(projMat (P ω)).toEuclideanLin (barXi ω)‖ ^ 2 +
      2 * (L ^ 2 / K) * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2 := fun ω ↦ by
    have h1 : ‖B ω‖ ^ 2 ≤ 2 * ‖(projMat (P ω)).toEuclideanLin (barXi ω)‖ ^ 2 +
        2 * ‖(projMat (P ω)).toEuclideanLin (barDelta ω)‖ ^ 2 := by
      rw [hB_eq ω]; exact norm_add_sq_le_two_mul _ _
    have h2 : ‖(projMat (P ω)).toEuclideanLin (barDelta ω)‖ ^ 2 ≤ ‖barDelta ω‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_projMat_le (hP.isOrthonormalCols ω) _) 2
    have hcs := norm_inv_card_smul_sum_sq_le (by simpa only [Fintype.card_fin] using hK)
      (fun k : Fin K ↦ gradF i (yFull ω k) - gradF i x)
    simp only [Fintype.card_fin] at hcs
    have h4 : ∑ k : Fin K, ‖gradF i (yFull ω k) - gradF i x‖ ^ 2 ≤
        L ^ 2 * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hAi.lipschitz (yFull ω k) x) 2
    have h5 : ‖barDelta ω‖ ^ 2 ≤ (L ^ 2 / K) * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2 := by
      refine (hcs.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_eq ?_
      rw [div_eq_mul_inv]; ring
    linarith [show 2 * (L ^ 2 / K * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2) =
      2 * (L ^ 2 / K) * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2 by ring]
  have hPxi_int : Integrable (fun ω ↦ ‖(projMat (P ω)).toEuclideanLin (barXi ω)‖ ^ 2) prob :=
    (memLp_projMat_apply hP.measurable hP.isOrthonormalCols
      ((memLp_sum_fun fun k ↦ hL2.2.2.2 i k).const_smul (K : ℝ)⁻¹)).integrable_norm_pow
      (by norm_num)
  have hFull_int : ∀ k : Fin K, Integrable (fun ω ↦ ‖yFull ω k - x‖ ^ 2) prob :=
    fun k ↦ ((hL2.2.1 i k.1).sub (memLp_const x)).integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable (fun ω ↦ 2 * ‖(projMat (P ω)).toEuclideanLin (barXi ω)‖ ^ 2 +
      2 * (L ^ 2 / K) * ∑ k : Fin K, ‖yFull ω k - x‖ ^ 2) prob :=
    (hPxi_int.const_mul 2).add ((integrable_finsetSum Finset.univ fun k _ ↦ hFull_int k).const_mul
      (2 * (L ^ 2 / K)))
  have hB_int : ∫ ω, ‖B ω‖ ^ 2 ∂prob ≤ 2 * σ ^ 2 / K +
      2 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i := by
    have hmono := integral_mono (hB_L2.integrable_norm_pow (by norm_num)) hrhs_int hB_pt
    have hadd := integral_add (hPxi_int.const_mul 2)
      ((integrable_finsetSum Finset.univ fun k _ ↦ hFull_int k).const_mul (2 * (L ^ 2 / K)))
    rw [hadd, integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun k _ ↦ hFull_int k] at hmono
    have hdrift := clientDrift_eq_localFull g ηl hP.isOrthonormalCols x cClient cGlob ξ prob i
    have hnoise := mul_le_mul_of_nonneg_left (integral_norm_projMat_clientNoise_avg_sq hA1 hA2 hP
      ηl x cClient cGlob hξ_m hξ_map hIndep hK i) (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [barXi, yFull] at hmono; rw [← hdrift] at hmono
    linarith [show 2 * (σ ^ 2 / K) = 2 * σ ^ 2 / K by ring,
      show 2 * (L ^ 2 / K) * clientDrift g ηl P x cClient cGlob ξ prob i =
        2 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i by ring]
  have hsplit_int := integral_add (hA_L2.integrable_norm_pow (by norm_num))
    (hB_L2.integrable_norm_pow (by norm_num))
  rw [hsplit, hsplit_int]
  dsimp only [A]
  rw [integral_norm_one_sub_projMat_sq hP (cClient i - gradF i x)]
  linarith

/-- Step 6: expected squared model movement bound `E[‖x^{t+1} - x^t‖ ^ 2]` in terms of
`‖∇F(x^t)‖ ^ 2`, `avgProjectedDrift`, and `σ ^ 2 / (N K)`. -/
theorem modelMovement_bound (hN : 0 < N) (hK : 0 < K)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) {cGlob : EuclideanSpace ℝ (Fin d)}
    (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, ‖nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) - x‖ ^ 2 ∂prob ≤
      4 * effectiveStepSize ηg ηl K ^ 2 * ‖globalGrad gradF x‖ ^ 2 +
        4 * L ^ 2 * effectiveStepSize ηg ηl K ^ 2 *
          avgProjectedDrift g ηl P x cClient cGlob ξ prob +
        2 * effectiveStepSize ηg ηl K ^ 2 * σ ^ 2 / ((N : ℝ) * K) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.2 hK).ne'
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  let etaT := effectiveStepSize ηg ηl K
  let xNext := fun ω ↦ nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
  let δ := fun ω (i : Fin N) (k : Fin K) ↦
    localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x
  have hnextX_int := ((memLp_nextX hA1 hA2 hP ηg ηl x cClient cGlob hξ_m hξ_map hIndep).sub
    (memLp_const x)).integrable_norm_pow (by norm_num)
  have hnoise_sq_int := (memLp_avgLocalNoise hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map
    hIndep).integrable_norm_pow (by norm_num)
  have hΔ_int : ∀ (i : Fin N) (k : Fin K), Integrable (fun ω ↦ ‖δ ω i k‖ ^ 2) prob :=
    fun i k ↦ ((hL2.1 i k.1).sub (memLp_xProj_apply hP.measurable hP.isOrthonormalCols
      (memLp_const x))).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖xNext ω - x‖ ^ 2 ≤ 4 * etaT ^ 2 * ‖globalGrad gradF x‖ ^ 2 +
      4 * L ^ 2 * etaT ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2) +
      2 * etaT ^ 2 * ‖avgLocalNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω)‖ ^ 2 := fun ω ↦ by
    let gBar := avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
    let xiBar := avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
    have hupd : xNext ω - x = -(etaT • (projMat (P ω)).toEuclideanLin (gBar + xiBar)) := by
      dsimp only [xNext, etaT, gBar, xiBar]
      rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc (fun a b ↦ ξ a b ω)]
      abel
    have h1 : ‖xNext ω - x‖ ^ 2 ≤ etaT ^ 2 * ‖gBar + xiBar‖ ^ 2 := by
      rw [hupd, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_projMat_le (hP.isOrthonormalCols ω) _) 2)
        (sq_nonneg etaT)
    have h2 := norm_add_sq_le_two_mul gBar xiBar
    have h3 : ‖gBar‖ ^ 2 ≤ 2 * ‖globalGrad gradF x‖ ^ 2 + 2 * ‖gBar - globalGrad gradF x‖ ^ 2 := by
      simpa only [add_sub_cancel] using
        norm_add_sq_le_two_mul (globalGrad gradF x) (gBar - globalGrad gradF x)
    have hglobal : ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ _k : Fin K, gradF i x =
        globalGrad gradF x := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [← Finset.smul_sum, smul_smul, globalGrad_def]
      congr 1; field_simp [hN_ne, hK_ne]
    have hdiff_eq : gBar - globalGrad gradF x = ((N : ℝ) * K)⁻¹ • ∑ p : Fin N × Fin K,
        (gradF p.1 (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) p.1 p.2.1) - gradF p.1 x) := by
      dsimp only [gBar]; rw [avgLocalFullGrad_def]
      conv_lhs => rhs; rw [← hglobal]
      rw [← smul_sub, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    have hcs := norm_inv_card_smul_sum_sq_le (ι := Fin N × Fin K)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_pos hN hK)
      (fun p ↦ gradF p.1 (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) p.1 p.2.1) - gradF p.1 x)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hcs
    have hterm : ∑ p : Fin N × Fin K, ‖gradF p.1 (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) p.1 p.2.1) - gradF p.1 x‖ ^ 2 ≤
        L ^ 2 * ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hlip := pow_le_pow_left₀ (norm_nonneg _) ((hA1' i).lipschitz (localFullIterates g ηl
        (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) x) 2
      simpa only [mul_pow, norm_localFullIterates_sub g ηl (hP.isOrthonormalCols ω)] using hlip
    have h4 : ‖gBar - globalGrad gradF x‖ ^ 2 ≤
        L ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2) := by
      rw [hdiff_eq]
      exact (hcs.trans (mul_le_mul_of_nonneg_left hterm (by positivity))).trans_eq (by ring)
    have hcomb : ‖gBar + xiBar‖ ^ 2 ≤ 4 * ‖globalGrad gradF x‖ ^ 2 +
        4 * L ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2) +
        2 * ‖xiBar‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg etaT)
    dsimp only [xiBar] at hmul; linarith
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2) prob :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      hΔ_int i k
  have hrhs_int : Integrable (fun ω ↦ 4 * etaT ^ 2 * ‖globalGrad gradF x‖ ^ 2 +
      4 * L ^ 2 * etaT ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖δ ω i k‖ ^ 2) +
      2 * etaT ^ 2 * ‖avgLocalNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω)‖ ^ 2) prob :=
    ((integrable_const _).add ((hsum_int.const_mul ((N : ℝ) * K)⁻¹).const_mul
      (4 * L ^ 2 * etaT ^ 2))).add (hnoise_sq_int.const_mul (2 * etaT ^ 2))
  have hmono := integral_mono hnextX_int hrhs_int hpt
  have hi1 := integral_add ((integrable_const (4 * etaT ^ 2 * ‖globalGrad gradF x‖ ^ 2)).add
    ((hsum_int.const_mul ((N : ℝ) * K)⁻¹).const_mul (4 * L ^ 2 * etaT ^ 2)))
    (hnoise_sq_int.const_mul (2 * etaT ^ 2))
  have hi2 := integral_add (integrable_const (4 * etaT ^ 2 * ‖globalGrad gradF x‖ ^ 2))
    ((hsum_int.const_mul ((N : ℝ) * K)⁻¹).const_mul (4 * L ^ 2 * etaT ^ 2))
  dsimp only [Pi.add_apply, Pi.sub_apply] at hmono hi1 hi2
  rw [hi1, hi2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hΔ_int i k] at hmono
  have hsum_eq : ∑ i : Fin N, ∫ ω, ∑ k : Fin K, ‖δ ω i k‖ ^ 2 ∂prob =
      ∑ i : Fin N, ∑ k : Fin K, ∫ ω, ‖δ ω i k‖ ^ 2 ∂prob :=
    Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun k _ ↦ hΔ_int i k
  rw [hsum_eq] at hmono; dsimp only [δ] at hmono
  rw [← avgProjectedDrift_eq g ηl P x cClient cGlob ξ prob] at hmono
  have hnoise_bd := mul_le_mul_of_nonneg_left (integral_norm_avgLocalNoise_sq hA1 hA2 hP ηl x
    cClient cGlob hξ_m hξ_map hIndep hN hK) (by positivity : 0 ≤ 2 * etaT ^ 2)
  dsimp only [etaT, xNext] at hmono hnoise_bd
  linarith [show 2 * effectiveStepSize ηg ηl K ^ 2 * (σ ^ 2 / ((N : ℝ) * K)) =
    2 * effectiveStepSize ηg ηl K ^ 2 * σ ^ 2 / ((N : ℝ) * K) by ring]

/-- Step 5 (`eq:Ct-plus1-before-movement-tight`): one-round control-variate recursion before
substituting the model-movement bound. -/
theorem controlVariate_before_movement (hN : 0 < N) (hK : 0 < K) (hr : 0 < r) (hrd : r ≤ d)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob ≤
      (1 - subspaceRatio r d / 2) * ctrlError gradF x cClient + 3 * σ ^ 2 / K +
        3 * L ^ 2 * avgProjectedDrift g ηl P x cClient cGlob ξ prob +
        3 * L ^ 2 / subspaceRatio r d *
          ∫ ω, ‖nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) - x‖ ^ 2 ∂prob := by
  have hd : 0 < d := Nat.lt_of_lt_of_le hr hrd
  have hρ_pos : 0 < subspaceRatio r d := subspaceRatio_pos hr hd
  have hρ_le : subspaceRatio r d ≤ 1 := subspaceRatio_le_one hrd hd
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.2 hK).ne'
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  let xNext := fun ω ↦ nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
  have hnextX_int := ((memLp_nextX hA1 hA2 hP ηg ηl x cClient cGlob hξ_m hξ_map hIndep).sub
    (memLp_const x)).integrable_norm_pow (by norm_num)
  have hper_client : ∀ i : Fin N,
      ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i (xNext ω)‖ ^ 2 ∂prob ≤
        (1 - subspaceRatio r d / 2) * ‖cClient i - gradF i x‖ ^ 2 + 3 * σ ^ 2 / K +
          3 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i +
          3 * L ^ 2 / subspaceRatio r d * ∫ ω, ‖xNext ω - x‖ ^ 2 ∂prob := by
    intro i
    have hCi_L2 := memLp_nextClientCtrl hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep i
    have hGi_L2 := memLp_grad_nextX hA1 hA2 hP ηg ηl x cClient cGlob hξ_m hξ_map hIndep i
    have hlhs_int := (hCi_L2.sub hGi_L2).integrable_norm_pow (by norm_num)
    have hCi_grad_int := (hCi_L2.sub (memLp_const (gradF i x))).integrable_norm_pow (by norm_num)
    let ρ := subspaceRatio r d
    have hpt : ∀ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i (xNext ω)‖ ^ 2 ≤
        (1 + ρ / 2) * ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i x‖ ^ 2 + (1 + (ρ / 2)⁻¹) * L ^ 2 * ‖xNext ω - x‖ ^ 2 := fun ω ↦ by
      have hy := norm_add_sq_le_young
        (nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i - gradF i x)
        (gradF i x - gradF i (xNext ω)) (half_pos hρ_pos)
      rw [show (nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i - gradF i x) +
          (gradF i x - gradF i (xNext ω)) = nextClientCtrl g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i - gradF i (xNext ω) by abel] at hy
      have hlip := pow_le_pow_left₀ (norm_nonneg _) ((hA1' i).lipschitz x (xNext ω)) 2
      rw [mul_pow, norm_sub_rev x] at hlip
      linarith [mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 1 + (ρ / 2)⁻¹)]
    have hrhs_int := (hCi_grad_int.const_mul (1 + ρ / 2)).add
      (hnextX_int.const_mul ((1 + (ρ / 2)⁻¹) * L ^ 2))
    have hmono := integral_mono hlhs_int hrhs_int hpt
    have hadd := integral_add (hCi_grad_int.const_mul (1 + ρ / 2))
      (hnextX_int.const_mul ((1 + (ρ / 2)⁻¹) * L ^ 2))
    simp only [Pi.add_apply, Pi.sub_apply] at hmono hadd
    rw [hadd, integral_const_mul, integral_const_mul] at hmono
    have ⟨hc1, hc2, hc3⟩ := young_contraction_coeffs hρ_pos hρ_le
    have hmul1 : (1 + ρ / 2) * ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i - gradF i x‖ ^ 2 ∂prob ≤
        (1 - ρ / 2) * ‖cClient i - gradF i x‖ ^ 2 + 3 * σ ^ 2 / K +
          3 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i := by
      have h0 := mul_le_mul_of_nonneg_left (integral_norm_nextClientCtrl_sub_grad_sq hK hA1 hA2 hP
        ηl x cClient cGlob hξ_m hξ_map hIndep i) (by positivity : 0 ≤ 1 + ρ / 2)
      have hdrift_nn := clientDrift_nonneg g ηl P x cClient cGlob ξ prob i
      rw [mul_add, mul_add, ← mul_assoc] at h0
      linarith [h0, mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖cClient i - gradF i x‖),
        mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 2 * σ ^ 2 / K),
        mul_le_mul_of_nonneg_right hc2
          (by positivity : 0 ≤ 2 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i),
        show 3 / 2 * (2 * σ ^ 2 / K) = 3 * σ ^ 2 / K by ring,
        show 3 / 2 * (2 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i) =
          3 * L ^ 2 / K * clientDrift g ηl P x cClient cGlob ξ prob i by ring]
    have h4 : (1 + (ρ / 2)⁻¹) * L ^ 2 * ∫ ω, ‖xNext ω - x‖ ^ 2 ∂prob ≤
        3 * L ^ 2 / ρ * ∫ ω, ‖xNext ω - x‖ ^ 2 ∂prob :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hc3 (sq_nonneg L),
        show 3 / ρ * L ^ 2 = 3 * L ^ 2 / ρ by ring])
        (integral_nonneg (μ := prob) fun ω ↦ sq_nonneg ‖xNext ω - x‖)
    dsimp only [ρ, xNext] at hmono hmul1 h4; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper_client i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  dsimp only [xNext] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans_eq
    (by rw [ctrlError_def, avgProjectedDrift_def]; field_simp [hN_ne, hK_ne])

/-- Lemma 4 (`lemma:control_variate`, `eq:control_variate_recursion`): one-round control-variate
contraction bound. -/
theorem controlVariate_contraction (hN : 0 < N) (hK : 0 < K) (hr : 0 < r) (hrd : r ≤ d)
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) {cGlob : EuclideanSpace ℝ (Fin d)}
    (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖nextClientCtrl g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i -
          gradF i (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob ≤
      (1 - subspaceRatio r d / 2) * ctrlError gradF x cClient +
        3 * σ ^ 2 / K +
        3 * L ^ 2 * avgProjectedDrift g ηl P x cClient cGlob ξ prob +
        12 * L ^ 2 / subspaceRatio r d * effectiveStepSize ηg ηl K ^ 2 *
          ‖globalGrad gradF x‖ ^ 2 +
        6 * L ^ 2 / subspaceRatio r d * (effectiveStepSize ηg ηl K ^ 2 * σ ^ 2 / ((N : ℝ) * K)) +
        12 * L ^ 4 / subspaceRatio r d * effectiveStepSize ηg ηl K ^ 2 *
          avgProjectedDrift g ηl P x cClient cGlob ξ prob := by
  have hρ_pos : 0 < subspaceRatio r d := subspaceRatio_pos hr (Nat.lt_of_lt_of_le hr hrd)
  have hbefore := controlVariate_before_movement hN hK hr hrd hA1 hA2 hP ηg ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hmov := mul_le_mul_of_nonneg_left
    (modelMovement_bound hN hK hA1 hA2 hP ηg ηl x cClient hc hξ_m hξ_map hIndep)
    (by positivity : 0 ≤ 3 * L ^ 2 / subspaceRatio r d)
  linarith [show 3 * L ^ 2 / subspaceRatio r d *
      (4 * effectiveStepSize ηg ηl K ^ 2 * ‖globalGrad gradF x‖ ^ 2 +
        4 * L ^ 2 * effectiveStepSize ηg ηl K ^ 2 *
          avgProjectedDrift g ηl P x cClient cGlob ξ prob +
        2 * effectiveStepSize ηg ηl K ^ 2 * σ ^ 2 / ((N : ℝ) * K)) =
      12 * L ^ 2 / subspaceRatio r d * effectiveStepSize ηg ηl K ^ 2 *
          ‖globalGrad gradF x‖ ^ 2 +
        6 * L ^ 2 / subspaceRatio r d * (effectiveStepSize ηg ηl K ^ 2 * σ ^ 2 / ((N : ℝ) * K)) +
        12 * L ^ 4 / subspaceRatio r d * effectiveStepSize ηg ηl K ^ 2 *
          avgProjectedDrift g ηl P x cClient cGlob ξ prob by ring]

end ControlVariate

end Papers.arxiv_2604_25467

end
