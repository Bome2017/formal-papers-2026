module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.Defs

/-!
# Gaussian Noise Spaces, Causal Policies, and Cost-to-Go (`arXiv:2609.02363`)

Product Gaussian noise measures, causal feedback policy classes, closed-loop trajectories, and
finite-horizon risk-sensitive cost-to-go functionals for standard and input-randomized discrete-time
risk-sensitive LQR (LEQR), formalized under standard Lean axioms from Yeongjun Jang,
*On the Invariance of Risk-Sensitive LQR Gain Under Input Randomization* (`arXiv:2609.02363`).

## Main declarations

* **Product Gaussian measures**: `extendFinSeq`, `leqrNoiseMeasure`, `leqrRandNoiseMeasure`,
  `lintegral_leqrNoiseMeasure_update`, `lintegral_leqrRandNoiseMeasure_update`.
* **Standard LEQR policies & cost-to-go**: `IsCausalLEQRPolicy`, `IsAdmissibleLEQRPolicy`,
  `leqrPolicyTraj`, `leqrExpMomentENNReal`, `leqrPolicyCost`, `leqrPolicyCostEReal`,
  `leqrCostToGo`, `leqrClosedLoopTraj`, `leqrLinearFeedbackPolicy`, `leqrOptimalFeedbackPolicy`,
  `leqrOptimalCost`.
* **Input-randomized LEQR policies & cost-to-go**: `IsCausalRandLEQRPolicy`,
  `IsAdmissibleRandLEQRPolicy`, `leqrRandPolicyTraj`, `leqrRandExpMomentENNReal`,
  `leqrRandPolicyCost`, `leqrRandPolicyCostEReal`, `leqrRandCostToGo`,
  `leqrRandLinearFeedbackPolicy`, `leqrRandOptimalFeedbackPolicy`, `leqrRandOptimalCost`.

## Source correspondence

* `\label{eq:LEQRProb}`--`\label{eq:costToGo}`: `IsCausalLEQRPolicy`, `IsAdmissibleLEQRPolicy`,
  `leqrPolicyCost`, `leqrPolicyCostEReal`, `leqrCostToGo`, `leqrOptimalCost`,
  `leqrOptimalFeedbackPolicy`.
* `\label{eq:LEQRProb2}`--`\label{eq:costToGo2}`: `IsCausalRandLEQRPolicy`,
  `IsAdmissibleRandLEQRPolicy`, `leqrRandPolicyCost`, `leqrRandPolicyCostEReal`,
  `leqrRandCostToGo`, `leqrRandOptimalCost`, `leqrRandOptimalFeedbackPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

section MeasurabilityHelpers

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma measurable_inner_matrix_quad
    {Ω : Type*} [MeasurableSpace Ω] (M : Matrix n n ℝ) {f : Ω → EuclideanSpace ℝ n}
    (hf : Measurable f) : Measurable fun ω ↦ ⟪f ω, M.toEuclideanLin (f ω)⟫ :=
  ((continuous_id.inner
    (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin)).measurable).comp hf

private lemma measurable_and_congr_stateTraj {Ω : Type*} [MeasurableSpace Ω]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (N : ℕ)
    (u : Ω → ℕ → EuclideanSpace ℝ m) (w : Ω → ℕ → EuclideanSpace ℝ n)
    (hu_m : ∀ k < N, Measurable fun ω ↦ u ω k) (hw_m : ∀ k < N, Measurable fun ω ↦ w ω k)
    (R_rel : ℕ → Ω → Ω → Prop)
    (hmono : ∀ k₁ k₂ ω₁ ω₂, k₁ ≤ k₂ → R_rel k₂ ω₁ ω₂ → R_rel k₁ ω₁ ω₂)
    (hstep : ∀ k < N, ∀ ω₁ ω₂, R_rel (k + 1) ω₁ ω₂ → u ω₁ k = u ω₂ k ∧ w ω₁ k = w ω₂ k) :
    (∀ k ≤ N, Measurable fun ω ↦ leqrStateTraj A B t x (u ω) (w ω) k) ∧
      ∀ k ≤ N, ∀ ω₁ ω₂, R_rel k ω₁ ω₂ →
        leqrStateTraj A B t x (u ω₁) (w ω₁) k = leqrStateTraj A B t x (u ω₂) (w ω₂) k := by
  refine ⟨fun k hk ↦ ?_, fun k hk ω₁ ω₂ hω ↦ ?_⟩
  · induction k with
    | zero => exact measurable_const
    | succ k ih =>
      by_cases htk : k < t
      · simpa only [leqrStateTraj_of_le A B (Nat.succ_le_of_lt htk)] using measurable_const
      · have hkN : k < N := Nat.lt_of_succ_le hk
        simp only [leqrStateTraj_succ_of_ge A B (Nat.le_of_not_lt htk)]
        exact measurable_leqrStep (A k) (B k) (ih hkN.le) (hu_m k hkN) (hw_m k hkN)
  · exact leqrStateTraj_congr A B t x k fun j _ hjk ↦
      hstep j (lt_of_lt_of_le hjk hk) ω₁ ω₂ (hmono (j + 1) k ω₁ ω₂ hjk hω)

private lemma measurable_leqrQuadCost_comp {Ω : Type*} [MeasurableSpace Ω]
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (t N : ℕ)
    {x : Ω → ℕ → EuclideanSpace ℝ n} {u : Ω → ℕ → EuclideanSpace ℝ m}
    (hx : ∀ k ≤ N, Measurable fun ω ↦ x ω k) (hu : ∀ k < N, Measurable fun ω ↦ u ω k) :
    Measurable fun ω ↦ leqrQuadCost Q R t N (x ω) (u ω) := by
  simp only [leqrQuadCost_def]
  refine (measurable_inner_matrix_quad (Q N) (hx N le_rfl)).add
    (Finset.measurable_sum (Finset.Ico t N) fun k hk ↦ ?_)
  rw [Finset.mem_Ico] at hk
  exact (measurable_inner_matrix_quad (Q k) (hx k hk.2.le)).add
    (measurable_inner_matrix_quad (R k) (hu k hk.2))

end MeasurabilityHelpers

/-! ### 5. Canonical Product Gaussian Spaces, Causal Policies, and Stochastic Cost-to-Go -/

section NoiseAndMeasures

/-- Zero-padded extension of a finite-horizon sequence `w : Fin N → α` to `ℕ → α`. -/
def extendFinSeq {N : ℕ} {α : Type*} [Zero α] (w : Fin N → α) (k : ℕ) : α :=
  if h : k < N then w ⟨k, h⟩ else 0
theorem extendFinSeq_def {N : ℕ} {α : Type*} [Zero α] (w : Fin N → α) (k : ℕ) :
    extendFinSeq w k = if h : k < N then w ⟨k, h⟩ else 0 := rfl
@[simp, grind =] lemma extendFinSeq_of_lt {N : ℕ} {α : Type*} [Zero α] (w : Fin N → α) {k : ℕ}
    (hk : k < N) : extendFinSeq w k = w ⟨k, hk⟩ := by simp [extendFinSeq_def, hk]
@[simp, grind =] lemma extendFinSeq_of_ge {N : ℕ} {α : Type*} [Zero α] (w : Fin N → α) {k : ℕ}
    (hk : N ≤ k) : extendFinSeq w k = 0 := by simp [extendFinSeq_def, Nat.not_lt.mpr hk]
@[grind =] lemma extendFinSeq_fin {N : ℕ} {α : Type*} [Zero α] (w : Fin N → α) (k : Fin N) :
    extendFinSeq w k.1 = w k := extendFinSeq_of_lt w k.2

/-- Measurability of coordinate `k` of `extendFinSeq`. -/
theorem measurable_extendFinSeq {N : ℕ} {α : Type*} [Zero α] [MeasurableSpace α] (k : ℕ) :
    Measurable fun w : Fin N → α ↦ extendFinSeq w k := by
  by_cases hk : k < N
  · simpa only [extendFinSeq_of_lt _ hk] using measurable_pi_apply (⟨k, hk⟩ : Fin N)
  · simpa only [extendFinSeq_of_ge _ (Nat.le_of_not_lt hk)] using measurable_const

/-- Product measure $\bigotimes_{k=0}^{N-1} \mathcal{N}(0, W_k)$ on finite-horizon Gaussian noise.
-/
def leqrNoiseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (W : ℕ → Matrix ι ι ℝ) :
    Measure (Fin N → EuclideanSpace ℝ ι) :=
  Measure.pi fun k : Fin N ↦ multivariateGaussian 0 (W k)
theorem leqrNoiseMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (W : ℕ → Matrix ι ι ℝ) :
    leqrNoiseMeasure N W = Measure.pi fun k : Fin N ↦ multivariateGaussian 0 (W k) := rfl

/-- `leqrNoiseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLeqrNoiseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (W : ℕ → Matrix ι ι ℝ) : IsProbabilityMeasure (leqrNoiseMeasure N W) := by
  rw [leqrNoiseMeasure_def]; infer_instance

/-- Joint product Gaussian measure for mutually independent process noises `w` and input noises `e`.
-/
def leqrRandNoiseMeasure {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (N : ℕ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ) :
    Measure ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :=
  (leqrNoiseMeasure N W).prod (leqrNoiseMeasure N SigmaE)
theorem leqrRandNoiseMeasure_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (N : ℕ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ) :
    leqrRandNoiseMeasure N W SigmaE = (leqrNoiseMeasure N W).prod (leqrNoiseMeasure N SigmaE) := rfl

/-- `leqrRandNoiseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureLeqrRandNoiseMeasure {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (N : ℕ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ) :
    IsProbabilityMeasure (leqrRandNoiseMeasure N W SigmaE) := by
  rw [leqrRandNoiseMeasure_def]; infer_instance

/-- Single-coordinate Tonelli disintegration on `leqrNoiseMeasure`. -/
theorem lintegral_leqrNoiseMeasure_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (W : ℕ → Matrix ι ι ℝ) (s : Fin N)
    {F : (Fin N → EuclideanSpace ℝ ι) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂(leqrNoiseMeasure N W) =
      ∫⁻ w, (∫⁻ v, F (Function.update w s v) ∂(multivariateGaussian 0 (W s)))
        ∂(leqrNoiseMeasure N W) := by
  let μ : Fin N → Measure (EuclideanSpace ℝ ι) := fun k ↦ multivariateGaussian 0 (W k)
  rw [leqrNoiseMeasure_def]
  change ∫⁻ w, F w ∂(Measure.pi μ) =
    ∫⁻ w, (∫⁻ v, F (Function.update w s v) ∂(μ s)) ∂(Measure.pi μ)
  rw [show (fun w ↦ ∫⁻ v, F (Function.update w s v) ∂(μ s)) = ∫⋯∫⁻_{s}, F ∂μ from
    (lmarginal_singleton F s).symm]
  refine lintegral_eq_of_lmarginal_eq {s} hF (hF.lmarginal μ) ?_
  ext w; rw [lmarginal_singleton (∫⋯∫⁻_{s}, F ∂μ) s]
  simp only [lmarginal_update_of_mem μ (Finset.mem_singleton_self s), lintegral_const,
    measure_univ, mul_one]

/-- Single-step Tonelli disintegration on `leqrRandNoiseMeasure` at `s : Fin N`. -/
theorem lintegral_leqrRandNoiseMeasure_update
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (N : ℕ) (W : ℕ → Matrix n n ℝ) (SigmaE : ℕ → Matrix m m ℝ) (s : Fin N)
    {F : ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(leqrRandNoiseMeasure N W SigmaE) =
      ∫⁻ ω, (∫⁻ e_s, (∫⁻ w_s, F (Function.update ω.1 s w_s, Function.update ω.2 s e_s)
          ∂(multivariateGaussian 0 (W s))) ∂(multivariateGaussian 0 (SigmaE s)))
        ∂(leqrRandNoiseMeasure N W SigmaE) := by
  rw [leqrRandNoiseMeasure_def, lintegral_prod _ hF.aemeasurable]
  have h1 : ∀ w : Fin N → EuclideanSpace ℝ n, ∫⁻ e, F (w, e) ∂(leqrNoiseMeasure N SigmaE) =
      ∫⁻ e, (∫⁻ e_s, F (w, Function.update e s e_s) ∂(multivariateGaussian 0 (SigmaE s)))
        ∂(leqrNoiseMeasure N SigmaE) := fun w ↦
    lintegral_leqrNoiseMeasure_update N SigmaE s (hF.comp (measurable_const.prodMk measurable_id))
  have hG_meas : Measurable fun p : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m) ↦
      ∫⁻ e_s, F (p.1, Function.update p.2 s e_s) ∂(multivariateGaussian 0 (SigmaE s)) :=
    Measurable.lintegral_prod_right' <| hF.comp (measurable_fst.fst.prodMk
      (measurable_update' (a := s) |>.comp (measurable_fst.snd.prodMk measurable_snd)))
  simp_rw [h1]
  rw [← lintegral_prod _ hG_meas.aemeasurable, lintegral_prod_symm _ hG_meas.aemeasurable]
  have h2 : ∀ e : Fin N → EuclideanSpace ℝ m,
      ∫⁻ w, (∫⁻ e_s, F (w, Function.update e s e_s) ∂(multivariateGaussian 0 (SigmaE s)))
          ∂(leqrNoiseMeasure N W) =
        ∫⁻ w, (∫⁻ e_s, (∫⁻ w_s, F (Function.update w s w_s, Function.update e s e_s)
            ∂(multivariateGaussian 0 (W s))) ∂(multivariateGaussian 0 (SigmaE s)))
          ∂(leqrNoiseMeasure N W) := fun e ↦ by
    have h_swap : ∀ w : Fin N → EuclideanSpace ℝ n,
        ∫⁻ w_s, (∫⁻ e_s, F (Function.update w s w_s, Function.update e s e_s)
            ∂(multivariateGaussian 0 (SigmaE s))) ∂(multivariateGaussian 0 (W s)) =
          ∫⁻ e_s, (∫⁻ w_s, F (Function.update w s w_s, Function.update e s e_s)
            ∂(multivariateGaussian 0 (W s))) ∂(multivariateGaussian 0 (SigmaE s)) := fun w ↦
      lintegral_lintegral_swap <| (hF.comp
        ((measurable_update' (a := s) |>.comp (measurable_const.prodMk measurable_fst)).prodMk
          (measurable_update' (a := s) |>.comp
            (measurable_const.prodMk measurable_snd)))).aemeasurable
    simp_rw [← h_swap]
    exact lintegral_leqrNoiseMeasure_update N W s
      (hG_meas.comp (measurable_id.prodMk measurable_const))
  simp_rw [h2]
  have hH_meas : Measurable fun p : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m) ↦
      ∫⁻ e_s, (∫⁻ w_s, F (Function.update p.1 s w_s, Function.update p.2 s e_s)
          ∂(multivariateGaussian 0 (W s))) ∂(multivariateGaussian 0 (SigmaE s)) :=
    Measurable.lintegral_prod_right' <| Measurable.lintegral_prod_right' <| hF.comp
      ((measurable_update' (a := s) |>.comp (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk
        (measurable_update' (a := s) |>.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)))
  rw [← lintegral_prod_symm _ hH_meas.aemeasurable]

private lemma integrable_exp_iff_lintegral_ofReal_exp_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ Real.exp (f ω)) μ ↔ ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ < ⊤ := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (f ω)) μ :=
    (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable
  have hcongr : (fun ω ↦ ‖Real.exp (f ω)‖ₑ) = fun ω ↦ ENNReal.ofReal (Real.exp (f ω)) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
  exact ⟨fun h ↦ by simpa only [HasFiniteIntegral, hcongr] using h.2,
    fun h ↦ ⟨hm, by simpa only [HasFiniteIntegral, hcongr] using h⟩⟩

private lemma csInf_singleton_cost_helper {Ω m : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : (ℕ → Ω → EuclideanSpace ℝ m) → Prop)
    (c : ℝ) (θ : ℝ) (hθ : θ ≠ 0) (pol₀ : ℕ → Ω → EuclideanSpace ℝ m) (hpol₀ : P pol₀)
    (L : (ℕ → Ω → EuclideanSpace ℝ m) → Ω → ℝ) (hL : ∀ pol ω, L pol ω = c) :
    sInf {J : ℝ | ∃ pol, (P pol ∧ Integrable (fun ω ↦ Real.exp (θ * L pol ω)) μ) ∧
      J = (1 / θ) * Real.log (∫ ω, Real.exp (θ * L pol ω) ∂μ)} = c := by
  have hval : ∀ pol, (1 / θ) * Real.log (∫ ω, Real.exp (θ * L pol ω) ∂μ) = c := fun pol ↦ by
    simp only [hL, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.log_exp]; field_simp
  have hset : {J : ℝ | ∃ pol, (P pol ∧ Integrable (fun ω ↦ Real.exp (θ * L pol ω)) μ) ∧
      J = (1 / θ) * Real.log (∫ ω, Real.exp (θ * L pol ω) ∂μ)} = {c} := by
    ext J; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨pol, _, hJ⟩ ↦ hJ.trans (hval pol), fun hJ ↦ ⟨pol₀, ⟨hpol₀, ?_⟩, ?_⟩⟩
    · simp only [hL]; exact integrable_const _
    · exact hJ.trans (hval pol₀).symm
  rw [hset, csInf_singleton]
end NoiseAndMeasures

section StandardLEQRProblem

section CausalPolicyDef
variable {n m : Type*}

/-- A finite-horizon control policy `pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m`
is **causal** if for each `k < N`, `pol k` is Borel measurable and depends only on `w j` for
`j < k`. -/
def IsCausalLEQRPolicy (N : ℕ)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) : Prop :=
  (∀ k < N, Measurable (pol k)) ∧ ∀ k < N, ∀ w₁ w₂ : Fin N → EuclideanSpace ℝ n,
    (∀ j : Fin N, j.1 < k → w₁ j = w₂ j) → pol k w₁ = pol k w₂
@[simp, grind =] lemma isCausalLEQRPolicy_iff {N : ℕ}
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m} :
    IsCausalLEQRPolicy N pol ↔ (∀ k < N, Measurable (pol k)) ∧
      ∀ k < N, ∀ w₁ w₂ : Fin N → EuclideanSpace ℝ n,
        (∀ j : Fin N, j.1 < k → w₁ j = w₂ j) → pol k w₁ = pol k w₂ := Iff.rfl
end CausalPolicyDef

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)

section StdPolicyTraj
variable (t : ℕ) (x : EuclideanSpace ℝ n)

/-- State trajectory induced by a policy `pol` starting from `(t, x)`. -/
def leqrPolicyTraj {N : ℕ} (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n :=
  leqrStateTraj A B t x (fun k ↦ pol k w) (extendFinSeq w)
theorem leqrPolicyTraj_def {N : ℕ} (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) :
    leqrPolicyTraj A B t x pol w = leqrStateTraj A B t x (fun k ↦ pol k w) (extendFinSeq w) :=
  rfl
@[simp, grind =] lemma leqrPolicyTraj_self {N : ℕ}
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) : leqrPolicyTraj A B t x pol w t = x :=
  leqrStateTraj_self A B t x _ _
omit t in
@[simp, grind =] lemma leqrPolicyTraj_succ_of_ge {t k : ℕ} (hk : t ≤ k) (x : EuclideanSpace ℝ n)
    {N : ℕ} (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) :
    leqrPolicyTraj A B t x pol w (k + 1) =
      leqrStep (A k) (B k) (leqrPolicyTraj A B t x pol w k) (pol k w) (extendFinSeq w k) :=
  leqrStateTraj_succ_of_ge A B hk x _ _

/-- Measurability and non-anticipative congruence of `leqrPolicyTraj`. -/
theorem measurable_and_congr_leqrPolicyTraj {N : ℕ}
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) :
    (∀ k ≤ N, Measurable fun w ↦ leqrPolicyTraj A B t x pol w k) ∧
      ∀ k ≤ N, ∀ w₁ w₂ : Fin N → EuclideanSpace ℝ n,
        (∀ j : Fin N, j.1 < k → w₁ j = w₂ j) →
          leqrPolicyTraj A B t x pol w₁ k = leqrPolicyTraj A B t x pol w₂ k :=
  measurable_and_congr_stateTraj A B t x N (fun w k ↦ pol k w) extendFinSeq hpol.1
    (fun k _ ↦ measurable_extendFinSeq k) (fun k w₁ w₂ ↦ ∀ j : Fin N, j.1 < k → w₁ j = w₂ j)
    (fun _ _ _ _ hk h j hj ↦ h j (lt_of_lt_of_le hj hk))
    (fun j hj w₁ w₂ hw ↦ ⟨hpol.2 j hj w₁ w₂ (fun i hi ↦ hw i (lt_trans hi (Nat.lt_succ_self j))),
      by rw [extendFinSeq_of_lt w₁ hj, extendFinSeq_of_lt w₂ hj]
         exact hw ⟨j, hj⟩ (Nat.lt_succ_self j)⟩)

/-- Measurability of the finite-horizon quadratic cost along a causal policy `pol`. -/
theorem measurable_leqrQuadCost_leqrPolicyTraj (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    {N : ℕ} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) :
    Measurable fun w ↦ leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w) :=
  measurable_leqrQuadCost_comp Q R t N (measurable_and_congr_leqrPolicyTraj A B t x hpol).1 hpol.1
end StdPolicyTraj

section StandardCostDefs
variable (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ)
  (t : ℕ) (x : EuclideanSpace ℝ n)

/-- An **admissible causal LEQR policy** for `(t, x)`. -/
def IsAdmissibleLEQRPolicy (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) : Prop :=
  IsCausalLEQRPolicy N pol ∧ Integrable (fun w ↦ Real.exp (θ * leqrQuadCost Q R t N
    (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w))) (leqrNoiseMeasure N W)

/-- Extended-nonnegative exponential moment $\mathbb{E}[e^{\theta L_t}] \in [0, \infty]$. -/
def leqrExpMomentENNReal (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w)
    (fun k ↦ pol k w))) ∂(leqrNoiseMeasure N W)
theorem leqrExpMomentENNReal_def (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    leqrExpMomentENNReal A B Q R W N θ t x pol = ∫⁻ w, ENNReal.ofReal (Real.exp
      (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w)))
      ∂(leqrNoiseMeasure N W) := rfl
/-- Real-valued risk-sensitive cost $\frac{1}{\theta} \log \mathbb{E}[e^{\theta L_t}]$. -/
def leqrPolicyCost (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) : ℝ :=
  (1 / θ) * Real.log (∫ w, Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w)
    (fun k ↦ pol k w)) ∂(leqrNoiseMeasure N W))
theorem leqrPolicyCost_def (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    leqrPolicyCost A B Q R W N θ t x pol = (1 / θ) * Real.log (∫ w, Real.exp
      (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w))
      ∂(leqrNoiseMeasure N W)) := rfl
/-- Extended-real risk-sensitive cost of an arbitrary causal policy `pol`. -/
def leqrPolicyCostEReal (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) : EReal :=
  if leqrExpMomentENNReal A B Q R W N θ t x pol = ⊤ then if 0 ≤ θ then ⊤ else ⊥
  else (((1 / θ) * Real.log (leqrExpMomentENNReal A B Q R W N θ t x pol).toReal : ℝ) : EReal)
theorem leqrPolicyCostEReal_def (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    leqrPolicyCostEReal A B Q R W N θ t x pol =
      if leqrExpMomentENNReal A B Q R W N θ t x pol = ⊤ then if 0 ≤ θ then ⊤ else ⊥
      else (((1 / θ) * Real.log (leqrExpMomentENNReal A B Q R W N θ t x pol).toReal : ℝ) :
        EReal) := rfl
/-- Optimal cost-to-go $V_t(x)$ of the standard finite-horizon risk-sensitive LQR problem. -/
def leqrCostToGo : ℝ :=
  sInf {J : ℝ | ∃ pol, IsAdmissibleLEQRPolicy A B Q R W N θ t x pol ∧
    J = leqrPolicyCost A B Q R W N θ t x pol}
theorem leqrCostToGo_def :
    leqrCostToGo A B Q R W N θ t x =
      sInf {J : ℝ | ∃ pol, IsAdmissibleLEQRPolicy A B Q R W N θ t x pol ∧
        J = leqrPolicyCost A B Q R W N θ t x pol} := rfl
omit t in
/-- At terminal time `t = N` (with `θ ≠ 0`), `leqrCostToGo` reduces to
`⟪x, (Q N).toEuclideanLin x⟫`. -/
theorem leqrCostToGo_terminal (hθ : θ ≠ 0) :
    leqrCostToGo A B Q R W N θ N x = ⟪x, (Q N).toEuclideanLin x⟫ := by
  rw [leqrCostToGo_def]
  exact csInf_singleton_cost_helper (leqrNoiseMeasure N W) (IsCausalLEQRPolicy N)
    ⟪x, (Q N).toEuclideanLin x⟫ θ hθ (fun _ _ ↦ 0)
    ⟨fun _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ rfl⟩
    (fun pol w ↦ leqrQuadCost Q R N N (leqrPolicyTraj A B N x pol w) (fun k ↦ pol k w))
    (fun pol w ↦ by simp)
end StandardCostDefs

section StandardCostProps
variable {A B} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
  {N : ℕ} {θ : ℝ} {t : ℕ} {x : EuclideanSpace ℝ n}
  {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
@[simp, grind =] lemma isAdmissibleLEQRPolicy_iff :
    IsAdmissibleLEQRPolicy A B Q R W N θ t x pol ↔ IsCausalLEQRPolicy N pol ∧
      Integrable (fun w ↦ Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w)
        (fun k ↦ pol k w))) (leqrNoiseMeasure N W) := Iff.rfl
/-- For any causal policy `pol`, `IsAdmissibleLEQRPolicy` holds iff `leqrExpMomentENNReal < ⊤`. -/
theorem isAdmissibleLEQRPolicy_iff_leqrExpMomentENNReal_lt_top (hpol : IsCausalLEQRPolicy N pol) :
    IsAdmissibleLEQRPolicy A B Q R W N θ t x pol ↔
      leqrExpMomentENNReal A B Q R W N θ t x pol < ⊤ := by
  rw [isAdmissibleLEQRPolicy_iff, and_iff_right hpol, leqrExpMomentENNReal_def]
  exact integrable_exp_iff_lintegral_ofReal_exp_lt_top
    (measurable_const.mul (measurable_leqrQuadCost_leqrPolicyTraj A B t x Q R hpol))
/-- Agreement of `leqrPolicyCostEReal` and `leqrPolicyCost` on every
admissible policy. -/
theorem leqrPolicyCostEReal_eq_coe_of_isAdmissible
    (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    leqrPolicyCostEReal A B Q R W N θ t x pol = (leqrPolicyCost A B Q R W N θ t x pol : EReal) := by
  simp only [leqrPolicyCostEReal_def, leqrPolicyCost_def, leqrExpMomentENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
end StandardCostProps

/-- Closed-loop state trajectory under linear feedback $u_k = K_k x_k + e_k$. -/
def leqrClosedLoopTraj (K : ℕ → Matrix m n ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (e : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x
  | k + 1 => if k < t then x else
      let xk := leqrClosedLoopTraj K t x e w k
      leqrStep (A k) (B k) xk ((K k).toEuclideanLin xk + e k) (w k)
/-- For `k ≤ t`, `leqrClosedLoopTraj` equals `x`. -/
theorem leqrClosedLoopTraj_of_le (K : ℕ → Matrix m n ℝ) {t k : ℕ} (hk : k ≤ t)
    (x : EuclideanSpace ℝ n) (e : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrClosedLoopTraj A B K t x e w k = x := by
  cases k with | zero => rfl | succ k => simp [leqrClosedLoopTraj, Nat.lt_of_succ_le hk]
@[simp, grind =] lemma leqrClosedLoopTraj_self (K : ℕ → Matrix m n ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) (e : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrClosedLoopTraj A B K t x e w t = x := leqrClosedLoopTraj_of_le A B K le_rfl x e w
@[simp, grind =] lemma leqrClosedLoopTraj_succ_of_ge (K : ℕ → Matrix m n ℝ) {t k : ℕ} (hk : t ≤ k)
    (x : EuclideanSpace ℝ n) (e : ℕ → EuclideanSpace ℝ m) (w : ℕ → EuclideanSpace ℝ n) :
    leqrClosedLoopTraj A B K t x e w (k + 1) = let xk := leqrClosedLoopTraj A B K t x e w k
      leqrStep (A k) (B k) xk ((K k).toEuclideanLin xk + e k) (w k) := by
  simp [leqrClosedLoopTraj, Nat.not_lt.mpr hk]

private lemma closedLoop_measurable_and_congr {Ω : Type*} [MeasurableSpace Ω]
    (K : ℕ → Matrix m n ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) (N : ℕ)
    (e : Ω → ℕ → EuclideanSpace ℝ m) (w : Ω → ℕ → EuclideanSpace ℝ n)
    (he_m : ∀ k < N, Measurable fun ω ↦ e ω k) (hw_m : ∀ k < N, Measurable fun ω ↦ w ω k)
    (R_rel : ℕ → Ω → Ω → Prop)
    (hmono : ∀ k₁ k₂ ω₁ ω₂, k₁ ≤ k₂ → R_rel k₂ ω₁ ω₂ → R_rel k₁ ω₁ ω₂)
    (hstep : ∀ k < N, ∀ ω₁ ω₂, R_rel (k + 1) ω₁ ω₂ → e ω₁ k = e ω₂ k ∧ w ω₁ k = w ω₂ k) :
    ∀ k ≤ N, (Measurable fun ω ↦ leqrClosedLoopTraj A B K t x (e ω) (w ω) k) ∧
      ∀ ω₁ ω₂, R_rel k ω₁ ω₂ → leqrClosedLoopTraj A B K t x (e ω₁) (w ω₁) k =
        leqrClosedLoopTraj A B K t x (e ω₂) (w ω₂) k := by
  intro k hk; induction k with
  | zero => exact ⟨measurable_const, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    by_cases htk : k < t
    · simp only [leqrClosedLoopTraj, htk, ↓reduceIte]; exact ⟨measurable_const, fun _ _ _ ↦ trivial⟩
    · have hkN : k < N := Nat.lt_of_succ_le hk
      obtain ⟨hm, hc⟩ := ih hkN.le
      simp only [leqrClosedLoopTraj, htk, ↓reduceIte]
      refine ⟨?_, fun ω₁ ω₂ hω ↦ ?_⟩
      · exact measurable_leqrStep (A k) (B k) hm
          (((LinearMap.continuous_of_finiteDimensional (K k).toEuclideanLin).measurable.comp
            hm).add (he_m k hkN)) (hw_m k hkN)
      · obtain ⟨hek, hwk⟩ := hstep k hkN ω₁ ω₂ hω
        rw [hc ω₁ ω₂ (hmono k (k + 1) ω₁ ω₂ (Nat.le_succ k) hω), hek, hwk]

section StdFeedback
variable (t : ℕ) (x : EuclideanSpace ℝ n)
/-- Causal policy induced by a linear state-feedback gain sequence `K : ℕ → Matrix m n ℝ`. -/
def leqrLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (w : Fin N → EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  (K k).toEuclideanLin (leqrClosedLoopTraj A B K t x 0 (extendFinSeq w) k)
theorem leqrLinearFeedbackPolicy_def (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (w : Fin N → EuclideanSpace ℝ n) :
    leqrLinearFeedbackPolicy A B t x K k w =
      (K k).toEuclideanLin (leqrClosedLoopTraj A B K t x 0 (extendFinSeq w) k) := rfl
/-- The trajectory induced by `leqrLinearFeedbackPolicy` coincides with `leqrClosedLoopTraj`. -/
theorem leqrPolicyTraj_leqrLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ n) (k : ℕ) :
    leqrPolicyTraj A B t x (leqrLinearFeedbackPolicy A B t x K) w k =
      leqrClosedLoopTraj A B K t x 0 (extendFinSeq w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases htk : k < t
    · simp [leqrPolicyTraj_def, leqrClosedLoopTraj, htk,
        leqrStateTraj_of_le A B (Nat.succ_le_of_lt htk)]
    · rw [leqrPolicyTraj_succ_of_ge A B (Nat.le_of_not_lt htk), ih]
      simp [leqrClosedLoopTraj, htk, leqrLinearFeedbackPolicy_def]
/-- Exact linear state-feedback law along `leqrLinearFeedbackPolicy`. -/
theorem leqrLinearFeedbackPolicy_eq_gain_mul_traj (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (w : Fin N → EuclideanSpace ℝ n) :
    leqrLinearFeedbackPolicy A B t x K k w =
      (K k).toEuclideanLin (leqrPolicyTraj A B t x (leqrLinearFeedbackPolicy A B t x K) w k) := by
  rw [leqrPolicyTraj_leqrLinearFeedbackPolicy, leqrLinearFeedbackPolicy_def]
/-- Every linear state-feedback policy `leqrLinearFeedbackPolicy` is causal. -/
theorem isCausalLEQRPolicy_leqrLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) (N : ℕ) :
    IsCausalLEQRPolicy N (leqrLinearFeedbackPolicy A B t x K (N := N)) := by
  have hcl := closedLoop_measurable_and_congr (Ω := Fin N → EuclideanSpace ℝ n) A B K t x N
    (fun _ _ ↦ 0) extendFinSeq (fun _ _ ↦ measurable_const) (fun k _ ↦ measurable_extendFinSeq k)
    (fun k w₁ w₂ ↦ ∀ j : Fin N, j.1 < k → w₁ j = w₂ j)
    (fun _ _ _ _ hk h j hj ↦ h j (lt_of_lt_of_le hj hk))
    (fun k hk w₁ w₂ hw ↦ ⟨rfl, by
      rw [extendFinSeq_of_lt w₁ hk, extendFinSeq_of_lt w₂ hk]
      exact hw ⟨k, hk⟩ (Nat.lt_succ_self k)⟩)
  refine ⟨fun k hk ↦ ?_, fun k hk w₁ w₂ hw ↦ ?_⟩
  · have hfn : (leqrLinearFeedbackPolicy A B t x K (N := N) k) =
        fun w ↦ (K k).toEuclideanLin (leqrClosedLoopTraj A B K t x 0 (extendFinSeq w) k) :=
      funext fun w ↦ leqrLinearFeedbackPolicy_def A B t x K k w
    rw [hfn]
    exact (LinearMap.continuous_of_finiteDimensional (K k).toEuclideanLin).measurable.comp
      (hcl k hk.le).1
  · have h0 := (hcl k hk.le).2 w₁ w₂ hw
    change leqrClosedLoopTraj A B K t x 0 (extendFinSeq w₁) k =
      leqrClosedLoopTraj A B K t x 0 (extendFinSeq w₂) k at h0
    rw [leqrLinearFeedbackPolicy_def, leqrLinearFeedbackPolicy_def, h0]
end StdFeedback

section StandardOptimalDefs
variable (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ)
/-- Optimal linear state-feedback policy $u_k^* = \widetilde{K}_k x_k$ for standard LEQR. -/
def leqrOptimalFeedbackPolicy (t : ℕ) (x : EuclideanSpace ℝ n) :
    ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m :=
  leqrLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ)
theorem leqrOptimalFeedbackPolicy_def (t : ℕ) (x : EuclideanSpace ℝ n) :
    leqrOptimalFeedbackPolicy A B Q R W N θ t x =
      leqrLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ) := rfl
/-- `leqrOptimalFeedbackPolicy` is causal. -/
theorem isCausalLEQRPolicy_leqrOptimalFeedbackPolicy (t : ℕ) (x : EuclideanSpace ℝ n) :
    IsCausalLEQRPolicy N (leqrOptimalFeedbackPolicy A B Q R W N θ t x) :=
  isCausalLEQRPolicy_leqrLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ) N
/-- Optimal total finite-horizon cost $J^* := V_0(x^{\mathrm{ini}})$ of standard LEQR. -/
def leqrOptimalCost (x_ini : EuclideanSpace ℝ n) : ℝ := leqrCostToGo A B Q R W N θ 0 x_ini
theorem leqrOptimalCost_def (x_ini : EuclideanSpace ℝ n) :
    leqrOptimalCost A B Q R W N θ x_ini = leqrCostToGo A B Q R W N θ 0 x_ini := rfl
end StandardOptimalDefs
end StandardLEQRProblem

/-! ### 6. Input-Randomized Risk-Sensitive LQR Policies and Cost-to-Go -/

section RandomizedLEQRProblem

section CausalRandPolicyDef
variable {n m : Type*}

/-- A nominal control policy for input-randomized LEQR is **causal** if for each `k < N`, `pol k`
is Borel measurable and depends only on `(w j, e j)` strictly prior to step `k` (`j < k`). -/
def IsCausalRandLEQRPolicy (N : ℕ)
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) : Prop :=
  (∀ k < N, Measurable (pol k)) ∧
    ∀ k < N, ∀ ω₁ ω₂ : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m),
      (∀ j : Fin N, j.1 < k → ω₁.1 j = ω₂.1 j ∧ ω₁.2 j = ω₂.2 j) → pol k ω₁ = pol k ω₂
@[simp, grind =] lemma isCausalRandLEQRPolicy_iff {N : ℕ}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} :
    IsCausalRandLEQRPolicy N pol ↔ (∀ k < N, Measurable (pol k)) ∧
      ∀ k < N, ∀ ω₁ ω₂ : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m),
        (∀ j : Fin N, j.1 < k → ω₁.1 j = ω₂.1 j ∧ ω₁.2 j = ω₂.2 j) → pol k ω₁ = pol k ω₂ := Iff.rfl
end CausalRandPolicyDef

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)

section RandPolicyTraj
variable (t : ℕ) (x : EuclideanSpace ℝ n)

/-- State trajectory induced by a nominal policy `pol` under additive input randomization. -/
def leqrRandPolicyTraj {N : ℕ}
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) : ℕ → EuclideanSpace ℝ n :=
  leqrStateTraj A B t x (fun k ↦ pol k ω + extendFinSeq ω.2 k) (extendFinSeq ω.1)
theorem leqrRandPolicyTraj_def {N : ℕ}
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandPolicyTraj A B t x pol ω =
      leqrStateTraj A B t x (fun k ↦ pol k ω + extendFinSeq ω.2 k) (extendFinSeq ω.1) := rfl
@[simp, grind =] lemma leqrRandPolicyTraj_self {N : ℕ}
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandPolicyTraj A B t x pol ω t = x := leqrStateTraj_self A B t x _ _
omit t in
@[simp, grind =] lemma leqrRandPolicyTraj_succ_of_ge {t k : ℕ} (hk : t ≤ k)
    (x : EuclideanSpace ℝ n) {N : ℕ}
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandPolicyTraj A B t x pol ω (k + 1) = leqrStep (A k) (B k)
      (leqrRandPolicyTraj A B t x pol ω k) (pol k ω + extendFinSeq ω.2 k) (extendFinSeq ω.1 k) :=
  leqrStateTraj_succ_of_ge A B hk x _ _

/-- Measurability and non-anticipative congruence of `leqrRandPolicyTraj`. -/
theorem measurable_and_congr_leqrRandPolicyTraj {N : ℕ}
    {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m}
    (hpol : IsCausalRandLEQRPolicy N pol) :
    (∀ k ≤ N, Measurable fun ω ↦ leqrRandPolicyTraj A B t x pol ω k) ∧
      ∀ k ≤ N, ∀ ω₁ ω₂ : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m),
        (∀ j : Fin N, j.1 < k → ω₁.1 j = ω₂.1 j ∧ ω₁.2 j = ω₂.2 j) →
          leqrRandPolicyTraj A B t x pol ω₁ k = leqrRandPolicyTraj A B t x pol ω₂ k :=
  measurable_and_congr_stateTraj A B t x N (fun ω k ↦ pol k ω + extendFinSeq ω.2 k)
    (fun ω k ↦ extendFinSeq ω.1 k)
    (fun k hk ↦ (hpol.1 k hk).add ((measurable_extendFinSeq k).comp measurable_snd))
    (fun k _ ↦ (measurable_extendFinSeq k).comp measurable_fst)
    (fun k ω₁ ω₂ ↦ ∀ j : Fin N, j.1 < k → ω₁.1 j = ω₂.1 j ∧ ω₁.2 j = ω₂.2 j)
    (fun _ _ _ _ hk h j hj ↦ h j (lt_of_lt_of_le hj hk))
    (fun j hj ω₁ ω₂ hω ↦ by
      have hpolj := hpol.2 j hj ω₁ ω₂ (fun i hi ↦ hω i (lt_trans hi (Nat.lt_succ_self j)))
      obtain ⟨hwj, hej⟩ := hω ⟨j, hj⟩ (Nat.lt_succ_self j)
      rw [hpolj, extendFinSeq_of_lt ω₁.2 hj, extendFinSeq_of_lt ω₂.2 hj, hej,
        extendFinSeq_of_lt ω₁.1 hj, extendFinSeq_of_lt ω₂.1 hj, hwj]; exact ⟨rfl, rfl⟩)

/-- Measurability of the input-randomized finite-horizon quadratic cost along `pol`. -/
theorem measurable_leqrQuadCost_leqrRandPolicyTraj (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    {N : ℕ} {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m} (hpol : IsCausalRandLEQRPolicy N pol) :
    Measurable fun ω ↦ leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
      (fun k ↦ pol k ω + extendFinSeq ω.2 k) :=
  measurable_leqrQuadCost_comp Q R t N (measurable_and_congr_leqrRandPolicyTraj A B t x hpol).1
    fun k hk ↦ (hpol.1 k hk).add ((measurable_extendFinSeq k).comp measurable_snd)
end RandPolicyTraj

section RandCostDefs
variable (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
  (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)

/-- An **admissible causal nominal policy** for input-randomized LEQR at `(t, x)`. -/
def IsAdmissibleRandLEQRPolicy
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) : Prop :=
  IsCausalRandLEQRPolicy N pol ∧
    Integrable (fun ω ↦ Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
      (fun k ↦ pol k ω + extendFinSeq ω.2 k))) (leqrRandNoiseMeasure N W SigmaE)

/-- Extended-nonnegative exponential moment for input-randomized LEQR. -/
def leqrRandExpMomentENNReal
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
    (fun k ↦ pol k ω + extendFinSeq ω.2 k))) ∂(leqrRandNoiseMeasure N W SigmaE)
theorem leqrRandExpMomentENNReal_def
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) :
    leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol = ∫⁻ ω, ENNReal.ofReal
      (Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
        (fun k ↦ pol k ω + extendFinSeq ω.2 k))) ∂(leqrRandNoiseMeasure N W SigmaE) := rfl
/-- Real-valued input-randomized risk-sensitive cost of an integrable nominal policy `pol`. -/
def leqrRandPolicyCost
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) : ℝ :=
  (1 / θ) * Real.log (∫ ω, Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
    (fun k ↦ pol k ω + extendFinSeq ω.2 k)) ∂(leqrRandNoiseMeasure N W SigmaE))
theorem leqrRandPolicyCost_def
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) :
    leqrRandPolicyCost A B Q R W SigmaE N θ t x pol = (1 / θ) * Real.log (∫ ω, Real.exp
      (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
        (fun k ↦ pol k ω + extendFinSeq ω.2 k)) ∂(leqrRandNoiseMeasure N W SigmaE)) := rfl
/-- Extended-real input-randomized risk-sensitive cost of an arbitrary causal nominal policy `pol`.
-/
def leqrRandPolicyCostEReal
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) : EReal :=
  if leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol = ⊤ then if 0 ≤ θ then ⊤ else ⊥
  else (((1 / θ) * Real.log (leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol).toReal : ℝ) :
    EReal)
theorem leqrRandPolicyCostEReal_def
    (pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) →
      EuclideanSpace ℝ m) :
    leqrRandPolicyCostEReal A B Q R W SigmaE N θ t x pol =
      if leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol = ⊤ then if 0 ≤ θ then ⊤ else ⊥
      else (((1 / θ) * Real.log (leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol).toReal :
        ℝ) : EReal) := rfl
/-- Optimal cost-to-go $\bar{V}_t(x)$ of the input-randomized LEQR problem. -/
def leqrRandCostToGo : ℝ :=
  sInf {J : ℝ | ∃ pol, IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol ∧
    J = leqrRandPolicyCost A B Q R W SigmaE N θ t x pol}
theorem leqrRandCostToGo_def :
    leqrRandCostToGo A B Q R W SigmaE N θ t x =
      sInf {J : ℝ | ∃ pol, IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol ∧
        J = leqrRandPolicyCost A B Q R W SigmaE N θ t x pol} := rfl
omit t in
/-- At terminal time `t = N` (with `θ ≠ 0`), `leqrRandCostToGo` reduces to
`⟪x, (Q N).toEuclideanLin x⟫`. -/
theorem leqrRandCostToGo_terminal (hθ : θ ≠ 0) :
    leqrRandCostToGo A B Q R W SigmaE N θ N x = ⟪x, (Q N).toEuclideanLin x⟫ := by
  rw [leqrRandCostToGo_def]
  exact csInf_singleton_cost_helper (leqrRandNoiseMeasure N W SigmaE) (IsCausalRandLEQRPolicy N)
    ⟪x, (Q N).toEuclideanLin x⟫ θ hθ (fun _ _ ↦ 0)
    ⟨fun _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ rfl⟩
    (fun pol ω ↦ leqrQuadCost Q R N N (leqrRandPolicyTraj A B N x pol ω)
      (fun k ↦ pol k ω + extendFinSeq ω.2 k))
    (fun pol ω ↦ by simp)
end RandCostDefs

section RandCostProps
variable {A B} {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ}
  {SigmaE : ℕ → Matrix m m ℝ} {N : ℕ} {θ : ℝ} {t : ℕ} {x : EuclideanSpace ℝ n}
  {pol : ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → EuclideanSpace ℝ m}
@[simp, grind =] lemma isAdmissibleRandLEQRPolicy_iff :
    IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol ↔ IsCausalRandLEQRPolicy N pol ∧
      Integrable (fun ω ↦ Real.exp (θ * leqrQuadCost Q R t N (leqrRandPolicyTraj A B t x pol ω)
        (fun k ↦ pol k ω + extendFinSeq ω.2 k))) (leqrRandNoiseMeasure N W SigmaE) := Iff.rfl
/-- For any causal nominal policy `pol`, `IsAdmissibleRandLEQRPolicy` holds iff
`leqrRandExpMomentENNReal < ⊤`. -/
theorem isAdmissibleRandLEQRPolicy_iff_leqrRandExpMomentENNReal_lt_top
    (hpol : IsCausalRandLEQRPolicy N pol) :
    IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol ↔
      leqrRandExpMomentENNReal A B Q R W SigmaE N θ t x pol < ⊤ := by
  rw [isAdmissibleRandLEQRPolicy_iff, and_iff_right hpol, leqrRandExpMomentENNReal_def]
  exact integrable_exp_iff_lintegral_ofReal_exp_lt_top
    (measurable_const.mul (measurable_leqrQuadCost_leqrRandPolicyTraj A B t x Q R hpol))
/-- Agreement of `leqrRandPolicyCostEReal` and `leqrRandPolicyCost` on
every admissible nominal policy. -/
theorem leqrRandPolicyCostEReal_eq_coe_of_isAdmissible
    (hadm : IsAdmissibleRandLEQRPolicy A B Q R W SigmaE N θ t x pol) :
    leqrRandPolicyCostEReal A B Q R W SigmaE N θ t x pol =
      (leqrRandPolicyCost A B Q R W SigmaE N θ t x pol : EReal) := by
  simp only [leqrRandPolicyCostEReal_def, leqrRandPolicyCost_def, leqrRandExpMomentENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
end RandCostProps

section RandFeedback
variable (t : ℕ) (x : EuclideanSpace ℝ n)
/-- Causal nominal policy induced by a linear state-feedback gain sequence `K`. -/
def leqrRandLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) : EuclideanSpace ℝ m :=
  (K k).toEuclideanLin (leqrClosedLoopTraj A B K t x (extendFinSeq ω.2) (extendFinSeq ω.1) k)
theorem leqrRandLinearFeedbackPolicy_def (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandLinearFeedbackPolicy A B t x K k ω = (K k).toEuclideanLin
      (leqrClosedLoopTraj A B K t x (extendFinSeq ω.2) (extendFinSeq ω.1) k) := rfl
/-- The trajectory induced by `leqrRandLinearFeedbackPolicy` coincides with `leqrClosedLoopTraj`.
-/
theorem leqrRandPolicyTraj_leqrRandLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) {N : ℕ}
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) (k : ℕ) :
    leqrRandPolicyTraj A B t x (leqrRandLinearFeedbackPolicy A B t x K) ω k =
      leqrClosedLoopTraj A B K t x (extendFinSeq ω.2) (extendFinSeq ω.1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases htk : k < t
    · simp [leqrRandPolicyTraj_def, leqrClosedLoopTraj, htk,
        leqrStateTraj_of_le A B (Nat.succ_le_of_lt htk)]
    · rw [leqrRandPolicyTraj_succ_of_ge A B (Nat.le_of_not_lt htk), ih]
      simp [leqrClosedLoopTraj, htk, leqrRandLinearFeedbackPolicy_def]
/-- Exact nominal linear state-feedback law along `leqrRandLinearFeedbackPolicy`. -/
theorem leqrRandLinearFeedbackPolicy_eq_gain_mul_traj (K : ℕ → Matrix m n ℝ) {N : ℕ} (k : ℕ)
    (ω : (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) :
    leqrRandLinearFeedbackPolicy A B t x K k ω = (K k).toEuclideanLin
      (leqrRandPolicyTraj A B t x (leqrRandLinearFeedbackPolicy A B t x K) ω k) := by
  rw [leqrRandPolicyTraj_leqrRandLinearFeedbackPolicy, leqrRandLinearFeedbackPolicy_def]
/-- Every nominal linear state-feedback policy `leqrRandLinearFeedbackPolicy` is causal. -/
theorem isCausalRandLEQRPolicy_leqrRandLinearFeedbackPolicy (K : ℕ → Matrix m n ℝ) (N : ℕ) :
    IsCausalRandLEQRPolicy N (leqrRandLinearFeedbackPolicy A B t x K (N := N)) := by
  have hcl := closedLoop_measurable_and_congr
    (Ω := (Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) A B K t x N
    (fun ω k ↦ extendFinSeq ω.2 k) (fun ω k ↦ extendFinSeq ω.1 k)
    (fun k _ ↦ (measurable_extendFinSeq k).comp measurable_snd)
    (fun k _ ↦ (measurable_extendFinSeq k).comp measurable_fst)
    (fun k ω₁ ω₂ ↦ ∀ j : Fin N, j.1 < k → ω₁.1 j = ω₂.1 j ∧ ω₁.2 j = ω₂.2 j)
    (fun _ _ _ _ hk h j hj ↦ h j (lt_of_lt_of_le hj hk))
    (fun k hk ω₁ ω₂ hω ↦ by
      obtain ⟨hwk, hek⟩ := hω ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [extendFinSeq_of_lt ω₁.2 hk, extendFinSeq_of_lt ω₂.2 hk,
        extendFinSeq_of_lt ω₁.1 hk, extendFinSeq_of_lt ω₂.1 hk]
      exact ⟨hek, hwk⟩)
  refine ⟨fun k hk ↦ ?_, fun k hk ω₁ ω₂ hω ↦ ?_⟩
  · have hfn : (leqrRandLinearFeedbackPolicy A B t x K (N := N) k) =
        fun ω ↦ (K k).toEuclideanLin
          (leqrClosedLoopTraj A B K t x (extendFinSeq ω.2) (extendFinSeq ω.1) k) :=
      funext fun ω ↦ leqrRandLinearFeedbackPolicy_def A B t x K k ω
    rw [hfn]
    exact (LinearMap.continuous_of_finiteDimensional (K k).toEuclideanLin).measurable.comp
      (hcl k hk.le).1
  · rw [leqrRandLinearFeedbackPolicy_def, leqrRandLinearFeedbackPolicy_def,
      (hcl k hk.le).2 ω₁ ω₂ hω]
end RandFeedback

section RandOptimalDefs
variable (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
/-- Optimal nominal linear state-feedback policy $\bar{u}_k^* = \widetilde{K}_k x_k$ for
input-randomized LEQR. -/
def leqrRandOptimalFeedbackPolicy (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    ℕ → ((Fin N → EuclideanSpace ℝ n) × (Fin N → EuclideanSpace ℝ m)) → EuclideanSpace ℝ m :=
  leqrRandLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ)
theorem leqrRandOptimalFeedbackPolicy_def (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n) :
    leqrRandOptimalFeedbackPolicy A B Q R W N θ t x =
      leqrRandLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ) := rfl
/-- `leqrRandOptimalFeedbackPolicy` is causal. -/
theorem isCausalRandLEQRPolicy_leqrRandOptimalFeedbackPolicy (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    IsCausalRandLEQRPolicy N (leqrRandOptimalFeedbackPolicy A B Q R W N θ t x) :=
  isCausalRandLEQRPolicy_leqrRandLinearFeedbackPolicy A B t x (leqrGain A B Q R W N θ) N
/-- Optimal total finite-horizon cost $\bar{J}^* := \bar{V}_0(x^{\mathrm{ini}})$ of
input-randomized LEQR. -/
def leqrRandOptimalCost (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ) (x_ini : EuclideanSpace ℝ n) :
    ℝ := leqrRandCostToGo A B Q R W SigmaE N θ 0 x_ini
theorem leqrRandOptimalCost_def (SigmaE : ℕ → Matrix m m ℝ) (N : ℕ) (θ : ℝ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrRandOptimalCost A B Q R W SigmaE N θ x_ini =
      leqrRandCostToGo A B Q R W SigmaE N θ 0 x_ini := rfl
end RandOptimalDefs
end RandomizedLEQRProblem

end Papers.arxiv_2609_02363
