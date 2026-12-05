module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias",
arXiv:2605.29152 (v1), https://arxiv.org/abs/2605.29152v1. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2605_29152.DeepLinearImbalance
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Minibatch Stochastic Leakage and Forgetting Clock (`arXiv:2605.29152`)

Minibatch stochastic gradient decomposition, conditional expected finite-step imbalance leakage,
layerwise variance propagation, and cumulative `sgdClock` bounds in Section 4 and Appendix G of
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
*"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias"*
(`arXiv:2605.29152v1`).
## Main declarations
* `norm_castMatrix`, `inducedLayerGrad_*`, `norm_inducedLayerGrad_le`, `inducedLayerGradCLM*`,
  `norm_prefixProd_le_pow`, `norm_suffixProd_le_pow`, `integrable_inducedLayerGrad`,
  `memLp_inducedLayerGrad`, `integral_inducedLayerGrad_eq_zero`, `condExp_inducedLayerGrad_eq_zero`.
* `adjacentLeakageMatrix*`, `adjacentLeakageCrossCLM*`, `twoFactorLeakageMatrix*`,
  `integral_adjacentImbalance_discrete_sub_eq`, `condExp_adjacentImbalance_discrete_sub_eq`,
  `integral_twoFactorImbalance_discrete_sub_eq`, `condExp_twoFactorImbalance_discrete_sub_eq`,
  `integral_norm_inducedLayerGrad_sq_le`, `norm_smul_integral_adjacentLeakageMatrix_le`,
  `norm_sum_smul_integral_adjacentLeakageMatrix_le_sgdClock`,
  `norm_sum_smul_integral_adjacentLeakageMatrix_const_le`, `threeLayer_rademacher_leakage_witness`.
## Source correspondence & errata
* `arxiv.tex`: `\label{sec:timescales}` (lines 746–771) and
  `\label{app:toy_model}` (lines 1627–1642, 2310–2383). Source discrepancies: None.
-/

namespace Papers.arxiv_2605_29152
@[expose] public section
noncomputable section
open Matrix MeasureTheory TauCeti.Neuromanifold
open scoped ENNReal Matrix.Norms.Frobenius InnerProductSpace MeasureTheory

/-- Frobenius `ESeminormedAddMonoid` instance on matrices, scoped to `Papers.arxiv_2605_29152`. -/
scoped instance instFrobeniusESeminormedAddMonoid {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ESeminormedAddMonoid (Matrix m n E) :=
  @SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup

/-- Frobenius `ContinuousENorm` instance on matrices, scoped to `Papers.arxiv_2605_29152`. -/
scoped instance instFrobeniusContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    instFrobeniusESeminormedAddMonoid

/-! ### Linearity, continuous linear map structure, and Frobenius bounds for `inducedLayerGrad` -/

/-- Reindexing a matrix along index-dimension equalities preserves its Frobenius norm. -/
theorem norm_castMatrix {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (hm : m₁ = m₂) (hn : n₁ = n₂) : ‖castMatrix A hm hn‖ = ‖A‖ := by subst hm hn; rfl

private lemma norm_one_matrix_fin (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
  have hrow (i : Fin n) : (∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖ ^ (2 : ℝ)) = 1 :=
    (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne' hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
private lemma condExp_clm_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {m₁ n₁ m₂ n₂ : ℕ}
    (T : Matrix (Fin m₁) (Fin n₁) ℝ →L[ℝ] Matrix (Fin m₂) (Fin n₂) ℝ)
    {ξ : Ω → Matrix (Fin m₁) (Fin n₁) ℝ} (hξ : Integrable ξ μ) (hmean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ T (ξ ω) | m] =ᵐ[μ] 0 := by
  let T' := T.toLinearMap.toAddMonoidHom.toRealLinearMap T.continuous
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (T'.integrable_comp hξ)
    (fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [Pi.zero_apply, integral_zero]; exact ((T'.integral_comp_comm (hξ.restrict (s := s))
    ).trans ((congrArg T' ((setIntegral_condExp hm hξ hs).symm.trans (setIntegral_congr_ae
      (hm s hs) (hmean.mono fun _ hω _ ↦ hω)))).trans (by simp))).symm

section QuadDiffHelpers
variable {m₁ n₁ r p q : ℕ} (L₀ : Matrix (Fin m₁) (Fin n₁) ℝ →L[ℝ] Matrix (Fin r) (Fin p) ℝ)
  (L₁ : Matrix (Fin m₁) (Fin n₁) ℝ →L[ℝ] Matrix (Fin q) (Fin r) ℝ)
private lemma norm_quadDiff_le (A : Matrix (Fin r) (Fin p) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) :
    ‖A * Aᵀ - Bᵀ * B‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add
  (by simpa [sq, Matrix.frobenius_norm_transpose] using Matrix.frobenius_norm_mul A Aᵀ)
  (by simpa [sq, Matrix.frobenius_norm_transpose] using Matrix.frobenius_norm_mul Bᵀ B))
private def quadDiffCrossCLM (Gbar : Matrix (Fin m₁) (Fin n₁) ℝ) :
    Matrix (Fin m₁) (Fin n₁) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun ξ := (L₀ Gbar * (L₀ ξ)ᵀ + L₀ ξ * (L₀ Gbar)ᵀ) - ((L₁ Gbar)ᵀ * L₁ ξ + (L₁ ξ)ᵀ * L₁ Gbar)
  map_add' _ _ := by simp only [map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by simp only [map_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    RingHom.id_apply, smul_add, smul_sub]
  cont := ((continuous_const.matrix_mul L₀.continuous.matrix_transpose).add
    (L₀.continuous.matrix_mul continuous_const)).sub ((continuous_const.matrix_mul
      L₁.continuous).add (L₁.continuous.matrix_transpose.matrix_mul continuous_const))
private lemma quadDiff_add (Gbar ξ : Matrix (Fin m₁) (Fin n₁) ℝ) :
    L₀ (Gbar + ξ) * (L₀ (Gbar + ξ))ᵀ - (L₁ (Gbar + ξ))ᵀ * L₁ (Gbar + ξ) =
      (L₀ Gbar * (L₀ Gbar)ᵀ - (L₁ Gbar)ᵀ * L₁ Gbar) + quadDiffCrossCLM L₀ L₁ Gbar ξ +
        (L₀ ξ * (L₀ ξ)ᵀ - (L₁ ξ)ᵀ * L₁ ξ) := by
  dsimp only [quadDiffCrossCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
private lemma integrable_quadDiff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Matrix (Fin m₁) (Fin n₁) ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hQ : ∀ G, Q G = L₀ G * (L₀ G)ᵀ - (L₁ G)ᵀ * L₁ G) {ξ : Ω → Matrix (Fin m₁) (Fin n₁) ℝ}
    (hξ2 : MemLp ξ 2 μ) : Integrable (fun ω ↦ Q (ξ ω)) μ := by
  simp_rw [hQ]; exact (((L₀.comp_memLp' hξ2).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
    ((L₁.comp_memLp' hξ2).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).mono'
    (((L₀.continuous.matrix_mul L₀.continuous.matrix_transpose).sub
      (L₁.continuous.matrix_transpose.matrix_mul L₁.continuous)).comp_aestronglyMeasurable
      hξ2.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ norm_quadDiff_le _ _)
private lemma integral_quadDiff_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Matrix (Fin r) (Fin r) ℝ}
    (Q : Matrix (Fin m₁) (Fin n₁) ℝ → Matrix (Fin r) (Fin r) ℝ)
    (Gbar : Matrix (Fin m₁) (Fin n₁) ℝ) (η : ℝ) {ξ : Ω → Matrix (Fin m₁) (Fin n₁) ℝ}
    (hQ : ∀ G, Q G = L₀ G * (L₀ G)ᵀ - (L₁ G)ᵀ * L₁ G) (hf : ∀ ω, f ω = η ^ 2 • Q (Gbar + ξ ω))
    (hξ2 : MemLp ξ 2 μ) (hmean : ∫ ω, ξ ω ∂μ = 0) :
    ∫ ω, f ω ∂μ = η ^ 2 • Q Gbar + η ^ 2 • ∫ ω, Q (ξ ω) ∂μ := by
  let L := quadDiffCrossCLM L₀ L₁ Gbar; have hξ1 := hξ2.integrable one_le_two
  let L' := L.toLinearMap.toAddMonoidHom.toRealLinearMap L.continuous
  have hi0 : Integrable (fun _ : Ω ↦ Q Gbar) μ := integrable_const _
  have hi1 : Integrable (fun ω ↦ L (ξ ω)) μ := L'.integrable_comp hξ1
  have hi01 : Integrable (fun ω ↦ Q Gbar + L (ξ ω)) μ := hi0.add hi1
  have hc : ∫ ω, L (ξ ω) ∂μ = L (∫ ω, ξ ω ∂μ) := L'.integral_comp_comm hξ1
  rw [show f = fun ω ↦ η ^ 2 • ((Q Gbar + L (ξ ω)) + Q (ξ ω)) from funext fun ω ↦ by
      rw [hf ω, hQ (Gbar + ξ ω), quadDiff_add, ← hQ Gbar, ← hQ (ξ ω)],
    integral_smul, integral_add hi01 (integrable_quadDiff L₀ L₁ hQ hξ2), integral_add hi0 hi1,
    integral_const, probReal_univ, one_smul, hc, hmean, map_zero, add_zero, smul_add]
private lemma condExp_quadDiff_decomp {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Matrix (Fin r) (Fin r) ℝ}
    (Q : Matrix (Fin m₁) (Fin n₁) ℝ → Matrix (Fin r) (Fin r) ℝ)
    (Gbar : Matrix (Fin m₁) (Fin n₁) ℝ) (η : ℝ) {ξ : Ω → Matrix (Fin m₁) (Fin n₁) ℝ}
    (hQ : ∀ G, Q G = L₀ G * (L₀ G)ᵀ - (L₁ G)ᵀ * L₁ G) (hf : ∀ ω, f ω = η ^ 2 • Q (Gbar + ξ ω))
    (hξ2 : MemLp ξ 2 μ) (hmean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[f | m] =ᵐ[μ] fun ω ↦ η ^ 2 • Q Gbar + η ^ 2 • μ[fun ω' ↦ Q (ξ ω') | m] ω := by
  let L := quadDiffCrossCLM L₀ L₁ Gbar; have hξ1 := hξ2.integrable one_le_two
  have hi0 : Integrable (fun _ : Ω ↦ Q Gbar) μ := integrable_const _
  have hi1 : Integrable (fun ω ↦ L (ξ ω)) μ :=
    (L.toLinearMap.toAddMonoidHom.toRealLinearMap L.continuous).integrable_comp hξ1
  let s : Ω → Matrix (Fin r) (Fin r) ℝ := ((fun _ ↦ Q Gbar) + fun ω ↦ L (ξ ω)) + fun ω ↦ Q (ξ ω)
  rw [show f = η ^ 2 • s from funext fun ω ↦ by dsimp only [s, Pi.smul_apply, Pi.add_apply]; rw [
    hf ω, hQ (Gbar + ξ ω), quadDiff_add, ← hQ Gbar, ← hQ (ξ ω)]]
  filter_upwards [condExp_smul (η ^ 2) s m (μ := μ),
    condExp_add (hi0.add hi1) (integrable_quadDiff L₀ L₁ hQ hξ2) m, condExp_add hi0 hi1 m,
    condExp_clm_eq_zero hm L hξ1 hmean] with ω hωs hω1 hω2 hωc
  simp only [s, Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at hωs hω1 hω2 hωc ⊢
  rw [hωs, hω1, hω2, condExp_const hm (Q Gbar) (μ := μ), hωc, add_zero, smul_add]
end QuadDiffHelpers

section InducedLayerGradLinearity
variable {L : ℕ} (d : Fin (L + 1) → ℕ) (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
@[simp, grind =] theorem inducedLayerGrad_zero (j : Fin L) : inducedLayerGrad d W 0 j = 0 := by
  rw [inducedLayerGrad_def, Matrix.mul_zero, Matrix.zero_mul]
section Algebraic
variable (G G₁ G₂ : Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
  (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ)
/-- Layerwise linearity `H_j(G₁ + G₂) = H_j(G₁) + H_j(G₂)` of `inducedLayerGrad`. -/
theorem inducedLayerGrad_add (j : Fin L) :
    inducedLayerGrad d W (G₁ + G₂) j = inducedLayerGrad d W G₁ j + inducedLayerGrad d W G₂ j := by
  simp only [inducedLayerGrad_def, Matrix.mul_add, Matrix.add_mul]
@[simp, grind =] theorem inducedLayerGrad_neg (j : Fin L) :
    inducedLayerGrad d W (-G) j = -inducedLayerGrad d W G j := by
  simp only [inducedLayerGrad_def, Matrix.mul_neg, Matrix.neg_mul]
/-- Layerwise subtraction identity for `inducedLayerGrad`. -/
theorem inducedLayerGrad_sub (j : Fin L) :
    inducedLayerGrad d W (G₁ - G₂) j = inducedLayerGrad d W G₁ j - inducedLayerGrad d W G₂ j := by
  simp only [inducedLayerGrad_def, Matrix.mul_sub, Matrix.sub_mul]
/-- Layerwise scalar-multiplication identity for `inducedLayerGrad`. -/
theorem inducedLayerGrad_smul (c : ℝ) (j : Fin L) :
    inducedLayerGrad d W (c • G) j = c • inducedLayerGrad d W G j := by
  simp only [inducedLayerGrad_def, Matrix.mul_smul, Matrix.smul_mul]
/-- Frobenius norm submultiplicativity bound `‖H_j‖ ≤ ‖A_j‖ * ‖B_j‖ * ‖G‖` at layer `j`. -/
theorem norm_inducedLayerGrad_le (j : Fin L) : ‖inducedLayerGrad d W G j‖ ≤
    ‖suffixProd d W (j.val + 1) j.isLt‖ * ‖prefixProd d W j.val j.isLt.le‖ * ‖G‖ := by
  rw [inducedLayerGrad_def]; refine (Matrix.frobenius_norm_mul _ _).trans ?_
  rw [Matrix.frobenius_norm_transpose, norm_castMatrix]
  refine (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)).trans ?_
  rw [Matrix.frobenius_norm_transpose, norm_castMatrix]; exact le_of_eq (by ring)
end Algebraic

/-- Continuous linear map `G ↦ H_j = A_jᵀ * G * B_jᵀ` for the induced gradient at layer `j`. -/
def inducedLayerGradCLM (j : Fin L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ →L[ℝ]
      Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width j.succ))
        (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width j.castSucc)) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ inducedLayerGrad d W G j
      map_add' := fun a b ↦ inducedLayerGrad_add d W a b j
      map_smul' := fun c G ↦ inducedLayerGrad_smul d W G c j }
    (‖suffixProd d W (j.val + 1) j.isLt‖ * ‖prefixProd d W j.val j.isLt.le‖)
    (fun G ↦ norm_inducedLayerGrad_le d W G j)
@[simp, grind =] theorem inducedLayerGradCLM_apply
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (j : Fin L) : inducedLayerGradCLM d W j G = inducedLayerGrad d W G j := rfl
/-- Unconditional Frobenius norm bound on `prefixProd d W k hk` for all `k ≤ L`. -/
theorem norm_prefixProd_le_pow (B : ℝ) (hB : 0 ≤ B) (hW : ∀ m : Fin L, ‖W m‖ ≤ B)
    (k : ℕ) (hk : k ≤ L) : ‖prefixProd d W k hk‖ ≤ max (Real.sqrt (d 0 : ℝ)) 1 * B ^ k := by
  induction k with
  | zero => rw [prefixProd_zero, pow_zero, mul_one, norm_one_matrix_fin, show
      (MLPSpec.linear d : MLPSpec ℝ L).width ⟨0, Nat.zero_lt_succ L⟩ = d 0 by
      simp [MLPSpec.linear_width]]; exact le_max_left _ _
  | succ k ih =>
    rw [prefixProd_succ, pow_succ', mul_left_comm]; refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [norm_castMatrix]; exact mul_le_mul (hW ⟨k, hk⟩) (ih (by omega)) (norm_nonneg _) hB
/-- Unconditional Frobenius norm bound on `suffixProd d W k hk` for all `k ≤ L`. -/
theorem norm_suffixProd_le_pow (B : ℝ) (hB : 0 ≤ B) (hW : ∀ m : Fin L, ‖W m‖ ≤ B)
    (k : ℕ) (hk : k ≤ L) :
    ‖suffixProd d W k hk‖ ≤ max (Real.sqrt (d (Fin.last L) : ℝ)) 1 * B ^ (L - k) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [suffixProd_self, Nat.sub_self, pow_zero, mul_one, norm_one_matrix_fin, show
      (MLPSpec.linear d : MLPSpec ℝ k).width ⟨k, Nat.lt_succ_self k⟩ = d (Fin.last k) by
      simp [MLPSpec.linear_width, Fin.last]]; exact le_max_left _ _
  · rw [suffixProd_eq_mul d W k hk hlt, show L - k = L - (k + 1) + 1 by omega, pow_succ,
      ← mul_assoc]
    refine (Matrix.frobenius_norm_mul _ _).trans ?_; rw [norm_castMatrix]
    exact mul_le_mul (norm_suffixProd_le_pow B hB hW (k + 1) hlt) (hW ⟨k, hlt⟩)
      (norm_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (pow_nonneg hB _))
termination_by L - k

/-! ### Zero-mean preservation and integrability of induced layer perturbations -/

section ZeroMean
variable {Ω : Type*} {ξ : Ω → Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
  (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ}
/-- Bochner integrability of the induced layer gradient perturbation `Δ_j`. -/
theorem integrable_inducedLayerGrad [MeasurableSpace Ω] {μ : Measure Ω} (j : Fin L)
    (hξ : Integrable ξ μ) : Integrable (fun ω ↦ inducedLayerGrad d W (ξ ω) j) μ :=
  (inducedLayerGradCLM d W j).integrable_comp hξ
/-- `MemLp` preservation for the induced layer gradient perturbation `Δ_j`. -/
theorem memLp_inducedLayerGrad [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} (j : Fin L)
    (hξ : MemLp ξ p μ) : MemLp (fun ω ↦ inducedLayerGrad d W (ξ ω) j) p μ :=
  (inducedLayerGradCLM d W j).comp_memLp' hξ
/-- Zero-mean preservation: `∫ ω, ξ ω ∂μ = 0` implies `∫ ω, inducedLayerGrad d W (ξ ω) j ∂μ = 0`. -/
theorem integral_inducedLayerGrad_eq_zero [MeasurableSpace Ω] {μ : Measure Ω} (j : Fin L)
    (hξ : Integrable ξ μ) (hmean : ∫ ω, ξ ω ∂μ = 0) : ∫ ω, inducedLayerGrad d W (ξ ω) j ∂μ = 0 := by
  let T := inducedLayerGradCLM d W j
  have h : ∫ ω, T (ξ ω) ∂μ = T (∫ ω, ξ ω ∂μ) :=
    (T.toLinearMap.toAddMonoidHom.toRealLinearMap T.continuous).integral_comp_comm hξ
  rwa [hmean, map_zero] at h
/-- Conditional zero-mean preservation when `μ[ξ | m] =ᵐ[μ] 0` for `m ≤ m₀`. -/
theorem condExp_inducedLayerGrad_eq_zero {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (j : Fin L) (hξ : Integrable ξ μ)
    (hmean : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ inducedLayerGrad d W (ξ ω) j | m] =ᵐ[μ] 0 :=
  condExp_clm_eq_zero hm (inducedLayerGradCLM d W j) hξ hmean
end ZeroMean
end InducedLayerGradLinearity

/-! ### Expected and conditional-expected finite-step leakage decomposition -/

section DeepLeakageDecomposition
variable {L : ℕ} (d : Fin (L + 1) → ℕ) (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
/-- Deterministic second-order adjacent-layer leakage matrix `H_j * H_jᵀ - H_{j+1}ᵀ * H_{j+1}`. -/
def adjacentLeakageMatrix
    (G : Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ) (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ :=
  castMatrix (inducedLayerGrad d W G ⟨j, by omega⟩ * (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ) -
    castMatrix ((inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W G ⟨j + 1, hj⟩)
/-- Defining formula for `adjacentLeakageMatrix`. -/
theorem adjacentLeakageMatrix_def
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (j : ℕ) (hj : j + 1 < L) : adjacentLeakageMatrix d W G j hj =
      castMatrix (inducedLayerGrad d W G ⟨j, by omega⟩ * (inducedLayerGrad d W G ⟨j, by omega⟩)ᵀ) -
        castMatrix ((inducedLayerGrad d W G ⟨j + 1, hj⟩)ᵀ *
          inducedLayerGrad d W G ⟨j + 1, hj⟩) := rfl
section BilinearAndStochastic
variable (Gbar : Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
  (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ)
/-- Continuous linear map for the first-order cross-term in `adjacentLeakageMatrix`. -/
def adjacentLeakageCrossCLM (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ →L[ℝ]
      Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
        (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ where
  toFun ξ := castMatrix (inducedLayerGrad d W Gbar ⟨j, Nat.lt_of_succ_lt hj⟩ *
        (inducedLayerGrad d W ξ ⟨j, Nat.lt_of_succ_lt hj⟩)ᵀ +
      inducedLayerGrad d W ξ ⟨j, Nat.lt_of_succ_lt hj⟩ *
        (inducedLayerGrad d W Gbar ⟨j, Nat.lt_of_succ_lt hj⟩)ᵀ) -
    castMatrix ((inducedLayerGrad d W Gbar ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W ξ ⟨j + 1, hj⟩ +
      (inducedLayerGrad d W ξ ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W Gbar ⟨j + 1, hj⟩)
  map_add' := by exact (quadDiffCrossCLM (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) Gbar).map_add'
  map_smul' := by exact (quadDiffCrossCLM (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) Gbar).map_smul'
  cont := by exact (quadDiffCrossCLM (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) Gbar).cont
@[simp, grind =] theorem adjacentLeakageCrossCLM_apply
    (ξ : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (j : ℕ) (hj : j + 1 < L) : adjacentLeakageCrossCLM d W Gbar j hj ξ =
      castMatrix (inducedLayerGrad d W Gbar ⟨j, by omega⟩ *
          (inducedLayerGrad d W ξ ⟨j, by omega⟩)ᵀ +
        inducedLayerGrad d W ξ ⟨j, by omega⟩ * (inducedLayerGrad d W Gbar ⟨j, by omega⟩)ᵀ) -
        castMatrix ((inducedLayerGrad d W Gbar ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W ξ ⟨j + 1, hj⟩ +
          (inducedLayerGrad d W ξ ⟨j + 1, hj⟩)ᵀ * inducedLayerGrad d W Gbar ⟨j + 1, hj⟩) := rfl
/-- Exact bilinear decomposition of `adjacentLeakageMatrix` at `Gbar + ξ`. -/
theorem adjacentLeakageMatrix_add
    (ξ : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (j : ℕ) (hj : j + 1 < L) : adjacentLeakageMatrix d W (Gbar + ξ) j hj =
      adjacentLeakageMatrix d W Gbar j hj + adjacentLeakageCrossCLM d W Gbar j hj ξ +
        adjacentLeakageMatrix d W ξ j hj :=
  quadDiff_add (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) Gbar ξ
section StochasticDeep
variable {Ω : Type*} {ξ : Ω → Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
  (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ}
/-- Bochner integrability of the quadratic stochastic leakage under `MemLp ξ 2 μ`. -/
theorem integrable_adjacentLeakageMatrix [MeasurableSpace Ω] {μ : Measure Ω} (j : ℕ)
    (hj : j + 1 < L) (hξ2 : MemLp ξ 2 μ) :
    Integrable (fun ω ↦ adjacentLeakageMatrix d W (ξ ω) j hj) μ :=
  integrable_quadDiff (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) (fun _ ↦ rfl) hξ2
/-- Bochner integrability of the single-step stochastic imbalance increment. -/
theorem integrable_adjacentImbalance_discrete_sub [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (η : ℝ) (j : ℕ) (hj : j + 1 < L) (hξ2 : MemLp ξ 2 μ) :
    Integrable (fun ω ↦ adjacentImbalance d
      (fun m ↦ W m - η • inducedLayerGrad d W (Gbar + ξ ω) m) j hj -
        adjacentImbalance d W j hj) μ := by
  simp_rw [fun ω ↦ (adjacentImbalance_discrete_sub_eq d W _ (Gbar + ξ ω) η j hj fun _ ↦ rfl).trans
    (congrArg (η ^ 2 • ·) (adjacentLeakageMatrix_add d W Gbar (ξ ω) j hj))]
  exact (((integrable_const _).add ((adjacentLeakageCrossCLM d W Gbar j hj).integrable_comp
    (hξ2.integrable one_le_two))).add (integrable_adjacentLeakageMatrix d W j hj hξ2)).smul (η ^ 2)
/-- Expected finite-step adjacent-layer imbalance leakage under zero-mean `L²` noise `ξ`. -/
theorem integral_adjacentImbalance_discrete_sub_eq [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (η : ℝ) (j : ℕ) (hj : j + 1 < L) (hξ2 : MemLp ξ 2 μ)
    (hmean : ∫ ω, ξ ω ∂μ = 0) :
    ∫ ω, (adjacentImbalance d (fun m ↦ W m - η • inducedLayerGrad d W (Gbar + ξ ω) m) j hj -
        adjacentImbalance d W j hj) ∂μ =
      η ^ 2 • adjacentLeakageMatrix d W Gbar j hj +
        η ^ 2 • ∫ ω, adjacentLeakageMatrix d W (ξ ω) j hj ∂μ :=
  integral_quadDiff_decomp (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) (fun G ↦ adjacentLeakageMatrix d W G j hj) Gbar η
    (fun _ ↦ rfl) (fun ω ↦ adjacentImbalance_discrete_sub_eq d W _ (Gbar + ξ ω) η j hj fun _ ↦ rfl)
    hξ2 hmean
/-- Conditional-expectation form of the finite-step adjacent-layer imbalance leakage identity. -/
theorem condExp_adjacentImbalance_discrete_sub_eq {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ] (η : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hξ2 : MemLp ξ 2 μ) (hmean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ adjacentImbalance d (fun m' ↦ W m' - η • inducedLayerGrad d W (Gbar + ξ ω) m') j hj -
        adjacentImbalance d W j hj | m] =ᵐ[μ] fun ω ↦ η ^ 2 • adjacentLeakageMatrix d W Gbar j hj +
        η ^ 2 • μ[fun ω' ↦ adjacentLeakageMatrix d W (ξ ω') j hj | m] ω :=
  condExp_quadDiff_decomp (inducedLayerGradCLM d W ⟨j, Nat.lt_of_succ_lt hj⟩)
    (inducedLayerGradCLM d W ⟨j + 1, hj⟩) hm (fun G ↦ adjacentLeakageMatrix d W G j hj) Gbar η
    (fun _ ↦ rfl) (fun ω ↦ adjacentImbalance_discrete_sub_eq d W _ (Gbar + ξ ω) η j hj fun _ ↦ rfl)
    hξ2 hmean
end StochasticDeep
end BilinearAndStochastic
end DeepLeakageDecomposition

section TwoFactorLeakageDecomposition
variable {dOut r dIn : ℕ} (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ)
/-- Deterministic second-order two-factor leakage matrix `V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U`. -/
def twoFactorLeakageMatrix (G : Matrix (Fin dOut) (Fin dIn) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U
/-- Defining formula for `twoFactorLeakageMatrix`. -/
theorem twoFactorLeakageMatrix_def (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    twoFactorLeakageMatrix U V G = V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U := rfl
private def twoFactorL0CLM : Matrix (Fin dOut) (Fin dIn) ℝ →L[ℝ] Matrix (Fin r) (Fin dOut) ℝ where
  toFun G := V * Gᵀ; map_add' _ _ := by simp only [Matrix.transpose_add, Matrix.mul_add]
  map_smul' _ _ := by simp only [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply]
  cont := continuous_const.matrix_mul continuous_id.matrix_transpose
private def twoFactorL1CLM : Matrix (Fin dOut) (Fin dIn) ℝ →L[ℝ] Matrix (Fin dIn) (Fin r) ℝ where
  toFun G := Gᵀ * U; map_add' _ _ := by simp only [Matrix.transpose_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.transpose_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := continuous_id.matrix_transpose.matrix_mul continuous_const
private lemma twoFactorLeakageMatrix_eq_quadDiff (G : Matrix (Fin dOut) (Fin dIn) ℝ) :
    twoFactorLeakageMatrix U V G =
      twoFactorL0CLM V G * (twoFactorL0CLM V G)ᵀ - (twoFactorL1CLM U G)ᵀ * twoFactorL1CLM U G := by
  dsimp only [twoFactorLeakageMatrix, twoFactorL0CLM, twoFactorL1CLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Two-factor expected finite-step imbalance leakage under zero-mean `L²` noise `ξ`. -/
theorem integral_twoFactorImbalance_discrete_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Gbar : Matrix (Fin dOut) (Fin dIn) ℝ)
    {ξ : Ω → Matrix (Fin dOut) (Fin dIn) ℝ} (η : ℝ) (hξ2 : MemLp ξ 2 μ) (hmean : ∫ ω, ξ ω ∂μ = 0) :
    ∫ ω, (twoFactorImbalance (U - η • ((Gbar + ξ ω) * Vᵀ)) (V - η • (Uᵀ * (Gbar + ξ ω))) -
        twoFactorImbalance U V) ∂μ =
      η ^ 2 • twoFactorLeakageMatrix U V Gbar + η ^ 2 • ∫ ω, twoFactorLeakageMatrix U V (ξ ω) ∂μ :=
  integral_quadDiff_decomp (twoFactorL0CLM V) (twoFactorL1CLM U) (twoFactorLeakageMatrix U V) Gbar η
    (twoFactorLeakageMatrix_eq_quadDiff U V)
    (fun ω ↦ twoFactorImbalance_discrete_sub_eq U V (Gbar + ξ ω) η) hξ2 hmean
/-- Conditional-expectation form of the two-factor finite-step imbalance leakage identity. -/
theorem condExp_twoFactorImbalance_discrete_sub_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ]
    (Gbar : Matrix (Fin dOut) (Fin dIn) ℝ) {ξ : Ω → Matrix (Fin dOut) (Fin dIn) ℝ} (η : ℝ)
    (hξ2 : MemLp ξ 2 μ) (hmean : μ[ξ | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ twoFactorImbalance (U - η • ((Gbar + ξ ω) * Vᵀ)) (V - η • (Uᵀ * (Gbar + ξ ω))) -
        twoFactorImbalance U V | m] =ᵐ[μ] fun ω ↦ η ^ 2 • twoFactorLeakageMatrix U V Gbar +
        η ^ 2 • μ[fun ω' ↦ twoFactorLeakageMatrix U V (ξ ω') | m] ω :=
  condExp_quadDiff_decomp (twoFactorL0CLM V) (twoFactorL1CLM U) hm (twoFactorLeakageMatrix U V)
    Gbar η (twoFactorLeakageMatrix_eq_quadDiff U V)
    (fun ω ↦ twoFactorImbalance_discrete_sub_eq U V (Gbar + ξ ω) η) hξ2 hmean
end TwoFactorLeakageDecomposition

/-! ### Layerwise variance propagation and cumulative `sgdClock` bounds -/
section VarianceAndClockBounds
variable {L : ℕ} (d : Fin (L + 1) → ℕ) {Ω : Type*} [MeasurableSpace Ω]
section SingleStep
variable {μ : Measure Ω} (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
  {ξ : Ω → Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
    (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ}
/-- Layerwise variance bound `∫ ‖Δ_j‖² ≤ (‖A_j‖ * ‖B_j‖)² * (C / b)` when `∫ ‖ξ‖² ≤ C / b`. -/
theorem integral_norm_inducedLayerGrad_sq_le (j : Fin L) (b C : ℝ) (hb : 0 < b)
    (hξ2 : MemLp ξ 2 μ) (hvar : ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ C / b) :
    ∫ ω, ‖inducedLayerGrad d W (ξ ω) j‖ ^ 2 ∂μ ≤
      (‖suffixProd d W (j.val + 1) j.isLt‖ * ‖prefixProd d W j.val j.isLt.le‖) ^ 2 * (C / b) := by
  let s := ‖suffixProd d W (j.val + 1) j.isLt‖ * ‖prefixProd d W j.val j.isLt.le‖
  refine (le_of_eq_of_le (rfl : _ = _) ((integral_const_mul (s ^ 2) _ ▸ integral_mono
    ((memLp_inducedLayerGrad d W j hξ2).integrable_norm_pow (by decide))
    ((hξ2.integrable_norm_pow (by decide)).const_mul (s ^ 2)) fun ω ↦
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inducedLayerGrad_le d W (ξ ω) j) 2).trans_eq
        (mul_pow s ‖ξ ω‖ 2)))).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp hvar) (sq_nonneg s)
/-- Single-step Frobenius norm bound on the minibatch-dependent stochastic leakage correction. -/
theorem norm_smul_integral_adjacentLeakageMatrix_le (η b C : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hb : 0 < b) (hξ2 : MemLp ξ 2 μ) (hvar : ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ C / b) :
    ‖η ^ 2 • ∫ ω, adjacentLeakageMatrix d W (ξ ω) j hj ∂μ‖ ≤
      η ^ 2 * (((‖suffixProd d W (j + 1) (by omega)‖ * ‖prefixProd d W j (by omega)‖) ^ 2 +
        (‖suffixProd d W (j + 2) hj‖ * ‖prefixProd d W (j + 1) (by omega)‖) ^ 2) * (C / b)) := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg η)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (sq_nonneg η)
  have hi0 := (memLp_inducedLayerGrad d W ⟨j, Nat.lt_of_succ_lt hj⟩ hξ2).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)
  have hi1 := (memLp_inducedLayerGrad d W ⟨j + 1, hj⟩ hξ2).integrable_norm_pow
    (by decide : (2 : ℕ) ≠ 0)
  refine (integral_mono (integrable_adjacentLeakageMatrix d W j hj hξ2).norm (hi0.add hi1)
    fun ω ↦ norm_quadDiff_le (inducedLayerGrad d W (ξ ω) ⟨j, Nat.lt_of_succ_lt hj⟩)
      (inducedLayerGrad d W (ξ ω) ⟨j + 1, hj⟩)).trans ?_
  simp only [Pi.add_apply]; rw [integral_add hi0 hi1, add_mul]
  exact add_le_add (integral_norm_inducedLayerGrad_sq_le d W ⟨j, Nat.lt_of_succ_lt hj⟩ b C hb hξ2
    hvar) (integral_norm_inducedLayerGrad_sq_le d W ⟨j + 1, hj⟩ b C hb hξ2 hvar)
end SingleStep
section Cumulative
variable (W : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights) (μ : ℕ → Measure Ω)
  (ξ : ℕ → Ω → Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width (Fin.last L)))
    (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width 0)) ℝ)
/-- Cumulative `K`-step Frobenius norm bound on the stochastic leakage via `sgdClock b η K`. -/
theorem norm_sum_smul_integral_adjacentLeakageMatrix_le_sgdClock (η : ℕ → ℝ) (b C M : ℝ)
    (K j : ℕ) (hj : j + 1 < L) (hb : 0 < b) (hC : 0 ≤ C)
    (hξ2 : ∀ k < K, MemLp (ξ k) 2 (μ k)) (hvar : ∀ k < K, ∫ ω, ‖ξ k ω‖ ^ 2 ∂(μ k) ≤ C / b)
    (htraj : ∀ k < K,
      (‖suffixProd d (W k) (j + 1) (by omega)‖ * ‖prefixProd d (W k) j (by omega)‖) ^ 2 +
        (‖suffixProd d (W k) (j + 2) hj‖ * ‖prefixProd d (W k) (j + 1) (by omega)‖) ^ 2 ≤ M) :
    ‖∑ k ∈ Finset.range K, η k ^ 2 • ∫ ω, adjacentLeakageMatrix d (W k) (ξ k ω) j hj ∂(μ k)‖ ≤
      (M * C) * sgdClock b η K := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, ← Finset.mul_sum, ← sgdClock_def]))
  have hk' := Finset.mem_range.mp hk
  exact ((norm_smul_integral_adjacentLeakageMatrix_le d (W k) (η k) b C j hj hb (hξ2 k hk')
    (hvar k hk')).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (htraj k hk')
      (div_nonneg hC hb.le)) (sq_nonneg (η k)))).trans_eq (by ring)
/-- Constant learning-rate specialization `(M * C) * (K * η₀ ^ 2 / b)` of the cumulative bound. -/
theorem norm_sum_smul_integral_adjacentLeakageMatrix_const_le (η₀ b C M : ℝ) (K j : ℕ)
    (hj : j + 1 < L) (hb : 0 < b) (hC : 0 ≤ C) (hξ2 : ∀ k < K, MemLp (ξ k) 2 (μ k))
    (hvar : ∀ k < K, ∫ ω, ‖ξ k ω‖ ^ 2 ∂(μ k) ≤ C / b) (htraj : ∀ k < K,
      (‖suffixProd d (W k) (j + 1) (by omega)‖ * ‖prefixProd d (W k) j (by omega)‖) ^ 2 +
        (‖suffixProd d (W k) (j + 2) hj‖ * ‖prefixProd d (W k) (j + 1) (by omega)‖) ^ 2 ≤ M) :
    ‖∑ k ∈ Finset.range K, η₀ ^ 2 • ∫ ω, adjacentLeakageMatrix d (W k) (ξ k ω) j hj ∂(μ k)‖ ≤
      (M * C) * ((K : ℝ) * η₀ ^ 2 / b) := by
  simpa only [sgdClock_const] using norm_sum_smul_integral_adjacentLeakageMatrix_le_sgdClock d W μ
    ξ (fun _ ↦ η₀) b C M K j hj hb hC hξ2 hvar htraj
end Cumulative
end VarianceAndClockBounds

/-! ### Concrete non-degenerate 3-layer Rademacher instantiation -/
private lemma w3_eq (i : Fin 4) : 2 = (MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width i := by
  fin_cases i <;> simp [MLPSpec.linear_width]
/-- Non-degenerate 3-layer width-2 linear network weights (`W 0 = I_2`, `W 1 = diag(2, 3)`,
`W 2 = I_2`). -/
def threeLayerWitnessWeights : (MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).Weights
  | ⟨0, _⟩ => castMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (by exact w3_eq _) (by exact w3_eq _)
  | ⟨1, _⟩ => castMatrix (Matrix.diagonal ![2, 3]) (by exact w3_eq _) (by exact w3_eq _)
  | ⟨2, _⟩ => castMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (by exact w3_eq _) (by exact w3_eq _)
/-- Nonzero zero-mean Rademacher gradient noise `x ↦ x • I_2` on the width-2 3-layer network. -/
def rademacherGradNoise (x : ℝ) :
    Matrix (Fin ((MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width (Fin.last 3)))
      (Fin ((MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width 0)) ℝ :=
  x • castMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (by exact w3_eq _) (by exact w3_eq _)
/-- Joint non-vacuity witness on the concrete 3-layer width-2 network (`L = 3`, `d = ![2, 2, 2, 2]`)
and `TauCeti.Probability.rademacherMeasure`: `MemLp`, zero mean, variance `2`, and strictly
positive expected stochastic leakage correction hold simultaneously. -/
theorem threeLayer_rademacher_leakage_witness :
    MemLp rademacherGradNoise 2 TauCeti.Probability.rademacherMeasure ∧
      ∫ x, rademacherGradNoise x ∂TauCeti.Probability.rademacherMeasure = 0 ∧
      ∫ x, ‖rademacherGradNoise x‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure = 2 ∧
      0 < ‖∫ x, adjacentLeakageMatrix ![2, 2, 2, 2] threeLayerWitnessWeights
          (rademacherGradNoise x) 0 (by decide) ∂TauCeti.Probability.rademacherMeasure‖ := by
  have hmem : MemLp rademacherGradNoise 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_id.smul continuous_const).aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have hmean : ∫ x, rademacherGradNoise x ∂TauCeti.Probability.rademacherMeasure = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure, rademacherGradNoise, rademacherGradNoise]
    simp
  have hvar : ∫ x, ‖rademacherGradNoise x‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure = 2 := by
    rw [TauCeti.Probability.integral_rademacherMeasure, rademacherGradNoise, rademacherGradNoise]
    simp only [neg_one_smul, one_smul, norm_neg, norm_castMatrix, norm_one_matrix_fin 2,
      Nat.cast_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
    norm_num
  refine ⟨hmem, hmean, hvar, ?_⟩
  let I := ∫ x, adjacentLeakageMatrix ![2, 2, 2, 2] threeLayerWitnessWeights
    (rademacherGradNoise x) 0 (by decide) ∂TauCeti.Probability.rademacherMeasure
  let i0 : Fin ((MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width ⟨1, by decide⟩) :=
    ⟨0, by simp [MLPSpec.linear_width]⟩
  have h00 : I i0 i0 = 3 := by
    dsimp [I]; rw [TauCeti.Probability.integral_rademacherMeasure]
    simp [i0, rademacherGradNoise, adjacentLeakageMatrix_def, inducedLayerGrad_def,
      prefixProd_succ, prefixProd_zero, suffixProd_eq_mul, suffixProd_self,
      threeLayerWitnessWeights]
    norm_num
  have hle := Matrix.norm_apply_le_frobenius_norm I i0 i0
  rw [h00, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hle; linarith
end
end
end Papers.arxiv_2605_29152
