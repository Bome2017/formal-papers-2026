module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2604_05913.LomaxPriors
public import Papers.arxiv_2604_05913.MmLqaSolvers

/-!
# Conditionally Laplace (`wCL`) and Conditionally Group Laplace (`wCGL`) Solvers

This module formalizes the subdifferential / KKT zero-minimizer characterizations, ratio-preserving
weight rescaling rules, joint and marginal hierarchical MAP objectives, and Iterative Alternating
Sequential (IAS) and Expectation-Maximization (EM) hyperparameter updates for Conditionally Laplace
(HAL1R / `wCL`) and Conditionally Group Laplace (`wCGL`) models from Sections 2.2.2, 3.1, and 4 of
Joonas Lahtinen and Alexandra Koulouri, *Overview of Bayesian Solvers in EEG Distributed Source
Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction*
(`arXiv:2604.05913v1`).

## Main declarations

- **Exact KKT zero-minimizer characterizations and weight rescaling**:
  `isMinOn_coordWeightedL1Objective_zero_iff`,
  `not_isMinOn_coordWeightedL1Objective_zero_of_lt_max`,
  `isMinOn_weightedLaplaceObjective_zero_iff`,
  `not_isMinOn_weightedLaplaceObjective_zero_iff`,
  `exists_ne_zero_isMinOn_weightedLaplaceObjective`,
  `isMinOn_weightedGroupLaplaceObjective_zero_iff`,
  `not_isMinOn_weightedGroupLaplaceObjective_zero_iff`,
  `exists_ne_zero_isMinOn_weightedGroupLaplaceObjective`,
  `wcl_weight_rescaling`,
  `wcgl_weight_rescaling`,
  `wcgl_line858_index_discrepancy_witness`.
- **Hierarchical `wCL` and `wCGL` joint and marginal MAP objectives**:
  `hal1r_line508_argmax_unbounded_counterexample`,
  `wclJointObjective`, `wclMarginalObjective`,
  `wcglJointObjective`, `wcglMarginalObjective`,
  `neg_log_wclJointDensity_eq`,
  `neg_log_wcglJointDensity_eq`,
  `eegMapObjective_prod_multivariateLomaxPDF`,
  `eegMapObjective_prod_groupLomaxPDF`.
- **Exact IAS and EM hyperparameter updates and monotone descent**:
  `wclIasGammaUpdate`, `isMinOn_wclIasGammaUpdate`,
  `wclJointObjective_ias_step_le`,
  `wcl_line822_ias_discrepancy_witness`,
  `wcglIasGammaUpdate`, `isMinOn_wcglIasGammaUpdate`,
  `wcglJointObjective_ias_step_le`,
  `wclEmGammaUpdate`, `integral_mul_gammaPDFReal_wcl`,
  `wcl_line826_em_discrepancy_witness`,
  `wcglEmGammaUpdate`, `integral_mul_gammaPDFReal_wcgl`,
  `log_add_le_log_add_add_div`,
  `wclMarginalObjective_em_step_le`,
  `wcglMarginalObjective_em_step_le`.

## Source correspondence

- `imag-ms-template-instr.tex`:
  - Section 2.2.2 (`\label{sec:CL}`, lines 490--548): scalar HAL1R joint posterior, IAS/EM
    updates, and initialization safeguard (line 518).
  - Section 3.1 (`\label{Algo:WeightedL1}`, lines 793--833; `\label{algo:l1-l2weighted}`,
    lines 836--891): weighted conditional Laplace (`wCL`) and weighted conditional Group Laplace
    (`wCGL`) IAS/EM algorithms, non-degeneracy conditions (lines 802, 850), and weight rescaling
    (lines 806, 856).
  - Section 4 (`\label{tab:map-costs}`, lines 947--956): `wCL` and `wCGL` joint cost functions.

## Formalization Notes

- In Section 2.2.2 (`arXiv:2604.05913v1`, line 508), the HAL1R $x$-update writes $\arg\max$ on the
  penalized misfit cost instead of $\arg\min$ (corrected to $\arg\min$ in Algorithm 3, line 527);
  on $m = n = d = 1$ with $L = 1$, $\Gamma_{\bm{\xi}} = 1$, $\mathbf{y} = 0$, $\gamma = 1$, this
  cost is unbounded above (`hal1r_line508_argmax_unbounded_counterexample`).
- In Section 3.1 (`\label{Algo:WeightedL1}`, `arXiv:2604.05913v1`, lines 822 and 826), the `wCL`
  hyperparameter updates carry over the scalar ($d = 1$) numerators $\bar{\alpha}$ (IAS) and
  $\bar{\alpha} + 1$ (EM) rather than the $d$-dimensional block-Laplace numerators
  $\bar{\alpha} + d - 1$ (IAS) and $\bar{\alpha} + d$ (EM) (which are correctly used for `wCGL` in
  `\label{algo:l1-l2weighted}`, lines 878 and 883); refuted at $d = 2, \bar{\alpha} = 3,
  \beta_k = 1, \mathbf{x}_k = 0$ (`wcl_line822_ias_discrepancy_witness`,
  `wcl_line826_em_discrepancy_witness`).
- In Section 3.1 (`\label{algo:l1-l2weighted}`, `arXiv:2604.05913v1`, line 858), the `wCGL`
  rescaling formula places $1 / \gamma_k^{(0)}$ instead of $1 / \gamma_j^{(0)}$ inside
  $\max_{j = 1, \ldots, n}$, cancelling $\gamma_k^{(0)}$ and collapsing distinct depth weights to
  identical values (`wcgl_line858_index_discrepancy_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix RealInnerProductSpace BigOperators

section ZeroMinimizerKKTAndRescaling

private lemma half_noiseMisfitSq_sub_zero {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) - (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ 0) =
      (1 / 2) * noiseMisfitSq Γξ (L *ᵥ x) - x ⬝ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
  rw [noiseMisfitSq_def, noiseMisfitSq_def, noiseMisfitSq_def, Matrix.mulVec_zero, sub_zero]
  have hT : (Γξ⁻¹)ᵀ = Γξ⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓξ.inv.isHermitian.eq
  have hsym : y ⬝ᵥ (Γξ⁻¹ *ᵥ (L *ᵥ x)) = (L *ᵥ x) ⬝ᵥ (Γξ⁻¹ *ᵥ y) := by
    calc y ⬝ᵥ (Γξ⁻¹ *ᵥ (L *ᵥ x))
        = ((Γξ⁻¹)ᵀ *ᵥ y) ⬝ᵥ (L *ᵥ x) := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (L *ᵥ x) ⬝ᵥ (Γξ⁻¹ *ᵥ y) := by rw [hT, dotProduct_comm]
  have hadj : (L *ᵥ x) ⬝ᵥ (Γξ⁻¹ *ᵥ y) = x ⬝ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm (L *ᵥ x), Matrix.dotProduct_mulVec,
      dotProduct_comm]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym, hadj]; ring

private lemma false_of_quad_step_nonneg {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    let t := δ / (A + 1)
    0 ≤ (1 / 2 : ℝ) * (t ^ 2 * A) - t * δ → False := by
  intro t hle
  have ht : 0 < t := div_pos hδ (by linarith)
  have hdiv : δ ≤ (1 / 2) * A * t :=
    le_of_mul_le_mul_left (by linarith : t * δ ≤ t * ((1 / 2) * A * t)) ht
  have hlt : (1 / 2) * A * t < δ := by
    dsimp [t]
    rw [show (1 / 2) * A * (δ / (A + 1)) = ((1 / 2) * A) * δ / (A + 1) by ring,
      div_lt_iff₀ (by linarith : 0 < A + 1)]
    nlinarith
  linarith

/-- Exact KKT zero-minimizer characterization for `coordWeightedL1Objective`: when `Γ_ξ.PosDef`
and `∀ p, 0 < γ p`, `0` minimizes `coordWeightedL1Objective L Γ_ξ γ y` if and only if
`∀ p, |(Lᵀ Γ_ξ⁻¹ y)_p| / γ_p ≤ 1`. -/
theorem isMinOn_coordWeightedL1Objective_zero_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) (y : Fin m → ℝ) :
    IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ 0 ↔
      ∀ p : Fin n × Fin d, |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p| / γ p ≤ 1 := by
  let g : Fin n × Fin d → ℝ := Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)
  have hgap : ∀ x : Fin n × Fin d → ℝ,
      coordWeightedL1Objective L Γξ γ y x - coordWeightedL1Objective L Γξ γ y 0 =
        (1 / 2) * noiseMisfitSq Γξ (L *ᵥ x) - x ⬝ᵥ g + ∑ p, γ p * |x p| := fun x ↦ by
    rw [coordWeightedL1Objective_def, coordWeightedL1Objective_def]
    simp only [Pi.zero_apply, abs_zero, mul_zero, Finset.sum_const_zero, add_zero]
    linarith [half_noiseMisfitSq_sub_zero L hΓξ y x]
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin p₀ ↦ ?_, fun hle x ↦ ?_⟩
  · rw [div_le_one (hγ p₀)]; by_contra hgt; push Not at hgt
    let s : ℝ := if 0 ≤ g p₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hsg : s * g p₀ = |g p₀| := by
      dsimp [s]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    let e : Fin n × Fin d → ℝ := fun p ↦ if p = p₀ then s else 0
    let A : ℝ := noiseMisfitSq Γξ (L *ᵥ e)
    let δ : ℝ := |g p₀| - γ p₀
    let t : ℝ := δ / (A + 1)
    have ht : 0 < t := div_pos (sub_pos.mpr hgt) (by linarith [noiseMisfitSq_nonneg hΓξ (L *ᵥ e)])
    have hle0 := sub_nonneg.mpr (hmin (t • e))
    rw [hgap (t • e)] at hle0
    have hmis : noiseMisfitSq Γξ (L *ᵥ (t • e)) = t ^ 2 * A := by
      rw [Matrix.mulVec_smul, noiseMisfitSq_def, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← noiseMisfitSq_def]; ring
    have hdot : (t • e) ⬝ᵥ g = t * |g p₀| := by
      simp only [dotProduct, e, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
      rw [hsg]
    have hpen : (∑ p : Fin n × Fin d, γ p * |(t • e) p|) = t * γ p₀ := by
      have hterm : ∀ p : Fin n × Fin d, γ p * |(t • e) p| = if p = p₀ then t * γ p₀ else 0 :=
        fun p ↦ by
          dsimp [e]; split_ifs with hp
          · subst hp; rw [abs_mul, abs_of_pos ht, hs_abs, mul_one, mul_comm]
          · simp
      simp_rw [hterm]; simp
    rw [hmis, hdot, hpen] at hle0
    exact false_of_quad_step_nonneg (noiseMisfitSq_nonneg hΓξ (L *ᵥ e)) (sub_pos.mpr hgt)
      (by linarith)
  · have hdot : x ⬝ᵥ g ≤ ∑ p : Fin n × Fin d, γ p * |x p| := by
      rw [dotProduct]; refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp : |g p| ≤ γ p := (div_le_one (hγ p)).mp (hle p)
      calc x p * g p ≤ |x p * g p| := le_abs_self _
        _ = |x p| * |g p| := abs_mul _ _
        _ ≤ |x p| * γ p := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = γ p * |x p| := mul_comm _ _
    linarith [hgap x, noiseMisfitSq_nonneg hΓξ (L *ᵥ x)]

/-- Algorithm 3 initialization safeguard (line 518): if `∃ p₀, ∀ p, γ p < |(Lᵀ Γ_ξ⁻¹ y)_{p₀}|`,
then `0` is not a global minimizer of `coordWeightedL1Objective`, every global minimizer is
nonzero, and a nonzero global minimizer exists. -/
theorem not_isMinOn_coordWeightedL1Objective_zero_of_lt_max {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) {y : Fin m → ℝ}
    (hmax : ∃ p₀ : Fin n × Fin d, ∀ p : Fin n × Fin d, γ p < |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p₀|) :
    ¬ IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ 0 ∧
      (∀ x₁, IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ x₁ → x₁ ≠ 0) ∧
      (∃ x₁, x₁ ≠ 0 ∧ IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ x₁) := by
  obtain ⟨p₀, hp₀⟩ := hmax
  have hnot0 : ¬ IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ 0 := by
    rw [isMinOn_coordWeightedL1Objective_zero_iff L hΓξ hγ y]
    exact fun hall ↦ by linarith [(div_le_one (hγ p₀)).mp (hall p₀), hp₀ p₀]
  obtain ⟨x₁, hx₁⟩ := exists_isMinOn_coordWeightedL1Objective L hΓξ hγ y
  exact ⟨hnot0, fun z hz h0 ↦ hnot0 (h0 ▸ hz), ⟨x₁, fun h0 ↦ hnot0 (h0 ▸ hx₁), hx₁⟩⟩

/-- Exact KKT zero-minimizer characterization for `weightedLaplaceObjective` (`wCL` / `wMCE`):
when `Γ_ξ.PosDef` and `∀ k, 0 < γ k`, `0` minimizes `weightedLaplaceObjective L Γ_ξ γ y` iff
`∀ k i, |(Lᵀ Γ_ξ⁻¹ y)_{k,i}| / γ_k ≤ 1`. -/
theorem isMinOn_weightedLaplaceObjective_zero_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (y : Fin m → ℝ) :
    IsMinOn (weightedLaplaceObjective L Γξ γ y) Set.univ 0 ↔
      ∀ k : Fin n, ∀ i : Fin d, |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) (k, i)| / γ k ≤ 1 := by
  rw [show weightedLaplaceObjective L Γξ γ y =
      coordWeightedL1Objective L Γξ (fun p ↦ γ p.1) y from
    funext (weightedLaplaceObjective_eq_coordWeightedL1Objective L Γξ γ y),
    isMinOn_coordWeightedL1Objective_zero_iff L hΓξ (fun p ↦ hγ p.1) y]
  exact Prod.forall

/-- Exact non-degeneracy iff (`\label{Algo:WeightedL1}`, line 802):
`(∃ k i, 1 < |(Lᵀ Γ_ξ⁻¹ y)_{k,i}| / γ_k) ↔ ¬ IsMinOn (weightedLaplaceObjective L Γ_ξ γ y) univ 0`.
-/
theorem not_isMinOn_weightedLaplaceObjective_zero_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (y : Fin m → ℝ) :
    (∃ k : Fin n, ∃ i : Fin d, 1 < |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) (k, i)| / γ k) ↔
      ¬ IsMinOn (weightedLaplaceObjective L Γξ γ y) Set.univ 0 := by
  rw [isMinOn_weightedLaplaceObjective_zero_iff L hΓξ hγ y]; push Not; rfl

/-- Under the line-802 non-degeneracy condition, every Step 1 minimizer `x₁` of
`weightedLaplaceObjective` satisfies `x₁ ≠ 0`, and such a nonzero minimizer exists. -/
theorem exists_ne_zero_isMinOn_weightedLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {y : Fin m → ℝ}
    (hnd : ∃ k : Fin n, ∃ i : Fin d, 1 < |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) (k, i)| / γ k) :
    (∀ x₁, IsMinOn (weightedLaplaceObjective L Γξ γ y) Set.univ x₁ → x₁ ≠ 0) ∧
      (∃ x₁, x₁ ≠ 0 ∧ IsMinOn (weightedLaplaceObjective L Γξ γ y) Set.univ x₁) := by
  have hnot0 := (not_isMinOn_weightedLaplaceObjective_zero_iff L hΓξ hγ y).mp hnd
  obtain ⟨x₁, hx₁⟩ := exists_isMinOn_weightedLaplaceObjective L hΓξ hγ y
  exact ⟨fun z hz h0 ↦ hnot0 (h0 ▸ hz), ⟨x₁, fun h0 ↦ hnot0 (h0 ▸ hx₁), hx₁⟩⟩

/-- Exact KKT zero-minimizer characterization for `weightedGroupLaplaceObjective` (`wCGL` / `wGL`):
when `Γ_ξ.PosDef` and `∀ k, 0 < γ k`, `0` minimizes `weightedGroupLaplaceObjective L Γ_ξ γ y` iff
`∀ k, ‖dipoleBlock (Lᵀ Γ_ξ⁻¹ y) k‖₂ / γ_k ≤ 1`. -/
theorem isMinOn_weightedGroupLaplaceObjective_zero_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (y : Fin m → ℝ) :
    IsMinOn (weightedGroupLaplaceObjective L Γξ γ y) Set.univ 0 ↔
      ∀ k : Fin n, ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) k‖ / γ k ≤ 1 := by
  let g : Fin n × Fin d → ℝ := Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)
  have hinner_sum : ∀ x : Fin n × Fin d → ℝ,
      x ⬝ᵥ g = ∑ k : Fin n, ⟪dipoleBlock x k, dipoleBlock g k⟫ := fun x ↦ by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dipoleBlock_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hgap : ∀ x : Fin n × Fin d → ℝ,
      weightedGroupLaplaceObjective L Γξ γ y x - weightedGroupLaplaceObjective L Γξ γ y 0 =
        (1 / 2) * noiseMisfitSq Γξ (L *ᵥ x) -
          (∑ k : Fin n, ⟪dipoleBlock x k, dipoleBlock g k⟫) +
          ∑ k : Fin n, γ k * ‖dipoleBlock x k‖ := fun x ↦ by
    rw [weightedGroupLaplaceObjective_def, weightedGroupLaplaceObjective_def]
    simp only [dipoleBlock_zero, norm_zero, mul_zero, Finset.sum_const_zero, add_zero]
    linarith [half_noiseMisfitSq_sub_zero L hΓξ y x, hinner_sum x]
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin k₀ ↦ ?_, fun hle x ↦ ?_⟩
  · rw [div_le_one (hγ k₀)]; by_contra hgt; push Not at hgt
    have hg_pos : 0 < ‖dipoleBlock g k₀‖ := lt_trans (hγ k₀) hgt
    let e : Fin n × Fin d → ℝ := fun p ↦ if p.1 = k₀ then g (k₀, p.2) else 0
    have he_block : ∀ k : Fin n, dipoleBlock e k = if k = k₀ then dipoleBlock g k₀ else 0 :=
      fun k ↦ by ext i; dsimp [e]; split_ifs with hk <;> [subst hk; skip] <;> rfl
    let A : ℝ := noiseMisfitSq Γξ (L *ᵥ e)
    let δ : ℝ := ‖dipoleBlock g k₀‖ * (‖dipoleBlock g k₀‖ - γ k₀)
    have hδ : 0 < δ := mul_pos hg_pos (sub_pos.mpr hgt)
    let t : ℝ := δ / (A + 1)
    have ht : 0 < t := div_pos hδ (by linarith [noiseMisfitSq_nonneg hΓξ (L *ᵥ e)])
    have hle0 := sub_nonneg.mpr (hmin (t • e))
    rw [hgap (t • e)] at hle0
    have hmis : noiseMisfitSq Γξ (L *ᵥ (t • e)) = t ^ 2 * A := by
      rw [Matrix.mulVec_smul, noiseMisfitSq_def, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← noiseMisfitSq_def]; ring
    have hdot : (∑ k : Fin n, ⟪dipoleBlock (t • e) k, dipoleBlock g k⟫) =
        t * ‖dipoleBlock g k₀‖ ^ 2 := by
      have hterm : ∀ k : Fin n, ⟪dipoleBlock (t • e) k, dipoleBlock g k⟫ =
          if k = k₀ then t * ‖dipoleBlock g k₀‖ ^ 2 else 0 := fun k ↦ by
        rw [dipoleBlock_smul, he_block k]; split_ifs with hk
        · subst hk; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        · simp
      simp_rw [hterm]; simp
    have hpen : (∑ k : Fin n, γ k * ‖dipoleBlock (t • e) k‖) =
        t * γ k₀ * ‖dipoleBlock g k₀‖ := by
      have hterm : ∀ k : Fin n, γ k * ‖dipoleBlock (t • e) k‖ =
          if k = k₀ then t * γ k₀ * ‖dipoleBlock g k₀‖ else 0 := fun k ↦ by
        rw [dipoleBlock_smul, he_block k]; split_ifs with hk
        · subst hk; rw [norm_smul, Real.norm_of_nonneg ht.le]; ring
        · simp
      simp_rw [hterm]; simp
    rw [hmis, hdot, hpen] at hle0
    exact false_of_quad_step_nonneg (noiseMisfitSq_nonneg hΓξ (L *ᵥ e)) hδ (by linarith)
  · have hcs : (∑ k : Fin n, ⟪dipoleBlock x k, dipoleBlock g k⟫) ≤
        ∑ k : Fin n, γ k * ‖dipoleBlock x k‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : ‖dipoleBlock g k‖ ≤ γ k := (div_le_one (hγ k)).mp (hle k)
      calc ⟪dipoleBlock x k, dipoleBlock g k⟫
          ≤ ‖dipoleBlock x k‖ * ‖dipoleBlock g k‖ := real_inner_le_norm _ _
        _ ≤ ‖dipoleBlock x k‖ * γ k := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ = γ k * ‖dipoleBlock x k‖ := mul_comm _ _
    linarith [hgap x, noiseMisfitSq_nonneg hΓξ (L *ᵥ x)]

/-- Exact Group-Laplace non-degeneracy iff (`\label{algo:l1-l2weighted}`, line 850):
`(∃ k, 1 < ‖dipoleBlock (Lᵀ Γ_ξ⁻¹ y) k‖₂ / γ_k) ↔
  ¬ IsMinOn (weightedGroupLaplaceObjective L Γ_ξ γ y) Set.univ 0`. -/
theorem not_isMinOn_weightedGroupLaplaceObjective_zero_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) (y : Fin m → ℝ) :
    (∃ k : Fin n, 1 < ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) k‖ / γ k) ↔
      ¬ IsMinOn (weightedGroupLaplaceObjective L Γξ γ y) Set.univ 0 := by
  rw [isMinOn_weightedGroupLaplaceObjective_zero_iff L hΓξ hγ y]; push Not; rfl

/-- Under the line-850 non-degeneracy condition, every Step 1 minimizer `x₁` of
`weightedGroupLaplaceObjective` satisfies `x₁ ≠ 0`, and such a nonzero minimizer exists. -/
theorem exists_ne_zero_isMinOn_weightedGroupLaplaceObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {y : Fin m → ℝ}
    (hnd : ∃ k : Fin n, 1 < ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) k‖ / γ k) :
    (∀ x₁, IsMinOn (weightedGroupLaplaceObjective L Γξ γ y) Set.univ x₁ → x₁ ≠ 0) ∧
      (∃ x₁, x₁ ≠ 0 ∧ IsMinOn (weightedGroupLaplaceObjective L Γξ γ y) Set.univ x₁) := by
  have hnot0 := (not_isMinOn_weightedGroupLaplaceObjective_zero_iff L hΓξ hγ y).mp hnd
  obtain ⟨x₁, hx₁⟩ := exists_isMinOn_weightedGroupLaplaceObjective L hΓξ hγ y
  exact ⟨fun z hz h0 ↦ hnot0 (h0 ▸ hz), ⟨x₁, fun h0 ↦ hnot0 (h0 ▸ hx₁), hx₁⟩⟩

private lemma finset_sup'_div_rescaled {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) {v w : ι → ℝ} {μ : ℝ}
    (hw : ∀ i, 0 < w i) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hpos : ∃ i₀ : ι, 0 < v i₀) :
    let M := Finset.univ.sup' hne (fun i ↦ v i / w i)
    0 < M ∧ Finset.univ.sup' hne (fun i ↦ v i / (w i * μ * M)) = 1 / μ ∧
      1 < 1 / μ ∧ (∃ i : ι, 1 < v i / (w i * μ * M)) := by
  intro M
  obtain ⟨i₀, hi₀⟩ := hpos
  have hM : 0 < M := lt_of_lt_of_le (div_pos hi₀ (hw i₀))
    (Finset.le_sup' (fun i ↦ v i / w i) (Finset.mem_univ i₀))
  obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ v i / w i)
  have hval : v istar / (w istar * μ * M) = 1 / μ := by
    rw [show w istar * μ * M = w istar * (μ * M) by ring, ← div_div,
      show v istar / w istar = M from histar.symm]
    field_simp [hμ0.ne', hM.ne']
  have hsup : Finset.univ.sup' hne (fun i ↦ v i / (w i * μ * M)) = 1 / μ := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      have hle : v i / w i ≤ M := Finset.le_sup' (fun j ↦ v j / w j) (Finset.mem_univ i)
      rw [show v i / (w i * μ * M) = (v i / w i) / (μ * M) by rw [div_div, mul_assoc],
        div_le_div_iff₀ (mul_pos hμ0 hM) hμ0]
      nlinarith
    · rw [← hval]
      exact Finset.le_sup' (fun i ↦ v i / (w i * μ * M)) (Finset.mem_univ istar)
  have h1lt : 1 < 1 / μ := (one_lt_div hμ0).mpr hμ1
  exact ⟨hM, hsup, h1lt, ⟨istar, hval.symm ▸ h1lt⟩⟩

/-- Ratio-preserving weight rescaling theorem for `wCL` (`\label{Algo:WeightedL1}`, line 806):
for `0 < n`, `0 < d`, `∀ k, 0 < γ k`, `0 < μ < 1`, and `Lᵀ Γ_ξ⁻¹ y ≠ 0`, rescaling
`γ̃_k = γ_k * μ * M₁` keeps `γ̃_k > 0`, preserves pairwise ratios
`γ̃_k / γ̃_{k'} = γ_k / γ_{k'}`, sets the maximum normalized gradient ratio to `1 / μ > 1`, and
guarantees every Step 1 minimizer is nonzero. -/
theorem wcl_weight_rescaling {m n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {y : Fin m → ℝ} (hy : Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y) ≠ 0) :
    let hne : (Finset.univ : Finset (Fin n × Fin d)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
    let M₁ := Finset.univ.sup' hne
      (fun p : Fin n × Fin d ↦ |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p| / γ p.1)
    let γtilde₁ : Fin n → ℝ := fun k ↦ γ k * μ * M₁
    0 < M₁ ∧ (∀ k, 0 < γtilde₁ k) ∧
      (∀ k k', γtilde₁ k / γtilde₁ k' = γ k / γ k') ∧
      Finset.univ.sup' hne
        (fun p : Fin n × Fin d ↦ |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p| / γtilde₁ p.1) = 1 / μ ∧
      1 < 1 / μ ∧
      (∀ x₁, IsMinOn (weightedLaplaceObjective L Γξ γtilde₁ y) Set.univ x₁ → x₁ ≠ 0) ∧
      (∃ x₁, x₁ ≠ 0 ∧ IsMinOn (weightedLaplaceObjective L Γξ γtilde₁ y) Set.univ x₁) := by
  intro hne M₁ γtilde₁
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hy
  obtain ⟨hM₁, hsup, h1lt, ⟨⟨k, i⟩, hnd⟩⟩ := finset_sup'_div_rescaled hne
    (v := fun p : Fin n × Fin d ↦ |(Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) p|) (w := fun p ↦ γ p.1)
    (fun p ↦ hγ p.1) hμ0 hμ1 ⟨p₀, abs_pos.mpr hp₀⟩
  have hγtilde : ∀ k, 0 < γtilde₁ k := fun k ↦ mul_pos (mul_pos (hγ k) hμ0) hM₁
  have hratio : ∀ k k', γtilde₁ k / γtilde₁ k' = γ k / γ k' := fun k k' ↦ by
    dsimp [γtilde₁]; rw [mul_assoc, mul_assoc, mul_div_mul_right _ _ (mul_pos hμ0 hM₁).ne']
  obtain ⟨hall_ne, hex_ne⟩ := exists_ne_zero_isMinOn_weightedLaplaceObjective L hΓξ hγtilde
    ⟨k, i, hnd⟩
  exact ⟨hM₁, hγtilde, hratio, hsup, h1lt, hall_ne, hex_ne⟩

/-- Ratio-preserving weight rescaling theorem for `wCGL` (`\label{algo:l1-l2weighted}`, line 856
with index `j` in the maximum): for `0 < n`, `∀ k, 0 < γ k`, `0 < μ < 1`, and `Lᵀ Γ_ξ⁻¹ y ≠ 0`,
rescaling `γ̃_k = γ_k * μ * M₂` keeps `γ̃_k > 0`, preserves pairwise ratios
`γ̃_k / γ̃_{k'} = γ_k / γ_{k'}`, sets the maximum normalized block norm to `1 / μ > 1`, and
guarantees every Step 1 minimizer is nonzero. -/
theorem wcgl_weight_rescaling {m n d : ℕ} (hn : 0 < n)
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {y : Fin m → ℝ} (hy : Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y) ≠ 0) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let M₂ := Finset.univ.sup' hne
      (fun j : Fin n ↦ ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) j‖ / γ j)
    let γtilde₂ : Fin n → ℝ := fun k ↦ γ k * μ * M₂
    0 < M₂ ∧ (∀ k, 0 < γtilde₂ k) ∧
      (∀ k k', γtilde₂ k / γtilde₂ k' = γ k / γ k') ∧
      Finset.univ.sup' hne
        (fun k : Fin n ↦ ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) k‖ / γtilde₂ k) = 1 / μ ∧
      1 < 1 / μ ∧
      (∀ x₁, IsMinOn (weightedGroupLaplaceObjective L Γξ γtilde₂ y) Set.univ x₁ → x₁ ≠ 0) ∧
      (∃ x₁, x₁ ≠ 0 ∧ IsMinOn (weightedGroupLaplaceObjective L Γξ γtilde₂ y) Set.univ x₁) := by
  intro hne M₂ γtilde₂
  obtain ⟨⟨j₀, i₀⟩, hp₀⟩ := Function.ne_iff.mp hy
  have hblk_ne : dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) j₀ ≠ 0 :=
    fun h0 ↦ hp₀ (by simpa using congrArg (fun v ↦ v i₀) h0)
  obtain ⟨hM₂, hsup, h1lt, hnd⟩ := finset_sup'_div_rescaled hne
    (v := fun j : Fin n ↦ ‖dipoleBlock (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) j‖) (w := γ)
    hγ hμ0 hμ1 ⟨j₀, norm_pos_iff.mpr hblk_ne⟩
  have hγtilde : ∀ k, 0 < γtilde₂ k := fun k ↦ mul_pos (mul_pos (hγ k) hμ0) hM₂
  have hratio : ∀ k k', γtilde₂ k / γtilde₂ k' = γ k / γ k' := fun k k' ↦ by
    dsimp [γtilde₂]; rw [mul_assoc, mul_assoc, mul_div_mul_right _ _ (mul_pos hμ0 hM₂).ne']
  obtain ⟨hall_ne, hex_ne⟩ := exists_ne_zero_isMinOn_weightedGroupLaplaceObjective L hΓξ hγtilde hnd
  exact ⟨hM₂, hγtilde, hratio, hsup, h1lt, hall_ne, hex_ne⟩

/-- Nondegenerate $m = 2, n = 2, d = 2$ discrepancy witness for `\label{algo:l1-l2weighted}`
line 858: with superficial/deep dipole lead-field norms `‖L_0‖_F = 2`, `‖L_1‖_F = 1`, initial
depth weights `γ = ![4, 2]` (ratio `2`), `Γ_ξ = I_2`, `y = ![1, 1]`, and `μ = 1 / 2`, the initial
non-degeneracy condition fails (`sup_k ‖g_k‖ / γ_k = 1 / 2 ≤ 1`); the literal line-858 formula
with `1 / γ_k` inside `max_j` cancels `γ_k` and collapses both weights to `1` (ratio `1 ≠ 2`),
whereas the repaired `1 / γ_j` formula gives `![1, 1 / 2]` preserving ratio `2`. -/
theorem wcgl_line858_index_discrepancy_witness :
    let L : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun r p ↦ if r = p.1 ∧ p.2 = 0 then (if p.1 = 0 then 2 else 1) else 0
    let Γξ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let γ : Fin 2 → ℝ := ![4, 2]
    let y : Fin 2 → ℝ := ![1, 1]
    let μ : ℝ := 1 / 2
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let g := Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)
    let γpaper : Fin 2 → ℝ :=
      fun k ↦ γ k * μ * Finset.univ.sup' hne (fun j : Fin 2 ↦ ‖dipoleBlock g j‖ / γ k)
    let γrepaired : Fin 2 → ℝ :=
      fun k ↦ γ k * μ * Finset.univ.sup' hne (fun j : Fin 2 ↦ ‖dipoleBlock g j‖ / γ j)
    Γξ.PosDef ∧ (∀ k, 0 < γ k) ∧ (0 < μ ∧ μ < 1) ∧ g ≠ 0 ∧
      Finset.univ.sup' hne (fun k : Fin 2 ↦ ‖dipoleBlock g k‖ / γ k) ≤ 1 ∧
      γ 0 / γ 1 = 2 ∧
      (γpaper 0 = 1 ∧ γpaper 1 = 1 ∧ γpaper 0 = γpaper 1 ∧ γpaper 0 / γpaper 1 ≠ γ 0 / γ 1) ∧
      (γrepaired 0 = 1 ∧ γrepaired 1 = 1 / 2 ∧ γrepaired 0 / γrepaired 1 = γ 0 / γ 1) := by
  intro L Γξ γ y μ hne g γpaper γrepaired
  have hΓξ : Γξ.PosDef := Matrix.PosDef.one
  have hγ : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
  have hΓinv : Γξ⁻¹ = 1 := inv_one
  have hg : ∀ p : Fin 2 × Fin 2, g p = if p.2 = 0 then (if p.1 = 0 then 2 else 1) else 0 := by
    rintro ⟨k, i⟩
    dsimp only [g]
    rw [hΓinv, Matrix.one_mulVec]
    fin_cases k <;> fin_cases i <;>
      simp [L, y, Matrix.mulVec, dotProduct]
  have hn0 : ‖dipoleBlock g 0‖ = 2 := by
    have hsq : ‖dipoleBlock g 0‖ ^ 2 = 4 := by
      rw [norm_dipoleBlock_sq, Fin.sum_univ_two, hg (0, 0), hg (0, 1)]; norm_num
    nlinarith [norm_nonneg (dipoleBlock g 0)]
  have hn1 : ‖dipoleBlock g 1‖ = 1 := by
    have hsq : ‖dipoleBlock g 1‖ ^ 2 = 1 := by
      rw [norm_dipoleBlock_sq, Fin.sum_univ_two, hg (1, 0), hg (1, 1)]; norm_num
    nlinarith [norm_nonneg (dipoleBlock g 1)]
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congrArg (fun f ↦ f (0, 0)) h0
    rw [hg (0, 0)] at this; norm_num at this
  have hsup_fn : ∀ f : Fin 2 → ℝ, Finset.univ.sup' hne f = max (f 0) (f 1) := fun f ↦
    le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _)
      (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  have hMrep : Finset.univ.sup' hne (fun j : Fin 2 ↦ ‖dipoleBlock g j‖ / γ j) = 1 / 2 := by
    rw [hsup_fn, hn0, hn1]; norm_num [γ]
  have hMpap0 : Finset.univ.sup' hne (fun j : Fin 2 ↦ ‖dipoleBlock g j‖ / γ 0) = 1 / 2 := by
    rw [hsup_fn, hn0, hn1]; norm_num [γ]
  have hMpap1 : Finset.univ.sup' hne (fun j : Fin 2 ↦ ‖dipoleBlock g j‖ / γ 1) = 1 := by
    rw [hsup_fn, hn0, hn1]; norm_num [γ]
  have hp0 : γpaper 0 = 1 := by dsimp only [γpaper]; rw [hMpap0]; norm_num [γ, μ]
  have hp1 : γpaper 1 = 1 := by dsimp only [γpaper]; rw [hMpap1]; norm_num [γ, μ]
  have hr0 : γrepaired 0 = 1 := by dsimp only [γrepaired]; rw [hMrep]; norm_num [γ, μ]
  have hr1 : γrepaired 1 = 1 / 2 := by dsimp only [γrepaired]; rw [hMrep]; norm_num [γ, μ]
  have hrat : γ 0 / γ 1 = 2 := by norm_num [γ]
  refine ⟨hΓξ, hγ, ⟨by norm_num [μ], by norm_num [μ]⟩, hg_ne, by linarith [hMrep], hrat,
    ⟨hp0, hp1, by rw [hp0, hp1], by rw [hp0, hp1, hrat]; norm_num⟩,
    ⟨hr0, hr1, by rw [hr0, hr1, hrat]; norm_num⟩⟩

end ZeroMinimizerKKTAndRescaling

section HierarchicalObjectivesAndUpdates

/-- Nondegenerate $m = 1, n = 1, d = 1$ counterexample to line 508 (`\argmax` vs `\argmin`):
on `L = 1`, `Γ_ξ = 1`, `y = 0`, `γ = 1`, `coordWeightedL1Objective` is unbounded above and has no
maximizer on `ℝ`, whereas `0` is its global minimizer. -/
theorem hal1r_line508_argmax_unbounded_counterexample :
    let L : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Γξ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 0
    let γ : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
    Γξ.PosDef ∧ (∀ p, 0 < γ p) ∧
      (∀ B : ℝ, ∃ x, B < coordWeightedL1Objective L Γξ γ y x) ∧
      (¬ ∃ xhat, IsMaxOn (coordWeightedL1Objective L Γξ γ y) Set.univ xhat) ∧
      IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ 0 := by
  intro L Γξ y γ
  have hΓξ : Γξ.PosDef := Matrix.PosDef.one
  have hγ : ∀ p : Fin 1 × Fin 1, 0 < γ p := fun _ ↦ one_pos
  have hunb : ∀ B : ℝ, ∃ x, B < coordWeightedL1Objective L Γξ γ y x := fun B ↦ by
    let x : Fin 1 × Fin 1 → ℝ := fun _ ↦ max B 0 + 1
    refine ⟨x, ?_⟩; rw [coordWeightedL1Objective_def]
    have hsum : (∑ p : Fin 1 × Fin 1, γ p * |x p|) = max B 0 + 1 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, γ, x, one_mul]
      exact abs_of_pos (by linarith [le_max_right B 0])
    rw [hsum]; linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ x), le_max_left B 0]
  have hnomax : ¬ ∃ xhat, IsMaxOn (coordWeightedL1Objective L Γξ γ y) Set.univ xhat := by
    rintro ⟨xhat, hxhat⟩
    obtain ⟨x, hx⟩ := hunb (coordWeightedL1Objective L Γξ γ y xhat)
    have hle : coordWeightedL1Objective L Γξ γ y x ≤ coordWeightedL1Objective L Γξ γ y xhat :=
      hxhat (Set.mem_univ x)
    linarith
  have hmin0 : IsMinOn (coordWeightedL1Objective L Γξ γ y) Set.univ 0 := by
    rw [isMinOn_coordWeightedL1Objective_zero_iff L hΓξ hγ y]; intro p; simp [y, γ]
  exact ⟨hΓξ, hγ, hunb, hnomax, hmin0⟩

/-- Exact $d$-dimensional negative log-joint-posterior objective for `wCL`
(`\label{tab:map-costs}`, line 948):
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, (γ_k ‖x_k‖₁ + β_k γ_k - (α_k + d - 1) log γ_k)`. -/
def wclJointObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (γ k * dipoleBlockL1 x k + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k))

theorem wclJointObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    wclJointObjective L Γξ α β y x γ =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n,
          (γ k * dipoleBlockL1 x k + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k)) := rfl

/-- Decomposition of `wclJointObjective` into `weightedLaplaceObjective` plus the `x`-independent
hyperparameter penalty. -/
theorem wclJointObjective_eq_weightedLaplaceObjective_add {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (α β : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    wclJointObjective L Γξ α β y x γ =
      weightedLaplaceObjective L Γξ γ y x +
        ∑ k : Fin n, (β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k)) := by
  rw [wclJointObjective_def, weightedLaplaceObjective_def, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma neg_log_scaleGamma_prod_eq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k)
    {K : Fin n → ℝ} {c u : Fin n → ℝ} (hc : ∀ k, 0 < c k)
    (hK : ∀ k, K k = c k * (γ k) ^ d * Real.exp (-γ k * u k)) :
    -Real.log (eegGaussianLikelihood L 0 Γξ x y *
        ∏ k : Fin n, (K k * gammaPDFReal (α k) (β k) (γ k))) =
      ((1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
          ∑ k : Fin n, (γ k * u k + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k))) -
        Real.log (((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2)) -
        ∑ k : Fin n, Real.log (c k * (β k) ^ (α k) / Real.Gamma (α k)) := by
  have hlik_pos := eegGaussianLikelihood_pos L 0 hΓξ x y
  have hfac_pos : ∀ k : Fin n, 0 < K k * gammaPDFReal (α k) (β k) (γ k) := fun k ↦ by
    rw [hK k, TauCeti.Probability.gammaPDFReal_of_nonneg (hγ k).le]
    exact mul_pos (mul_pos (mul_pos (hc k) (pow_pos (hγ k) d)) (Real.exp_pos _))
      (mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (hβ k) _) (Real.Gamma_pos_of_pos (hα k)))
        (Real.rpow_pos_of_pos (hγ k) _)) (Real.exp_pos _))
  rw [Real.log_mul hlik_pos.ne' (Finset.prod_pos fun k _ ↦ hfac_pos k).ne',
    Real.log_prod (fun k _ ↦ (hfac_pos k).ne'), eegGaussianLikelihood_eq L 0 hΓξ x y, sub_zero,
    Real.log_mul (Real.rpow_pos_of_pos (mul_pos (by positivity) hΓξ.det_pos) _).ne'
      (Real.exp_pos _).ne', Real.log_exp]
  have hterm : ∀ k : Fin n, Real.log (K k * gammaPDFReal (α k) (β k) (γ k)) =
      Real.log (c k * (β k) ^ (α k) / Real.Gamma (α k)) -
        (γ k * u k + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k)) := fun k ↦ by
    have hconst_pos : 0 < c k * (β k) ^ (α k) / Real.Gamma (α k) :=
      div_pos (mul_pos (hc k) (Real.rpow_pos_of_pos (hβ k) _)) (Real.Gamma_pos_of_pos (hα k))
    have hγpow_pos : 0 < (γ k) ^ (α k + (d : ℝ) - 1) := Real.rpow_pos_of_pos (hγ k) _
    have hrew : K k * gammaPDFReal (α k) (β k) (γ k) =
        (c k * (β k) ^ (α k) / Real.Gamma (α k)) * (γ k) ^ (α k + (d : ℝ) - 1) *
          Real.exp (-(γ k * u k + β k * γ k)) := by
      rw [hK k, TauCeti.Probability.gammaPDFReal_of_nonneg (hγ k).le]
      have hpow : (γ k) ^ d * (γ k) ^ (α k - 1) = (γ k) ^ (α k + (d : ℝ) - 1) := by
        rw [← Real.rpow_natCast (γ k) d, ← Real.rpow_add (hγ k)]; congr 1; ring
      have hexp : Real.exp (-γ k * u k) * Real.exp (-(β k * γ k)) =
          Real.exp (-(γ k * u k + β k * γ k)) := by rw [← Real.exp_add]; congr 1; ring
      calc c k * (γ k) ^ d * Real.exp (-γ k * u k) *
            ((β k) ^ (α k) / Real.Gamma (α k) * (γ k) ^ (α k - 1) * Real.exp (-(β k * γ k)))
          = (c k * (β k) ^ (α k) / Real.Gamma (α k)) * ((γ k) ^ d * (γ k) ^ (α k - 1)) *
              (Real.exp (-γ k * u k) * Real.exp (-(β k * γ k))) := by ring
        _ = _ := by rw [hpow, hexp]
    rw [hrew, Real.log_mul (mul_pos hconst_pos hγpow_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul hconst_pos.ne' hγpow_pos.ne', Real.log_rpow (hγ k), Real.log_exp]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]; ring

/-- Exact negative-log-joint-posterior derivation of `wclJointObjective` from
`eegGaussianLikelihood`, `blockLaplacePDF`, and `gammaPDFReal` up to `(x, γ)`-independent
constants. -/
theorem neg_log_wclJointDensity_eq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) :
    -Real.log (eegGaussianLikelihood L 0 Γξ x y *
        ∏ k : Fin n, (blockLaplacePDF d (γ k) (dipoleBlock x k) *
          gammaPDFReal (α k) (β k) (γ k))) =
      wclJointObjective L Γξ α β y x γ -
        Real.log (((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2)) -
        ∑ k : Fin n, Real.log ((β k) ^ (α k) / (2 ^ d * Real.Gamma (α k))) := by
  have h := neg_log_scaleGamma_prod_eq L hΓξ hα hβ y x hγ
    (K := fun k ↦ blockLaplacePDF d (γ k) (dipoleBlock x k))
    (c := fun _ ↦ (2 ^ d : ℝ)⁻¹) (u := fun k ↦ dipoleBlockL1 x k) (fun _ ↦ by positivity)
    (fun k ↦ by
      rw [blockLaplacePDF_of_pos d (hγ k), div_pow]
      simp only [dipoleBlock_apply, ← dipoleBlockL1_def]; ring)
  rw [h, ← wclJointObjective_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ring

/-- Marginal Lomax MAP objective (`wCL`) obtained by integrating out `γ`:
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, (α_k + d) log (‖x_k‖₁ + β_k)`. -/
def wclMarginalObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (dipoleBlockL1 x k + β k)

theorem wclMarginalObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    wclMarginalObjective L Γξ α β y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (dipoleBlockL1 x k + β k) := rfl

/-- Exact negative-log-marginal-posterior identity connecting `multivariateLomaxPDF` to
`wclMarginalObjective`. -/
theorem eegMapObjective_prod_multivariateLomaxPDF {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L 0 Γξ
        (fun z ↦ ∏ k : Fin n, multivariateLomaxPDF d (α k) (β k) (dipoleBlock z k)) y x =
      wclMarginalObjective L Γξ α β y x -
        ∑ k : Fin n,
          Real.log ((β k) ^ (α k) * Real.Gamma ((d : ℝ) + α k) / (2 ^ d * Real.Gamma (α k))) := by
  rw [eegMapObjective_def, wclMarginalObjective_def, sub_zero,
    Real.log_prod fun k _ ↦ (multivariateLomaxPDF_pos d (hα k) (hβ k) (dipoleBlock x k)).ne']
  have hterm : ∀ k : Fin n, Real.log (multivariateLomaxPDF d (α k) (β k) (dipoleBlock x k)) =
      Real.log ((β k) ^ (α k) * Real.Gamma ((d : ℝ) + α k) / (2 ^ d * Real.Gamma (α k))) -
        (α k + (d : ℝ)) * Real.log (dipoleBlockL1 x k + β k) := fun k ↦ by
    have hG1 : 0 < Real.Gamma ((d : ℝ) + α k) :=
      Real.Gamma_pos_of_pos (by linarith [hα k, Nat.cast_nonneg (α := ℝ) d])
    have hc_pos : 0 < (β k) ^ (α k) * Real.Gamma ((d : ℝ) + α k) / (2 ^ d * Real.Gamma (α k)) :=
      div_pos (mul_pos (Real.rpow_pos_of_pos (hβ k) _) hG1)
        (mul_pos (pow_pos two_pos d) (Real.Gamma_pos_of_pos (hα k)))
    have hbase : 0 < (∑ i : Fin d, |(dipoleBlock x k) i|) + β k :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hβ k)
    rw [multivariateLomaxPDF_of_pos d (hα k) (hβ k),
      Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
    simp only [dipoleBlock_apply, ← dipoleBlockL1_def]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]; ring

/-- Exact $d$-dimensional negative log-joint-posterior objective for `wCGL`
(`\label{tab:map-costs}`, line 953):
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, (γ_k ‖x_k‖₂ + β_k γ_k - (α_k + d - 1) log γ_k)`. -/
def wcglJointObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (γ k * ‖dipoleBlock x k‖ + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k))

theorem wcglJointObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    wcglJointObjective L Γξ α β y x γ =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n,
          (γ k * ‖dipoleBlock x k‖ + β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k)) := rfl

/-- Decomposition of `wcglJointObjective` into `weightedGroupLaplaceObjective` plus the
`x`-independent hyperparameter penalty. -/
theorem wcglJointObjective_eq_weightedGroupLaplaceObjective_add {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (α β : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) (γ : Fin n → ℝ) :
    wcglJointObjective L Γξ α β y x γ =
      weightedGroupLaplaceObjective L Γξ γ y x +
        ∑ k : Fin n, (β k * γ k - (α k + (d : ℝ) - 1) * Real.log (γ k)) := by
  rw [wcglJointObjective_def, weightedGroupLaplaceObjective_def, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact negative-log-joint-posterior derivation of `wcglJointObjective` from
`eegGaussianLikelihood`, `groupLaplacePDF`, and `gammaPDFReal` up to `(x, γ)`-independent
constants. -/
theorem neg_log_wcglJointDensity_eq {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) {γ : Fin n → ℝ} (hγ : ∀ k, 0 < γ k) :
    -Real.log (eegGaussianLikelihood L 0 Γξ x y *
        ∏ k : Fin n, (groupLaplacePDF d (γ k) (dipoleBlock x k) *
          gammaPDFReal (α k) (β k) (γ k))) =
      wcglJointObjective L Γξ α β y x γ -
        Real.log (((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2)) -
        ∑ k : Fin n, Real.log ((β k) ^ (α k) /
          (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) *
            Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma (α k))) := by
  have hGh : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h := neg_log_scaleGamma_prod_eq L hΓξ hα hβ y x hγ
    (K := fun k ↦ groupLaplacePDF d (γ k) (dipoleBlock x k))
    (c := fun _ ↦ (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))⁻¹)
    (u := fun k ↦ ‖dipoleBlock x k‖) (fun _ ↦ by positivity)
    (fun k ↦ by rw [groupLaplacePDF_of_pos d (hγ k), groupLaplaceNormConst_def]; ring)
  rw [h, ← wcglJointObjective_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ring

/-- Marginal Group-Lomax MAP objective (`wCGL`) obtained by integrating out `γ`:
`½ (y - L x)ᵀ Γ_ξ⁻¹ (y - L x) + ∑ k, (α_k + d) log (‖x_k‖₂ + β_k)`. -/
def wcglMarginalObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (‖dipoleBlock x k‖ + β k)

theorem wcglMarginalObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    wcglMarginalObjective L Γξ α β y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (‖dipoleBlock x k‖ + β k) := rfl

/-- Exact negative-log-marginal-posterior identity connecting `groupLomaxPDF` to
`wcglMarginalObjective`. -/
theorem eegMapObjective_prod_groupLomaxPDF {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L 0 Γξ
        (fun z ↦ ∏ k : Fin n, groupLomaxPDF d (α k) (β k) (dipoleBlock z k)) y x =
      wcglMarginalObjective L Γξ α β y x -
        ∑ k : Fin n, Real.log (groupLomaxNormConst d (α k) (β k)) := by
  rw [eegMapObjective_def, wcglMarginalObjective_def, sub_zero,
    Real.log_prod fun k _ ↦ (groupLomaxPDF_pos d (hα k) (hβ k) (dipoleBlock x k)).ne']
  have hterm : ∀ k : Fin n, Real.log (groupLomaxPDF d (α k) (β k) (dipoleBlock x k)) =
      Real.log (groupLomaxNormConst d (α k) (β k)) -
        (α k + (d : ℝ)) * Real.log (‖dipoleBlock x k‖ + β k) := fun k ↦ by
    have hc_pos := groupLomaxNormConst_pos d (hα k) (hβ k)
    have hbase : 0 < β k + ‖dipoleBlock x k‖ := add_pos_of_pos_of_nonneg (hβ k) (norm_nonneg _)
    rw [groupLomaxPDF_of_pos d (hα k) (hβ k),
      Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hbase _).ne',
      Real.log_rpow hbase, add_comm (β k) ‖dipoleBlock x k‖]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]; ring

private lemma strict_min_gamma_neg_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {γ : ℝ}
    (hγ : 0 < γ) (hne : γ ≠ a / b) :
    b * (a / b) - a * Real.log (a / b) < b * γ - a * Real.log γ := by
  have hstar : 0 < a / b := div_pos ha hb
  have hz_ne : (b / a) * γ ≠ 1 := fun h1 ↦ hne <| by
    have hbg := congrArg (fun t ↦ (a / b) * t) h1
    field_simp [ha.ne', hb.ne'] at hbg
    exact (eq_div_iff hb.ne').mpr (by linarith)
  have hlt := Real.log_lt_sub_one_of_pos (mul_pos (div_pos hb ha) hγ) hz_ne
  rw [show (b / a) * γ = γ / (a / b) by field_simp [ha.ne', hb.ne'],
    Real.log_div hγ.ne' hstar.ne'] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt ha
  linarith [show a * (γ / (a / b) - 1) = b * γ - a by field_simp [ha.ne', hb.ne'],
    mul_div_cancel₀ a hb.ne']

/-- Exact `wCL` IAS hyperparameter update `(α_k + d - 1) / (β_k + ‖x_k‖₁)`. -/
def wclIasGammaUpdate (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (αk + (d : ℝ) - 1) / (βk + ∑ i : Fin d, |xk i|)

theorem wclIasGammaUpdate_def (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) :
    wclIasGammaUpdate d αk βk xk = (αk + (d : ℝ) - 1) / (βk + ∑ i : Fin d, |xk i|) := rfl

@[simp, grind =]
theorem wclIasGammaUpdate_dipoleBlock {n d : ℕ} (αk βk : ℝ) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    wclIasGammaUpdate d αk βk (dipoleBlock x k) =
      (αk + (d : ℝ) - 1) / (βk + dipoleBlockL1 x k) := by
  rw [wclIasGammaUpdate_def, dipoleBlockL1_def]; rfl

/-- At `d = 1`, `wclIasGammaUpdate` reduces to `α_k / (β_k + |x_k|)` (lines 509 and 536). -/
theorem wclIasGammaUpdate_fin_one (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin 1)) :
    wclIasGammaUpdate 1 αk βk xk = αk / (βk + |xk 0|) := by
  rw [wclIasGammaUpdate_def, Fin.sum_univ_one, Nat.cast_one]; ring

/-- For `0 < α_k + d - 1` and `0 < β_k`, `wclIasGammaUpdate d α_k β_k (dipoleBlock x k)` is the
unique strict minimizer of `γ_k ↦ γ_k * dipoleBlockL1 x k + β_k * γ_k - (α_k + d - 1) * log γ_k`
on `(0, ∞)`. -/
theorem isMinOn_wclIasGammaUpdate {n d : ℕ} {αk βk : ℝ}
    (hα : 0 < αk + (d : ℝ) - 1) (hβ : 0 < βk) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    let γstar := wclIasGammaUpdate d αk βk (dipoleBlock x k)
    let f (γk : ℝ) := γk * dipoleBlockL1 x k + βk * γk - (αk + (d : ℝ) - 1) * Real.log γk
    0 < γstar ∧ IsMinOn f (Ioi 0) γstar ∧ (∀ γk > 0, γk ≠ γstar → f γstar < f γk) := by
  intro γstar f
  have hb : 0 < βk + dipoleBlockL1 x k := add_pos_of_pos_of_nonneg hβ (dipoleBlockL1_nonneg x k)
  have hstar_eq : γstar = (αk + (d : ℝ) - 1) / (βk + dipoleBlockL1 x k) :=
    wclIasGammaUpdate_dipoleBlock αk βk x k
  have hpos : 0 < γstar := by rw [hstar_eq]; exact div_pos hα hb
  have hstrict : ∀ γk > 0, γk ≠ γstar → f γstar < f γk := fun γk hγk hne ↦ by
    have hlt := strict_min_gamma_neg_log hα hb hγk (hstar_eq ▸ hne)
    rw [← hstar_eq] at hlt; dsimp [f]; linarith
  refine ⟨hpos, isMinOn_iff.mpr fun γk hγk ↦ ?_, hstrict⟩
  by_cases h : γk = γstar <;> [rw [h]; exact (hstrict γk hγk h).le]

/-- Monotone decrease of `wclJointObjective` under a full `wCL` IAS iteration (`x`-minimization
followed by exact `wclIasGammaUpdate`). -/
theorem wclJointObjective_ias_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k + (d : ℝ) - 1) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x₀ x₁ : Fin n × Fin d → ℝ) {γ₀ : Fin n → ℝ} (hγ₀ : ∀ k, 0 < γ₀ k)
    (hx₁ : IsMinOn (weightedLaplaceObjective L Γξ γ₀ y) Set.univ x₁) :
    let γ₁ : Fin n → ℝ := fun k ↦ wclIasGammaUpdate d (α k) (β k) (dipoleBlock x₁ k)
    wclJointObjective L Γξ α β y x₁ γ₁ ≤ wclJointObjective L Γξ α β y x₁ γ₀ ∧
      wclJointObjective L Γξ α β y x₁ γ₁ ≤ wclJointObjective L Γξ α β y x₀ γ₀ := by
  intro γ₁
  have hx_joint : IsMinOn (fun x ↦ wclJointObjective L Γξ α β y x γ₀) Set.univ x₁ :=
    isMinOn_iff.mpr fun x _ ↦ by
      rw [wclJointObjective_eq_weightedLaplaceObjective_add,
        wclJointObjective_eq_weightedLaplaceObjective_add]
      exact add_le_add_left (hx₁ (Set.mem_univ x)) _
  have hγ_joint : IsMinOn (fun γ ↦ wclJointObjective L Γξ α β y x₁ γ) {γ | ∀ k, 0 < γ k} γ₁ :=
    isMinOn_iff.mpr fun γ hγ ↦ by
      rw [wclJointObjective_def, wclJointObjective_def]
      exact add_le_add_right (Finset.sum_le_sum fun k _ ↦
        (isMinOn_wclIasGammaUpdate (hα k) (hβ k) x₁ k).2.1 (hγ k)) _
  exact ias_coordinate_descent_monotone (wclJointObjective L Γξ α β y) {γ | ∀ k, 0 < γ k}
    hγ₀ hx_joint hγ_joint

/-- Discrepancy witness for `\label{Algo:WeightedL1}` line 822 at `d = 2, α = 3, β = 1, x = 0`:
under the algorithm's standing assumption `α > 2`, line 822's scalar formula `α / (β_k + ‖x_k‖₁)`
evaluates to `3`, whereas the unique `wclJointObjective` minimizer on `(0, ∞)` is
`wclIasGammaUpdate 2 3 1 0 = 4`. -/
theorem wcl_line822_ias_discrepancy_witness :
    let L : Matrix (Fin 2) (Fin 1 × Fin 2) ℝ := Matrix.of fun r p ↦ if r = p.2 then 1 else 0
    let Γξ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : Fin 1 → ℝ := ![3]
    let β : Fin 1 → ℝ := ![1]
    let y : Fin 2 → ℝ := 0
    let x : Fin 1 × Fin 2 → ℝ := 0
    (2 < α 0) ∧ (0 < β 0) ∧
      wclIasGammaUpdate 2 (α 0) (β 0) (dipoleBlock x 0) = 4 ∧
      α 0 / (β 0 + dipoleBlockL1 x 0) = 3 ∧ (3 : ℝ) ≠ 4 ∧
      wclJointObjective L Γξ α β y x (![4]) < wclJointObjective L Γξ α β y x (![3]) := by
  intro L Γξ α β y x
  have hupdate : wclIasGammaUpdate 2 (α 0) (β 0) (dipoleBlock x 0) = 4 := by
    rw [wclIasGammaUpdate_dipoleBlock]; norm_num [α, β, x]
  have hstrict : wclJointObjective L Γξ α β y x (![4]) <
      wclJointObjective L Γξ α β y x (![3]) := by
    rw [wclJointObjective_def, wclJointObjective_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hlt := (isMinOn_wclIasGammaUpdate (n := 1) (d := 2) (αk := 3) (βk := 1)
      (by norm_num) one_pos x 0).2.2 3 (by norm_num)
      (by rw [wclIasGammaUpdate_dipoleBlock]; norm_num [x])
    rw [wclIasGammaUpdate_dipoleBlock] at hlt; norm_num [x] at hlt
    simp only [α, β, x, Matrix.cons_val_zero, dipoleBlockL1_zero, mul_zero, zero_add] at hlt ⊢
    linarith
  exact ⟨by norm_num [α], by norm_num [β], hupdate, by norm_num [α, β, x], by norm_num, hstrict⟩

/-- Exact `wCGL` IAS hyperparameter update `(α_k + d - 1) / (β_k + ‖x_k‖₂)`
(`\label{algo:l1-l2weighted}`, line 878). -/
def wcglIasGammaUpdate (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (αk + (d : ℝ) - 1) / (βk + ‖xk‖)

theorem wcglIasGammaUpdate_def (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) :
    wcglIasGammaUpdate d αk βk xk = (αk + (d : ℝ) - 1) / (βk + ‖xk‖) := rfl

/-- For `0 < α_k + d - 1` and `0 < β_k`, `wcglIasGammaUpdate d α_k β_k (dipoleBlock x k)` is the
unique strict minimizer of `γ_k ↦ γ_k * ‖dipoleBlock x k‖ + β_k * γ_k - (α_k + d - 1) * log γ_k`
on `(0, ∞)`. -/
theorem isMinOn_wcglIasGammaUpdate {n d : ℕ} {αk βk : ℝ}
    (hα : 0 < αk + (d : ℝ) - 1) (hβ : 0 < βk) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    let γstar := wcglIasGammaUpdate d αk βk (dipoleBlock x k)
    let f (γk : ℝ) := γk * ‖dipoleBlock x k‖ + βk * γk - (αk + (d : ℝ) - 1) * Real.log γk
    0 < γstar ∧ IsMinOn f (Ioi 0) γstar ∧ (∀ γk > 0, γk ≠ γstar → f γstar < f γk) := by
  intro γstar f
  have hb : 0 < βk + ‖dipoleBlock x k‖ := add_pos_of_pos_of_nonneg hβ (norm_nonneg _)
  have hstrict : ∀ γk > 0, γk ≠ γstar → f γstar < f γk := fun γk hγk hne ↦ by
    have hlt := strict_min_gamma_neg_log hα hb hγk hne
    dsimp [f, γstar, wcglIasGammaUpdate]; linarith
  refine ⟨div_pos hα hb, isMinOn_iff.mpr fun γk hγk ↦ ?_, hstrict⟩
  by_cases h : γk = γstar <;> [rw [h]; exact (hstrict γk hγk h).le]

/-- Monotone decrease of `wcglJointObjective` under a full `wCGL` IAS iteration. -/
theorem wcglJointObjective_ias_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k + (d : ℝ) - 1) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x₀ x₁ : Fin n × Fin d → ℝ) {γ₀ : Fin n → ℝ} (hγ₀ : ∀ k, 0 < γ₀ k)
    (hx₁ : IsMinOn (weightedGroupLaplaceObjective L Γξ γ₀ y) Set.univ x₁) :
    let γ₁ : Fin n → ℝ := fun k ↦ wcglIasGammaUpdate d (α k) (β k) (dipoleBlock x₁ k)
    wcglJointObjective L Γξ α β y x₁ γ₁ ≤ wcglJointObjective L Γξ α β y x₁ γ₀ ∧
      wcglJointObjective L Γξ α β y x₁ γ₁ ≤ wcglJointObjective L Γξ α β y x₀ γ₀ := by
  intro γ₁
  have hx_joint : IsMinOn (fun x ↦ wcglJointObjective L Γξ α β y x γ₀) Set.univ x₁ :=
    isMinOn_iff.mpr fun x _ ↦ by
      rw [wcglJointObjective_eq_weightedGroupLaplaceObjective_add,
        wcglJointObjective_eq_weightedGroupLaplaceObjective_add]
      exact add_le_add_left (hx₁ (Set.mem_univ x)) _
  have hγ_joint : IsMinOn (fun γ ↦ wcglJointObjective L Γξ α β y x₁ γ) {γ | ∀ k, 0 < γ k} γ₁ :=
    isMinOn_iff.mpr fun γ hγ ↦ by
      rw [wcglJointObjective_def, wcglJointObjective_def]
      exact add_le_add_right (Finset.sum_le_sum fun k _ ↦
        (isMinOn_wcglIasGammaUpdate (hα k) (hβ k) x₁ k).2.1 (hγ k)) _
  exact ias_coordinate_descent_monotone (wcglJointObjective L Γξ α β y) {γ | ∀ k, 0 < γ k}
    hγ₀ hx_joint hγ_joint

private lemma integral_id_mul_gammaPDFReal_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ γ : ℝ, γ * gammaPDFReal a r γ = a / r := by
  have hmom := TauCeti.Probability.integral_pow_gammaMeasure ha hr 1
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha hr] at hmom
  simp only [Nat.cast_one, pow_one, smul_eq_mul] at hmom
  rw [show (fun γ : ℝ ↦ γ * gammaPDFReal a r γ) = fun γ ↦ gammaPDFReal a r γ * γ from
      funext fun _ ↦ mul_comm _ _, hmom, Real.Gamma_add_one ha.ne']
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp [hG, hr.ne']

/-- Exact `wCL` EM conditional-expectation hyperparameter update `(α_k + d) / (β_k + ‖x_k‖₁)`. -/
def wclEmGammaUpdate (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (αk + (d : ℝ)) / (βk + ∑ i : Fin d, |xk i|)

theorem wclEmGammaUpdate_def (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) :
    wclEmGammaUpdate d αk βk xk = (αk + (d : ℝ)) / (βk + ∑ i : Fin d, |xk i|) := rfl

@[simp, grind =]
theorem wclEmGammaUpdate_dipoleBlock {n d : ℕ} (αk βk : ℝ) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    wclEmGammaUpdate d αk βk (dipoleBlock x k) =
      (αk + (d : ℝ)) / (βk + dipoleBlockL1 x k) := by
  rw [wclEmGammaUpdate_def, dipoleBlockL1_def]; rfl

/-- At `d = 1`, `wclEmGammaUpdate` reduces to `(α_k + 1) / (β_k + |x_k|)` (lines 511 and 540). -/
theorem wclEmGammaUpdate_fin_one (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin 1)) :
    wclEmGammaUpdate 1 αk βk xk = (αk + 1) / (βk + |xk 0|) := by
  rw [wclEmGammaUpdate_def, Fin.sum_univ_one, Nat.cast_one]

/-- Exact `wCL` EM conditional posterior expectation `(α_k + d) / (β_k + dipoleBlockL1 x k)`. -/
theorem integral_mul_gammaPDFReal_wcl {n d : ℕ} {αk βk : ℝ}
    (hα : 0 < αk) (hβ : 0 < βk) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    ∫ γ : ℝ, γ * gammaPDFReal (αk + d) (βk + dipoleBlockL1 x k) γ =
      (αk + (d : ℝ)) / (βk + dipoleBlockL1 x k) :=
  integral_id_mul_gammaPDFReal_eq (by positivity)
    (add_pos_of_pos_of_nonneg hβ (dipoleBlockL1_nonneg x k))

/-- Discrepancy witness for `\label{Algo:WeightedL1}` line 826 at `d = 2, α = 3, β = 1, x_k = 0`:
under `α > 2`, the true conditional posterior expectation equals `5`, whereas line 826's scalar
formula `(α + 1) / (‖x_k‖₁ + β_k)` evaluates to `4 ≠ 5`. -/
theorem wcl_line826_em_discrepancy_witness :
    let xk : EuclideanSpace ℝ (Fin 2) := 0
    (2 < (3 : ℝ)) ∧
      (∫ γ : ℝ, γ * (blockLaplacePDF 2 γ xk * gammaPDFReal 3 1 γ)) /
        (∫ γ : ℝ, blockLaplacePDF 2 γ xk * gammaPDFReal 3 1 γ) = 5 ∧
      wclEmGammaUpdate 2 3 1 xk = 5 ∧
      ((3 : ℝ) + 1) / ((∑ i : Fin 2, |xk i|) + 1) = 4 ∧ (4 : ℝ) ≠ 5 := by
  intro xk
  have hden := integral_blockLaplacePDF_mul_gammaPDFReal 2 (by norm_num : (0 : ℝ) < 3) one_pos xk
  have hm_pos := multivariateLomaxPDF_pos 2 (by norm_num : (0 : ℝ) < 3) one_pos xk
  have hnum : ∫ γ : ℝ, γ * (blockLaplacePDF 2 γ xk * gammaPDFReal 3 1 γ) =
      multivariateLomaxPDF 2 3 1 xk * 5 := by
    have hcongr : (fun γ : ℝ ↦ γ * (blockLaplacePDF 2 γ xk * gammaPDFReal 3 1 γ)) =
        fun γ ↦ multivariateLomaxPDF 2 3 1 xk * (γ * gammaPDFReal (3 + (2 : ℕ)) (1 + 0) γ) := by
      funext γ
      have hfac := blockLaplacePDF_mul_gammaPDFReal (by decide : 0 < 2)
        (by norm_num : (0 : ℝ) < 3) one_pos γ xk
      have h0 : (∑ i : Fin 2, |xk i|) = 0 := by simp [xk]
      rw [h0] at hfac; rw [hfac]; ring
    rw [hcongr, integral_const_mul,
      integral_id_mul_gammaPDFReal_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, by rw [wclEmGammaUpdate_def]; simp [xk]; norm_num,
    by simp [xk]; norm_num, by norm_num⟩
  rw [hnum, hden, mul_div_cancel_left₀ _ hm_pos.ne']

/-- Exact `wCGL` EM conditional-expectation hyperparameter update `(α_k + d) / (β_k + ‖x_k‖₂)`
(`\label{algo:l1-l2weighted}`, line 883). -/
def wcglEmGammaUpdate (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (αk + (d : ℝ)) / (βk + ‖xk‖)

theorem wcglEmGammaUpdate_def (d : ℕ) (αk βk : ℝ) (xk : EuclideanSpace ℝ (Fin d)) :
    wcglEmGammaUpdate d αk βk xk = (αk + (d : ℝ)) / (βk + ‖xk‖) := rfl

/-- Exact `wCGL` EM conditional posterior expectation `(α_k + d) / (β_k + ‖dipoleBlock x k‖)`. -/
theorem integral_mul_gammaPDFReal_wcgl {n d : ℕ} {αk βk : ℝ}
    (hα : 0 < αk) (hβ : 0 < βk) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    ∫ γ : ℝ, γ * gammaPDFReal (αk + d) (βk + ‖dipoleBlock x k‖) γ =
      wcglEmGammaUpdate d αk βk (dipoleBlock x k) := by
  rw [wcglEmGammaUpdate_def]
  exact integral_id_mul_gammaPDFReal_eq (by positivity)
    (add_pos_of_pos_of_nonneg hβ (norm_nonneg _))

/-- Concave tangent-line majorization `log (u + β) ≤ log (u₀ + β) + (u - u₀) / (u₀ + β)`. -/
theorem log_add_le_log_add_add_div {β u u₀ : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀) :
    Real.log (u + β) ≤ Real.log (u₀ + β) + (u - u₀) / (u₀ + β) := by
  have huβ : 0 < u + β := by linarith
  have hu₀β : 0 < u₀ + β := by linarith
  have hle := Real.log_le_sub_one_of_pos (div_pos huβ hu₀β)
  rw [Real.log_div huβ.ne' hu₀β.ne',
    show (u + β) / (u₀ + β) - 1 = (u - u₀) / (u₀ + β) by field_simp [hu₀β.ne']; ring] at hle
  linarith

private lemma mul_log_add_sub_le {a β u₁ u₀ : ℝ} (ha : 0 ≤ a) (hβ : 0 < β)
    (hu₁ : 0 ≤ u₁) (hu₀ : 0 ≤ u₀) :
    a * Real.log (u₁ + β) - a * Real.log (u₀ + β) ≤
      (a / (β + u₀)) * u₁ - (a / (β + u₀)) * u₀ := by
  have hlog := log_add_le_log_add_add_div hβ hu₁ hu₀
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.log (u₁ + β) - Real.log (u₀ + β) ≤ (u₁ - u₀) / (u₀ + β) by linarith) ha
  rw [mul_sub] at hmul; rw [add_comm β u₀]
  linarith [show a * ((u₁ - u₀) / (u₀ + β)) =
    (a / (u₀ + β)) * u₁ - (a / (u₀ + β)) * u₀ by ring]

/-- Every `wCL` EM step monotonically decreases `wclMarginalObjective`. -/
theorem wclMarginalObjective_em_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x₀ x₁ : Fin n × Fin d → ℝ)
    (hx₁ : IsMinOn (weightedLaplaceObjective L Γξ
      (fun k ↦ wclEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y) Set.univ x₁) :
    wclMarginalObjective L Γξ α β y x₁ ≤ wclMarginalObjective L Γξ α β y x₀ := by
  have hstep : weightedLaplaceObjective L Γξ
      (fun k ↦ wclEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y x₁ ≤
      weightedLaplaceObjective L Γξ
        (fun k ↦ wclEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y x₀ := hx₁ (Set.mem_univ x₀)
  rw [weightedLaplaceObjective_def, weightedLaplaceObjective_def] at hstep
  have hpen : ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (dipoleBlockL1 x₁ k + β k) -
      ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (dipoleBlockL1 x₀ k + β k) ≤
      ∑ k : Fin n, wclEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k) * dipoleBlockL1 x₁ k -
        ∑ k : Fin n, wclEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k) * dipoleBlockL1 x₀ k := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [wclEmGammaUpdate_dipoleBlock]
    exact mul_log_add_sub_le (by linarith [hα k, Nat.cast_nonneg (α := ℝ) d]) (hβ k)
      (dipoleBlockL1_nonneg x₁ k) (dipoleBlockL1_nonneg x₀ k)
  rw [wclMarginalObjective_def, wclMarginalObjective_def]; linarith

/-- Every `wCGL` EM step monotonically decreases `wcglMarginalObjective`. -/
theorem wcglMarginalObjective_em_step_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x₀ x₁ : Fin n × Fin d → ℝ)
    (hx₁ : IsMinOn (weightedGroupLaplaceObjective L Γξ
      (fun k ↦ wcglEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y) Set.univ x₁) :
    wcglMarginalObjective L Γξ α β y x₁ ≤ wcglMarginalObjective L Γξ α β y x₀ := by
  have hstep : weightedGroupLaplaceObjective L Γξ
      (fun k ↦ wcglEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y x₁ ≤
      weightedGroupLaplaceObjective L Γξ
        (fun k ↦ wcglEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k)) y x₀ := hx₁ (Set.mem_univ x₀)
  rw [weightedGroupLaplaceObjective_def, weightedGroupLaplaceObjective_def] at hstep
  have hpen : ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (‖dipoleBlock x₁ k‖ + β k) -
      ∑ k : Fin n, (α k + (d : ℝ)) * Real.log (‖dipoleBlock x₀ k‖ + β k) ≤
      ∑ k : Fin n, wcglEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k) * ‖dipoleBlock x₁ k‖ -
        ∑ k : Fin n, wcglEmGammaUpdate d (α k) (β k) (dipoleBlock x₀ k) * ‖dipoleBlock x₀ k‖ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [wcglEmGammaUpdate_def]
    exact mul_log_add_sub_le (by linarith [hα k, Nat.cast_nonneg (α := ℝ) d]) (hβ k)
      (norm_nonneg (dipoleBlock x₁ k)) (norm_nonneg (dipoleBlock x₀ k))
  rw [wcglMarginalObjective_def, wcglMarginalObjective_def]; linarith

end HierarchicalObjectivesAndUpdates

end Papers.arxiv_2604_05913
