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

public import Papers.arxiv_2603_28591.FeedForwardCritical
public import Papers.arxiv_2603_28591.FeedForwardError
public import Papers.arxiv_2603_28591.NeuralODE
public import Papers.arxiv_2603_28591.TunnelEffect
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional ResNet Examples, Joint Non-Vacuity, and Euler Error Counterexample

Formalization of Section 5.2 of `arXiv:2603.28591v1` under standard Lean axioms, covering the
prototypical 2D `Circle` and `XOR` targets, the 2D `Circle` binary classification dataset and
tunnel-effect boundary intersection theorem, the 2D canonical ResNet architecture across channel
ratio regimes (`0 < α ≪ 1`, `α = 1`, `α ≫ 1`, neural ODEs, MLPs, and augmented `n_hid = 3`
networks), intended-domain `n_in = 2` joint non-vacuity and universal-approximation impossibility
checks, and compile-time verified counterexamples demonstrating the missing chain-rule factor `ω_∞`
in the printed Corollary 3.8 Euler discretization error bound together with verification of the
repaired bound.

## Main declarations

- `psiCirc`, `psiXor`, `inputGrad_psiCirc_eq_zero_iff`, `psiCirc_isMin`,
  `inputGrad_psiXor_eq_zero_iff`, `psiXor_saddle_at_zero`: 2D prototypical target functions and
  classification of their unique critical point at the origin.
- `circleDataset2D`, `circleDataset2D_successfullyClassifies_psiCirc`,
  `circleDataset2D_tunnel_effect`: 2D `Circle` binary dataset and tunnel-effect application on
  `Metric.closedBall 0 2 ⊆ Metric.ball 0 (5 / 2)`.
- `canonicalResNet2D`, `canonicalResNet2D_isRegular`, `canonicalResNet2D_isNonAugmented`,
  `canonicalResNet2D_isAugmented`, `canonicalResNet2D_hasNonSingularIO`: 2D ResNet architecture
  with `Real.tanh` input/residual blocks and `Real.sigmoid` output normalization.
- `cnet2DNode`, `cnet2DNode_no_critical_points`, `cnet2DNode_tunnel_effect`, `node2D`,
  `node2D_no_critical_points_and_euler_error`, `mlp2D`, `mlp2D_no_critical_points`,
  `cnet2DAlphaLarge`, `cnet2DAlphaLarge_no_critical_points`,
  `nonAugmented2D_not_hasUniversalApprox`, `cnet2DBalancedCrit`,
  `cnet2DBalancedCrit_has_critical_point`, `cnet2DAugmentedCrit`,
  `cnet2DAugmentedCrit_has_critical_point`: intended-domain `n_in = 2` joint non-vacuity,
  universal-approximation impossibility, and critical-point witnesses across all regimes.
- `erratumCorNode`, `erratum_cor_node_resnet_error_counterexample`,
  `erratum_cor_node_resnet_error_counterexample_open`: explicit 1D `NeuralODEArch` counterexamples
  refuting the printed Corollary 3.8 bound `(3.5)` and confirming
  `cor_node_resnet_error_repaired`.

## Source correspondence

- `\label{eq:Psi_prototypical}` & Figure `\label{fig:datasets}`: `psiCirc`, `psiXor`,
  `inputGrad_psiCirc_eq_zero_iff`, `psiCirc_isMin`, `inputGrad_psiXor_eq_zero_iff`,
  `psiXor_saddle_at_zero`, `circleDataset2D`, `circleDataset2D_tunnel_effect`.
- `\label{eq:2dphi}` & `\label{eq:2dresfun}`: `canonicalResNet2D`, `canonicalResNet2D_isRegular`,
  `canonicalResNet2D_isNonAugmented`, `canonicalResNet2D_isAugmented`,
  `canonicalResNet2D_hasNonSingularIO`.
- Section 5.2 numerical regimes: `cnet2DNode`, `node2D`,
  `mlp2D`, `cnet2DAlphaLarge`, `nonAugmented2D_not_hasUniversalApprox`, `cnet2DBalancedCrit`,
  `cnet2DAugmentedCrit`.
- Corollary 3.8 (`\label{cor:node_resnet_error}`, Appendix B.1): `erratumCorNode`,
  `erratum_cor_node_resnet_error_counterexample`,
  `erratum_cor_node_resnet_error_counterexample_open`.

## Formalization Notes

- Corollary 3.8: the printed bound `(3.5)` divides by `2 * ω_∞`
  because the chain-rule factor `ω_∞` was omitted when differentiating `W̃ σ(W h(t) + b) + b̃` wrt
  `t`. `erratum_cor_node_resnet_error_counterexample` and
  `erratum_cor_node_resnet_error_counterexample_open` exhibit a concrete `NeuralODEArch 1 1 1 4`
  with `ω_∞ = 10` on `T = 1 / 50` and `L = 1` whose discretization error strictly exceeds the
  printed bound while satisfying `cor_node_resnet_error_repaired`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2603_28591

/-! ### Private Matrix, Norm, and Smoothness Helpers -/

private lemma isFullRank_one (n : ℕ) : IsFullRank (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isFullRank_iff_isUnit]
  exact isUnit_one

private lemma isFullRank_neg_one (n : ℕ) : IsFullRank (-1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isFullRank_iff_isUnit]
  exact isUnit_one.neg

private lemma isFullRank_rowVec_ones_two : IsFullRank (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) := by
  rw [isFullRank_iff_surjective_of_le (by norm_num : 1 ≤ 2)]
  intro y
  refine ⟨![y 0, 0], ?_⟩
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

private lemma isFullRank_rowVec_aug :
    IsFullRank (!![-1, -1, 1] : Matrix (Fin 1) (Fin 3) ℝ) := by
  rw [isFullRank_iff_surjective_of_le (by norm_num : 1 ≤ 3)]
  intro y
  refine ⟨![0, 0, y 0], ?_⟩
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma isFullRank_aug_input :
    IsFullRank (!![1, 0; 0, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) := by
  rw [isFullRank_iff_injective_of_ge (by norm_num : 2 ≤ 3)]
  intro u v huv
  have h0 := congr_fun huv 0
  have h1 := congr_fun huv 1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hu0 : u 0 = v 0 := by linarith
  have hu1 : u 1 = v 1 := by linarith
  ext i
  fin_cases i <;> simp [hu0, hu1]

private lemma sigmaMax_one_le (n : ℕ) : sigmaMax (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  rw [sigmaMax_eq_matL2Norm]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, matL2Norm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ ↦ by norm_num

private lemma one_le_sigmaMin_one {n : ℕ} (hn : 0 < n) :
    1 ≤ sigmaMin (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [sigmaMin_eq_sInf_div hn]
  have hne : ((fun v : Fin n → ℝ ↦
      euclidNorm ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) / euclidNorm v) ''
      {v | v ≠ 0}).Nonempty :=
    ⟨_, ⟨Pi.single ⟨0, hn⟩ 1, fun h ↦ by simpa using congr_fun h ⟨0, hn⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rw [Matrix.one_mulVec, div_self (euclidNorm_pos_iff.mpr hv).ne']

private lemma matInfNorm_one_le (n : ℕ) : matInfNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ 1) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, matInfNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ ↦ by norm_num

private lemma matInfNorm_rowVec_ones_two :
    matInfNorm (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) ≤ 2 := by
  rw [matInfNorm_def]
  norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  fin_cases i
  norm_num [Fin.sum_univ_two]

private lemma matInfNorm_scalar (c : ℝ) :
    matInfNorm (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = |c| := by
  rw [matInfNorm_def]
  have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
  rw [h1, Finset.sup_singleton, Finset.sum_singleton]
  simp [coe_nnNorm, Real.norm_eq_abs]

private lemma contDiff_affine_fin {a b : ℕ} {k : WithTop ℕ∞}
    (W : Matrix (Fin b) (Fin a) ℝ) (v : Fin b → ℝ) :
    ContDiff ℝ k (fun x : Fin a → ℝ ↦ W *ᵥ x + v) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ k fun x : Fin a → ℝ ↦ (∑ j : Fin a, W i j * x j) + v i
  fun_prop

private lemma castMat_eq_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (fun i j ↦ M i j) = M := rfl

/-! ### Section 5.2: Prototypical 2D Circle and XOR Targets -/

/-- Prototypical 2D Circle target `Ψ_circ(x) = x₀² + x₁² - 1/2`. -/
noncomputable def psiCirc (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 - 1 / 2

/-- Defining equality for `psiCirc`. -/
lemma psiCirc_def (x : Fin 2 → ℝ) : psiCirc x = x 0 ^ 2 + x 1 ^ 2 - 1 / 2 := rfl

/-- Prototypical 2D XOR target `Ψ_xor(x) = x₁² - x₀² - 1/2`. -/
noncomputable def psiXor (x : Fin 2 → ℝ) : ℝ := x 1 ^ 2 - x 0 ^ 2 - 1 / 2

/-- Defining equality for `psiXor`. -/
lemma psiXor_def (x : Fin 2 → ℝ) : psiXor x = x 1 ^ 2 - x 0 ^ 2 - 1 / 2 := rfl

private lemma hasFDerivAt_psiCirc (x : Fin 2 → ℝ) :
    HasFDerivAt psiCirc
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    have hp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    simpa [pow_one] using hp.pow 2
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    have hp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    simpa [pow_one] using hp.pow 2
  exact (h0.add h1).sub_const (1 / 2)

private lemma hasFDerivAt_psiXor (x : Fin 2 → ℝ) :
    HasFDerivAt psiXor
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        (2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    have hp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    simpa [pow_one] using hp.pow 2
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    have hp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    simpa [pow_one] using hp.pow 2
  exact (h1.sub h0).sub_const (1 / 2)

/-- The origin `0` is the unique critical point of `psiCirc`. -/
theorem inputGrad_psiCirc_eq_zero_iff (x : Fin 2 → ℝ) :
    inputGrad psiCirc x = 0 ↔ x = 0 := by
  have hfd := (hasFDerivAt_psiCirc x).fderiv
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [inputGrad_apply, hfd, Pi.zero_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul, add_apply, smul_apply] at h0 h1
    norm_num at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    ext i
    fin_cases i <;> simp [inputGrad_apply, hfd]

/-- The origin `0` is a global minimizer of `psiCirc`. -/
theorem psiCirc_isMin (x : Fin 2 → ℝ) : psiCirc 0 ≤ psiCirc x := by
  simp only [psiCirc_def, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The origin `0` is the unique critical point of `psiXor`. -/
theorem inputGrad_psiXor_eq_zero_iff (x : Fin 2 → ℝ) :
    inputGrad psiXor x = 0 ↔ x = 0 := by
  have hfd := (hasFDerivAt_psiXor x).fderiv
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [inputGrad_apply, hfd, Pi.zero_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul, sub_apply, smul_apply] at h0 h1
    norm_num at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    ext i
    fin_cases i <;> simp [inputGrad_apply, hfd]

/-- The origin `0` is a strict saddle point of `psiXor`: moving along coordinate `0` strictly
decreases `psiXor`, while moving along coordinate `1` strictly increases `psiXor`. -/
theorem psiXor_saddle_at_zero {t : ℝ} (ht : t ≠ 0) :
    psiXor (fun i ↦ if i = 0 then t else 0) < psiXor 0 ∧
      psiXor 0 < psiXor (fun i ↦ if i = 1 then t else 0) := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  simp only [psiXor_def, Pi.zero_apply]
  constructor <;> norm_num <;> linarith

/-! ### Section 5.2: 2D Circle Dataset and Tunnel-Effect Application -/

/-- Finite 2D `Circle` binary classification dataset on `Metric.closedBall (0 : Fin 2 → ℝ) 2`,
with `0` labeled `0` and `(±1, 0), (0, ±1)` labeled `1`. -/
def circleDataset2D : BinaryDataset (Metric.closedBall (0 : Fin 2 → ℝ) 2) 0 1 where
  isCompact_K := isCompact_closedBall 0 2
  nonempty_K := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  hc_lt := zero_lt_one
  N_data := 5
  pts := ![0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  pts_mem i := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num
  labels := ![0, 1, 1, 1, 1]
  labels_mem i := by fin_cases i <;> simp

/-- `psiCirc` strictly separates `circleDataset2D` at `c = 1 / 4 ∈ (0, 1)`, while taking the
exact boundary value `1 / 2` on `(±1, 0), (0, ±1)`. -/
theorem circleDataset2D_successfullyClassifies_psiCirc :
    circleDataset2D.SuccessfullyClassifiesAt psiCirc (1 / 4) ∧
      ∀ x ∈ circleDataset2D.classOne, 1 / 2 ≤ psiCirc x := by
  have hcont : ContinuousOn psiCirc (Metric.closedBall (0 : Fin 2 → ℝ) 2) := by
    have hfun : psiCirc = fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 - 1 / 2 := funext psiCirc_def
    rw [hfun]
    fun_prop
  have hpts : circleDataset2D.pts = ![0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]] := rfl
  have hlbl : circleDataset2D.labels = ![0, 1, 1, 1, 1] := rfl
  have hzero_val : ∀ k : Fin 5, (![0, 1, 1, 1, 1] : Fin 5 → ℝ) k = 0 →
      psiCirc (![0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]] k) < 1 / 4 := by
    intro k hk
    fin_cases k
    · norm_num [psiCirc_def]
    all_goals norm_num at hk
  have hone_val : ∀ k : Fin 5, (![0, 1, 1, 1, 1] : Fin 5 → ℝ) k = 1 →
      1 / 2 ≤ psiCirc (![0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]] k) := by
    intro k hk
    fin_cases k
    · norm_num at hk
    all_goals norm_num [psiCirc_def]
  refine ⟨⟨hcont, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_⟩
  · rintro x hx
    rw [BinaryDataset.mem_classZero_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩
    refine ⟨circleDataset2D.pts_mem i, ?_⟩
    rw [hlbl] at hi
    rw [hpts]
    exact hzero_val i hi
  · rintro x hx
    rw [BinaryDataset.mem_classOne_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩
    refine ⟨circleDataset2D.pts_mem i, ?_⟩
    rw [hlbl] at hi
    rw [hpts]
    exact lt_of_lt_of_le (by norm_num) (hone_val i hi)
  · rintro x hx
    rw [BinaryDataset.mem_classOne_iff] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [hlbl] at hi
    rw [hpts]
    exact hone_val i hi

/-- Tunnel effect for `circleDataset2D`: any classifier `Φ` lying in a `μ`-tube around a
critical-point-free `C^1` map `Φ_bar` on `X = Metric.ball 0 (5 / 2)` has a decision boundary
intersecting `frontier (Metric.closedBall 0 2)` that cannot remain inside the interior. -/
theorem circleDataset2D_tunnel_effect
    {Φ Φ_bar : (Fin 2 → ℝ) → ℝ}
    (hΦ_bar_reg : ContDiffOn ℝ 1 Φ_bar (Metric.ball (0 : Fin 2 → ℝ) (5 / 2)))
    (hΦ_bar_grad : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2), inputGrad Φ_bar x ≠ 0)
    {a b μ : ℝ}
    (hIcc : Set.Icc a b ⊆ Φ_bar '' Metric.closedBall (0 : Fin 2 → ℝ) 2)
    (hsup : supNormOn (Metric.closedBall (0 : Fin 2 → ℝ) 2) (fun x ↦ Φ x - Φ_bar x) ≤
      (μ : EReal))
    (hμ : μ < (b - a) / 2)
    {cStar : ℝ} (hcStar : cStar ∈ Set.Ioo (a + μ) (b - μ))
    (hclass : circleDataset2D.SuccessfullyClassifiesAt Φ cStar) :
    (decisionBoundary (Metric.closedBall (0 : Fin 2 → ℝ) 2) Φ cStar ∩
        frontier (Metric.closedBall (0 : Fin 2 → ℝ) 2)).Nonempty ∧
      ¬ (decisionBoundary (Metric.closedBall (0 : Fin 2 → ℝ) 2) Φ cStar ⊆
        interior (Metric.closedBall (0 : Fin 2 → ℝ) 2)) :=
  tunnel_decisionBoundary_intersects_frontier le_rfl Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 5 / 2))
    (convex_closedBall (0 : Fin 2 → ℝ) 2) circleDataset2D
    hΦ_bar_reg hΦ_bar_grad hIcc hsup hμ hcStar hclass

/-! ### Section 5.2: Two-Dimensional Canonical ResNet Architecture -/

/-- Canonical 2D ResNet architecture (`n_in = 2`, `n_out = 1`) with `Real.tanh` input layer,
outer-nonlinearity `Real.tanh` residual blocks (`W̃_l = I`), and `Real.sigmoid` output layer. -/
noncomputable def canonicalResNet2D {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    CanonicalResNetArch 2 n_hid 1 L where
  skipParam := ε
  resParam := δ
  interDim _ := n_hid
  inputMap x i := Real.tanh ((W₀ *ᵥ x + b₀) i)
  outputMap y _ := Real.sigmoid ((WtildeOut *ᵥ y + btildeOut) 0)
  act _ := Real.tanh
  layerParams l := CanonicalLayer.mk (W l) 1 (b l) 0

@[simp, grind =] lemma canonicalResNet2D_skipParam {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).skipParam = ε := rfl

@[simp, grind =] lemma canonicalResNet2D_resParam {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).resParam = δ := rfl

@[simp, grind =] lemma canonicalResNet2D_interDim {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ)
    (l : Fin L) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).interDim l = n_hid := rfl

@[simp, grind =] lemma canonicalResNet2D_act {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ)
    (l : Fin L) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).act l = Real.tanh := rfl

@[simp, grind =] lemma canonicalResNet2D_layerParams {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ)
    (l : Fin L) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).layerParams l =
      CanonicalLayer.mk (W l) 1 (b l) 0 := rfl

private lemma canonicalResNet2D_inputMap_eq {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).inputMap =
      (CanonicalLayer.mk W₀ 1 b₀ 0).eval Real.tanh := by
  ext x i
  simp [canonicalResNet2D, CanonicalLayer.eval_apply, CanonicalLayer.preAct_def]

private lemma canonicalResNet2D_outputMap_eq {n_hid L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).outputMap =
      (CanonicalLayer.mk WtildeOut 1 btildeOut 0).eval Real.sigmoid := by
  ext y i
  fin_cases i
  simp [canonicalResNet2D, CanonicalLayer.eval_apply, CanonicalLayer.preAct_def]

/-- Every `canonicalResNet2D` is `C^k` regular for all `k : ℕ`. -/
theorem canonicalResNet2D_isRegular {n_hid L : ℕ} (k : ℕ) (ε δ : ℝ)
    (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).IsRegular k := by
  rw [CanonicalResNetArch.isRegular_def,
    canonicalResNet2D_inputMap_eq, canonicalResNet2D_outputMap_eq]
  refine ⟨CanonicalLayer.contDiff_eval contDiff_tanh _,
    CanonicalLayer.contDiff_eval (contDiff_sigmoid.of_le le_top) _, fun _ ↦ contDiff_tanh⟩

/-- When `n_hid = 2`, `canonicalResNet2D` is non-augmented. -/
theorem canonicalResNet2D_isNonAugmented {L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin 2) (Fin 2) ℝ) (b₀ : Fin 2 → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin 2) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin L → Fin 2 → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).IsNonAugmented := by
  rw [CanonicalResNetArch.isNonAugmented_iff]

/-- When `n_hid = 3`, `canonicalResNet2D` is augmented. -/
theorem canonicalResNet2D_isAugmented {L : ℕ} (ε δ : ℝ)
    (W₀ : Matrix (Fin 3) (Fin 2) ℝ) (b₀ : Fin 3 → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin 3) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin 3) (Fin 3) ℝ) (b : Fin L → Fin 3 → ℝ) :
    (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).IsAugmented := by
  rw [CanonicalResNetArch.isAugmented_iff]
  decide

/-- When `1 ≤ n_hid ≤ 2` and `W₀`, `WtildeOut` have full rank, `canonicalResNet2D` satisfies
`(C1)` non-singularity of the input and output transformations. -/
theorem canonicalResNet2D_hasNonSingularIO {n_hid L : ℕ} (hn_pos : 0 < n_hid) (hn_le : n_hid ≤ 2)
    (ε δ : ℝ) (W₀ : Matrix (Fin n_hid) (Fin 2) ℝ) (b₀ : Fin n_hid → ℝ)
    (WtildeOut : Matrix (Fin 1) (Fin n_hid) ℝ) (btildeOut : Fin 1 → ℝ)
    (W : Fin L → Matrix (Fin n_hid) (Fin n_hid) ℝ) (b : Fin L → Fin n_hid → ℝ)
    (hW₀ : IsFullRank W₀) (hWL : IsFullRank WtildeOut) :
    HasNonSingularIO (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).inputMap
      (canonicalResNet2D ε δ W₀ b₀ WtildeOut btildeOut W b).outputMap := by
  rw [canonicalResNet2D_inputMap_eq, canonicalResNet2D_outputMap_eq]
  have h0fr :
      (CanonicalLayer.mk W₀ (1 : Matrix (Fin n_hid) (Fin n_hid) ℝ) b₀ 0).HasFullRankWeights :=
    ⟨hW₀, isFullRank_one n_hid⟩
  have hLfr :
      (CanonicalLayer.mk WtildeOut
        (1 : Matrix (Fin 1) (Fin 1) ℝ) btildeOut 0).HasFullRankWeights :=
    ⟨hWL, isFullRank_one 1⟩
  exact hasNonSingularIO_of_canonical contDiff_tanh (contDiff_sigmoid.of_le le_top)
    (fun z ↦ (deriv_tanh_pos z).ne') (fun z ↦ (deriv_sigmoid_pos z).ne')
    h0fr hLfr ⟨le_rfl, hn_le⟩ (Or.inl ⟨le_rfl, hn_pos⟩)

/-! ### Intended-Domain `n_in = 2` Joint Non-Vacuity Across Regimes -/

/-- Concrete 20-layer non-augmented 2D ResNet in the small channel-ratio regime (`ε = 1`,
`δ = 1 / 10`, `α = 1 / 10`). -/
noncomputable def cnet2DNode : CanonicalResNetArch 2 2 1 20 :=
  canonicalResNet2D 1 (1 / 10) 1 0 !![1, 1] 0 (fun _ ↦ 1) (fun _ ↦ 0)

/-- Joint non-vacuity for the small channel-ratio regime: `cnet2DNode` satisfies all hypotheses of
`canonical_resnet_no_critical_points_alpha_small` and therefore has no critical points. -/
theorem cnet2DNode_no_critical_points :
    cnet2DNode.IsWellFormed 1 ∧
      cnet2DNode.IsNonAugmented ∧
      HasNonSingularIO cnet2DNode.inputMap cnet2DNode.outputMap ∧
      IsActLipschitz cnet2DNode.act 1 ∧
      (∀ l : Fin 20, sigmaMax ((cnet2DNode.layerParams l).W *
        (cnet2DNode.layerParams l).Wtilde) ≤ 1) ∧
      cnet2DNode.toResNetArch.channelRatio < 1 / (1 * 1) ∧
      ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2),
        inputGrad (fun y ↦ cnet2DNode.eval y 0) x ≠ 0 := by
  have hwf : cnet2DNode.IsWellFormed 1 := by
    rw [CanonicalResNetArch.isWellFormed_def]
    simp only [cnet2DNode, canonicalResNet2D_skipParam, canonicalResNet2D_resParam]
    refine ⟨by norm_num, by norm_num, by norm_num, canonicalResNet2D_isRegular 1 _ _ _ _ _ _ _ _⟩
  have hna : cnet2DNode.IsNonAugmented := canonicalResNet2D_isNonAugmented _ _ _ _ _ _ _ _
  have hIO : HasNonSingularIO cnet2DNode.inputMap cnet2DNode.outputMap :=
    canonicalResNet2D_hasNonSingularIO (by norm_num) le_rfl _ _ _ _ _ _ _ _
      (isFullRank_one 2) isFullRank_rowVec_ones_two
  have hact : IsActLipschitz cnet2DNode.act 1 := tanh_assumptions.1
  have hW : ∀ l : Fin 20,
      sigmaMax ((cnet2DNode.layerParams l).W * (cnet2DNode.layerParams l).Wtilde) ≤ 1 := by
    intro l
    change sigmaMax ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1
    rw [Matrix.one_mul]
    exact sigmaMax_one_le 2
  have hα : cnet2DNode.toResNetArch.channelRatio < 1 / (1 * 1) := by
    rw [CanonicalResNetArch.toResNetArch_channelRatio]
    change (1 / 10 : ℝ) / 1 < 1 / (1 * 1)
    norm_num
  exact ⟨hwf, hna, hIO, hact, hW, hα,
    canonical_resnet_no_critical_points_alpha_small hwf hIO hact one_pos hW hα⟩

private lemma cnet2DNode_hiddenState_coord_pos :
    ∀ (l : Fin 21) (u : Fin 2 → ℝ), 0 < u 0 → u 1 = 0 →
      0 < cnet2DNode.toResNetArch.hiddenState l u 0 ∧
        cnet2DNode.toResNetArch.hiddenState l u 1 = 0 := by
  intro l u hu0 hu1
  induction l using Fin.induction with
  | zero => exact ⟨hu0, hu1⟩
  | succ j ih =>
    rw [ResNetArch.hiddenState_succ, CanonicalResNetArch.toResNetArch_resFunc_params]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CanonicalLayer.eval_apply,
      CanonicalLayer.preAct_def, cnet2DNode, canonicalResNet2D]
    have h0 : 0 < Real.tanh (cnet2DNode.toResNetArch.hiddenState j.castSucc u 0) := by
      simpa using strictMono_tanh ih.1
    change 0 < (1 : ℝ) * cnet2DNode.toResNetArch.hiddenState j.castSucc u 0 +
        (1 / 10 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          NeuralNetwork.multidimAct Real.tanh
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              cnet2DNode.toResNetArch.hiddenState j.castSucc u + 0) + 0) 0) ∧
      (1 : ℝ) * cnet2DNode.toResNetArch.hiddenState j.castSucc u 1 +
        (1 / 10 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          NeuralNetwork.multidimAct Real.tanh
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              cnet2DNode.toResNetArch.hiddenState j.castSucc u + 0) + 0) 1) = 0
    simp only [Matrix.one_mulVec, add_zero, Pi.add_apply, Pi.zero_apply,
      NeuralNetwork.multidimAct_apply, one_mul]
    constructor
    · linarith [ih.1, h0]
    · simp [ih.2]

private lemma cnet2DNode_hiddenState_coord_neg :
    ∀ (l : Fin 21) (u : Fin 2 → ℝ), u 0 < 0 → u 1 = 0 →
      cnet2DNode.toResNetArch.hiddenState l u 0 < 0 ∧
        cnet2DNode.toResNetArch.hiddenState l u 1 = 0 := by
  intro l u hu0 hu1
  induction l using Fin.induction with
  | zero => exact ⟨hu0, hu1⟩
  | succ j ih =>
    rw [ResNetArch.hiddenState_succ, CanonicalResNetArch.toResNetArch_resFunc_params]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CanonicalLayer.eval_apply,
      CanonicalLayer.preAct_def, cnet2DNode, canonicalResNet2D]
    have h0 : Real.tanh (cnet2DNode.toResNetArch.hiddenState j.castSucc u 0) < 0 := by
      simpa using strictMono_tanh ih.1
    change (1 : ℝ) * cnet2DNode.toResNetArch.hiddenState j.castSucc u 0 +
        (1 / 10 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          NeuralNetwork.multidimAct Real.tanh
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              cnet2DNode.toResNetArch.hiddenState j.castSucc u + 0) + 0) 0) < 0 ∧
      (1 : ℝ) * cnet2DNode.toResNetArch.hiddenState j.castSucc u 1 +
        (1 / 10 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          NeuralNetwork.multidimAct Real.tanh
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
              cnet2DNode.toResNetArch.hiddenState j.castSucc u + 0) + 0) 1) = 0
    simp only [Matrix.one_mulVec, add_zero, Pi.add_apply, Pi.zero_apply,
      NeuralNetwork.multidimAct_apply, one_mul]
    constructor
    · linarith [ih.1, h0]
    · simp [ih.2]

/-- Tunnel-effect application triggered by `cnet2DNode` on `circleDataset2D`: any classifier `Φ`
in a `μ`-tube around `cnet2DNode` with `μ < (b - a) / 2` (for `a = cnet2DNode.eval ![-2, 0] 0 <
1 / 2 < b = cnet2DNode.eval ![2, 0] 0`) cannot contain its decision boundary inside
`interior (Metric.closedBall 0 2)`. -/
theorem cnet2DNode_tunnel_effect :
    let Φ_bar : (Fin 2 → ℝ) → ℝ := fun x ↦ cnet2DNode.eval x 0
    let a := Φ_bar ![-2, 0]
    let b := Φ_bar ![2, 0]
    a < 1 / 2 ∧ 1 / 2 < b ∧
      ∀ (Φ : (Fin 2 → ℝ) → ℝ) (μ cStar : ℝ),
        supNormOn (Metric.closedBall (0 : Fin 2 → ℝ) 2) (fun x ↦ Φ x - Φ_bar x) ≤ (μ : EReal) →
        μ < (b - a) / 2 →
        cStar ∈ Set.Ioo (a + μ) (b - μ) →
        circleDataset2D.SuccessfullyClassifiesAt Φ cStar →
        (decisionBoundary (Metric.closedBall (0 : Fin 2 → ℝ) 2) Φ cStar ∩
          frontier (Metric.closedBall (0 : Fin 2 → ℝ) 2)).Nonempty ∧
          ¬ (decisionBoundary (Metric.closedBall (0 : Fin 2 → ℝ) 2) Φ cStar ⊆
            interior (Metric.closedBall (0 : Fin 2 → ℝ) 2)) := by
  intro Φ_bar a b
  have hneg_in : (cnet2DNode.inputMap ![-2, 0] 0 < 0) ∧ cnet2DNode.inputMap ![-2, 0] 1 = 0 := by
    simp only [cnet2DNode, canonicalResNet2D, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, by simp⟩
    simpa using strictMono_tanh (by norm_num : (-2 : ℝ) < 0)
  have hpos_in : (0 < cnet2DNode.inputMap ![2, 0] 0) ∧ cnet2DNode.inputMap ![2, 0] 1 = 0 := by
    simp only [cnet2DNode, canonicalResNet2D, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, by simp⟩
    simpa using strictMono_tanh (by norm_num : (0 : ℝ) < 2)
  have hneg_hid := cnet2DNode_hiddenState_coord_neg (Fin.last 20)
    (cnet2DNode.inputMap ![-2, 0]) hneg_in.1 hneg_in.2
  have hpos_hid := cnet2DNode_hiddenState_coord_pos (Fin.last 20)
    (cnet2DNode.inputMap ![2, 0]) hpos_in.1 hpos_in.2
  have hvec (v : Fin 2 → ℝ) : (!![1, 1] *ᵥ v + (0 : Fin 1 → ℝ)) 0 = v 0 + v 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have ha_lt : a < 1 / 2 := by
    have hsig : a = Real.sigmoid
        (cnet2DNode.toResNetArch.hiddenState (Fin.last 20) (cnet2DNode.inputMap ![-2, 0]) 0) := by
      rw [show a = cnet2DNode.eval ![-2, 0] 0 from rfl, CanonicalResNetArch.eval_def,
        ResNetArch.eval_def, CanonicalResNetArch.toResNetArch_outputMap]
      change Real.sigmoid
          ((!![1, 1] *ᵥ cnet2DNode.toResNetArch.hiddenAt (Fin.last 20) ![-2, 0] + 0) 0) = _
      rw [hvec, ResNetArch.hiddenAt_def, CanonicalResNetArch.toResNetArch_inputMap,
        hneg_hid.2, add_zero]
    rw [hsig, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
    exact Real.sigmoid_strictMono hneg_hid.1
  have hb_gt : 1 / 2 < b := by
    have hsig : b = Real.sigmoid
        (cnet2DNode.toResNetArch.hiddenState (Fin.last 20) (cnet2DNode.inputMap ![2, 0]) 0) := by
      rw [show b = cnet2DNode.eval ![2, 0] 0 from rfl, CanonicalResNetArch.eval_def,
        ResNetArch.eval_def, CanonicalResNetArch.toResNetArch_outputMap]
      change Real.sigmoid
          ((!![1, 1] *ᵥ cnet2DNode.toResNetArch.hiddenAt (Fin.last 20) ![2, 0] + 0) 0) = _
      rw [hvec, ResNetArch.hiddenAt_def, CanonicalResNetArch.toResNetArch_inputMap,
        hpos_hid.2, add_zero]
    rw [hsig, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero, one_div]]
    exact Real.sigmoid_strictMono hpos_hid.1
  have hX_reg : ContDiffOn ℝ 1 Φ_bar (Metric.ball (0 : Fin 2 → ℝ) (5 / 2)) := by
    have hcd : ContDiff ℝ 1 Φ_bar :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
        (CanonicalResNetArch.contDiff_eval cnet2DNode_no_critical_points.1.2.2.2)
    exact hcd.contDiffOn
  have hm_neg : (![-2, 0] : Fin 2 → ℝ) ∈ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
    fin_cases i <;> norm_num
  have hm_pos : (![2, 0] : Fin 2 → ℝ) ∈ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
    fin_cases i <;> norm_num
  have hIcc : Set.Icc a b ⊆ Φ_bar '' Metric.closedBall (0 : Fin 2 → ℝ) 2 :=
    (convex_closedBall (0 : Fin 2 → ℝ) 2).isPreconnected.intermediate_value
      hm_neg hm_pos (hX_reg.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 5 / 2)))
  exact ⟨ha_lt, hb_gt, fun Φ μ cStar hsup hμ hcStar hclass ↦
    circleDataset2D_tunnel_effect hX_reg cnet2DNode_no_critical_points.2.2.2.2.2.2
      hIcc hsup hμ hcStar hclass⟩

/-- Canonical parameter tuple `θ₀ = (I, I, 0, 0)` for the 2D non-augmented `NeuralODEArch`. -/
noncomputable def node2DTheta0 : CanonicalLayer 2 2 2 := CanonicalLayer.mk 1 1 0 0

/-- Autonomous vector field `(t, h) ↦ node2DTheta0.eval Real.tanh h` for `node2D`. -/
noncomputable def node2DFlowField : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun _ h ↦ node2DTheta0.eval Real.tanh h

/-- Concrete 2D non-augmented canonical `NeuralODEArch` on `[0, 2]` with `Real.tanh`
input/dynamics and `Real.sigmoid` output layer. -/
noncomputable def node2D : NeuralODEArch 2 2 1 12 where
  timeHorizon := 2
  inputMap := (CanonicalLayer.mk (a := 2) (m := 2) (c := 2) 1 1 0 0).eval Real.tanh
  outputMap :=
    (CanonicalLayer.mk (a := 2) (m := 1) (c := 1) !![1, 1] 1 0 0).eval Real.sigmoid
  vecField h v := (CanonicalLayer.unflatten (a := 2) (m := 2) (c := 2) v).eval Real.tanh h
  paramCurve _ := node2DTheta0.flatten
  flowAt a := ODE.nonautFlow node2DFlowField 0 2 0 a

/-- Joint non-vacuity for `node_no_critical_points` and `cor_node_resnet_error_repaired`:
`node2D` is `C^1` well-posed on `Metric.ball 0 (5 / 2)`, satisfies `(C1)` non-singularity, has no
critical points, and satisfies the repaired discretization error bound. -/
theorem node2D_no_critical_points_and_euler_error (L : ℕ) (hL : 0 < L) :
    node2D.IsWellPosedOn 1 (Metric.ball (0 : Fin 2 → ℝ) (5 / 2)) ∧
      node2D.IsNonAugmented ∧
      HasNonSingularIO node2D.inputMap node2D.outputMap ∧
      (∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2),
        inputGrad (fun y ↦ node2D.eval y 0) x ≠ 0) ∧
      supNormOn (Metric.ball (0 : Fin 2 → ℝ) (5 / 2))
          (fun x ↦ (eulerDiscretize node2D L).eval x - node2D.eval x) ≤
        ((2 * ((1 * 1 + 0) * (node2D.timeHorizon / L) / 2) *
          (Real.exp (1 * 1 * 1 * node2D.timeHorizon) - 1) : ℝ) : EReal) := by
  have hθ0_bdd : node2DTheta0.BoundedInf 1 1 0 0 := by
    rw [CanonicalLayer.boundedInf_def]
    refine ⟨zero_le_one, zero_le_one, le_rfl, le_rfl, matInfNorm_one_le 2, matInfNorm_one_le 2,
      by simp [node2DTheta0], by simp [node2DTheta0]⟩
  have hF_cont : ContinuousOn (Function.uncurry node2DFlowField) (Set.Icc 0 2 ×ˢ Set.univ) :=
    (node2DTheta0.contDiff_eval (k := (1 : WithTop ℕ∞)) contDiff_tanh).continuous.comp
      continuous_snd |>.continuousOn
  have hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ h₁ h₂ : Fin 2 → ℝ,
      ‖node2DFlowField t h₁ - node2DFlowField t h₂‖ ≤ 1 * ‖h₁ - h₂‖ := fun _ _ h₁ h₂ ↦ by
    simpa [node2DFlowField] using
      canonicalLayer_eval_lipschitz node2DTheta0 tanh_assumptions.1 hθ0_bdd h₁ h₂
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hmix : IsContDiffMixed 1 0 node2D.vecField :=
    isContDiffMixed_canonicalLayer_unflatten_eval (a := 2) (m := 2) (c := 2)
      (contDiff_tanh : ContDiff ℝ 1 Real.tanh)
  have hwp : node2D.IsWellPosedOn 1 (Metric.ball (0 : Fin 2 → ℝ) (5 / 2)) := by
    rw [NeuralODEArch.isWellPosedOn_def]
    refine ⟨le_rfl, by norm_num, by norm_num [node2D],
      CanonicalLayer.contDiff_eval contDiff_tanh _,
      CanonicalLayer.contDiff_eval (contDiff_sigmoid.of_le le_top) _,
      continuousOn_const, hmix,
      fun a _ ↦ ⟨ODE.continuousOn_nonautFlow ht0 hF_cont hF_lip a,
        ODE.nonautFlow_init node2DFlowField ht0 a, fun t ht ↦ ?_⟩⟩
    have hd := ODE.hasDerivAt_nonautFlow ht0 hF_cont hF_lip a ht
    simpa [node2D, node2DFlowField, CanonicalLayer.unflatten_flatten] using hd
  have hna : node2D.IsNonAugmented := by rw [NeuralODEArch.isNonAugmented_iff]
  have hIO : HasNonSingularIO node2D.inputMap node2D.outputMap :=
    hasNonSingularIO_of_canonical contDiff_tanh (contDiff_sigmoid.of_le le_top)
      (fun z ↦ (deriv_tanh_pos z).ne') (fun z ↦ (deriv_sigmoid_pos z).ne')
      ⟨isFullRank_one 2, isFullRank_one 2⟩ ⟨isFullRank_rowVec_ones_two, isFullRank_one 1⟩
      ⟨le_rfl, le_rfl⟩ (Or.inl ⟨le_rfl, by norm_num⟩)
  have hθL_bdd : (CanonicalLayer.mk !![1, 1] (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).BoundedInf
      2 1 0 0 := by
    rw [CanonicalLayer.boundedInf_def]
    refine ⟨by norm_num, zero_le_one, le_rfl, le_rfl, matInfNorm_rowVec_ones_two,
      matInfNorm_one_le 1, by simp, by simp⟩
  have hout_lip : LipschitzWith (2 : ℝ).toNNReal node2D.outputMap := by
    change LipschitzWith (2 : ℝ).toNNReal
      ((CanonicalLayer.mk (a := 2) (m := 1) (c := 1) !![1, 1] 1 0 0).eval Real.sigmoid)
    rw [show (2 : ℝ) = 1 * 1 * 2 by norm_num]
    exact canonicalLayer_eval_lipschitzWith' _ sigmoid_assumptions.1 hθL_bdd
  refine ⟨hwp, hna, hIO, node_no_critical_points node2D _ Metric.isOpen_ball hwp hIO, ?_⟩
  exact cor_node_resnet_error_repaired hwp (by norm_num [node2D]) hL (θ₀ := node2DTheta0) rfl
    (fun _ _ ↦ rfl) contDiff_tanh tanh_assumptions.2.1 tanh_assumptions.1 hθ0_bdd
    (by norm_num) (by norm_num) hout_lip

private lemma isFullRank_eye {a b : ℕ} (ha : a = 2) (hb : b = 2) :
    IsFullRank (fun (i : Fin a) (j : Fin b) ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
  subst ha hb
  have heq : (fun (i j : Fin 2) ↦ if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  rw [heq]
  exact isFullRank_one 2

private lemma isFullRank_ones_row {a b : ℕ} (ha : a = 1) (hb : b = 2) :
    IsFullRank (fun (_ : Fin a) (_ : Fin b) ↦ (1 : ℝ)) := by
  subst ha hb
  have heq : (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) =
      (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  rw [heq]
  exact isFullRank_rowVec_ones_two

/-- Concrete 1-hidden-layer non-augmented 2D MLP (`n_in = 2`, `n_out = 1`, `L = 1`, `n_hid = 2`,
`m_l = 2`). -/
noncomputable def mlp2D : MLPArch 2 1 1 where
  stepParam := 1
  hiddenWidth _ := 2
  interDim _ := 2
  act l := if (l : ℕ) < 2 then Real.tanh else Real.sigmoid
  layerParams l :=
    { W := fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
      Wtilde := if (l : ℕ) < 2 then (fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0)
        else fun _ _ ↦ 1
      b := 0
      btilde := 0 }

/-- Joint non-vacuity for `mlp_no_critical_points`: `mlp2D` is `C^1` well-formed, non-augmented,
has nowhere-vanishing activation derivatives and full-rank weights, and therefore has no critical
points. -/
theorem mlp2D_no_critical_points :
    mlp2D.IsWellFormed 1 ∧
      mlp2D.IsNonAugmented ∧
      HasNonvanishingActDeriv mlp2D.act ∧
      (∀ l : Fin 3, (mlp2D.layerParams l).HasFullRankWeights) ∧
      ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2), inputGrad (fun y ↦ mlp2D.eval y 0) x ≠ 0 := by
  have hwf : mlp2D.IsWellFormed 1 := by
    rw [MLPArch.isWellFormed_def, MLPArch.isRegular_def]
    refine ⟨one_pos, fun l ↦ ?_⟩
    rcases l with ⟨l, hl⟩
    interval_cases l
    · change ContDiff ℝ 1 (if (0 : ℕ) < 2 then Real.tanh else Real.sigmoid)
      simpa using (contDiff_tanh : ContDiff ℝ 1 Real.tanh)
    · change ContDiff ℝ 1 (if (1 : ℕ) < 2 then Real.tanh else Real.sigmoid)
      simpa using (contDiff_tanh : ContDiff ℝ 1 Real.tanh)
    · change ContDiff ℝ 1 (if (2 : ℕ) < 2 then Real.tanh else Real.sigmoid)
      simpa using (contDiff_sigmoid.of_le le_top : ContDiff ℝ 1 Real.sigmoid)
  have hna : mlp2D.IsNonAugmented := by
    rw [MLPArch.isNonAugmented_iff]
    intro l
    rcases l with ⟨l, hl⟩
    interval_cases l
    · change outDim 1 (fun _ ↦ 2) (0 : Fin 2).castSucc ≤ 2 ∧ 2 ≤ inDim 2 (fun _ ↦ 2) 0
      rw [outDim_castSucc, inDim_zero]
      exact ⟨le_rfl, le_rfl⟩
    · change outDim 1 (fun _ ↦ 2) (1 : Fin 2).castSucc ≤ 2 ∧
        2 ≤ inDim 2 (fun _ ↦ 2) (0 : Fin 2).succ
      rw [outDim_castSucc, inDim_succ]
      exact ⟨le_rfl, le_rfl⟩
    · change outDim 1 (fun _ ↦ 2) (Fin.last 2) ≤ 2 ∧
        2 ≤ inDim 2 (fun _ ↦ 2) (1 : Fin 2).succ
      rw [outDim_last, inDim_succ]
      exact ⟨by norm_num, le_rfl⟩
  have hact : HasNonvanishingActDeriv mlp2D.act := by
    rw [hasNonvanishingActDeriv_def]
    intro l y
    rcases l with ⟨l, hl⟩
    interval_cases l
    · change deriv (if (0 : ℕ) < 2 then Real.tanh else Real.sigmoid) y ≠ 0
      simpa using (deriv_tanh_pos y).ne'
    · change deriv (if (1 : ℕ) < 2 then Real.tanh else Real.sigmoid) y ≠ 0
      simpa using (deriv_tanh_pos y).ne'
    · change deriv (if (2 : ℕ) < 2 then Real.tanh else Real.sigmoid) y ≠ 0
      simpa using (deriv_sigmoid_pos y).ne'
  have hW : ∀ l : Fin 3, (mlp2D.layerParams l).HasFullRankWeights := by
    intro l
    rw [CanonicalLayer.hasFullRankWeights_iff]
    have hin : inDim 2 (fun _ ↦ 2) l = 2 := by
      rcases l with ⟨l, hl⟩
      interval_cases l
      · exact inDim_zero 2 _
      · exact inDim_succ 2 _ 0
      · exact inDim_succ 2 _ 1
    rcases l with ⟨l, hl⟩
    interval_cases l
    · have hout : outDim 1 (fun _ ↦ 2) ⟨0, hl⟩ = 2 := outDim_castSucc 1 _ 0
      exact ⟨isFullRank_eye rfl hin, by simpa [mlp2D] using isFullRank_eye hout rfl⟩
    · have hout : outDim 1 (fun _ ↦ 2) ⟨1, hl⟩ = 2 := outDim_castSucc 1 _ 1
      exact ⟨isFullRank_eye rfl hin, by simpa [mlp2D] using isFullRank_eye hout rfl⟩
    · have hout : outDim 1 (fun _ ↦ 2) ⟨2, hl⟩ = 1 := outDim_last 1 _
      exact ⟨isFullRank_eye rfl hin, by simpa [mlp2D] using isFullRank_ones_row hout rfl⟩
  exact ⟨hwf, hna, hact, hW, mlp_no_critical_points hwf hna hact hW⟩

/-- Concrete non-augmented 2D ResNet in the large channel-ratio regime (`ε = 1 / 10`, `δ = 10`,
`α = 100`, `L = 1`, `W_0 = I`, `b_0 = 0`). -/
noncomputable def cnet2DAlphaLarge : CanonicalResNetArch 2 2 1 1 :=
  canonicalResNet2D (1 / 10) 10 1 0 !![1, 1] 0 (fun _ ↦ 1) (fun _ ↦ 0)

private lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hexpm1 : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
  rw [Real.cosh_eq]
  linarith

/-- Joint non-vacuity for `canonical_resnet_no_critical_points_alpha_large`: on
`Metric.ball (0 : Fin 2 → ℝ) (5 / 2)`, `cnet2DAlphaLarge` satisfies the trajectory derivative
lower bound `k_σ = 1 / 4`, weight-product bound `ν_min = 1`, and `1 / (ν_min * k_σ) < α = 100`,
so it has no critical points on `Metric.ball 0 (5 / 2)`. -/
theorem cnet2DAlphaLarge_no_critical_points :
    cnet2DAlphaLarge.IsWellFormed 1 ∧
      cnet2DAlphaLarge.IsNonAugmented ∧
      HasNonSingularIO cnet2DAlphaLarge.inputMap cnet2DAlphaLarge.outputMap ∧
      (∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2), ∀ (l : Fin 1) (i : Fin 2),
        (1 / 4 : ℝ) ≤ |deriv (cnet2DAlphaLarge.act l)
          ((cnet2DAlphaLarge.layerParams l).preAct
            (cnet2DAlphaLarge.toResNetArch.hiddenAt l.castSucc x) i)|) ∧
      (∀ l : Fin 1, (1 : ℝ) ≤ sigmaMin ((cnet2DAlphaLarge.layerParams l).W *
        (cnet2DAlphaLarge.layerParams l).Wtilde)) ∧
      1 / ((1 : ℝ) * (1 / 4 : ℝ)) < cnet2DAlphaLarge.toResNetArch.channelRatio ∧
      ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2),
        inputGrad (fun y ↦ cnet2DAlphaLarge.eval y 0) x ≠ 0 := by
  have hwf : cnet2DAlphaLarge.IsWellFormed 1 := by
    rw [CanonicalResNetArch.isWellFormed_def]
    simp only [cnet2DAlphaLarge, canonicalResNet2D_skipParam, canonicalResNet2D_resParam]
    refine ⟨by norm_num, by norm_num, by norm_num, canonicalResNet2D_isRegular 1 _ _ _ _ _ _ _ _⟩
  have hna : cnet2DAlphaLarge.IsNonAugmented := canonicalResNet2D_isNonAugmented _ _ _ _ _ _ _ _
  have hIO : HasNonSingularIO cnet2DAlphaLarge.inputMap cnet2DAlphaLarge.outputMap :=
    canonicalResNet2D_hasNonSingularIO (by norm_num) le_rfl _ _ _ _ _ _ _ _
      (isFullRank_one 2) isFullRank_rowVec_ones_two
  have hk_act : ∀ x ∈ Metric.ball (0 : Fin 2 → ℝ) (5 / 2), ∀ (l : Fin 1) (i : Fin 2),
      (1 / 4 : ℝ) ≤ |deriv (cnet2DAlphaLarge.act l)
        ((cnet2DAlphaLarge.layerParams l).preAct
          (cnet2DAlphaLarge.toResNetArch.hiddenAt l.castSucc x) i)| := by
    intro x _ l i
    obtain rfl : l = 0 := Subsingleton.elim l 0
    have hpre_eq : (cnet2DAlphaLarge.layerParams 0).preAct
        (cnet2DAlphaLarge.toResNetArch.hiddenAt (0 : Fin 1).castSucc x) i =
        Real.tanh (x i) := by
      rw [show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, ResNetArch.hiddenAt_zero,
        CanonicalResNetArch.toResNetArch_inputMap]
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (fun j ↦ Real.tanh (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x + 0) j)) + 0) i =
        Real.tanh (x i)
      simp
    have hact_eq : cnet2DAlphaLarge.act 0 = Real.tanh := rfl
    rw [hact_eq, hpre_eq, deriv_tanh,
      abs_of_pos (div_pos one_pos (sq_pos_of_pos (Real.cosh_pos _)))]
    have hpre : |Real.tanh (x i)| ≤ 1 := (Real.abs_tanh_lt_one _).le
    have hcosh_le : Real.cosh (Real.tanh (x i)) ≤ Real.cosh 1 := by
      rw [← Real.cosh_abs]
      exact Real.cosh_le_cosh.mpr (by simpa using hpre)
    have hsq_lt : Real.cosh (Real.tanh (x i)) ^ 2 < 4 := by
      have hpos : 0 < Real.cosh (Real.tanh (x i)) := Real.cosh_pos _
      have hlt2 : Real.cosh (Real.tanh (x i)) < 2 := hcosh_le.trans_lt cosh_one_lt_two
      nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos _))]
    linarith
  have hW : ∀ l : Fin 1, (1 : ℝ) ≤ sigmaMin ((cnet2DAlphaLarge.layerParams l).W *
      (cnet2DAlphaLarge.layerParams l).Wtilde) := by
    intro l
    change (1 : ℝ) ≤ sigmaMin ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ))
    rw [Matrix.one_mul]
    exact one_le_sigmaMin_one (by norm_num)
  have hα : 1 / ((1 : ℝ) * (1 / 4 : ℝ)) < cnet2DAlphaLarge.toResNetArch.channelRatio := by
    rw [CanonicalResNetArch.toResNetArch_channelRatio]
    change 1 / ((1 : ℝ) * (1 / 4 : ℝ)) < (10 : ℝ) / (1 / 10)
    norm_num
  exact ⟨hwf, hna, hIO, hk_act, hW, hα,
    canonical_resnet_no_critical_points_alpha_large hwf hIO (by norm_num) one_pos hk_act hW hα⟩

/-- Concrete non-augmented 2D ResNet in the balanced regime (`ε = 1`, `δ = 1`, `α = 1`, `L = 1`)
that embeds a critical point at the origin `0`. -/
noncomputable def cnet2DBalancedCrit : CanonicalResNetArch 2 2 1 1 :=
  canonicalResNet2D 1 1 1 0 !![1, 1] 0 (fun _ ↦ -1) (fun _ ↦ 0)

/-- `cnet2DBalancedCrit` is well-formed, non-augmented, satisfies `(C1)`, and has a critical point
at the origin `0`. -/
theorem cnet2DBalancedCrit_has_critical_point :
    cnet2DBalancedCrit.IsWellFormed 1 ∧
      cnet2DBalancedCrit.IsNonAugmented ∧
      HasNonSingularIO cnet2DBalancedCrit.inputMap cnet2DBalancedCrit.outputMap ∧
      inputGrad (fun y ↦ cnet2DBalancedCrit.eval y 0) 0 = 0 := by
  have hwf : cnet2DBalancedCrit.IsWellFormed 1 := by
    rw [CanonicalResNetArch.isWellFormed_def]
    simp only [cnet2DBalancedCrit, canonicalResNet2D_skipParam, canonicalResNet2D_resParam]
    refine ⟨by norm_num, by norm_num, by norm_num, canonicalResNet2D_isRegular 1 _ _ _ _ _ _ _ _⟩
  have hna : cnet2DBalancedCrit.IsNonAugmented := canonicalResNet2D_isNonAugmented _ _ _ _ _ _ _ _
  have hIO : HasNonSingularIO cnet2DBalancedCrit.inputMap cnet2DBalancedCrit.outputMap :=
    canonicalResNet2D_hasNonSingularIO (by norm_num) le_rfl _ _ _ _ _ _ _ _
      (isFullRank_one 2) isFullRank_rowVec_ones_two
  refine ⟨hwf, hna, hIO, ?_⟩
  rw [CanonicalResNetArch.eval_eq_toResNetArch_eval,
    inputGrad_resnet_eval hwf.toResNetArch.isRegular 0]
  have hhid0 : cnet2DBalancedCrit.toResNetArch.hiddenAt 0 0 = 0 := by
    rw [ResNetArch.hiddenAt_zero, CanonicalResNetArch.toResNetArch_inputMap]
    ext i
    simp [cnet2DBalancedCrit, canonicalResNet2D]
  have hstep : cnet2DBalancedCrit.toResNetArch.layerStepJacobian 0 0 = 0 := by
    rw [ResNetArch.layerStepJacobian_def,
      jacobianMatrix_canonicalResNet_resFunc hwf.2.2.2 0 0]
    simp only [cnet2DBalancedCrit, CanonicalResNetArch.toResNetArch_skipParam,
      CanonicalResNetArch.toResNetArch_resParam, canonicalResNet2D_skipParam,
      canonicalResNet2D_resParam, canonicalResNet2D_interDim, canonicalResNet2D_act,
      canonicalResNet2D_layerParams, CanonicalLayer.preAct_def, Matrix.mulVec_zero, zero_add,
      Pi.zero_apply, deriv_tanh, Real.cosh_zero, one_pow, div_one, one_smul]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) * (-1) = 0
    have hdiag2 : Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag2]
    refine Eq.trans ?_ (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 * 1 * (-1) = 0)
    rfl
  have hchain : cnet2DBalancedCrit.toResNetArch.hiddenChainJacobian 0 = 0 := by
    rw [ResNetArch.hiddenChainJacobian_def, show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl,
      ResNetArch.hiddenChainJacobianUpTo_succ, show (0 : Fin 1).castSucc = 0 from rfl,
      hhid0, hstep, Matrix.zero_mul]
  rw [hchain, Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, Matrix.zero_mulVec]

/-- Concrete augmented 2D MLP / zero-skip ResNet (`n_hid = 3`, `ε = 0`, `δ = 1`, `L = 1`) with
full-rank weights that embeds a critical point at the origin `0`. -/
noncomputable def cnet2DAugmentedCrit : CanonicalResNetArch 2 3 1 1 :=
  canonicalResNet2D 0 1 !![1, 0; 0, 1; 1, 1] 0 !![-1, -1, 1] 0 (fun _ ↦ 1) (fun _ ↦ 0)

/-- `cnet2DAugmentedCrit` is `C^1`-regular, augmented (`n_hid = 3 > 2`), has full-rank input and
output weights, and has a critical point at the origin `0`. -/
theorem cnet2DAugmentedCrit_has_critical_point :
    cnet2DAugmentedCrit.IsRegular 1 ∧
      cnet2DAugmentedCrit.IsAugmented ∧
      IsFullRank (!![1, 0; 0, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) ∧
      IsFullRank (!![-1, -1, 1] : Matrix (Fin 1) (Fin 3) ℝ) ∧
      inputGrad (fun y ↦ cnet2DAugmentedCrit.eval y 0) 0 = 0 := by
  have hreg : cnet2DAugmentedCrit.IsRegular 1 :=
    canonicalResNet2D_isRegular 1 _ _ _ _ _ _ _ _
  refine ⟨hreg, canonicalResNet2D_isAugmented _ _ _ _ _ _ _ _,
    isFullRank_aug_input, isFullRank_rowVec_aug, ?_⟩
  rw [CanonicalResNetArch.eval_eq_toResNetArch_eval,
    inputGrad_resnet_eval hreg.toResNetArch 0]
  have hhid0 : cnet2DAugmentedCrit.toResNetArch.hiddenAt 0 0 = 0 := by
    rw [ResNetArch.hiddenAt_zero, CanonicalResNetArch.toResNetArch_inputMap]
    ext i
    simp only [cnet2DAugmentedCrit, canonicalResNet2D, Matrix.mulVec_zero, zero_add,
      Pi.zero_apply, Real.tanh_zero]
  have hhid1 : cnet2DAugmentedCrit.toResNetArch.hiddenAt (Fin.last 1) 0 = 0 := by
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, ResNetArch.hiddenAt_succ,
      show (0 : Fin 1).castSucc = 0 from rfl, hhid0, CanonicalResNetArch.toResNetArch_skipParam,
      CanonicalResNetArch.toResNetArch_resParam, CanonicalResNetArch.toResNetArch_resFunc_params]
    change (0 : ℝ) • 0 + (1 : ℝ) • _ = 0
    rw [zero_smul, zero_add, one_smul]
    ext i
    simp [cnet2DAugmentedCrit, canonicalResNet2D, CanonicalLayer.eval_apply,
      CanonicalLayer.preAct_def]
  have hchain : cnet2DAugmentedCrit.toResNetArch.hiddenChainJacobian 0 = 1 := by
    rw [ResNetArch.hiddenChainJacobian_def, show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl,
      ResNetArch.hiddenChainJacobianUpTo_succ, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      ResNetArch.hiddenChainJacobianUpTo_zero, Matrix.mul_one, hhid0,
      ResNetArch.layerStepJacobian_def, jacobianMatrix_canonicalResNet_resFunc hreg 0 0]
    simp only [cnet2DAugmentedCrit, CanonicalResNetArch.toResNetArch_skipParam,
      CanonicalResNetArch.toResNetArch_resParam, canonicalResNet2D_skipParam,
      canonicalResNet2D_resParam, canonicalResNet2D_interDim, canonicalResNet2D_act,
      canonicalResNet2D_layerParams, CanonicalLayer.preAct_def, Matrix.mulVec_zero, zero_add,
      Pi.zero_apply, deriv_tanh, Real.cosh_zero, one_pow, div_one, zero_smul, one_smul]
    change (1 * Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ))) * 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hdiag3 : Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag3]
    refine Eq.trans ?_ (by simp : (1 : Matrix (Fin 3) (Fin 3) ℝ) * 1 * 1 = 1)
    rfl
  have hA : jacobianMatrix cnet2DAugmentedCrit.toResNetArch.outputMap 0 =
      (1 / 4 : ℝ) • (!![-1, -1, 1] : Matrix (Fin 1) (Fin 3) ℝ) := by
    rw [CanonicalResNetArch.toResNetArch_outputMap]
    rw [show cnet2DAugmentedCrit.outputMap =
        (CanonicalLayer.mk !![-1, -1, 1] 1 0 0).eval Real.sigmoid from
      canonicalResNet2D_outputMap_eq _ _ _ _ _ _ _ _]
    rw [(CanonicalLayer.mk !![-1, -1, 1] (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).jacobianMatrix_eval
      (contDiff_sigmoid.of_le le_top) 0]
    have hd0 : deriv Real.sigmoid 0 = (1 / 4 : ℝ) := by
      rw [congr_fun Real.deriv_sigmoid 0, Real.sigmoid_zero]; norm_num
    ext i j
    fin_cases i
    fin_cases j <;> simp [hd0]
  have hB : jacobianMatrix cnet2DAugmentedCrit.toResNetArch.inputMap 0 =
      (!![1, 0; 0, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) := by
    rw [CanonicalResNetArch.toResNetArch_inputMap]
    rw [show cnet2DAugmentedCrit.inputMap =
        (CanonicalLayer.mk !![1, 0; 0, 1; 1, 1] 1 0 0).eval Real.tanh from
      canonicalResNet2D_inputMap_eq _ _ _ _ _ _ _ _]
    rw [(CanonicalLayer.mk !![1, 0; 0, 1; 1, 1]
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0).jacobianMatrix_eval contDiff_tanh 0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [deriv_tanh]
  rw [hhid1, hchain, Matrix.mul_one, hA, hB, Matrix.smul_mul]
  have hzero : (!![-1, -1, 1] : Matrix (Fin 1) (Fin 3) ℝ) *
      (!![1, 0; 0, 1; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ) = 0 := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hzero, smul_zero, Matrix.transpose_zero, Matrix.zero_mulVec]

/-- Joint 2D non-vacuity of the architectural classes and universal-approximation impossibility
corollaries across all four non-augmented regimes (`0 < α ≪ 1` canonical ResNet, Neural ODE, MLP,
and `α ≫ 1` canonical ResNet), alongside inhabitedness of `augmentedCanonicalResnetClass`. -/
theorem nonAugmented2D_not_hasUniversalApprox (k : ℕ) :
    let X : Set (Fin 2 → ℝ) := Metric.ball 0 (5 / 2)
    cnet2DNode.eval ∈ nonAugmentedCanonicalResnetClass 1 1 (1 / 10) 2 1 ∧
      node2D.eval ∈ nonAugmentedNodeClass 1 2 X 1 ∧
      mlp2D.eval ∈ nonAugmentedMlpClass 1 1 2 1 ∧
      cnet2DAlphaLarge.eval ∈ nonAugmentedCanonicalResnetClass 1 (1 / 10) 10 2 1 ∧
      cnet2DAugmentedCrit.eval ∈ augmentedCanonicalResnetClass 1 0 1 2 1 ∧
      ¬ HasUniversalApprox k X {cnet2DNode.eval} ∧
      ¬ HasUniversalApprox k X {node2D.eval} ∧
      ¬ HasUniversalApprox k X {mlp2D.eval} ∧
      ¬ HasUniversalApprox k X {cnet2DAlphaLarge.eval} := by
  intro X
  have hX_open : IsOpen X := Metric.isOpen_ball
  have hX_ne : X.Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨hwf_sm, hna_sm, hIO_sm, hact_sm, hW_sm, hα_sm, _⟩ := cnet2DNode_no_critical_points
  obtain ⟨hwp_nd, hna_nd, hIO_nd, _, _⟩ := node2D_no_critical_points_and_euler_error 1 one_pos
  obtain ⟨hwf_mlp, hna_mlp, hact_mlp, hW_mlp, _⟩ := mlp2D_no_critical_points
  obtain ⟨hwf_lg, hna_lg, hIO_lg, hk_lg, hW_lg, hα_lg, _⟩ := cnet2DAlphaLarge_no_critical_points
  obtain ⟨hreg_aug, ha_aug, _, _, _⟩ := cnet2DAugmentedCrit_has_critical_point
  refine ⟨⟨2, 20, cnet2DNode, by norm_num, hna_sm, rfl, rfl, hwf_sm.2.2.2, rfl⟩,
    ⟨2, 12, node2D, hna_nd, rfl, hwp_nd, rfl⟩,
    ⟨1, mlp2D, hna_mlp, rfl, hwf_mlp.2, rfl⟩,
    ⟨2, 1, cnet2DAlphaLarge, by norm_num, hna_lg, rfl, rfl, hwf_lg.2.2.2, rfl⟩,
    ⟨3, 1, cnet2DAugmentedCrit, by norm_num, ha_aug, rfl, rfl, hreg_aug, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact not_hasUniversalApprox_canonicalResnet_alpha_small k hX_open hX_ne
      fun Φ hΦ ↦ ⟨2, 20, cnet2DNode, 1, 1, hwf_sm, hIO_sm, hact_sm, one_pos, hW_sm, hα_sm, hΦ⟩
  · exact not_hasUniversalApprox_nonAugmentedNode k hX_open hX_ne
      fun Φ hΦ ↦ ⟨2, 12, node2D, hwp_nd, hIO_nd, hΦ⟩
  · exact not_hasUniversalApprox_nonAugmentedMlp k hX_open hX_ne
      fun Φ hΦ ↦ ⟨1, mlp2D, hwf_mlp, hna_mlp, hact_mlp, hW_mlp, hΦ⟩
  · exact not_hasUniversalApprox_canonicalResnet_alpha_large k hX_open hX_ne
      fun Φ hΦ ↦ ⟨2, 1, cnet2DAlphaLarge, 1 / 4, 1, hwf_lg, hIO_lg, by norm_num, one_pos,
        hk_lg, hW_lg, hα_lg, hΦ⟩

/-! ### Erratum 3 Counterexample: Corollary 3.8 Printed Bound vs. Repaired Bound -/

/-- Canonical parameter tuple `θ₀ = (10, 1, 0, 0)` for the explicit Euler error counterexample. -/
noncomputable def erratumCorTheta0 : CanonicalLayer 1 1 1 :=
  CanonicalLayer.mk !![10] !![1] 0 0

/-- Autonomous vector field `(t, h) ↦ erratumCorTheta0.eval Real.tanh h` for `erratumCorNode`. -/
noncomputable def erratumCorFlowField : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ h ↦ erratumCorTheta0.eval Real.tanh h

/-- Concrete 1D autonomous `NeuralODEArch 1 1 1 4` with `T = 1 / 50`, `σ = Real.tanh`,
`W = !![10]`, `W̃ = !![1]`, `b = b̃ = 0`, and `inputMap = outputMap = id`. -/
noncomputable def erratumCorNode : NeuralODEArch 1 1 1 4 where
  timeHorizon := 1 / 50
  inputMap := id
  outputMap := id
  vecField h v := (CanonicalLayer.unflatten (a := 1) (m := 1) (c := 1) v).eval Real.tanh h
  paramCurve _ := erratumCorTheta0.flatten
  flowAt a := ODE.nonautFlow erratumCorFlowField 0 (1 / 50) 0 a

private lemma erratumCor_exp_one_fifth_lt : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
  have hpow : Real.exp (1 / 5 : ℝ) ^ 5 < (5 / 4 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_three.trans (by norm_num)
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 5) hpow

private lemma erratumCor_exp_seven_tenths_lt : Real.exp (7 / 10 : ℝ) < 17 / 8 := by
  have h1 : Real.exp (7 / 10 : ℝ) ≤ Real.exp (3 / 4 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hpow : Real.exp (3 / 4 : ℝ) ^ 4 < (17 / 8 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he3]
    have hlt : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 3 < (17 / 8 : ℝ) ^ 4 by norm_num]
  have hlt34 : Real.exp (3 / 4 : ℝ) < 17 / 8 := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 4) hpow
  exact h1.trans_lt hlt34

private lemma erratumCor_cosh_bound {y : ℝ} (hy0 : 0 ≤ y) (hy7 : y ≤ 7 / 10) :
    Real.cosh y < 369 / 272 := by
  have hmono : Real.cosh y ≤ Real.cosh (7 / 10) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hy0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    exact hy7
  have hexp_pos : Real.exp (7 / 10 : ℝ) < 17 / 8 := erratumCor_exp_seven_tenths_lt
  have hexp_neg : Real.exp (-(7 / 10 : ℝ)) ≤ 10 / 17 := by
    rw [Real.exp_neg]
    have hadd : (17 / 10 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (7 / 10 : ℝ)]
    have hinv := (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hadd
    linarith [show (17 / 10 : ℝ)⁻¹ = 10 / 17 by norm_num]
  have hcosh7 : Real.cosh (7 / 10) < 369 / 272 := by
    rw [Real.cosh_eq]
    linarith
  exact hmono.trans_lt hcosh7

private lemma erratumCor_tanh_half_gt : (46 / 100 : ℝ) < Real.tanh (1 / 2) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := (by norm_num : (2.718 : ℝ) < 2.7182818283).trans
    Real.exp_one_gt_d9
  have heq : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    field_simp
    have h1' : (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) * Real.exp (1 / 2 : ℝ) =
        Real.exp 1 - 1 := by
      linarith [hmul, hsq]
    have h2' : (Real.exp (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ))) * Real.exp (1 / 2 : ℝ) =
        Real.exp 1 + 1 := by
      linarith [hmul, hsq]
    nlinarith
  rw [heq, lt_div_iff₀ (by positivity)]
  linarith

private lemma erratumCor_second_deriv_ge {y : ℝ} (hy_lo : 1 / 2 ≤ y) (hy_hi : y ≤ 7 / 10) :
    (2 : ℝ) ≤ 10 * (1 / Real.cosh y ^ 2) * Real.tanh y := by
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hcosh_lt : Real.cosh y < 369 / 272 := erratumCor_cosh_bound (by linarith) hy_hi
  have hcosh_sq : Real.cosh y ^ 2 < (369 / 272 : ℝ) ^ 2 := by nlinarith
  have hsech : (272 / 369 : ℝ) ^ 2 ≤ 1 / Real.cosh y ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hcosh_pos)]
    have : (272 / 369 : ℝ) ^ 2 * (369 / 272 : ℝ) ^ 2 = 1 := by norm_num
    nlinarith
  have htanh : (46 / 100 : ℝ) ≤ Real.tanh y :=
    erratumCor_tanh_half_gt.le.trans (strictMono_tanh.monotone hy_lo)
  have h1 : 10 * (272 / 369 : ℝ) ^ 2 * (46 / 100 : ℝ) ≤
      10 * (1 / Real.cosh y ^ 2) * Real.tanh y := by
    have hp1 : 0 ≤ (10 : ℝ) * (272 / 369 : ℝ) ^ 2 := by positivity
    have hp2 : 0 ≤ Real.tanh y := by linarith
    nlinarith
  linarith [show (2 : ℝ) ≤ 10 * (272 / 369 : ℝ) ^ 2 * (46 / 100 : ℝ) by norm_num]

/-- Compile-time verified counterexample showing that the extra `1 / ω_∞` factor renders the
corresponding explicit Euler error bound invalid (while confirming
`cor_node_resnet_error_repaired`) on the 1D canonical neural ODE `erratumCorNode` with
`X = {fun _ ↦ 1 / 20}` and `L = 1`. -/
theorem erratum_cor_node_resnet_error_counterexample :
    let X : Set (Fin 1 → ℝ) := {fun _ ↦ 1 / 20}
    erratumCorNode.IsWellPosedOn 1 X ∧
      0 < erratumCorNode.timeHorizon ∧
      0 < (1 : ℕ) ∧
      erratumCorNode.vecField =
        (fun h v ↦ (CanonicalLayer.unflatten (a := 1) (m := 1) (c := 1) v).eval Real.tanh h) ∧
      (∀ t ∈ Set.Icc 0 erratumCorNode.timeHorizon,
        erratumCorNode.paramCurve t = erratumCorTheta0.flatten) ∧
      ContDiff ℝ 1 Real.tanh ∧
      IsActBounded (fun _ : Unit ↦ Real.tanh) 1 ∧
      IsActLipschitz (fun _ : Unit ↦ Real.tanh) 1 ∧
      erratumCorTheta0.BoundedInf 10 1 0 0 ∧
      (0 : ℝ) < 1 * 1 * 10 ∧
      (0 : ℝ) ≤ 1 ∧
      LipschitzWith (1 : ℝ).toNNReal erratumCorNode.outputMap ∧
      ((1 * ((1 * 1 + 0) * (erratumCorNode.timeHorizon / (1 : ℕ)) / (2 * 10)) *
        (Real.exp (1 * 1 * 10 * erratumCorNode.timeHorizon) - 1) : ℝ) : EReal) <
        supNormOn X (fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x) ∧
      supNormOn X (fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x) ≤
        ((1 * ((1 * 1 + 0) * (erratumCorNode.timeHorizon / (1 : ℕ)) / 2) *
          (Real.exp (1 * 1 * 10 * erratumCorNode.timeHorizon) - 1) : ℝ) : EReal) := by
  intro X
  have hθ0_bdd : erratumCorTheta0.BoundedInf 10 1 0 0 := by
    rw [CanonicalLayer.boundedInf_def]
    refine ⟨by norm_num, zero_le_one, le_rfl, le_rfl, ?_, ?_, by simp [erratumCorTheta0],
      by simp [erratumCorTheta0]⟩
    · change matInfNorm (!![10] : Matrix (Fin 1) (Fin 1) ℝ) ≤ 10
      rw [matInfNorm_scalar]; norm_num
    · change matInfNorm (!![1] : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1
      rw [matInfNorm_scalar]; norm_num
  have hF_cont : ContinuousOn (Function.uncurry erratumCorFlowField)
      (Set.Icc 0 (1 / 50) ×ˢ Set.univ) :=
    (erratumCorTheta0.contDiff_eval (k := (1 : WithTop ℕ∞)) contDiff_tanh).continuous.comp
      continuous_snd |>.continuousOn
  have hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 50), ∀ h₁ h₂ : Fin 1 → ℝ,
      ‖erratumCorFlowField t h₁ - erratumCorFlowField t h₂‖ ≤ 10 * ‖h₁ - h₂‖ :=
    fun _ _ h₁ h₂ ↦ by
      simpa [erratumCorFlowField] using
        canonicalLayer_eval_lipschitz erratumCorTheta0 tanh_assumptions.1 hθ0_bdd h₁ h₂
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 50) := ⟨le_rfl, by norm_num⟩
  have hmix : IsContDiffMixed 1 0 erratumCorNode.vecField :=
    isContDiffMixed_canonicalLayer_unflatten_eval (a := 1) (m := 1) (c := 1)
      (contDiff_tanh : ContDiff ℝ 1 Real.tanh)
  have hwp_all : ∀ Y : Set (Fin 1 → ℝ), erratumCorNode.IsWellPosedOn 1 Y := fun Y ↦ by
    rw [NeuralODEArch.isWellPosedOn_def]
    refine ⟨le_rfl, one_pos, by norm_num [erratumCorNode], contDiff_id, contDiff_id,
      continuousOn_const, hmix,
      fun a _ ↦ ⟨ODE.continuousOn_nonautFlow ht0 hF_cont hF_lip a,
        ODE.nonautFlow_init erratumCorFlowField ht0 a, fun t ht ↦ ?_⟩⟩
    have hd := ODE.hasDerivAt_nonautFlow ht0 hF_cont hF_lip a ht
    simpa [erratumCorNode, erratumCorFlowField, CanonicalLayer.unflatten_flatten] using hd
  have hwpX := hwp_all X
  have hout_lip : LipschitzWith (1 : ℝ).toNNReal erratumCorNode.outputMap := by
    simpa [erratumCorNode] using LipschitzWith.id
  have hrepaired := cor_node_resnet_error_repaired hwpX (by norm_num [erratumCorNode]) one_pos
    (θ₀ := erratumCorTheta0) rfl (fun _ _ ↦ rfl) contDiff_tanh tanh_assumptions.2.1
    tanh_assumptions.1 hθ0_bdd (by norm_num) zero_le_one hout_lip
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 20
  let u : ℝ → ℝ := fun t ↦ erratumCorNode.flowAt x₀ t 0
  have hu_cont : ContinuousOn u (Set.Icc 0 (1 / 50)) :=
    (continuous_apply 0).comp_continuousOn (ODE.continuousOn_nonautFlow ht0 hF_cont hF_lip x₀)
  have hu0 : u 0 = 1 / 20 := by
    dsimp only [u, erratumCorNode]
    rw [ODE.nonautFlow_init erratumCorFlowField ht0 x₀]
  have hu_deriv_within : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 50),
      HasDerivWithinAt u (Real.tanh (10 * u t)) (Set.Icc 0 (1 / 50)) t := by
    intro t ht
    have hd := ODE.hasDerivWithinAt_nonautFlow ht0 hF_cont hF_lip x₀ ht
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivWithinAt t hd
    have hval : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
        (erratumCorFlowField t (ODE.nonautFlow erratumCorFlowField 0 (1 / 50) 0 x₀ t)) =
        Real.tanh (10 * u t) := by
      simp [u, erratumCorNode, erratumCorFlowField, erratumCorTheta0,
        CanonicalLayer.eval_apply, CanonicalLayer.preAct_def, Matrix.mulVec, dotProduct]
    rw [hval] at hp
    exact hp
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50), HasDerivAt u (Real.tanh (10 * u t)) t :=
    fun t ht ↦ (hu_deriv_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hu_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 50), 1 / 20 ≤ u t ∧ u t ≤ 7 / 100 := by
    have hcrude : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 50), 3 / 100 ≤ u t ∧ u t ≤ 7 / 100 := by
      intro t ht
      have heq := ODE.nonautFlow_eq_integral ht0 hF_cont hF_lip x₀ ht
      have heq0 := congr_fun heq 0
      have hu_int : u t = 1 / 20 + ∫ s in (0 : ℝ)..t, Real.tanh (10 * u s) := by
        have hcomp : (fun s ↦ erratumCorFlowField s
            (ODE.nonautFlow erratumCorFlowField 0 (1 / 50) 0 x₀ s)) =
            fun s ↦ fun _ : Fin 1 ↦ Real.tanh (10 * u s) := by
          ext s i
          obtain rfl : i = 0 := Subsingleton.elim i 0
          simp [u, erratumCorNode, erratumCorFlowField, erratumCorTheta0,
            CanonicalLayer.eval_apply, CanonicalLayer.preAct_def, Matrix.mulVec, dotProduct]
        rw [hcomp] at heq0
        have hint_pi :
            (∫ s in (0 : ℝ)..t, (fun _ : Fin 1 ↦ Real.tanh (10 * u s))) 0 =
              ∫ s in (0 : ℝ)..t, Real.tanh (10 * u s) := by
          have hint_c : ContinuousOn (fun s ↦ Real.tanh (10 * u s)) (Set.Icc 0 (1 / 50)) :=
            (contDiff_tanh (k := (1 : WithTop ℕ∞))).continuous.comp_continuousOn
              (continuousOn_const.mul hu_cont)
          have hint_i : IntervalIntegrable (fun s ↦ fun _ : Fin 1 ↦ Real.tanh (10 * u s))
              MeasureTheory.volume 0 t :=
            ((continuousOn_pi.mpr fun _ ↦ hint_c).mono
              (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
          exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
            |>.intervalIntegral_comp_comm hint_i).symm
        rw [Pi.add_apply, hint_pi] at heq0
        exact heq0
      have hint_le : |∫ s in (0 : ℝ)..t, Real.tanh (10 * u s)| ≤ t := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t)
          (μ := MeasureTheory.volume) (f := fun s ↦ Real.tanh (10 * u s))
          (g := fun _ ↦ (1 : ℝ)) ht.1
          (Filter.Eventually.of_forall fun s _ ↦ by
            rw [Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one _).le)
          (Continuous.intervalIntegrable continuous_const _ _)
        simpa [Real.norm_eq_abs] using hle
      have habs := abs_le.mp hint_le
      constructor <;> linarith [ht.2]
    have humono : MonotoneOn u (Set.Icc 0 (1 / 50)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ Real.tanh (10 * u t))
        (convex_Icc 0 (1 / 50)) hu_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact (hu_deriv t ht).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have hpos : 0 < 10 * u t := by linarith [(hcrude t (Ioo_subset_Icc_self ht)).1]
        exact (strictMono_tanh hpos).le.trans_eq' (by simp)
    intro t ht
    refine ⟨?_, (hcrude t ht).2⟩
    rw [← hu0]
    exact humono ⟨le_rfl, by norm_num⟩ ht ht.1
  let g : ℝ → ℝ := fun t ↦ Real.tanh (10 * u t)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 50)) :=
    (contDiff_tanh (k := (1 : WithTop ℕ∞))).continuous.comp_continuousOn
      (continuousOn_const.mul hu_cont)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 50),
      HasDerivAt g (10 * (1 / Real.cosh (10 * u t) ^ 2) * Real.tanh (10 * u t)) t := by
    intro t ht
    have h1 := (hasDerivAt_tanh (10 * u t)).comp t ((hu_deriv t ht).const_mul 10)
    rw [show (10 : ℝ) * (1 / Real.cosh (10 * u t) ^ 2) * Real.tanh (10 * u t) =
        1 / Real.cosh (10 * u t) ^ 2 * (10 * Real.tanh (10 * u t)) by ring]
    exact h1
  have hpsi_mono : MonotoneOn (fun t ↦ g t - 2 * t) (Set.Icc 0 (1 / 50)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 10 * (1 / Real.cosh (10 * u t) ^ 2) * Real.tanh (10 * u t) - 2)
      (convex_Icc 0 (1 / 50))
      (hg_cont.sub (continuousOn_const.mul continuousOn_id)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact ((hg_deriv t ht).fun_sub h2).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hb := hu_bounds t (Ioo_subset_Icc_self ht)
      have h2 := erratumCor_second_deriv_ge (y := 10 * u t) (by linarith) (by linarith)
      linarith
  have hphi_mono : MonotoneOn (fun t ↦ u t - u 0 - t * g 0 - t ^ 2) (Set.Icc 0 (1 / 50)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ g t - g 0 - 2 * t)
      (convex_Icc 0 (1 / 50))
      (((hu_cont.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)).sub
        (continuousOn_id.pow 2)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        have h := (hasDerivAt_id' t).fun_pow 2
        convert h using 1
        ring
      have hlin : HasDerivAt (fun s : ℝ ↦ s * g 0) (g 0) t := by
        simpa using (hasDerivAt_id' t).mul_const (g 0)
      have h1 : HasDerivAt (fun s ↦ u s - u 0 - s * g 0 - s ^ 2) (g t - g 0 - 2 * t) t :=
        (((hu_deriv t ht).sub_const (u 0)).fun_sub hlin).fun_sub hsq
      exact h1.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hle := hpsi_mono ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self ht) ht.1.le
      dsimp only at hle
      linarith
  have herr_ge : (1 / 2500 : ℝ) ≤ u (1 / 50) - (u 0 + (1 / 50) * g 0) := by
    have h0T := hphi_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only at h0T
    norm_num at h0T
    linarith
  have heuler : (eulerDiscretize erratumCorNode 1).eval x₀ 0 = u 0 + (1 / 50) * g 0 := by
    rw [ResNetArch.eval_def, show Fin.last 1 = (0 : Fin 1).succ from rfl,
      ResNetArch.hiddenAt_succ, show (0 : Fin 1).castSucc = 0 from rfl,
      ResNetArch.hiddenAt_zero, eulerDiscretize_outputMap, eulerDiscretize_inputMap,
      eulerDiscretize_skipParam, eulerDiscretize_resParam, eulerDiscretize_resFunc,
      eulerDiscretize_params]
    simp only [erratumCorNode, id_eq, Nat.cast_one, div_one, CanonicalLayer.unflatten_flatten,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, CanonicalLayer.eval_apply,
      CanonicalLayer.preAct_def, erratumCorTheta0, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply, add_zero,
      NeuralNetwork.multidimAct_apply, hu0, g, x₀]
  have hnorm_ge : (1 / 2500 : ℝ) ≤
      ‖(eulerDiscretize erratumCorNode 1).eval x₀ - erratumCorNode.eval x₀‖ := by
    have hc :=
      norm_le_pi_norm ((eulerDiscretize erratumCorNode 1).eval x₀ - erratumCorNode.eval x₀) 0
    have hev : ((eulerDiscretize erratumCorNode 1).eval x₀ - erratumCorNode.eval x₀) 0 =
        (u 0 + (1 / 50) * g 0) - u (1 / 50) := by
      rw [Pi.sub_apply, heuler, NeuralODEArch.eval_def]
      rfl
    rw [hev, Real.norm_eq_abs] at hc
    linarith [(abs_nonneg (u 0 + (1 / 50) * g 0 - u (1 / 50))),
      neg_le_abs (u 0 + (1 / 50) * g 0 - u (1 / 50))]
  have hsup_ge : ((1 / 2500 : ℝ) : EReal) ≤
      supNormOn X (fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x) :=
    (EReal.coe_le_coe_iff.mpr hnorm_ge).trans
      (norm_le_supNormOn (D := X)
        (f := fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x)
        (Set.mem_singleton x₀))
  have hprinted_lt :
      1 * ((1 * 1 + 0) * (erratumCorNode.timeHorizon / (1 : ℕ)) / (2 * 10)) *
        (Real.exp (1 * 1 * 10 * erratumCorNode.timeHorizon) - 1) < (1 / 2500 : ℝ) := by
    have hT : erratumCorNode.timeHorizon = 1 / 50 := rfl
    rw [hT]
    have hexp : Real.exp (1 * 1 * 10 * (1 / 50 : ℝ)) < 5 / 4 := by
      norm_num
      exact erratumCor_exp_one_fifth_lt
    linarith
  exact ⟨hwpX, by norm_num [erratumCorNode], one_pos, rfl, fun _ _ ↦ rfl, contDiff_tanh,
    tanh_assumptions.2.1, tanh_assumptions.1, hθ0_bdd, by norm_num, zero_le_one, hout_lip,
    (EReal.coe_lt_coe_iff.mpr hprinted_lt).trans_le hsup_ge, hrepaired⟩

/-- Open-domain companion to `erratum_cor_node_resnet_error_counterexample` on
`X = Metric.ball (fun _ ↦ 1 / 20) (1 / 100)`, showing the un-repaired `1 / ω_∞` Euler error
bound fails on an open domain as well. -/
theorem erratum_cor_node_resnet_error_counterexample_open :
    let X : Set (Fin 1 → ℝ) := Metric.ball (fun _ ↦ 1 / 20) (1 / 100)
    IsOpen X ∧
      erratumCorNode.IsWellPosedOn 1 X ∧
      ((1 * ((1 * 1 + 0) * (erratumCorNode.timeHorizon / (1 : ℕ)) / (2 * 10)) *
        (Real.exp (1 * 1 * 10 * erratumCorNode.timeHorizon) - 1) : ℝ) : EReal) <
        supNormOn X (fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x) ∧
      supNormOn X (fun x ↦ (eulerDiscretize erratumCorNode 1).eval x - erratumCorNode.eval x) ≤
        ((1 * ((1 * 1 + 0) * (erratumCorNode.timeHorizon / (1 : ℕ)) / 2) *
          (Real.exp (1 * 1 * 10 * erratumCorNode.timeHorizon) - 1) : ℝ) : EReal) := by
  intro X
  have hmain := erratum_cor_node_resnet_error_counterexample
  have hF_cont : ContinuousOn (Function.uncurry erratumCorFlowField)
      (Set.Icc 0 (1 / 50) ×ˢ Set.univ) :=
    (erratumCorTheta0.contDiff_eval (k := (1 : WithTop ℕ∞)) contDiff_tanh).continuous.comp
      continuous_snd |>.continuousOn
  have hθ0_bdd := hmain.2.2.2.2.2.2.2.2.1
  have hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 50), ∀ h₁ h₂ : Fin 1 → ℝ,
      ‖erratumCorFlowField t h₁ - erratumCorFlowField t h₂‖ ≤ 10 * ‖h₁ - h₂‖ :=
    fun _ _ h₁ h₂ ↦ by
      simpa [erratumCorFlowField] using
        canonicalLayer_eval_lipschitz erratumCorTheta0 tanh_assumptions.1 hθ0_bdd h₁ h₂
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 50) := ⟨le_rfl, by norm_num⟩
  have hmix : IsContDiffMixed 1 0 erratumCorNode.vecField :=
    isContDiffMixed_canonicalLayer_unflatten_eval (a := 1) (m := 1) (c := 1)
      (contDiff_tanh : ContDiff ℝ 1 Real.tanh)
  have hwp : erratumCorNode.IsWellPosedOn 1 X := by
    rw [NeuralODEArch.isWellPosedOn_def]
    refine ⟨le_rfl, one_pos, by norm_num [erratumCorNode], contDiff_id, contDiff_id,
      continuousOn_const, hmix,
      fun a _ ↦ ⟨ODE.continuousOn_nonautFlow ht0 hF_cont hF_lip a,
        ODE.nonautFlow_init erratumCorFlowField ht0 a, fun t ht ↦ ?_⟩⟩
    have hd := ODE.hasDerivAt_nonautFlow ht0 hF_cont hF_lip a ht
    simpa [erratumCorNode, erratumCorFlowField, CanonicalLayer.unflatten_flatten] using hd
  have hsub : ({fun _ : Fin 1 ↦ (1 / 20 : ℝ)} : Set (Fin 1 → ℝ)) ⊆ X :=
    Set.singleton_subset_iff.mpr (Metric.mem_ball_self (by norm_num))
  have hlt := hmain.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_le (supNormOn_mono hsub _)
  have hrep := cor_node_resnet_error_repaired hwp hmain.2.1 hmain.2.2.1
    hmain.2.2.2.1 hmain.2.2.2.2.1 hmain.2.2.2.2.2.1 hmain.2.2.2.2.2.2.1
    hmain.2.2.2.2.2.2.2.1 hθ0_bdd hmain.2.2.2.2.2.2.2.2.2.1 hmain.2.2.2.2.2.2.2.2.2.2.1
    hmain.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨Metric.isOpen_ball, hwp, hlt, hrep⟩

end Papers.arxiv_2603_28591
