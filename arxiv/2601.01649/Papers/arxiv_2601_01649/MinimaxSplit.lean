module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2601_01649.ConvexTools
public import Papers.arxiv_2601_01649.MinimaxDefs
public import Papers.arxiv_2601_01649.ProbabilityTools
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Convex.Strong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Minimax Structural Properties, Yan Lemmas, and Lemma 1 Split

This module establishes the structural smoothness, strong-convexity, and weak-convexity
consequences of `MinimaxAssumptions` (Assumption 1, `main.tex:784-796`), proves Auxiliary Lemmas
`lem:Yan1` (`main.tex:1275-1294`) and `lem:Yan5` (`main.tex:1297-1305`) from Yan et al. (2020)
under standard Lean axioms, and proves Lemma 1 (`lem:minimax_one_stage` /
`lem:codaplus_one_state_split`, `main.tex:842-859, 1308-1449`).
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace

section DerivedProperties

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Group size is positive (`G₀ ≥ 1`) under `MinimaxAssumptions`. -/
theorem MinimaxAssumptions.hG0 {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) : 1 ≤ P.G₀ :=
  le_trans hA.hM1 hA.hMG

/-- Each sample objective is `ℓ`-smooth in `v`. -/
theorem MinimaxAssumptions.sampleObj_isSmooth_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (k : Fin P.K) (m : Fin P.G₀) (α : ℝ) (z : Z) :
    IsSmooth ℓ (fun v => P.sampleObj k m v α z) := by
  refine isSmooth_mk (hA.sample_diff_v k m α z) (LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hsq := hA.sample_gradV_lip k m z v₁ v₂ α α
  rw [sub_self, zero_pow two_ne_zero, add_zero] at hsq
  have h1 : ‖P.sampleGradV k m v₁ α z - P.sampleGradV k m v₂ α z‖ ^ 2 ≤
      ((ℓ : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
    simpa only [mul_pow] using hsq
  have h2 := sq_le_sq.mp h1
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg ℓ.coe_nonneg (norm_nonneg _)),
    P.sampleGradV_eq, P.sampleGradV_eq] at h2
  exact h2

/-- Each sample objective is `ℓ`-smooth in `α`. -/
theorem MinimaxAssumptions.sampleObj_isSmooth_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) (z : Z) :
    IsSmooth ℓ (fun α => P.sampleObj k m v α z) := by
  refine isSmooth_mk (hA.sample_diff_alpha k m v z) (LipschitzWith.of_dist_le_mul fun α₁ α₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq := hA.sample_gradAlpha_lip k m z v v α₁ α₂
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  have h1 : |P.sampleGradAlpha k m v α₁ z - P.sampleGradAlpha k m v α₂ z| ^ 2 ≤
      ((ℓ : ℝ) * |α₁ - α₂|) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs]
    exact hsq
  have h2 := sq_le_sq.mp h1
  rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg ℓ.coe_nonneg (abs_nonneg _)),
    P.sampleGradAlpha_eq, P.sampleGradAlpha_eq] at h2
  exact h2

/-- Stage sample primal gradient `∇_v F^s_{k,m}` is jointly `(3ℓ)`-Lipschitz in `(v, α)`. -/
theorem MinimaxAssumptions.stageSampleGradV_lip {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (k : Fin P.K) (m : Fin P.G₀) (z : Z) (v₁ v₂ : V) (α₁ α₂ : ℝ) :
    ‖P.stageSampleGradV center (2 * (ℓ : ℝ)) k m v₁ α₁ z -
      P.stageSampleGradV center (2 * (ℓ : ℝ)) k m v₂ α₂ z‖ ^ 2 ≤
      9 * (ℓ : ℝ) ^ 2 * (‖v₁ - v₂‖ ^ 2 + (α₁ - α₂) ^ 2) := by
  rw [P.stageSampleGradV_eq center (2 * (ℓ : ℝ)) k m v₁ α₁ z (hA.sample_diff_v k m α₁ z),
    P.stageSampleGradV_eq center (2 * (ℓ : ℝ)) k m v₂ α₂ z (hA.sample_diff_v k m α₂ z)]
  have hdiff : (P.sampleGradV k m v₁ α₁ z + (2 * (ℓ : ℝ)) • (v₁ - center)) -
      (P.sampleGradV k m v₂ α₂ z + (2 * (ℓ : ℝ)) • (v₂ - center)) =
      (P.sampleGradV k m v₁ α₁ z - P.sampleGradV k m v₂ α₂ z) +
      (2 * (ℓ : ℝ)) • (v₁ - v₂) := by
    have hv : (2 * (ℓ : ℝ)) • (v₁ - center) - (2 * (ℓ : ℝ)) • (v₂ - center) =
        (2 * (ℓ : ℝ)) • (v₁ - v₂) := by
      rw [← smul_sub]
      congr 1
      abel
    calc (P.sampleGradV k m v₁ α₁ z + (2 * (ℓ : ℝ)) • (v₁ - center)) -
          (P.sampleGradV k m v₂ α₂ z + (2 * (ℓ : ℝ)) • (v₂ - center))
        = (P.sampleGradV k m v₁ α₁ z - P.sampleGradV k m v₂ α₂ z) +
          ((2 * (ℓ : ℝ)) • (v₁ - center) - (2 * (ℓ : ℝ)) • (v₂ - center)) := by abel
      _ = _ := by rw [hv]
  rw [hdiff]
  have hwt := norm_add_sq_le_weighted
    (P.sampleGradV k m v₁ α₁ z - P.sampleGradV k m v₂ α₂ z)
    ((2 * (ℓ : ℝ)) • (v₁ - v₂)) (by norm_num : (0 : ℝ) < 2)
  have hlip := hA.sample_gradV_lip k m z v₁ v₂ α₁ α₂
  have hsmul : ‖(2 * (ℓ : ℝ)) • (v₁ - v₂)‖ ^ 2 = 4 * (ℓ : ℝ) ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [hsmul] at hwt
  have hα : 0 ≤ (ℓ : ℝ) ^ 2 * (α₁ - α₂) ^ 2 := by positivity
  linarith

/-- Stage sample dual gradient `∇_α F^s_{k,m}` is jointly `ℓ`-Lipschitz in `(v, α)`. -/
theorem MinimaxAssumptions.stageSampleGradAlpha_lip {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (γ : ℝ) (k : Fin P.K) (m : Fin P.G₀) (z : Z) (v₁ v₂ : V) (α₁ α₂ : ℝ) :
    (P.stageSampleGradAlpha center γ k m v₁ α₁ z -
      P.stageSampleGradAlpha center γ k m v₂ α₂ z) ^ 2 ≤
      (ℓ : ℝ) ^ 2 * (‖v₁ - v₂‖ ^ 2 + (α₁ - α₂) ^ 2) := by
  rw [P.stageSampleGradAlpha_eq center γ k m v₁ α₁ z (hA.sample_diff_alpha k m v₁ z),
    P.stageSampleGradAlpha_eq center γ k m v₂ α₂ z (hA.sample_diff_alpha k m v₂ z)]
  exact hA.sample_gradAlpha_lip k m z v₁ v₂ α₁ α₂

/-- Each client objective is `ℓ`-smooth in `v`. -/
theorem MinimaxAssumptions.clientObj_isSmooth_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (k : Fin P.K) (m : Fin P.G₀) (α : ℝ) :
    IsSmooth ℓ (fun v => P.clientObj k m v α) := by
  have hd : ∀ v, HasGradientAt (fun u => P.clientObj k m u α)
      (pmfExpVec (P.localDist k m) (fun z => P.sampleGradV k m v α z)) v :=
    fun v => P.hasGradientAt_clientObj_v k m v α (fun z => hA.sample_diff_v k m α z)
  refine isSmooth_mk (fun v => (hd v).differentiableAt)
    (LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm, (hd v₁).gradient, (hd v₂).gradient, ← pmfExpVec_sub,
    pmfExpVec_eq_sum]
  calc ‖∑ z : Z, (P.localDist k m z).toReal •
          (P.sampleGradV k m v₁ α z - P.sampleGradV k m v₂ α z)‖
      ≤ ∑ z : Z, ‖(P.localDist k m z).toReal •
          (P.sampleGradV k m v₁ α z - P.sampleGradV k m v₂ α z)‖ := norm_sum_le _ _
    _ ≤ ∑ z : Z, (P.localDist k m z).toReal * ((ℓ : ℝ) * ‖v₁ - v₂‖) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, P.sampleGradV_eq,
          P.sampleGradV_eq]
        exact mul_le_mul_of_nonneg_left
          ((hA.sampleObj_isSmooth_v k m α z).norm_gradient_sub_le v₁ v₂) ENNReal.toReal_nonneg
    _ = (ℓ : ℝ) * ‖v₁ - v₂‖ := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- Each client objective is `ℓ`-smooth in `α`. -/
theorem MinimaxAssumptions.clientObj_isSmooth_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (k : Fin P.K) (m : Fin P.G₀) (v : V) :
    IsSmooth ℓ (fun α => P.clientObj k m v α) := by
  have hd : ∀ α, HasGradientAt (fun a => P.clientObj k m v a)
      (pmfExp (P.localDist k m) (fun z => P.sampleGradAlpha k m v α z)) α :=
    fun α => P.hasGradientAt_clientObj_alpha k m v α (fun z => hA.sample_diff_alpha k m v z)
  refine isSmooth_mk (fun α => (hd α).differentiableAt)
    (LipschitzWith.of_dist_le_mul fun α₁ α₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm, (hd α₁).gradient, (hd α₂).gradient, ← pmfExp_sub, pmfExp_eq_sum,
    Real.norm_eq_abs]
  calc |∑ z : Z, (P.localDist k m z).toReal *
          (P.sampleGradAlpha k m v α₁ z - P.sampleGradAlpha k m v α₂ z)|
      ≤ ∑ z : Z, |(P.localDist k m z).toReal *
          (P.sampleGradAlpha k m v α₁ z - P.sampleGradAlpha k m v α₂ z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Z, (P.localDist k m z).toReal * ((ℓ : ℝ) * |α₁ - α₂|) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, P.sampleGradAlpha_eq,
          P.sampleGradAlpha_eq]
        have h := (hA.sampleObj_isSmooth_alpha k m v z).norm_gradient_sub_le α₁ α₂
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
        exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg
    _ = (ℓ : ℝ) * |α₁ - α₂| := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- The global minimax objective `f(·, α)` is `ℓ`-smooth in `v`. -/
theorem MinimaxAssumptions.globalObj_isSmooth_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (α : ℝ) :
    IsSmooth ℓ (fun v => P.globalObj v α) := by
  have : Nonempty (Fin P.K) := ⟨⟨0, hA.hK⟩⟩
  have : Nonempty (Fin P.G₀) := ⟨⟨0, hA.hG0⟩⟩
  have hgrp : ∀ k : Fin P.K, IsSmooth ℓ (fun v => P.groupObj k v α) := fun k =>
    (isSmooth_avg fun m : Fin P.G₀ => hA.clientObj_isSmooth_v k m α).congr fun v => by
      rw [P.groupObj_eq, Fintype.card_fin]
  exact (isSmooth_avg hgrp).congr fun v => by rw [P.globalObj_eq, Fintype.card_fin]

/-- The global minimax objective `f(v, ·)` is `ℓ`-smooth in `α`. -/
theorem MinimaxAssumptions.globalObj_isSmooth_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (v : V) :
    IsSmooth ℓ (fun α => P.globalObj v α) := by
  have : Nonempty (Fin P.K) := ⟨⟨0, hA.hK⟩⟩
  have : Nonempty (Fin P.G₀) := ⟨⟨0, hA.hG0⟩⟩
  have hgrp : ∀ k : Fin P.K, IsSmooth ℓ (fun α => P.groupObj k v α) := fun k =>
    (isSmooth_avg fun m : Fin P.G₀ => hA.clientObj_isSmooth_alpha k m v).congr fun a => by
      rw [P.groupObj_eq, Fintype.card_fin]
  exact (isSmooth_avg hgrp).congr fun a => by rw [P.globalObj_eq, Fintype.card_fin]

/-- The stage-regularized objective `f^s(·, α)` with `γ = 2ℓ` is `(3ℓ)`-smooth in `v`. -/
theorem MinimaxAssumptions.stageGlobalObj_isSmooth_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (α : ℝ) :
    IsSmooth (3 * ℓ) (fun v => P.stageGlobalObj center (2 * (ℓ : ℝ)) v α) := by
  have h := (hA.globalObj_isSmooth_v α).add_prox (γ := 2 * ℓ) center
  have h3 : ℓ + 2 * ℓ = 3 * ℓ := by ring
  rw [h3] at h
  exact h.congr fun v => by rw [P.stageGlobalObj_eq, NNReal.coe_mul, NNReal.coe_ofNat]

/-- The stage-regularized objective `f^s(v, ·)` is `ℓ`-smooth in `α`. -/
theorem MinimaxAssumptions.stageGlobalObj_isSmooth_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (γ : ℝ) (v : V) :
    IsSmooth ℓ (fun α => P.stageGlobalObj center γ v α) := by
  have hf := hA.globalObj_isSmooth_alpha v
  have hgrad : ∀ α, HasGradientAt (fun a => P.stageGlobalObj center γ v a)
      (gradient (fun a => P.globalObj v a) α) α := fun α => by
    have hc : HasGradientAt (fun _ : ℝ => (γ / 2) * ‖v - center‖ ^ 2) 0 α := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hasFDerivAt_const _ _
    have hadd := hasGradientAt_add (hf.hasGradientAt α) hc
    rw [add_zero] at hadd
    exact hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a => P.stageGlobalObj_eq _ _ _ _)
  refine isSmooth_mk (fun α => (hgrad α).differentiableAt)
    (LipschitzWith.of_dist_le_mul fun α₁ α₂ => ?_)
  rw [dist_eq_norm, dist_eq_norm, (hgrad α₁).gradient, (hgrad α₂).gradient]
  exact hf.norm_gradient_sub_le α₁ α₂

/-- The stage-regularized objective `f^s(·, α)` with `γ = 2ℓ` is `ℓ`-strongly convex in `v`. -/
theorem MinimaxAssumptions.stageGlobalObj_strongConvex_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (α : ℝ) :
    StrongConvexOn Set.univ (ℓ : ℝ) (fun v => P.stageGlobalObj center (2 * (ℓ : ℝ)) v α) := by
  have h := (hA.globalObj_isSmooth_v α).strongConvexOn_prox center
  convert h using 1
  ext v
  rw [P.stageGlobalObj_eq]
  ring

/-- The stage-regularized objective `f^s(v, ·)` is `μ₂`-strongly concave in `α`. -/
theorem MinimaxAssumptions.stageGlobalObj_strongConcave_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (γ : ℝ) (v : V) :
    StrongConvexOn Set.univ μ₂ (fun α => -P.stageGlobalObj center γ v α) := by
  have h := hA.strongConcave_alpha v
  rw [strongConvexOn_iff_convex] at h ⊢
  have hrew : (fun α : ℝ => -P.stageGlobalObj center γ v α - μ₂ / 2 * ‖α‖ ^ 2) =
      (fun α : ℝ => -P.globalObj v α - μ₂ / 2 * ‖α‖ ^ 2) +
      (fun _ : ℝ => -((γ / 2) * ‖v - center‖ ^ 2)) := by
    ext α
    simp only [Pi.add_apply]
    rw [P.stageGlobalObj_eq]
    ring
  rw [hrew]
  exact h.add (convexOn_const _ convex_univ)

/-- Cross-Lipschitz bound in `α` for the global stage primal gradient:
`‖∇_v f^s(v, α₁) - ∇_v f^s(v, α₂)‖ ≤ ℓ |α₁ - α₂|`. -/
theorem MinimaxAssumptions.stageGlobalGradV_lip_alpha {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (γ : ℝ) (v : V) (α₁ α₂ : ℝ) :
    ‖P.stageGlobalGradV center γ v α₁ - P.stageGlobalGradV center γ v α₂‖ ≤
      (ℓ : ℝ) * |α₁ - α₂| := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hA.hG0
  rw [P.stageGlobalGradV_eq_avg center γ hA.hK hA.hG0 v α₁ (fun k m z => hA.sample_diff_v k m α₁ z),
    P.stageGlobalGradV_eq_avg center γ hA.hK hA.hG0 v α₂ (fun k m z => hA.sample_diff_v k m α₂ z),
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le)]
  have hgrp : ∀ k : Fin P.K,
      ‖P.stageGroupGradV center γ k v α₁ - P.stageGroupGradV center γ k v α₂‖ ≤
        (ℓ : ℝ) * |α₁ - α₂| := fun k => by
    rw [P.stageGroupGradV_eq_avg center γ hA.hG0 k v α₁ (fun m z => hA.sample_diff_v k m α₁ z),
      P.stageGroupGradV_eq_avg center γ hA.hG0 k v α₂ (fun m z => hA.sample_diff_v k m α₂ z),
      ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hGpos.le)]
    have hcl : ∀ m : Fin P.G₀,
        ‖P.stageClientGradV center γ k m v α₁ - P.stageClientGradV center γ k m v α₂‖ ≤
          (ℓ : ℝ) * |α₁ - α₂| := fun m => by
      rw [P.stageClientGradV_eq_pmfExpVec center γ k m v α₁ (fun z => hA.sample_diff_v k m α₁ z),
        P.stageClientGradV_eq_pmfExpVec center γ k m v α₂ (fun z => hA.sample_diff_v k m α₂ z),
        ← pmfExpVec_sub, pmfExpVec_eq_sum]
      calc ‖∑ z : Z, (P.localDist k m z).toReal •
              (P.stageSampleGradV center γ k m v α₁ z - P.stageSampleGradV center γ k m v α₂ z)‖
          ≤ ∑ z : Z, ‖(P.localDist k m z).toReal •
              (P.stageSampleGradV center γ k m v α₁ z -
                P.stageSampleGradV center γ k m v α₂ z)‖ := norm_sum_le _ _
        _ ≤ ∑ z : Z, (P.localDist k m z).toReal * ((ℓ : ℝ) * |α₁ - α₂|) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
              P.stageSampleGradV_eq center γ k m v α₁ z (hA.sample_diff_v k m α₁ z),
              P.stageSampleGradV_eq center γ k m v α₂ z (hA.sample_diff_v k m α₂ z),
              add_sub_add_right_eq_sub]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hsq := hA.sample_gradV_lip k m z v v α₁ α₂
            rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
            have h1 : ‖P.sampleGradV k m v α₁ z - P.sampleGradV k m v α₂ z‖ ^ 2 ≤
                ((ℓ : ℝ) * |α₁ - α₂|) ^ 2 := by
              rw [mul_pow, sq_abs]
              exact hsq
            have h2 := sq_le_sq.mp h1
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (mul_nonneg ℓ.coe_nonneg (abs_nonneg _))] at h2
            exact h2
        _ = (ℓ : ℝ) * |α₁ - α₂| := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    calc ((P.G₀ : ℝ)⁻¹) * ‖∑ m : Fin P.G₀,
            (P.stageClientGradV center γ k m v α₁ - P.stageClientGradV center γ k m v α₂)‖
        ≤ ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀,
            ‖P.stageClientGradV center γ k m v α₁ - P.stageClientGradV center γ k m v α₂‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hGpos.le)
      _ ≤ ((P.G₀ : ℝ)⁻¹) * ∑ _m : Fin P.G₀, ((ℓ : ℝ) * |α₁ - α₂|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hcl m) (inv_nonneg.mpr hGpos.le)
      _ = (ℓ : ℝ) * |α₁ - α₂| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hGpos.ne']
  calc ((P.K : ℝ)⁻¹) * ‖∑ k : Fin P.K,
          (P.stageGroupGradV center γ k v α₁ - P.stageGroupGradV center γ k v α₂)‖
      ≤ ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K,
          ‖P.stageGroupGradV center γ k v α₁ - P.stageGroupGradV center γ k v α₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hKpos.le)
    _ ≤ ((P.K : ℝ)⁻¹) * ∑ _k : Fin P.K, ((ℓ : ℝ) * |α₁ - α₂|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hgrp k) (inv_nonneg.mpr hKpos.le)
    _ = (ℓ : ℝ) * |α₁ - α₂| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']

/-- Cross-Lipschitz bound in `v` for the global stage dual gradient:
`|∇_α f^s(v₁, α) - ∇_α f^s(v₂, α)| ≤ ℓ ‖v₁ - v₂‖`. -/
theorem MinimaxAssumptions.stageGlobalGradAlpha_lip_v {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ)
    (center : V) (γ : ℝ) (v₁ v₂ : V) (α : ℝ) :
    |P.stageGlobalGradAlpha center γ v₁ α - P.stageGlobalGradAlpha center γ v₂ α| ≤
      (ℓ : ℝ) * ‖v₁ - v₂‖ := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hGpos : (0 : ℝ) < P.G₀ := Nat.cast_pos.mpr hA.hG0
  rw [P.stageGlobalGradAlpha_eq_avg center γ v₁ α (fun k m z => hA.sample_diff_alpha k m v₁ z),
    P.stageGlobalGradAlpha_eq_avg center γ v₂ α (fun k m z => hA.sample_diff_alpha k m v₂ z),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hKpos.le)]
  have hgrp : ∀ k : Fin P.K,
      |P.stageGroupGradAlpha center γ k v₁ α - P.stageGroupGradAlpha center γ k v₂ α| ≤
        (ℓ : ℝ) * ‖v₁ - v₂‖ := fun k => by
    rw [P.stageGroupGradAlpha_eq_avg center γ k v₁ α (fun m z => hA.sample_diff_alpha k m v₁ z),
      P.stageGroupGradAlpha_eq_avg center γ k v₂ α (fun m z => hA.sample_diff_alpha k m v₂ z),
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hGpos.le)]
    have hcl : ∀ m : Fin P.G₀,
        |P.stageClientGradAlpha center γ k m v₁ α - P.stageClientGradAlpha center γ k m v₂ α| ≤
          (ℓ : ℝ) * ‖v₁ - v₂‖ := fun m => by
      rw [P.stageClientGradAlpha_eq_pmfExp center γ k m v₁ α
          (fun z => hA.sample_diff_alpha k m v₁ z),
        P.stageClientGradAlpha_eq_pmfExp center γ k m v₂ α
          (fun z => hA.sample_diff_alpha k m v₂ z),
        ← pmfExp_sub, pmfExp_eq_sum]
      calc |∑ z : Z, (P.localDist k m z).toReal *
              (P.stageSampleGradAlpha center γ k m v₁ α z -
                P.stageSampleGradAlpha center γ k m v₂ α z)|
          ≤ ∑ z : Z, |(P.localDist k m z).toReal *
              (P.stageSampleGradAlpha center γ k m v₁ α z -
                P.stageSampleGradAlpha center γ k m v₂ α z)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z : Z, (P.localDist k m z).toReal * ((ℓ : ℝ) * ‖v₁ - v₂‖) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hsq := hA.stageSampleGradAlpha_lip center γ k m z v₁ v₂ α α
            rw [sub_self, zero_pow two_ne_zero, add_zero] at hsq
            have h1 : |P.stageSampleGradAlpha center γ k m v₁ α z -
                P.stageSampleGradAlpha center γ k m v₂ α z| ^ 2 ≤ ((ℓ : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
              rw [sq_abs, mul_pow]
              exact hsq
            have h2 := sq_le_sq.mp h1
            rw [abs_of_nonneg (abs_nonneg _),
              abs_of_nonneg (mul_nonneg ℓ.coe_nonneg (norm_nonneg _))] at h2
            exact h2
        _ = (ℓ : ℝ) * ‖v₁ - v₂‖ := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    calc ((P.G₀ : ℝ)⁻¹) * |∑ m : Fin P.G₀,
            (P.stageClientGradAlpha center γ k m v₁ α -
              P.stageClientGradAlpha center γ k m v₂ α)|
        ≤ ((P.G₀ : ℝ)⁻¹) * ∑ m : Fin P.G₀,
            |P.stageClientGradAlpha center γ k m v₁ α -
              P.stageClientGradAlpha center γ k m v₂ α| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hGpos.le)
      _ ≤ ((P.G₀ : ℝ)⁻¹) * ∑ _m : Fin P.G₀, ((ℓ : ℝ) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hcl m) (inv_nonneg.mpr hGpos.le)
      _ = (ℓ : ℝ) * ‖v₁ - v₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hGpos.ne']
  calc ((P.K : ℝ)⁻¹) * |∑ k : Fin P.K,
          (P.stageGroupGradAlpha center γ k v₁ α - P.stageGroupGradAlpha center γ k v₂ α)|
      ≤ ((P.K : ℝ)⁻¹) * ∑ k : Fin P.K,
          |P.stageGroupGradAlpha center γ k v₁ α - P.stageGroupGradAlpha center γ k v₂ α| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hKpos.le)
    _ ≤ ((P.K : ℝ)⁻¹) * ∑ _k : Fin P.K, ((ℓ : ℝ) * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hgrp k) (inv_nonneg.mpr hKpos.le)
    _ = (ℓ : ℝ) * ‖v₁ - v₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']

/-- The stage primal envelope `φ_s(v) = φ(v) + ℓ ‖v - c‖²` is `(L + 2ℓ)`-smooth (`L̂ = L + 2ℓ`,
`main.tex:1674`). -/
theorem MinimaxAssumptions.stagePhi_isSmooth {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) :
    IsSmooth (L + 2 * ℓ) (P.stagePhi center (2 * (ℓ : ℝ))) := by
  have h := hA.phi_smooth.add_prox (γ := 2 * ℓ) center
  exact h.congr fun v => by rw [P.stagePhi_eq, NNReal.coe_mul, NNReal.coe_ofNat]

/-- Primal envelope `φ(v) = sup_α f(v, α)` is `ℓ`-weakly convex (`main.tex:1675`). -/
theorem MinimaxAssumptions.phi_weaklyConvex {P : FederatedMinimaxObj V Z}
    {ℓ L : NNReal} {μ₂ μ σ : ℝ} (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) :
    ConvexOn ℝ Set.univ (fun v => P.phi v + ((ℓ : ℝ) / 2) * ‖v‖ ^ 2) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab => ?_⟩
  obtain ⟨αHat, hα⟩ := hA.best_alpha_exists (a • v₁ + b • v₂)
  have hphi_eq : ∀ v, P.globalObj v αHat ≤ P.phi v := fun v => by
    obtain ⟨αv, hαv⟩ := hA.best_alpha_exists v
    rw [P.phi_eq]
    exact le_ciSup ⟨P.globalObj v αv, fun _ ⟨a', ha'⟩ => ha' ▸ hαv (Set.mem_univ a')⟩ αHat
  have hphi_att : P.phi (a • v₁ + b • v₂) = P.globalObj (a • v₁ + b • v₂) αHat := by
    rw [P.phi_eq]
    refine le_antisymm (ciSup_le fun a' => hα (Set.mem_univ a')) ?_
    exact le_ciSup ⟨P.globalObj (a • v₁ + b • v₂) αHat,
      fun _ ⟨a', ha'⟩ => ha' ▸ hα (Set.mem_univ a')⟩ αHat
  have hconv := (hA.globalObj_isSmooth_v αHat).weaklyConvex.2 (Set.mem_univ v₁) (Set.mem_univ v₂)
    ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [hphi_att]
  have h1 := hphi_eq v₁
  have h2 := hphi_eq v₂
  nlinarith

end DerivedProperties

section AuxiliaryYanLemmas

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

omit [CompleteSpace V] in
/-- Lemma 1 of Yan et al. (2020) (`lem:Yan1`, `main.tex:1275-1294`):
for any `m₁`-strongly convex in `v`, `m₂`-strongly concave in `α` objective `f` admitting a saddle
point `(vS, αS)` and best responses at `(v₀, α₀)` and `(v₁, α₁)`,
`(m₁ / 4) ‖v̂_f(α₁) - v₀‖² + (m₂ / 4) (α̂_f(v₁) - α₀)² ≤ Gap_f(v₀, α₀) + Gap_f(v₁, α₁)`. -/
theorem yan_lemma1_distance_le_gap {f : V → ℝ → ℝ} {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hsc_v : ∀ α, StrongConvexOn Set.univ m₁ (fun v => f v α))
    (hsc_α : ∀ v, StrongConvexOn Set.univ m₂ (fun α => -f v α))
    {vS : V} {αS : ℝ}
    (hsaddle_α : ∀ α, f vS α ≤ f vS αS) (hsaddle_v : ∀ v, f vS αS ≤ f v αS)
    {v₀ v₁ vHat₀ vHat₁ : V} {α₀ α₁ αHat₀ αHat₁ : ℝ}
    (hv₀ : IsMinOn (fun v => f v α₀) Set.univ vHat₀)
    (hα₀ : IsMaxOn (f v₀) Set.univ αHat₀)
    (hv₁ : IsMinOn (fun v => f v α₁) Set.univ vHat₁)
    (hα₁ : IsMaxOn (f v₁) Set.univ αHat₁) :
    (m₁ / 4) * ‖vHat₁ - v₀‖ ^ 2 + (m₂ / 4) * (αHat₁ - α₀) ^ 2 ≤
      FederatedMinimaxObj.minimaxGap f v₀ α₀ + FederatedMinimaxObj.minimaxGap f v₁ α₁ := by
  rw [FederatedMinimaxObj.minimaxGap_eq_of_extr hα₀ hv₀,
    FederatedMinimaxObj.minimaxGap_eq_of_extr hα₁ hv₁]
  have h1 : f vS αS + m₁ / 2 * ‖v₀ - vS‖ ^ 2 ≤ f v₀ αS :=
    (hsc_v αS).add_le_of_isMinOn (Set.mem_univ vS) (fun v _ => hsaddle_v v) (Set.mem_univ v₀)
  have h2 : -f vS αS + m₂ / 2 * (α₀ - αS) ^ 2 ≤ -f vS α₀ := by
    have hmin : IsMinOn (fun α => -f vS α) Set.univ αS := fun α _ => neg_le_neg (hsaddle_α α)
    have h := (hsc_α vS).add_le_of_isMinOn (Set.mem_univ αS) hmin (Set.mem_univ α₀)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hgap0 : m₁ / 2 * ‖v₀ - vS‖ ^ 2 + m₂ / 2 * (α₀ - αS) ^ 2 ≤ f v₀ αHat₀ - f vHat₀ α₀ := by
    have ha : f v₀ αS ≤ f v₀ αHat₀ := hα₀ (Set.mem_univ αS)
    have hb : f vHat₀ α₀ ≤ f vS α₀ := hv₀ (Set.mem_univ vS)
    linarith
  have h3 : f vHat₁ α₁ + m₁ / 2 * ‖vS - vHat₁‖ ^ 2 ≤ f vS α₁ :=
    (hsc_v α₁).add_le_of_isMinOn (Set.mem_univ vHat₁) hv₁ (Set.mem_univ vS)
  have h4 : -f v₁ αHat₁ + m₂ / 2 * (αS - αHat₁) ^ 2 ≤ -f v₁ αS := by
    have hmin : IsMinOn (fun α => -f v₁ α) Set.univ αHat₁ :=
      fun α _ => neg_le_neg (hα₁ (Set.mem_univ α))
    have h := (hsc_α v₁).add_le_of_isMinOn (Set.mem_univ αHat₁) hmin (Set.mem_univ αS)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hgap1 : m₁ / 2 * ‖vS - vHat₁‖ ^ 2 + m₂ / 2 * (αS - αHat₁) ^ 2 ≤
      f v₁ αHat₁ - f vHat₁ α₁ := by
    have hmid : f vS α₁ ≤ f v₁ αS := le_trans (hsaddle_α α₁) (hsaddle_v v₁)
    linarith
  have htri_v : ‖vHat₁ - v₀‖ ^ 2 ≤ 2 * ‖v₀ - vS‖ ^ 2 + 2 * ‖vS - vHat₁‖ ^ 2 := by
    have heq : vHat₁ - v₀ = -(v₀ - vS) + -(vS - vHat₁) := by abel
    rw [heq]
    have h := norm_add_sq_le_two_mul (-(v₀ - vS)) (-(vS - vHat₁))
    simpa only [norm_neg] using h
  have htri_α : (αHat₁ - α₀) ^ 2 ≤ 2 * (α₀ - αS) ^ 2 + 2 * (αS - αHat₁) ^ 2 := by
    nlinarith [sq_nonneg ((α₀ - αS) - (αS - αHat₁))]
  have hv_sc : (m₁ / 4) * ‖vHat₁ - v₀‖ ^ 2 ≤
      m₁ / 2 * ‖v₀ - vS‖ ^ 2 + m₁ / 2 * ‖vS - vHat₁‖ ^ 2 := by
    nlinarith
  have hα_sc : (m₂ / 4) * (αHat₁ - α₀) ^ 2 ≤
      m₂ / 2 * (α₀ - αS) ^ 2 + m₂ / 2 * (αS - αHat₁) ^ 2 := by
    nlinarith
  linarith

/-- Specialization of Lemma 1 of Yan et al. (2020) to a stage objective `f^s` under
`MinimaxAssumptions` (noting `min(ℓ, μ₂) = μ₂`). -/
theorem yan_lemma1_stageGap {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center v₀ v₁ vHat₁ : V) (α₀ α₁ αHat₁ : ℝ)
    (hv₁ : IsMinOn (fun v => P.stageGlobalObj center (2 * (ℓ : ℝ)) v α₁) Set.univ vHat₁)
    (hα₁ : IsMaxOn (P.stageGlobalObj center (2 * (ℓ : ℝ)) v₁) Set.univ αHat₁) :
    ‖vHat₁ - v₀‖ ^ 2 + (αHat₁ - α₀) ^ 2 ≤
      (4 / μ₂) * (FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center (2 * (ℓ : ℝ))) v₀ α₀ +
        FederatedMinimaxObj.minimaxGap (P.stageGlobalObj center (2 * (ℓ : ℝ))) v₁ α₁) := by
  obtain ⟨vS, αS, hsα, hsv⟩ := hA.stage_saddle_exists center
  obtain ⟨vHat₀, hv₀⟩ := hA.best_v_stage_exists center α₀
  obtain ⟨αHat₀, hα₀⟩ := hA.best_alpha_exists v₀
  have hα₀' : IsMaxOn (P.stageGlobalObj center (2 * (ℓ : ℝ)) v₀) Set.univ αHat₀ := fun a _ => by
    change P.stageGlobalObj center (2 * (ℓ : ℝ)) v₀ a ≤
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v₀ αHat₀
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left (hα₀ (Set.mem_univ a)) ((2 * (ℓ : ℝ) / 2) * ‖v₀ - center‖ ^ 2)
  have h := yan_lemma1_distance_le_gap hA.hℓ_pos.le hA.hμ2_pos.le
    (fun α => hA.stageGlobalObj_strongConvex_v center α)
    (fun v => hA.stageGlobalObj_strongConcave_alpha center (2 * (ℓ : ℝ)) v)
    hsα hsv hv₀ hα₀' hv₁ hα₁
  have hle : (μ₂ / 4) * (‖vHat₁ - v₀‖ ^ 2 + (αHat₁ - α₀) ^ 2) ≤
      ((ℓ : ℝ) / 4) * ‖vHat₁ - v₀‖ ^ 2 + (μ₂ / 4) * (αHat₁ - α₀) ^ 2 := by
    have hμl := hA.hμ2_le
    nlinarith [sq_nonneg ‖vHat₁ - v₀‖]
  have hcomb := le_trans hle h
  have hμpos := hA.hμ2_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hμpos]
  linarith

/-- Lemma 5 of Yan et al. (2020) (`lem:Yan5`, `main.tex:1297-1305`):
relating consecutive stage duality gaps and primal envelope progress:
`Gap_s(v₁, α₁) ≥ (3 / 50) Gap_{s+1}(v₁, α₁) + (4 / 5) (φ(v₁) - φ(v₀))`. -/
theorem yan_lemma5_gap_lower_bound {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (v₀ v₁ : V) (α₁ : ℝ) :
    (3 / 50 : ℝ) * FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v₁ (2 * (ℓ : ℝ))) v₁ α₁ +
      (4 / 5 : ℝ) * (P.phi v₁ - P.phi v₀) ≤
      FederatedMinimaxObj.minimaxGap (P.stageGlobalObj v₀ (2 * (ℓ : ℝ))) v₁ α₁ := by
  obtain ⟨αHat₁, hα₁⟩ := hA.best_alpha_exists v₁
  obtain ⟨αHat₀, hα₀⟩ := hA.best_alpha_exists v₀
  obtain ⟨vHat_s, hvs⟩ := hA.best_v_stage_exists v₀ α₁
  obtain ⟨vHat_next, hvnext⟩ := hA.best_v_stage_exists v₁ α₁
  have hα₁_s : IsMaxOn (P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁) Set.univ αHat₁ := fun a _ => by
    change P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁ a ≤ P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁ αHat₁
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left (hα₁ (Set.mem_univ a)) ((2 * (ℓ : ℝ) / 2) * ‖v₁ - v₀‖ ^ 2)
  have hα₁_next : IsMaxOn (P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁) Set.univ αHat₁ := fun a _ => by
    change P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ a ≤ P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq]
    exact add_le_add_left (hα₁ (Set.mem_univ a)) ((2 * (ℓ : ℝ) / 2) * ‖v₁ - v₁‖ ^ 2)
  have hphi₁ : P.phi v₁ = P.globalObj v₁ αHat₁ := by
    rw [P.phi_eq]
    refine le_antisymm (ciSup_le fun a => hα₁ (Set.mem_univ a)) ?_
    exact le_ciSup ⟨P.globalObj v₁ αHat₁, fun _ ⟨a, ha⟩ => ha ▸ hα₁ (Set.mem_univ a)⟩ αHat₁
  have hphi₀ : P.phi v₀ = P.globalObj v₀ αHat₀ := by
    rw [P.phi_eq]
    refine le_antisymm (ciSup_le fun a => hα₀ (Set.mem_univ a)) ?_
    exact le_ciSup ⟨P.globalObj v₀ αHat₀, fun _ ⟨a, ha⟩ => ha ▸ hα₀ (Set.mem_univ a)⟩ αHat₀
  rw [FederatedMinimaxObj.minimaxGap_eq_of_extr hα₁_s hvs,
    FederatedMinimaxObj.minimaxGap_eq_of_extr hα₁_next hvnext, hphi₁, hphi₀]
  have hgap_next_nonneg : 0 ≤ P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ -
      P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) vHat_next α₁ := by
    have h1 : P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) vHat_next α₁ ≤
        P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ α₁ := hvnext (Set.mem_univ v₁)
    have h2 : P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ α₁ ≤
        P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ := hα₁_next (Set.mem_univ α₁)
    linarith
  have hb1 : P.globalObj v₁ αHat₁ - P.globalObj v₀ αHat₀ + (ℓ : ℝ) * ‖v₁ - v₀‖ ^ 2 ≤
      P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁ αHat₁ -
        P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_s α₁ := by
    have hle1 : P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_s α₁ ≤
        P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₀ α₁ := hvs (Set.mem_univ v₀)
    have hle2 : P.globalObj v₀ α₁ ≤ P.globalObj v₀ αHat₀ := hα₀ (Set.mem_univ α₁)
    rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq] at hle1
    rw [P.stageGlobalObj_eq v₀ (2 * (ℓ : ℝ)) v₁ αHat₁,
      P.stageGlobalObj_eq v₀ (2 * (ℓ : ℝ)) vHat_s α₁]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle1
    linarith
  have hsc_next : (ℓ : ℝ) * ‖v₁ - vHat_next‖ ^ 2 ≤
      2 * (P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ -
        P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) vHat_next α₁) := by
    have h := (hA.stageGlobalObj_strongConvex_v v₁ α₁).add_le_of_isMinOn
      (Set.mem_univ vHat_next) hvnext (Set.mem_univ v₁)
    have h2 : P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ α₁ ≤
        P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ := hα₁_next (Set.mem_univ α₁)
    linarith
  have hb2 : (1 / 2 : ℝ) * (P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ -
        P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) vHat_next α₁) -
      4 * (ℓ : ℝ) * ‖v₁ - v₀‖ ^ 2 ≤
      P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁ αHat₁ -
        P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_s α₁ := by
    have hle1 : P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_s α₁ ≤
        P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_next α₁ := hvs (Set.mem_univ vHat_next)
    have hnorm : ‖vHat_next - v₀‖ ^ 2 ≤ 5 * ‖v₁ - v₀‖ ^ 2 + (5 / 4 : ℝ) * ‖v₁ - vHat_next‖ ^ 2 := by
      have heq : vHat_next - v₀ = (v₁ - v₀) + -(v₁ - vHat_next) := by abel
      rw [heq]
      have hw := norm_add_sq_le_weighted (v₁ - v₀) (-(v₁ - vHat_next)) (by norm_num : (0 : ℝ) < 4)
      rw [norm_neg] at hw
      linarith
    have hℓnn : 0 ≤ (ℓ : ℝ) := hA.hℓ_pos.le
    have hnorm_l : (ℓ : ℝ) * ‖vHat_next - v₀‖ ^ 2 ≤
        5 * (ℓ : ℝ) * ‖v₁ - v₀‖ ^ 2 + (5 / 4 : ℝ) * ((ℓ : ℝ) * ‖v₁ - vHat_next‖ ^ 2) := by
      nlinarith
    have hdiff : P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) v₁ αHat₁ -
          P.stageGlobalObj v₀ (2 * (ℓ : ℝ)) vHat_next α₁ =
        (P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) v₁ αHat₁ -
          P.stageGlobalObj v₁ (2 * (ℓ : ℝ)) vHat_next α₁) +
        (ℓ : ℝ) * ‖v₁ - v₀‖ ^ 2 + (ℓ : ℝ) * ‖v₁ - vHat_next‖ ^ 2 -
        (ℓ : ℝ) * ‖vHat_next - v₀‖ ^ 2 := by
      rw [P.stageGlobalObj_eq, P.stageGlobalObj_eq, P.stageGlobalObj_eq, P.stageGlobalObj_eq,
        sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_sub_rev vHat_next v₁]
      ring
    linarith
  linarith

end AuxiliaryYanLemmas

section Lemma1Split

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [Fintype Z]

/-- Single-epoch primal-dual split inequality (`main.tex:1423-1430`). -/
theorem minimax_epoch_split {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (v₀ v₁ v : V) (α₀ α₁ α : ℝ) :
    P.stageGlobalObj center (2 * (ℓ : ℝ)) v₁ α - P.stageGlobalObj center (2 * (ℓ : ℝ)) v α₁ ≤
      ⟪P.stageGlobalGradV center (2 * (ℓ : ℝ)) v₀ α₀, v₁ - v⟫ +
      P.stageGlobalGradAlpha center (2 * (ℓ : ℝ)) v₀ α₀ * (α - α₁) +
      ((3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2) * ‖v₁ - v₀‖ ^ 2 +
      2 * (ℓ : ℝ) * (α₁ - α₀) ^ 2 -
      ((ℓ : ℝ) / 3) * ‖v - v₀‖ ^ 2 - (μ₂ / 3) * (α₀ - α) ^ 2 := by
  set γ : ℝ := 2 * (ℓ : ℝ)
  have hℓpos := hA.hℓ_pos
  have hμpos := hA.hμ2_pos
  have hstrong_v : P.stageGlobalObj center γ v₀ α₀ +
      ⟪P.stageGlobalGradV center γ v₀ α₀, v - v₀⟫ + ((ℓ : ℝ) / 2) * ‖v - v₀‖ ^ 2 ≤
      P.stageGlobalObj center γ v α₀ := by
    have h := (hA.stageGlobalObj_strongConvex_v center α₀).add_inner_add_le_of_hasGradientAt
      (Set.mem_univ v₀) (Set.mem_univ v)
      ((hA.stageGlobalObj_isSmooth_v center α₀).hasGradientAt v₀)
    rw [← P.stageGlobalGradV_eq] at h
    exact h
  have hsmooth_v : P.stageGlobalObj center γ v₁ α ≤
      P.stageGlobalObj center γ v₀ α + ⟪P.stageGlobalGradV center γ v₀ α₀, v₁ - v₀⟫ +
      ((3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2) * ‖v₁ - v₀‖ ^ 2 +
      (μ₂ / 6) * (α₀ - α) ^ 2 := by
    have hd := (hA.stageGlobalObj_isSmooth_v center α).descent_le v₀ v₁
    rw [← P.stageGlobalGradV_eq] at hd
    have hcross : ⟪P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀,
        v₁ - v₀⟫ ≤
        (μ₂ / 6) * (α₀ - α) ^ 2 + (3 * (ℓ : ℝ) ^ 2 / (2 * μ₂)) * ‖v₁ - v₀‖ ^ 2 := by
      have hy := inner_le_young
        (P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀)
        (v₁ - v₀) (c := 3 * (ℓ : ℝ) ^ 2 / μ₂) (by positivity)
      have hlip := hA.stageGlobalGradV_lip_alpha center γ v₀ α α₀
      have hsq : ‖P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀‖ ^ 2 ≤
          (ℓ : ℝ) ^ 2 * (α₀ - α) ^ 2 := by
        have h1 : ‖P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀‖ ^ 2 ≤
            ((ℓ : ℝ) * |α - α₀|) ^ 2 := by
          nlinarith [norm_nonneg (P.stageGlobalGradV center γ v₀ α -
            P.stageGlobalGradV center γ v₀ α₀), abs_nonneg (α - α₀)]
        rw [mul_pow, sq_abs] at h1
        linarith [show (α - α₀) ^ 2 = (α₀ - α) ^ 2 by ring]
      have hc1 : 1 / (2 * (3 * (ℓ : ℝ) ^ 2 / μ₂)) *
            ‖P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀‖ ^ 2 ≤
          (μ₂ / 6) * (α₀ - α) ^ 2 := by
        have hmul : 1 / (2 * (3 * (ℓ : ℝ) ^ 2 / μ₂)) * ((ℓ : ℝ) ^ 2 * (α₀ - α) ^ 2) =
            (μ₂ / 6) * (α₀ - α) ^ 2 := by field_simp [hℓpos.ne', hμpos.ne']; ring
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hc2 : (3 * (ℓ : ℝ) ^ 2 / μ₂) / 2 = 3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) := by ring
      rw [hc2] at hy
      linarith
    have hsplit : ⟪P.stageGlobalGradV center γ v₀ α, v₁ - v₀⟫ =
        ⟪P.stageGlobalGradV center γ v₀ α₀, v₁ - v₀⟫ +
        ⟪P.stageGlobalGradV center γ v₀ α - P.stageGlobalGradV center γ v₀ α₀, v₁ - v₀⟫ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcoe : ((3 * ℓ : NNReal) : ℝ) / 2 = 3 * (ℓ : ℝ) / 2 := by push_cast; ring
    have h3 : 3 * (ℓ : ℝ) / 2 + 3 * (ℓ : ℝ) ^ 2 / (2 * μ₂) =
        (3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2 := by field_simp [hμpos.ne']
    rw [hsplit, hcoe] at hd
    nlinarith
  have hstrong_α : -P.stageGlobalObj center γ v₀ α₀ -
      P.stageGlobalGradAlpha center γ v₀ α₀ * (α - α₀) + (μ₂ / 2) * (α₀ - α) ^ 2 ≤
      -P.stageGlobalObj center γ v₀ α := by
    have hgrad : HasGradientAt (fun a => -P.stageGlobalObj center γ v₀ a)
        (-P.stageGlobalGradAlpha center γ v₀ α₀) α₀ := by
      rw [P.stageGlobalGradAlpha_eq]
      exact hasGradientAt_neg ((hA.stageGlobalObj_isSmooth_alpha center γ v₀).hasGradientAt α₀)
    have h := (hA.stageGlobalObj_strongConcave_alpha center γ v₀).add_inner_add_le_of_hasGradientAt
      (Set.mem_univ α₀) (Set.mem_univ α) hgrad
    rw [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h
    have hsq : (α - α₀) ^ 2 = (α₀ - α) ^ 2 := by ring
    linarith
  have hsmooth_α : -P.stageGlobalObj center γ v α₁ ≤
      -P.stageGlobalObj center γ v α₀ - P.stageGlobalGradAlpha center γ v₀ α₀ * (α₁ - α₀) +
      2 * (ℓ : ℝ) * (α₁ - α₀) ^ 2 + ((ℓ : ℝ) / 6) * ‖v - v₀‖ ^ 2 := by
    have hd := (hA.stageGlobalObj_isSmooth_alpha center γ v).le_descent α₀ α₁
    rw [← P.stageGlobalGradAlpha_eq, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      sq_abs] at hd
    have hcross : -(P.stageGlobalGradAlpha center γ v α₀ -
          P.stageGlobalGradAlpha center γ v₀ α₀) * (α₁ - α₀) ≤
        ((ℓ : ℝ) / 6) * ‖v - v₀‖ ^ 2 + (3 * (ℓ : ℝ) / 2) * (α₁ - α₀) ^ 2 := by
      have hlip := hA.stageGlobalGradAlpha_lip_v center γ v v₀ α₀
      have habs : -(P.stageGlobalGradAlpha center γ v α₀ -
            P.stageGlobalGradAlpha center γ v₀ α₀) * (α₁ - α₀) ≤
          |P.stageGlobalGradAlpha center γ v α₀ -
            P.stageGlobalGradAlpha center γ v₀ α₀| * |α₁ - α₀| := by
        rw [← abs_mul]
        simpa only [neg_mul] using neg_le_abs _
      have hmul : |P.stageGlobalGradAlpha center γ v α₀ -
            P.stageGlobalGradAlpha center γ v₀ α₀| * |α₁ - α₀| ≤
          ((ℓ : ℝ) * ‖v - v₀‖) * |α₁ - α₀| :=
        mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
      have hy : ((ℓ : ℝ) * ‖v - v₀‖) * |α₁ - α₀| ≤
          ((ℓ : ℝ) / 6) * ‖v - v₀‖ ^ 2 + (3 * (ℓ : ℝ) / 2) * (α₁ - α₀) ^ 2 := by
        have hsq : 0 ≤ (ℓ : ℝ) * (‖v - v₀‖ / Real.sqrt 3 - Real.sqrt 3 * |α₁ - α₀|) ^ 2 := by
          positivity
        have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hne3 : Real.sqrt 3 ≠ 0 := by positivity
        have hexp : (‖v - v₀‖ / Real.sqrt 3 - Real.sqrt 3 * |α₁ - α₀|) ^ 2 =
            ‖v - v₀‖ ^ 2 / 3 - 2 * ‖v - v₀‖ * |α₁ - α₀| + 3 * (α₁ - α₀) ^ 2 := by
          have h1 : (‖v - v₀‖ / Real.sqrt 3) ^ 2 = ‖v - v₀‖ ^ 2 / 3 := by rw [div_pow, hsq3]
          have h2 : (Real.sqrt 3 * |α₁ - α₀|) ^ 2 = 3 * (α₁ - α₀) ^ 2 := by
            rw [mul_pow, hsq3, sq_abs]
          have hcross2 : 2 * (‖v - v₀‖ / Real.sqrt 3) * (Real.sqrt 3 * |α₁ - α₀|) =
              2 * ‖v - v₀‖ * |α₁ - α₀| := by field_simp [hne3]
          linarith [sub_sq (‖v - v₀‖ / Real.sqrt 3) (Real.sqrt 3 * |α₁ - α₀|)]
        rw [hexp] at hsq
        linarith
      linarith
    linarith
  have hinner_v : ⟪P.stageGlobalGradV center γ v₀ α₀, v₁ - v₀⟫ -
      ⟪P.stageGlobalGradV center γ v₀ α₀, v - v₀⟫ =
      ⟪P.stageGlobalGradV center γ v₀ α₀, v₁ - v⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith

/-- Lemma 1 (`lem:minimax_one_stage` / `lem:codaplus_one_state_split`,
`main.tex:842-859, 1308-1449`): for any noise realization `ω` and any `(v, α)`, the epoch-average
output `(v̄, ᾱ)` of OSFM satisfies the primal-dual split inequality. -/
theorem minimax_one_stage_split {P : FederatedMinimaxObj V Z} {ℓ L : NNReal} {μ₂ μ σ : ℝ}
    (hA : MinimaxAssumptions P ℓ L μ₂ μ σ) (center : V) (η : ℝ) {E I : ℕ} (hE : 1 ≤ E)
    (ω : Fin E → OsfmEpochSample P.K P.G₀ P.M I Z) (v₀ v : V) (α₀ α : ℝ) :
    let out := P.osfmAvgOutput center (2 * (ℓ : ℝ)) η ω v₀ α₀
    P.stageGlobalObj center (2 * (ℓ : ℝ)) out.1 α -
      P.stageGlobalObj center (2 * (ℓ : ℝ)) v out.2 ≤
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        let st := P.osfmEpochIter center (2 * (ℓ : ℝ)) η ω v₀ α₀ e.1
        let st' := P.osfmEpochIter center (2 * (ℓ : ℝ)) η ω v₀ α₀ (e.1 + 1)
        (⟪P.stageGlobalGradV center (2 * (ℓ : ℝ)) st.1 st.2, st'.1 - v⟫ +
          P.stageGlobalGradAlpha center (2 * (ℓ : ℝ)) st.1 st.2 * (α - st'.2) +
          ((3 * (ℓ : ℝ) + 3 * (ℓ : ℝ) ^ 2 / μ₂) / 2) * ‖st'.1 - st.1‖ ^ 2 +
          2 * (ℓ : ℝ) * (st'.2 - st.2) ^ 2 -
          ((ℓ : ℝ) / 3) * ‖v - st.1‖ ^ 2 - (μ₂ / 3) * (st.2 - α) ^ 2) := by
  intro out
  set γ : ℝ := 2 * (ℓ : ℝ)
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hwt_nonneg : ∀ e ∈ (Finset.univ : Finset (Fin E)), (0 : ℝ) ≤ (E : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hEpos.le
  have hwt_sum : ∑ _e ∈ (Finset.univ : Finset (Fin E)), (E : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hEpos.ne']
  have hjensen_v : P.stageGlobalObj center γ out.1 α ≤
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        P.stageGlobalObj center γ (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 α := by
    have hconv : ConvexOn ℝ Set.univ (fun u => P.stageGlobalObj center γ u α) :=
      (hA.stageGlobalObj_strongConvex_v center α).convexOn fun r => by
        change (0 : ℝ) ≤ (ℓ : ℝ) / 2 * r ^ 2; positivity
    have h := hconv.map_sum_le hwt_nonneg hwt_sum (fun _ _ => Set.mem_univ _)
      (p := fun e : Fin E => (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1)
    rw [P.osfmAvgOutput_fst]
    simpa only [Finset.centerMass, hwt_sum, inv_one, one_smul, ← Finset.smul_sum,
      ← Finset.mul_sum, smul_eq_mul] using h
  have hjensen_α : -P.stageGlobalObj center γ v out.2 ≤
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        (-P.stageGlobalObj center γ v (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2) := by
    have hconv : ConvexOn ℝ Set.univ (fun a => -P.stageGlobalObj center γ v a) :=
      (hA.stageGlobalObj_strongConcave_alpha center γ v).convexOn fun r => by
        change (0 : ℝ) ≤ μ₂ / 2 * r ^ 2; have := hA.hμ2_pos; positivity
    have h := hconv.map_sum_le hwt_nonneg hwt_sum (fun _ _ => Set.mem_univ _)
      (p := fun e : Fin E => (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2)
    rw [P.osfmAvgOutput_snd]
    simpa only [Finset.centerMass, hwt_sum, inv_one, one_smul, ← Finset.mul_sum,
      smul_eq_mul] using h
  have hjensen : P.stageGlobalObj center γ out.1 α - P.stageGlobalObj center γ v out.2 ≤
      ((E : ℝ)⁻¹) * ∑ e : Fin E,
        (P.stageGlobalObj center γ (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 α -
          P.stageGlobalObj center γ v (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2) := by
    have hsum := add_le_add hjensen_v hjensen_α
    rw [← mul_add, ← Finset.sum_add_distrib] at hsum
    simpa only [sub_eq_add_neg] using hsum
  refine le_trans hjensen ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hEpos.le)
  refine Finset.sum_le_sum fun e _ => ?_
  exact minimax_epoch_split hA center
    (P.osfmEpochIter center γ η ω v₀ α₀ e.1).1
    (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).1 v
    (P.osfmEpochIter center γ η ω v₀ α₀ e.1).2
    (P.osfmEpochIter center γ η ω v₀ α₀ (e.1 + 1)).2 α

end Lemma1Split

end Papers.arxiv_2601_01649
