module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.ExactTDPMD

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-State Example: Coordinate Weighting Can Improve Convergence

Formalization of the two-state, two-action example ("Coordinate weighting can improve convergence")
in Section 3 of Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`), proved
under standard Lean axioms.

## Main declarations

- **MDP & mirror setup**: `twoStateP`, `twoStateR`, `isNormalizedReward_twoStateR`, `twoStateMu`,
  `twoStateOptPolicy`, `isSimplexStrongConvex_halfSqNormMirror_fin2`,
  `hasFDerivAt_toReal_halfSqNormMirror`, `fderiv_toReal_halfSqNormMirror`,
  `bregmanDivergence_toReal_halfSqNormMirror`, `bregmanDivergence_toReal_halfSqNormMirror_fin2`.
- **Values & optimal policy**: `twoState_expected_regReward`, `twoState_regPolicyValue`,
  `twoState_regPolicyDistValue`, `twoState_regOptValue`, `twoState_regOptPolicy_eq`,
  `twoState_value_gap_eq`.
- **Weights, initialization & recursions**: `twoStateWeightW`, `isDiagWeight_twoStateWeightW`,
  `twoStateWeightI`, `isDiagWeight_twoStateWeightI`, `twoStateQ0`, `twoStatePi0`,
  `isPolicyInteriorDom_twoStatePi0`, `twoState_critic_diff_succ`, `twoState_pmd_step_eq`,
  `twoState_policy_prob_succ`.
- **Closed forms, strict improvement & joint non-vacuity**: `twoStateW_critic_diff_zero`,
  `twoStateW_critic_diff_one`, `twoStateW_policy_zero`, `twoStateW_policy_one`,
  `twoStateI_critic_diff`, `twoStateI_policy_zero`, `twoStateI_policy_one`, `twoStateW_value_gap`,
  `twoStateI_value_gap`, `twoStateW_value_gap_lt_twoStateI_value_gap`, `twoState_joint_nonvacuity`.

## Source correspondence

Corresponds to `exact-TD-PMD.tex`
("Coordinate weighting can improve convergence"):
, ,
, and .

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Two-State MDP, Quadratic Mirror Map, and Bregman Divergence -/

section Setup

/-- Deterministic state-swap transition kernel on `Fin 2`: both actions move `s` to `1 - s`. -/
def twoStateP (s : Fin 2) (_ : Fin 2) : PMF (Fin 2) := PMF.pure (1 - s)

lemma twoStateP_def : twoStateP = fun s _ ↦ PMF.pure (1 - s) := by unfold twoStateP; rfl

@[simp, grind =] lemma twoStateP_apply (s a : Fin 2) : twoStateP s a = PMF.pure (1 - s) := by
  unfold twoStateP; rfl

/-- Immediate reward function `r(s, 0) = 1/2`, `r(s, 1) = 0` on `Fin 2`. -/
def twoStateR (_ : Fin 2) (a : Fin 2) : ℝ := if a = 0 then 1 / 2 else 0

lemma twoStateR_def : twoStateR = fun _ a ↦ if a = 0 then (1 / 2 : ℝ) else 0 := by
  unfold twoStateR; rfl

@[simp, grind =] lemma twoStateR_apply (s a : Fin 2) :
    twoStateR s a = if a = 0 then (1 / 2 : ℝ) else 0 := by unfold twoStateR; rfl

lemma isNormalizedReward_twoStateR : IsNormalizedReward twoStateR := by
  rw [isNormalizedReward_iff]; intro s a; fin_cases a <;> norm_num [twoStateR_apply]

/-- Uniform evaluation distribution `(1/2, 1/2)` on `Fin 2`. -/
def twoStateMu : PMF (Fin 2) :=
  (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF

lemma twoStateMu_def : twoStateMu =
    (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF := by
  unfold twoStateMu; rfl

@[simp, grind =] lemma twoStateMu_toReal (s : Fin 2) : (twoStateMu s).toReal = 1 / 2 := by
  rw [← PMF.toProbDist_apply, twoStateMu_def, IsProbDist.toProbDist_toPMF]
  fin_cases s <;> norm_num [binaryPrior_apply]

/-- Optimal regularized policy `(3/4, 1/4)` at both states of the two-state MDP. -/
def twoStateOptPolicy : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ (isProbDist_binaryPrior (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).toPMF

lemma twoStateOptPolicy_def : twoStateOptPolicy =
    fun _ ↦ (isProbDist_binaryPrior (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).toPMF := by
  unfold twoStateOptPolicy; rfl

@[simp, grind =] lemma twoStateOptPolicy_zero_toReal (s : Fin 2) :
    (twoStateOptPolicy s 0).toReal = 3 / 4 := by
  rw [← PMF.toProbDist_apply, twoStateOptPolicy_def, IsProbDist.toProbDist_toPMF, binaryPrior_zero]

@[simp, grind =] lemma twoStateOptPolicy_one_toReal (s : Fin 2) :
    (twoStateOptPolicy s 1).toReal = 1 / 4 := by
  rw [← PMF.toProbDist_apply, twoStateOptPolicy_def, IsProbDist.toProbDist_toPMF, binaryPrior_one]
  norm_num

/-- On `Fin 2`, `Optimization.halfSqNormMirror` is `(1 / 2)`-strongly convex with respect to `ℓ₁`.
-/
theorem isSimplexStrongConvex_halfSqNormMirror_fin2 :
    IsSimplexStrongConvex (halfSqNormMirror (A := Fin 2)) (1 / 2) := by
  simpa using isSimplexStrongConvex_halfSqNormMirror (Fin 2)

/-- Every policy lies in the interior effective domain of `Optimization.halfSqNormMirror`. -/
theorem isPolicyInteriorDom_halfSqNormMirror {S A : Type*} [Fintype A] (π : S → PMF A) :
    IsPolicyInteriorDom (halfSqNormMirror (A := A)) π := by
  rw [isPolicyInteriorDom_iff]; intro s
  have hdom : {z : A → ℝ | halfSqNormMirror z ≠ ⊤} = Set.univ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, halfSqNormMirror_def]
    exact EReal.coe_ne_top _
  rw [hdom, interior_univ]; exact Set.mem_univ _

/-- Fréchet derivative of `z ↦ (halfSqNormMirror z).toReal` on `A → ℝ`. -/
theorem hasFDerivAt_toReal_halfSqNormMirror {A : Type*} [Fintype A] (p : A → ℝ) :
    HasFDerivAt (fun z : A → ℝ ↦ (halfSqNormMirror z).toReal)
      (∑ a : A, p a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a) p := by
  have heq : (fun z : A → ℝ ↦ (halfSqNormMirror z).toReal) =
      fun z : A → ℝ ↦ ∑ a : A, (1 / 2 : ℝ) * z a ^ 2 := by
    ext z; rw [toReal_halfSqNormMirror, Finset.mul_sum]
  rw [heq]
  refine HasFDerivAt.fun_sum fun a _ ↦ ?_
  have hsq := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).hasFDerivAt
    (x := p)).pow 2).const_mul (1 / 2 : ℝ)
  have heq' : (1 / 2 : ℝ) • ((2 : ℕ) • (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : A ↦ ℝ) a p) ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : A ↦ ℝ) a =
      p a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a := by
    rw [smul_smul]; congr 1; simp [ContinuousLinearMap.proj_apply]
  exact heq' ▸ hsq

/-- Evaluation of `fderiv` of `z ↦ (halfSqNormMirror z).toReal`. -/
theorem fderiv_toReal_halfSqNormMirror {A : Type*} [Fintype A] (p v : A → ℝ) :
    fderiv ℝ (fun z : A → ℝ ↦ (halfSqNormMirror z).toReal) p v = ∑ a : A, p a * v a := by
  rw [(hasFDerivAt_toReal_halfSqNormMirror p).fderiv]
  simp [ContinuousLinearMap.proj_apply]

/-- Closed form for the Bregman divergence of `Optimization.halfSqNormMirror`:
`D_h(p || q) = (1 / 2) * ∑ a, (p a - q a) ^ 2`. -/
theorem bregmanDivergence_toReal_halfSqNormMirror {A : Type*} [Fintype A] (p q : A → ℝ) :
    bregmanDivergence (fun z : A → ℝ ↦ (halfSqNormMirror z).toReal) p q =
      (1 / 2 : ℝ) * ∑ a : A, (p a - q a) ^ 2 := by
  rw [(hasFDerivAt_toReal_halfSqNormMirror q).bregmanDivergence_eq p,
    toReal_halfSqNormMirror, toReal_halfSqNormMirror]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- On the binary simplex `Fin 2`, `D_h(p || q) = (p 0 - q 0) ^ 2` for `halfSqNormMirror`. -/
theorem bregmanDivergence_toReal_halfSqNormMirror_fin2 {p q : Fin 2 → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) :
    bregmanDivergence (fun z : Fin 2 → ℝ ↦ (halfSqNormMirror z).toReal) p q = (p 0 - q 0) ^ 2 := by
  rw [bregmanDivergence_toReal_halfSqNormMirror, Fin.sum_univ_two]
  have hp1 : p 1 = 1 - p 0 := by linarith [Fin.sum_univ_two p ▸ hp.sum_eq_one]
  have hq1 : q 1 = 1 - q 0 := by linarith [Fin.sum_univ_two q ▸ hq.sum_eq_one]
  rw [hp1, hq1]; ring

end Setup

/-! ### 2. Regularized One-Step Reward, Optimal Policy, and Value Gap -/

section ValuesAndGap

private lemma pmf_fin2_one_toReal (μ : PMF (Fin 2)) : (μ 1).toReal = 1 - (μ 0).toReal := by
  have h := PMF.sum_toReal_eq_one μ; rw [Fin.sum_univ_two] at h; linarith

/-- Expected regularized one-step reward at state `s`:
`p(s)/2 - (1/2) [p(s)^2 + (1 - p(s))^2] = 1/16 - (p(s) - 3/4)^2`. -/
theorem twoState_expected_regReward (π : Fin 2 → PMF (Fin 2)) (s : Fin 2) :
    ∑ a : Fin 2, (π s a).toReal *
        regReward twoStateR (halfSqNormMirror (A := Fin 2)) 1 π s a =
      1 / 16 - ((π s 0).toReal - 3 / 4) ^ 2 := by
  simp only [regReward_apply, one_mul, regPolicyVal_apply, toReal_halfSqNormMirror,
    PMF.toProbDist_apply, Fin.sum_univ_two, twoStateR_apply]
  norm_num; rw [pmf_fin2_one_toReal (π s)]; ring

private lemma twoState_regBellmanOp_apply (π : Fin 2 → PMF (Fin 2)) (V : Fin 2 → ℝ) (s : Fin 2) :
    regBellmanOp twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2) π V s =
      (1 / 16 - ((π s 0).toReal - 3 / 4) ^ 2) + (1 / 2 : ℝ) * V (1 - s) := by
  rw [regBellmanOp_apply, ← twoState_expected_regReward π s]
  simp only [bellmanActionVal_def, regReward_apply, one_mul, twoStateP_apply, PMF.pure_apply,
    apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

/-- Exact closed form of the regularized state-value function `V_1^π` on the two-state MDP. -/
theorem twoState_regPolicyValue {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    (π : Fin 2 → PMF (Fin 2)) (s : Fin 2) :
    regPolicyValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁ π s =
      (4 / 3 : ℝ) * (1 / 16 - ((π s 0).toReal - 3 / 4) ^ 2) +
        (2 / 3 : ℝ) * (1 / 16 - ((π (1 - s) 0).toReal - 3 / 4) ^ 2) := by
  let V : Fin 2 → ℝ := fun t ↦ (4 / 3 : ℝ) * (1 / 16 - ((π t 0).toReal - 3 / 4) ^ 2) +
    (2 / 3 : ℝ) * (1 / 16 - ((π (1 - t) 0).toReal - 3 / 4) ^ 2)
  have hfix : regBellmanOp twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2) π V =
      V := by
    ext t; rw [twoState_regBellmanOp_apply]; dsimp only [V]
    fin_cases t <;> norm_num <;> ring
  exact (congr_fun (regPolicyValue_unique twoStateP twoStateR (halfSqNormMirror (A := Fin 2))
    1 hγ₀ hγ₁ π hfix) s).symm

/-- Exact closed form of the uniform-evaluated policy value `V_1^π(μ)`. -/
theorem twoState_regPolicyDistValue {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    (π : Fin 2 → PMF (Fin 2)) :
    regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁ π twoStateMu =
      1 / 8 - ((π 0 0).toReal - 3 / 4) ^ 2 - ((π 1 0).toReal - 3 / 4) ^ 2 := by
  rw [regPolicyDistValue_apply, Fin.sum_univ_two, twoStateMu_toReal, twoStateMu_toReal,
    twoState_regPolicyValue, twoState_regPolicyValue]
  norm_num; ring

/-- The optimal regularized value is identically `1 / 8` at both states. -/
theorem twoState_regOptValue {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))}
    {hτ : (0 : ℝ) ≤ 1} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} (s : Fin 2) :
    regOptValue twoStateP twoStateR hh hτ hγ₀ hγ₁ s = 1 / 8 := by
  have hlo : (1 / 8 : ℝ) ≤ regOptValue twoStateP twoStateR hh hτ hγ₀ hγ₁ s := by
    have hopt := regPolicyValue_le_regOptValue twoStateP twoStateR hh hτ hγ₀ hγ₁
      twoStateOptPolicy s
    rw [twoState_regPolicyValue, twoStateOptPolicy_zero_toReal, twoStateOptPolicy_zero_toReal]
      at hopt
    linarith
  have hhi : regOptValue twoStateP twoStateR hh hτ hγ₀ hγ₁ s ≤ 1 / 8 := by
    rw [← regPolicyValue_regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁, twoState_regPolicyValue]
    nlinarith [sq_nonneg ((regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ s 0).toReal - 3 / 4),
      sq_nonneg ((regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ (1 - s) 0).toReal - 3 / 4)]
  linarith

/-- `twoStateOptPolicy` achieves the optimal regularized value function. -/
theorem twoState_regPolicyValue_optPolicy_eq_regOptValue
    {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))} {hτ : (0 : ℝ) ≤ 1}
    {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    regPolicyValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
      twoStateOptPolicy = regOptValue twoStateP twoStateR hh hτ hγ₀ hγ₁ := by
  ext s
  rw [twoState_regPolicyValue, twoStateOptPolicy_zero_toReal, twoStateOptPolicy_zero_toReal,
    twoState_regOptValue]
  ring

/-- The unique optimal regularized policy `regOptPolicy` equals `twoStateOptPolicy`. -/
theorem twoState_regOptPolicy_eq {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))}
    {hτ : (0 : ℝ) ≤ 1} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1} :
    regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ = twoStateOptPolicy := by
  funext s
  have hV := congr_fun (regPolicyValue_regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) s
  rw [twoState_regPolicyValue, twoState_regOptValue] at hV
  have hp0 : (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ s 0).toReal = 3 / 4 := by
    nlinarith [sq_nonneg ((regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ s 0).toReal - 3 / 4),
      sq_nonneg ((regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ (1 - s) 0).toReal - 3 / 4)]
  ext a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)).mp ?_
  fin_cases a
  · change (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ s 0).toReal =
      (twoStateOptPolicy s 0).toReal
    rw [hp0, twoStateOptPolicy_zero_toReal]
  · change (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁ s 1).toReal =
      (twoStateOptPolicy s 1).toReal
    rw [pmf_fin2_one_toReal, hp0, twoStateOptPolicy_one_toReal]; norm_num

/-- Exact value gap under the uniform distribution `twoStateMu`:
`V_1^*(μ) - V_1^π(μ) = (p(0) - 3/4)^2 + (p(1) - 3/4)^2`. -/
theorem twoState_value_gap_eq {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))}
    {hτ : (0 : ℝ) ≤ 1} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    (π : Fin 2 → PMF (Fin 2)) :
    regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
      regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        π twoStateMu =
      ((π 0 0).toReal - 3 / 4) ^ 2 + ((π 1 0).toReal - 3 / 4) ^ 2 := by
  rw [twoState_regOptPolicy_eq, twoState_regPolicyDistValue, twoState_regPolicyDistValue,
    twoStateOptPolicy_zero_toReal, twoStateOptPolicy_zero_toReal]
  ring

end ValuesAndGap

/-! ### 3. Coordinate Weights, Initialization, and One-Step Recursions -/

section Recursions

/-- Nonuniform diagonal weights `W = diag(3/4, 3/4, 1, 1)`. -/
def twoStateWeightW (sa : Fin 2 × Fin 2) : ℝ := if sa.1 = 0 then 3 / 4 else 1

lemma twoStateWeightW_def :
    twoStateWeightW = fun sa : Fin 2 × Fin 2 ↦ if sa.1 = 0 then (3 / 4 : ℝ) else 1 := by
  unfold twoStateWeightW; rfl

@[simp, grind =] lemma twoStateWeightW_apply (sa : Fin 2 × Fin 2) :
    twoStateWeightW sa = if sa.1 = 0 then (3 / 4 : ℝ) else 1 := by unfold twoStateWeightW; rfl

lemma isDiagWeight_twoStateWeightW : IsDiagWeight twoStateWeightW := by
  rw [isDiagWeight_iff]; rintro ⟨s, a⟩; fin_cases s <;> norm_num [twoStateWeightW_apply]

/-- Identity diagonal weights `W' = I`. -/
def twoStateWeightI : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1

lemma twoStateWeightI_def : twoStateWeightI = fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ) := by
  unfold twoStateWeightI; rfl

@[simp, grind =] lemma twoStateWeightI_apply (sa : Fin 2 × Fin 2) : twoStateWeightI sa = 1 := by
  unfold twoStateWeightI; rfl

lemma isDiagWeight_twoStateWeightI : IsDiagWeight twoStateWeightI := by
  rw [twoStateWeightI_def]; exact isDiagWeight_const_one

/-- Common initial critic `Q^0(0, 0) = 3/4`, `Q^0(1, 0) = 1`, `Q^0(s, 1) = 0`. -/
def twoStateQ0 (sa : Fin 2 × Fin 2) : ℝ :=
  if sa.2 = 0 then (if sa.1 = 0 then 3 / 4 else 1) else 0

lemma twoStateQ0_def : twoStateQ0 =
    fun sa : Fin 2 × Fin 2 ↦ if sa.2 = 0 then (if sa.1 = 0 then (3 / 4 : ℝ) else 1) else 0 := by
  unfold twoStateQ0; rfl

@[simp, grind =] lemma twoStateQ0_apply (sa : Fin 2 × Fin 2) :
    twoStateQ0 sa = if sa.2 = 0 then (if sa.1 = 0 then (3 / 4 : ℝ) else 1) else 0 := by
  unfold twoStateQ0; rfl

/-- Common uniform initial policy `π_0(· | s) = (1/2, 1/2)`. -/
def twoStatePi0 : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF

lemma twoStatePi0_def : twoStatePi0 =
    fun _ ↦ (isProbDist_binaryPrior (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).toPMF := by
  unfold twoStatePi0; rfl

@[simp, grind =] lemma twoStatePi0_toReal (s a : Fin 2) : (twoStatePi0 s a).toReal = 1 / 2 := by
  rw [← PMF.toProbDist_apply, twoStatePi0_def, IsProbDist.toProbDist_toPMF]
  fin_cases a <;> norm_num [binaryPrior_apply]

lemma isPolicyInteriorDom_twoStatePi0 :
    IsPolicyInteriorDom (halfSqNormMirror (A := Fin 2)) twoStatePi0 :=
  isPolicyInteriorDom_halfSqNormMirror twoStatePi0

/-- Critic difference recursion: whenever `w(s, 0) = w(s, 1)`,
subtracting the two action updates eliminates the shared Bellman continuation term. -/
theorem twoState_critic_diff_succ {w : Fin 2 × Fin 2 → ℝ} (hw_eq : ∀ s, w (s, 0) = w (s, 1))
    {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) w QSeq πSeq) (k : ℕ) (s : Fin 2) :
    QSeq (k + 1) (s, 0) - QSeq (k + 1) (s, 1) =
      (1 - w (s, 0)) * (QSeq k (s, 0) - QSeq k (s, 1)) + (1 / 2 : ℝ) * w (s, 0) := by
  rw [halg.critic_update k (s, 0), halg.critic_update k (s, 1), ← hw_eq s]
  simp only [regQBellmanOp_apply, bellmanActionVal_def, twoStateP_apply, twoStateR_apply]
  norm_num; ring

/-- Exact one-step PMD update on the binary simplex for `halfSqNormMirror` with `τ = η = 1`:
whenever the unconstrained maximizer `x* = (1/2) p_k(s) + 1/4 + (1/4)(Q(s, 0) - Q(s, 1))`
lies in `[0, 1]`, it is the unique updated probability `p_{k+1}(s)`. -/
theorem twoState_pmd_step_eq {Q : Fin 2 × Fin 2 → ℝ} {πCur πNext : Fin 2 → PMF (Fin 2)}
    {s : Fin 2} (hstep : IsPMDStep (halfSqNormMirror (A := Fin 2)) Q 1 1 πCur πNext s)
    (hx₀ : 0 ≤ (1 / 2 : ℝ) * (πCur s 0).toReal + 1 / 4 + (1 / 4 : ℝ) * (Q (s, 0) - Q (s, 1)))
    (hx₁ : (1 / 2 : ℝ) * (πCur s 0).toReal + 1 / 4 + (1 / 4 : ℝ) * (Q (s, 0) - Q (s, 1)) ≤ 1) :
    (πNext s 0).toReal =
      (1 / 2 : ℝ) * (πCur s 0).toReal + 1 / 4 + (1 / 4 : ℝ) * (Q (s, 0) - Q (s, 1)) := by
  let xStar : ℝ := (1 / 2 : ℝ) * (πCur s 0).toReal + 1 / 4 + (1 / 4 : ℝ) * (Q (s, 0) - Q (s, 1))
  have hmax := (isPMDStep_iff_isMaxOn.mp hstep) (isProbDist_binaryPrior hx₀ hx₁)
  simp only [Set.mem_ofPred_eq, one_mul, inv_one] at hmax
  rw [bregmanDivergence_toReal_halfSqNormMirror_fin2 (isProbDist_binaryPrior hx₀ hx₁)
      (πCur s).isProbDist_toProbDist,
    bregmanDivergence_toReal_halfSqNormMirror_fin2 (πNext s).isProbDist_toProbDist
      (πCur s).isProbDist_toProbDist] at hmax
  simp only [toReal_halfSqNormMirror, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one,
    PMF.toProbDist_apply] at hmax
  rw [pmf_fin2_one_toReal (πNext s)] at hmax
  have hsq : 2 * ((πNext s 0).toReal - xStar) ^ 2 ≤ 0 := by dsimp only [xStar] at *; linarith
  nlinarith [sq_nonneg ((πNext s 0).toReal - xStar)]

private lemma twoState_critic_diff_mem_Icc {w : Fin 2 × Fin 2 → ℝ} (hw : IsDiagWeight w)
    (hw_eq : ∀ s, w (s, 0) = w (s, 1)) {QSeq : ℕ → Fin 2 × Fin 2 → ℝ}
    {πSeq : ℕ → Fin 2 → PMF (Fin 2)} (hQ0 : QSeq 0 = twoStateQ0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) w QSeq πSeq) (k : ℕ) (s : Fin 2) :
    (1 / 2 : ℝ) ≤ QSeq k (s, 0) - QSeq k (s, 1) ∧ QSeq k (s, 0) - QSeq k (s, 1) ≤ 1 := by
  induction k with
  | zero => rw [hQ0]; fin_cases s <;> norm_num [twoStateQ0_apply]
  | succ k ih =>
    rw [twoState_critic_diff_succ hw_eq halg k s]
    have hw0 := hw.pos (s, 0); have hw1 := hw.le_one (s, 0)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Along any exact diagonal TD–PMD trajectory starting from `twoStateQ0` with state-uniform
weights `w(s, 0) = w(s, 1)`, the policy probability satisfies the unconstrained linear recursion.
-/
theorem twoState_policy_prob_succ {w : Fin 2 × Fin 2 → ℝ} (hw : IsDiagWeight w)
    (hw_eq : ∀ s, w (s, 0) = w (s, 1)) {QSeq : ℕ → Fin 2 × Fin 2 → ℝ}
    {πSeq : ℕ → Fin 2 → PMF (Fin 2)} (hQ0 : QSeq 0 = twoStateQ0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) w QSeq πSeq) (k : ℕ) (s : Fin 2) :
    (πSeq (k + 1) s 0).toReal =
      (1 / 2 : ℝ) * (πSeq k s 0).toReal + 1 / 4 +
        (1 / 4 : ℝ) * (QSeq k (s, 0) - QSeq k (s, 1)) := by
  have hd := twoState_critic_diff_mem_Icc hw hw_eq hQ0 halg k s
  have hp0 : 0 ≤ (πSeq k s 0).toReal := ENNReal.toReal_nonneg
  have hp1 : (πSeq k s 0).toReal ≤ 1 := by
    have h := (πSeq k s).isProbDist_toProbDist.mem_Icc 0
    simpa only [PMF.toProbDist_apply, Set.mem_Icc] using h.2
  exact twoState_pmd_step_eq (halg.pmdStep k s) (by linarith) (by linarith)

end Recursions

/-! ### 4. Closed-Form Trajectories, Exact Value Gaps, and Strict Improvement -/

section ClosedForms

/-- Critic difference at state `0` under weights `W`:
`Q^k(0, 0) - Q^k(0, 1) = 1/2 + (1/4) * 4^{-k}`. -/
theorem twoStateW_critic_diff_zero {QSeq : ℕ → Fin 2 × Fin 2 → ℝ}
    {πSeq : ℕ → Fin 2 → PMF (Fin 2)} (hQ0 : QSeq 0 = twoStateQ0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeq πSeq) (k : ℕ) :
    QSeq k (0, 0) - QSeq k (0, 1) = 1 / 2 + (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => rw [hQ0]; norm_num [twoStateQ0_apply]
  | succ k ih =>
    rw [twoState_critic_diff_succ (fun s ↦ by simp [twoStateWeightW_apply]) halg k 0, ih]
    simp only [twoStateWeightW_apply, ↓reduceIte, pow_succ]; ring

/-- Critic difference at state `1` under weights `W`: `Q^k(1, 0) - Q^k(1, 1) = 1/2` for `k ≥ 1`. -/
theorem twoStateW_critic_diff_one {QSeq : ℕ → Fin 2 × Fin 2 → ℝ}
    {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    QSeq k (1, 0) - QSeq k (1, 1) = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [twoState_critic_diff_succ (fun s ↦ by simp [twoStateWeightW_apply]) halg m 1]
  simp [twoStateWeightW_apply]

/-- Policy probability at state `0` under weights `W`:
`p_k(0) = 3/4 - (1/4) * 4^{-k}`. -/
theorem twoStateW_policy_zero {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeq πSeq) (k : ℕ) :
    (πSeq k 0 0).toReal = 3 / 4 - (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => rw [hPi0, twoStatePi0_toReal]; norm_num
  | succ k ih =>
    rw [twoState_policy_prob_succ isDiagWeight_twoStateWeightW
        (fun s ↦ by simp [twoStateWeightW_apply]) hQ0 halg k 0,
      ih, twoStateW_critic_diff_zero hQ0 halg k, pow_succ]
    ring

/-- Policy probability at state `1` under weights `W`:
`p_k(1) = 3/4` for every `k ≥ 1`. -/
theorem twoStateW_policy_one {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    (πSeq k 1 0).toReal = 3 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [Nat.zero_add, twoState_policy_prob_succ isDiagWeight_twoStateWeightW
        (fun s ↦ by simp [twoStateWeightW_apply]) hQ0 halg 0 1,
      hPi0, twoStatePi0_toReal, hQ0]
    norm_num [twoStateQ0_apply]
  | succ m ih =>
    rw [twoState_policy_prob_succ isDiagWeight_twoStateWeightW
        (fun s ↦ by simp [twoStateWeightW_apply]) hQ0 halg (m + 1) 1,
      ih (Nat.succ_pos m), twoStateW_critic_diff_one halg (Nat.succ_pos m)]
    norm_num

/-- Critic difference under identity weights `W' = I`: `Q'^k(s, 0) - Q'^k(s, 1) = 1/2` for `k ≥ 1`.
-/
theorem twoStateI_critic_diff {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightI QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) (s : Fin 2) :
    QSeq k (s, 0) - QSeq k (s, 1) = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [twoState_critic_diff_succ (fun _ ↦ rfl) halg m s]
  simp [twoStateWeightI_apply]

/-- Policy probability at state `0` under identity weights `W' = I`: `p'_k(0) = 3/4 - (1/8) *
2^{-k}` for every `k ≥ 1`. -/
theorem twoStateI_policy_zero {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightI QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    (πSeq k 0 0).toReal = 3 / 4 - (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [Nat.zero_add, twoState_policy_prob_succ isDiagWeight_twoStateWeightI
        (fun _ ↦ rfl) hQ0 halg 0 0,
      hPi0, twoStatePi0_toReal, hQ0]
    norm_num [twoStateQ0_apply]
  | succ m ih =>
    rw [twoState_policy_prob_succ isDiagWeight_twoStateWeightI
        (fun _ ↦ rfl) hQ0 halg (m + 1) 0,
      ih (Nat.succ_pos m), twoStateI_critic_diff halg (Nat.succ_pos m) 0, pow_succ]
    ring

/-- Policy probability at state `1` under identity weights `W' = I`: `p'_k(1) = 3/4` for every
`k ≥ 1`. -/
theorem twoStateI_policy_one {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightI QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    (πSeq k 1 0).toReal = 3 / 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [Nat.zero_add, twoState_policy_prob_succ isDiagWeight_twoStateWeightI
        (fun _ ↦ rfl) hQ0 halg 0 1,
      hPi0, twoStatePi0_toReal, hQ0]
    norm_num [twoStateQ0_apply]
  | succ m ih =>
    rw [twoState_policy_prob_succ isDiagWeight_twoStateWeightI
        (fun _ ↦ rfl) hQ0 halg (m + 1) 1,
      ih (Nat.succ_pos m), twoStateI_critic_diff halg (Nat.succ_pos m) 1]
    norm_num

/-- Exact value gap under nonuniform weights `W`:
`V_1^*(μ) - V_1^{π_k}(μ) = (1/16) * 16^{-k}` for every `k ≥ 1`. -/
theorem twoStateW_value_gap {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))}
    {hτ : (0 : ℝ) ≤ 1} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
      regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (πSeq k) twoStateMu =
      (1 / 16 : ℝ) * (16 : ℝ)⁻¹ ^ k := by
  rw [twoState_value_gap_eq, twoStateW_policy_zero hQ0 hPi0 halg k,
    twoStateW_policy_one hQ0 hPi0 halg hk]
  have hpow : ((4 : ℝ)⁻¹ ^ k) ^ 2 = (16 : ℝ)⁻¹ ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  linarith [show (3 / 4 - (1 / 4 : ℝ) * (4 : ℝ)⁻¹ ^ k - 3 / 4) ^ 2 + (3 / 4 - 3 / 4) ^ 2 =
    (1 / 16 : ℝ) * ((4 : ℝ)⁻¹ ^ k) ^ 2 by ring]

/-- Exact value gap under identity weights `W' = I`:
`V_1^*(μ) - V_1^{π'_k}(μ) = (1/64) * 4^{-k}` for every `k ≥ 1`. -/
theorem twoStateI_value_gap {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))}
    {hτ : (0 : ℝ) ≤ 1} {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    {QSeq : ℕ → Fin 2 × Fin 2 → ℝ} {πSeq : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0 : QSeq 0 = twoStateQ0) (hPi0 : πSeq 0 = twoStatePi0)
    (halg : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightI QSeq πSeq) {k : ℕ} (hk : 1 ≤ k) :
    regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
      regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (πSeq k) twoStateMu =
      (1 / 64 : ℝ) * (4 : ℝ)⁻¹ ^ k := by
  rw [twoState_value_gap_eq, twoStateI_policy_zero hQ0 hPi0 halg hk,
    twoStateI_policy_one hQ0 hPi0 halg hk]
  have hpow : ((2 : ℝ)⁻¹ ^ k) ^ 2 = (4 : ℝ)⁻¹ ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  linarith [show (3 / 4 - (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ k - 3 / 4) ^ 2 + (3 / 4 - 3 / 4) ^ 2 =
    (1 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 by ring]

/-- Nonuniform weights `W` achieve a strictly smaller value gap than identity weights `W' = I`
for every `k ≥ 2`, improving the exact exponential rate from `1/4` to `1/16`. -/
theorem twoStateW_value_gap_lt_twoStateI_value_gap
    {hh : IsSimplexMirror (halfSqNormMirror (A := Fin 2))} {hτ : (0 : ℝ) ≤ 1}
    {hγ₀ : (0 : ℝ) ≤ 1 / 2} {hγ₁ : (1 / 2 : ℝ) < 1}
    {QSeqW QSeqI : ℕ → Fin 2 × Fin 2 → ℝ} {πSeqW πSeqI : ℕ → Fin 2 → PMF (Fin 2)}
    (hQ0W : QSeqW 0 = twoStateQ0) (hPi0W : πSeqW 0 = twoStatePi0)
    (halgW : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightW QSeqW πSeqW)
    (hQ0I : QSeqI 0 = twoStateQ0) (hPi0I : πSeqI 0 = twoStatePi0)
    (halgI : IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
      (fun _ ↦ 1) twoStateWeightI QSeqI πSeqI) {k : ℕ} (hk : 2 ≤ k) :
    regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
      regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
        (πSeqW k) twoStateMu <
      regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
          (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
        regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
          (πSeqI k) twoStateMu := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  rw [twoStateW_value_gap hQ0W hPi0W halgW hk1, twoStateI_value_gap hQ0I hPi0I halgI hk1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : (16 : ℝ)⁻¹ ^ m ≤ (4 : ℝ)⁻¹ ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ m := by positivity
  rw [pow_add, pow_add]
  nlinarith [show (1 / 16 : ℝ) * ((16 : ℝ)⁻¹ ^ m * (16 : ℝ)⁻¹ ^ 2) =
      (1 / 4096 : ℝ) * (16 : ℝ)⁻¹ ^ m by ring,
    show (1 / 64 : ℝ) * ((4 : ℝ)⁻¹ ^ m * (4 : ℝ)⁻¹ ^ 2) =
      (1 / 1024 : ℝ) * (4 : ℝ)⁻¹ ^ m by ring]

/-- Joint non-vacuity witness: the two-state MDP with `twoStateP`, `twoStateR`,
`Optimization.halfSqNormMirror`, `twoStatePi0`, `twoStateWeightW`, `twoStateWeightI`, and
`twoStateMu` jointly inhabits all hypotheses of `value_gap_le_diagIteratedConst`, produces
explicit trajectories for both `W` and `I`, and exhibits strict improvement for all `k ≥ 2`. -/
theorem twoState_joint_nonvacuity :
    ∃ (QSeqW QSeqI : ℕ → Fin 2 × Fin 2 → ℝ) (πSeqW πSeqI : ℕ → Fin 2 → PMF (Fin 2)),
      IsNormalizedReward twoStateR ∧
      IsSimplexMirror (halfSqNormMirror (A := Fin 2)) ∧
      IsSimplexStrongConvex (halfSqNormMirror (A := Fin 2)) (1 / 2) ∧
      IsPolicyInteriorDom (halfSqNormMirror (A := Fin 2)) (πSeqW 0) ∧
      IsDiagWeight twoStateWeightW ∧
      IsDiagWeight twoStateWeightI ∧
      IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
        (fun _ ↦ 1) twoStateWeightW QSeqW πSeqW ∧
      IsExactDiagTDPMD twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2)
        (fun _ ↦ 1) twoStateWeightI QSeqI πSeqI ∧
      (∀ k,
        let hh := isSimplexMirror_halfSqNormMirror (Fin 2)
        let hτ : (0 : ℝ) ≤ 1 := by norm_num
        let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
        let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
        let hξ : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by norm_num
        regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
            (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
          regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
            (πSeqW (k + 1)) twoStateMu ≤
          densityRatioInfNorm twoStateMu
              (resolventVisitation twoStateP
                (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu hγ₀ hξ) *
            diagIteratedConst twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 (1 / 2) 1
              (resolventEffectiveDiscount twoStateP
                (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu hγ₀ hξ)
              twoStateWeightW
              (resolventVisitation twoStateP
                (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu hγ₀ hξ)
              (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁)
              (regOptQValue twoStateP twoStateR hh hτ hγ₀ hγ₁) QSeqW πSeqW k) ∧
      (∀ k, 2 ≤ k →
        let hh := isSimplexMirror_halfSqNormMirror (Fin 2)
        let hτ : (0 : ℝ) ≤ 1 := by norm_num
        let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
        let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
        regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
            (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
          regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
            (πSeqW k) twoStateMu <
          regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
              (regOptPolicy twoStateP twoStateR hh hτ hγ₀ hγ₁) twoStateMu -
            regPolicyDistValue twoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1 hγ₀ hγ₁
              (πSeqI k) twoStateMu) := by
  let hh := isSimplexMirror_halfSqNormMirror (Fin 2)
  have hτ : (0 : ℝ) ≤ 1 := by norm_num
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hη : ∀ _ : ℕ, (0 : ℝ) < 1 := fun _ ↦ by norm_num
  let seqW := exactDiagTDPMDSeq twoStateP twoStateR hh hτ (1 / 2) hη twoStateWeightW
    twoStateQ0 twoStatePi0
  let seqI := exactDiagTDPMDSeq twoStateP twoStateR hh hτ (1 / 2) hη twoStateWeightI
    twoStateQ0 twoStatePi0
  have halgW := isExactDiagTDPMD_exactDiagTDPMDSeq twoStateP twoStateR hh hτ (1 / 2) hη
    twoStateWeightW twoStateQ0 twoStatePi0
  have halgI := isExactDiagTDPMD_exactDiagTDPMDSeq twoStateP twoStateR hh hτ (1 / 2) hη
    twoStateWeightI twoStateQ0 twoStatePi0
  have hQ0W : (seqW 0).1 = twoStateQ0 := by dsimp only [seqW]; rw [exactDiagTDPMDSeq_zero]
  have hPi0W : (seqW 0).2 = twoStatePi0 := by dsimp only [seqW]; rw [exactDiagTDPMDSeq_zero]
  have hQ0I : (seqI 0).1 = twoStateQ0 := by dsimp only [seqI]; rw [exactDiagTDPMDSeq_zero]
  have hPi0I : (seqI 0).2 = twoStatePi0 := by dsimp only [seqI]; rw [exactDiagTDPMDSeq_zero]
  refine ⟨fun k ↦ (seqW k).1, fun k ↦ (seqI k).1, fun k ↦ (seqW k).2, fun k ↦ (seqI k).2,
    isNormalizedReward_twoStateR, hh, isSimplexStrongConvex_halfSqNormMirror_fin2,
    isPolicyInteriorDom_halfSqNormMirror _, isDiagWeight_twoStateWeightW,
    isDiagWeight_twoStateWeightI, halgW, halgI, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · exact (value_gap_le_diagIteratedConst twoStateP twoStateR hh hτ hγ₀ hγ₁ (by norm_num)
      isDiagWeight_twoStateWeightW twoStateMu (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1)
      (isPolicyInteriorDom_halfSqNormMirror _) halgW k).2
  · exact twoStateW_value_gap_lt_twoStateI_value_gap hQ0W hPi0W halgW hQ0I hPi0I halgI hk

end ClosedForms

end Papers.arxiv_2609_39837

end
end
