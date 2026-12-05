module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.ErrorDecompConcrete
public import Papers.arxiv_2608_23554.EffectiveTC

/-!
# Pure Masking Boundary ($p_M = 1$): Semigroup, Sampler Bridge, and Error Decomposition

This module formalizes the $p_M = 1$ (pure masking) boundary of the remasking process in
`arXiv:2608.23554v1` by reducing to the reachable $(S + 1)$-state alphabet `Option (Fin S)`
(via `optEmb : Option (Fin S) → RemaskState S`, `optMaskQtok`, `optMaskTransition`, `optLiftDist`
from `EffectiveTC.lean`) and transporting sampler distributions and KL divergences back to
`RemaskState S`:

1. **Semigroup, sampler bridge, and Proposition 1 at $p_M = 1$**:
   `optMaskTransition_eq_exp`, `samplerParallelKernel_eq_markovFlow_mask`,
   `samplerMultiStepDist_eq_ctmcMultiStepFlow_mask`, `samplerMultiStepDist_eq_markovFlow_mask`,
   `samplerMultiStepDist_remask_one_eq_opt`, and `discreteKLDiv_remask_one_eq_opt`.
2. **Error decomposition at $p_M = 1$ ($q_0 > 0$)**:
   `twoTimeLooJoint_optMask_pos`, `optMask_twoTimeLooCondProb_eq`, `optMask_inflow_true_and_hat`,
   and `thm_main_err_decomp_mask_pos` (Proposition 2).

## Main declarations

- `Papers.arxiv_2608_23554.optTokenLift`,
  `Papers.arxiv_2608_23554.optMaskTransition_eq_exp`,
  `Papers.arxiv_2608_23554.optMaskSamplerKernel`,
  `Papers.arxiv_2608_23554.samplerParallelKernel_eq_markovFlow_mask`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_ctmcMultiStepFlow_mask`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_markovFlow_mask`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_remask_one_eq_opt`,
  `Papers.arxiv_2608_23554.discreteKLDiv_remask_one_eq_opt`.
- `Papers.arxiv_2608_23554.twoTimeLooJoint_optMask_pos`,
  `Papers.arxiv_2608_23554.optMask_twoTimeLooCondProb_eq`,
  `Papers.arxiv_2608_23554.optMask_inflow_true_and_hat`,
  `Papers.arxiv_2608_23554.thm_main_err_decomp_mask_pos`.

## Source correspondence

- `setting.tex` (lines 42–46, 194–198):
  `optMaskTransition_eq_exp`, `samplerParallelKernel_eq_markovFlow_mask`,
  `samplerMultiStepDist_eq_ctmcMultiStepFlow_mask`, `samplerMultiStepDist_eq_markovFlow_mask`.
- `results.tex`:
  `thm_main_err_decomp_mask_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory Real Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Reachable `Option (Fin S)` Semigroup, Sampler Bridge, and Proposition 1 at $p_M = 1$ -/

section MaskingSemigroupAndBridge

variable {d : ℕ}

/-- Token lift from `Fin S → ℝ` to `Option (Fin S) → ℝ` assigning $0$ to `none` (`MASK`). -/
def optTokenLift {S : ℕ} (p0 : Fin S → ℝ) : Option (Fin S) → ℝ
  | some c => p0 c
  | none => 0

lemma optTokenLift_def {S : ℕ} (p0 : Fin S → ℝ) (b : Option (Fin S)) :
    optTokenLift p0 b = match b with | some c => p0 c | none => 0 := by
  unfold optTokenLift; rfl

@[simp, grind =]
lemma optTokenLift_some {S : ℕ} (p0 : Fin S → ℝ) (c : Fin S) :
    optTokenLift p0 (some c) = p0 c := optTokenLift_def p0 (some c)

@[simp, grind =]
lemma optTokenLift_none {S : ℕ} (p0 : Fin S → ℝ) :
    optTokenLift p0 none = 0 := optTokenLift_def p0 none

lemma optMaskQtok_nonneg (S : ℕ) (a b : Option (Fin S)) : 0 ≤ optMaskQtok S a b := by
  cases b <;> simp [optMaskQtok_apply_some, optMaskQtok_apply_none]

lemma sum_optMaskQtok_row (S : ℕ) (a : Option (Fin S)) :
    ∑ b : Option (Fin S), optMaskQtok S a b = 1 := by
  rw [Fintype.sum_option]
  simp [optMaskQtok_apply_some, optMaskQtok_apply_none]

lemma optMaskTransition_zero (S : ℕ) : optMaskTransition S 0 = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [optMaskTransition_some_some, optMaskTransition_some_none,
      optMaskTransition_none_some, optMaskTransition_none_none, Matrix.one_apply]

lemma optMaskTransition_mul (S : ℕ) (u v : ℝ) :
    optMaskTransition S u * optMaskTransition S v = optMaskTransition S (u + v) := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  have hexp : Real.exp (-u) * Real.exp (-v) = Real.exp (-(u + v)) := by
    rw [← Real.exp_add]; congr 1; ring
  cases a with
  | some c =>
    cases b with
    | some c' =>
      simp only [optMaskTransition_some_none, optMaskTransition_none_some, mul_zero, zero_add,
        optMaskTransition_some_some]
      by_cases hcc : c = c'
      · subst hcc
        rw [sum_eq_single c]
        · simp [hexp]
        · intro x _ hxc; simp [Ne.symm hxc]
        · simp
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hcc]
        refine sum_eq_zero fun x _ ↦ ?_
        by_cases hcx : c = x
        · subst hcx; simp [hcc]
        · simp [hcx]
    | none =>
      simp only [optMaskTransition_some_none, optMaskTransition_none_none, mul_one,
        optMaskTransition_some_some]
      rw [sum_eq_single c]
      · simp only [↓reduceIte]; linarith
      · intro x _ hxc; simp [Ne.symm hxc]
      · simp
  | none =>
    cases b <;> simp [optMaskTransition_none_some, optMaskTransition_none_none]

/-- Matrix-exponential identification of `optMaskTransition S t`. -/
theorem optMaskTransition_eq_exp (S : ℕ) (t : ℝ) :
    optMaskTransition S t = NormedSpace.exp (t • coordRateMatrix (optMaskQtok S)) :=
  eq_exp_smul_of_hasDerivAt (coordRateMatrix (optMaskQtok S)) (optMaskTransition S)
    (optMaskTransition_zero S) (hasDerivAt_optMaskTransition S) t

lemma optMaskTransition_nonneg (S : ℕ) {t : ℝ} (ht : 0 ≤ t) (a b : Option (Fin S)) :
    0 ≤ optMaskTransition S t a b := by
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  cases a with
  | some c =>
    cases b with
    | some c' => rw [optMaskTransition_some_some]; split_ifs <;> positivity
    | none => rw [optMaskTransition_some_none]; linarith
  | none =>
    cases b with
    | some c' => rw [optMaskTransition_none_some]
    | none => rw [optMaskTransition_none_none]; norm_num

lemma sum_optTokenLift_mul_transition (S : ℕ) (t : ℝ) {p0 : Fin S → ℝ}
    (hp0 : ∑ c : Fin S, p0 c = 1) (b : Option (Fin S)) :
    ∑ c : Option (Fin S), optTokenLift p0 c * optMaskTransition S t c b =
      match b with
      | some c => p0 c * Real.exp (-t)
      | none => 1 - Real.exp (-t) := by
  rw [Fintype.sum_option]
  cases b with
  | some c =>
    simp only [optTokenLift_none, zero_mul, zero_add, optTokenLift_some,
      optMaskTransition_some_some]
    rw [sum_eq_single c]
    · simp
    · intro x _ hxc; simp [hxc]
    · simp
  | none =>
    simp only [optTokenLift_none, zero_mul, zero_add, optTokenLift_some,
      optMaskTransition_some_none, ← sum_mul, hp0, one_mul]

lemma sum_optTokenLift_mul_transition_pos (S : ℕ) {t : ℝ} (ht : 0 < t) {p0 : Fin S → ℝ}
    (hp0_pos : ∀ c, 0 < p0 c) (hp0_sum : ∑ c : Fin S, p0 c = 1) (b : Option (Fin S)) :
    0 < ∑ c : Option (Fin S), optTokenLift p0 c * optMaskTransition S t c b := by
  rw [sum_optTokenLift_mul_transition S t hp0_sum b]
  cases b with
  | some c => exact mul_pos (hp0_pos c) (Real.exp_pos (-t))
  | none => exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

lemma estTimeCondProb_remask_one_optEmb (S : ℕ) {r : ℝ} (hr : r ≠ 0) {p0 : Fin S → ℝ}
    (hp0_sum : ∑ c : Fin S, p0 c = 1) (b : Option (Fin S)) :
    estTimeCondProb (remaskTokenLift p0) (remaskNu S 1 r) r (optEmb b) =
      ∑ c : Option (Fin S), optTokenLift p0 c * optMaskTransition S r c b := by
  obtain ⟨hnu_tok, _, hnu_msk⟩ := remaskNu_of_pM_eq_one S hr
  rw [sum_optTokenLift_mul_transition S r hp0_sum b]
  cases b with
  | some c =>
    rw [optEmb_some, estTimeCondProb_apply, remaskTokenLift_token, hnu_tok c]; ring
  | none =>
    rw [optEmb_none, estTimeCondProb_apply, remaskTokenLift_mask, hnu_msk]; ring

/-- Single-coordinate sampling kernel of Algorithm 1 on `Option (Fin S)` at $p_M = 1$. -/
def optMaskSamplerKernel (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ) :
    Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ :=
  fun i z b ↦
    coordBayesKernel (optMaskTransition S (ℓ - u))
      (fun a ↦ ∑ c : Option (Fin S),
        optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S u c a)
      (fun a ↦ ∑ c : Option (Fin S),
        optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S ℓ c a)
      (z i) b

lemma optMaskSamplerKernel_def (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ) :
    optMaskSamplerKernel S u ℓ p0Hat = fun i z b ↦
      coordBayesKernel (optMaskTransition S (ℓ - u))
        (fun a ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S u c a)
        (fun a ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S ℓ c a)
        (z i) b := by
  unfold optMaskSamplerKernel; rfl

@[simp, grind =]
lemma optMaskSamplerKernel_apply (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (i : Fin d) (z : Fin d → Option (Fin S)) (b : Option (Fin S)) :
    optMaskSamplerKernel S u ℓ p0Hat i z b =
      coordBayesKernel (optMaskTransition S (ℓ - u))
        (fun a ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S u c a)
        (fun a ↦ ∑ c : Option (Fin S),
          optTokenLift (p0Hat i (eraseCoord z i)) c * optMaskTransition S ℓ c a)
        (z i) b := by
  rw [optMaskSamplerKernel_def]

/-- **Proposition 1 (`\label{prop:sampler}`, `setting.tex`, lines 241–246) at $p_M = 1$**:
for any strictly positive leave-one-out denoiser `p0Hat` summing to $1$ and $0 < u \le \ell$, the
parallel masking sampler kernel on `Option (Fin S)` equals `Matrix.markovFlow` of the clamped
reverse generator `clampedReverseGen (optMaskQtok S)`. -/
theorem samplerParallelKernel_eq_markovFlow_mask (S : ℕ) {u ℓ : ℝ} (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0_pos : ∀ i zMinus c, 0 < p0Hat i zMinus c)
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (xEll : Fin d → Option (Fin S)) (xU : Fin d → Option (Fin S)) :
    samplerParallelKernel (optMaskSamplerKernel S u ℓ p0Hat) xEll xU =
      Matrix.markovFlow
        (clampedReverseGen (optMaskQtok S) (fun i zM ↦ optTokenLift (p0Hat i zM)) u ℓ xEll)
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
  have hp_exp : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : Option (Fin S)),
      0 < ∑ c : Option (Fin S), optTokenLift (p0Hat i (eraseCoord xEll i)) c *
        NormedSpace.exp (r • coordRateMatrix (optMaskQtok S)) c b := by
    intro r hr i b
    simp_rw [← optMaskTransition_eq_exp]
    exact sum_optTokenLift_mul_transition_pos S (lt_of_lt_of_le hu hr.1)
      (hp0_pos i _) (hp0_sum i _) b
  have hpar := samplerParallelKernel_eq_markovFlow (optMaskQtok S)
    (fun a b _ ↦ optMaskQtok_nonneg S a b)
    (fun i zM ↦ optTokenLift (p0Hat i zM)) huℓ xEll hp_exp xU
  refine Eq.trans ?_ hpar
  rw [samplerParallelKernel_apply, samplerParallelKernel_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [optMaskSamplerKernel_apply]
  simp_rw [optMaskTransition_eq_exp]

/-- **Proposition 1 (`\label{prop:sampler}`, multi-step flow equivalence at $p_M = 1$, general
denoiser)** on the reachable $(S + 1)$-state alphabet `Option (Fin S)`. -/
theorem samplerMultiStepDist_eq_ctmcMultiStepFlow_mask (S : ℕ)
    (T : ℝ) (t : ℕ → ℝ) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → Option (Fin S)) → ℝ)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0_pos : ∀ k i zMinus c, 0 < p0Hat k i zMinus c)
    (hp0_sum : ∀ k i zMinus, ∑ c : Fin S, p0Hat k i zMinus c = 1)
    (N : ℕ) (ht_lt : ∀ k < N, t (k + 1) < T)
    {k : ℕ} (hk : k ≤ N) (z : Fin d → Option (Fin S)) :
    let μ := fun m ↦ optMaskSamplerKernel S (T - t (m + 1)) (T - t m) (p0Hat m)
    let Q_piece := fun m zEll ↦
      clampedReverseGen (optMaskQtok S) (fun i zM ↦ optTokenLift (p0Hat m i zM))
        (T - t (m + 1)) (T - t m) zEll
    samplerMultiStepDist p0 μ k z = ctmcMultiStepFlow p0 Q_piece t k z := by
  intro μ Q_piece
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [samplerMultiStepDist_succ, samplerStepDist_def, ctmcMultiStepFlow_succ]
    refine sum_congr rfl fun zEll _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) zEll]
    congr 1
    have hu : 0 < T - t (k + 1) := sub_pos.mpr (ht_lt k hk)
    have hpar := samplerParallelKernel_eq_markovFlow_mask S hu (sub_le_sub_left (ht_mono k) T)
      (p0Hat k) (hp0_pos k) (hp0_sum k) zEll z
    rwa [show (T - t k) - (T - t (k + 1)) = t (k + 1) - t k by ring] at hpar

/-- **Proposition 1 (`\label{prop:sampler}`, multi-step `Matrix.markovFlow` equivalence at
$p_M = 1$, coordinate-factorized denoiser)** on `Option (Fin S)`. -/
theorem samplerMultiStepDist_eq_markovFlow_mask (S : ℕ)
    (T : ℝ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → Option (Fin S)) → ℝ) (p0Hat : ℕ → Fin d → Fin S → ℝ)
    (hp0_pos : ∀ k i c, 0 < p0Hat k i c)
    (hp0_sum : ∀ k i, ∑ c : Fin S, p0Hat k i c = 1)
    (N : ℕ) (ht_lt : ∀ k < N, t (k + 1) < T)
    {k : ℕ} (hk : k ≤ N) :
    let μ := fun m ↦ optMaskSamplerKernel S (T - t (m + 1)) (T - t m) (fun i _ ↦ p0Hat m i)
    let Q_piece := fun m ↦
      if m < N then
        clampedReverseGen (optMaskQtok S) (fun i _ ↦ optTokenLift (p0Hat m i))
          (T - t (m + 1)) (T - t m) (fun _ ↦ none)
      else fun _ ↦ 0
    Matrix.IsLocallyIntegrableGenerator (concatPieceGenerator Q_piece t k) ∧
      ∀ z : Fin d → Option (Fin S),
        samplerMultiStepDist p0 μ k z =
          Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) z := by
  intro μ Q_piece
  have hpos_exp : ∀ (m : ℕ) (_hm : m < N),
      ∀ r ∈ Set.Icc (T - t (m + 1)) (T - t m), ∀ (i : Fin d) (b : Option (Fin S)),
        0 < ∑ c : Option (Fin S), optTokenLift (p0Hat m i) c *
          NormedSpace.exp (r • coordRateMatrix (optMaskQtok S)) c b := by
    intro m hm r hr i b
    simp_rw [← optMaskTransition_eq_exp]
    have hr_pos : 0 < r := lt_of_lt_of_le (sub_pos.mpr (ht_lt m hm)) hr.1
    exact sum_optTokenLift_mul_transition_pos S hr_pos (hp0_pos m i) (hp0_sum m i) b
  have hgen_piece : ∀ m : ℕ, Matrix.IsLocallyIntegrableGenerator (Q_piece m) := by
    intro m; dsimp only [Q_piece]; split_ifs with hm
    · exact isLocallyIntegrableGenerator_clampedReverseGen (optMaskQtok S)
        (fun a b _ ↦ optMaskQtok_nonneg S a b) (fun i _ ↦ optTokenLift (p0Hat m i))
        (sub_le_sub_left (ht_mono m) T) (fun _ ↦ none) (hpos_exp m hm)
    · exact Matrix.isLocallyIntegrableGenerator_const Matrix.isMarkovGenerator_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨?_, fun z ↦ ?_⟩
    · rw [concatPieceGenerator_zero]; exact hgen_piece 0
    · rw [concatPieceGenerator_zero, ht0, Matrix.markovFlow_zero]; rfl
  · let μ' : ℕ → Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ :=
      fun m ↦ if m < N then μ m else fun i z b ↦ if b = z i then 1 else 0
    have hmain := samplerMultiStepDist_eq_markovFlow p0 μ' t ht0 ht_mono Q_piece hgen_piece
      (fun m zEll zU ↦ ?_) k
    · have hμ_eq : ∀ m ≤ N, samplerMultiStepDist p0 μ' m = samplerMultiStepDist p0 μ m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [samplerMultiStepDist_succ, ihm (Nat.le_of_succ_le hm), μ']
          congr 1; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      rw [hμ_eq k hk] at hmain
      exact hmain
    · dsimp only [μ', Q_piece]; split_ifs with hm
      · have hu : 0 < T - t (m + 1) := sub_pos.mpr (ht_lt m hm)
        have hpar := samplerParallelKernel_eq_markovFlow_mask S hu
          (sub_le_sub_left (ht_mono m) T) (fun i _ ↦ p0Hat m i)
          (fun i _ c ↦ hp0_pos m i c) (fun i _ ↦ hp0_sum m i) zEll zU
        rwa [show (T - t m) - (T - t (m + 1)) = t (m + 1) - t m by ring] at hpar
      · rw [Matrix.markovFlow_apply,
          Matrix.markovEvolution_const Matrix.isMarkovGenerator_zero le_rfl
            (sub_nonneg.mpr (ht_mono m)), sub_zero, smul_zero, NormedSpace.exp_zero]
        by_cases hEq : zU = zEll
        · subst hEq; simp [samplerParallelKernel_apply]
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hEq
          have hlhs : samplerParallelKernel (fun i z b ↦ if b = z i then (1 : ℝ) else 0) zEll zU =
              0 := by
            rw [samplerParallelKernel_apply]
            exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
          rw [hlhs]; symm
          exact sum_eq_zero fun y _ ↦ by
            by_cases hy : y = zEll
            · subst hy; simp [Matrix.one_apply_ne (Ne.symm hEq)]
            · simp [hy]

lemma remaskSamplerKernel_one_optEmb (S : ℕ) {u ℓ : ℝ} (hu : u ≠ 0) (hℓ : ℓ ≠ 0)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0_sum : ∀ i xMinus, ∑ c : Fin S, p0Hat i xMinus c = 1)
    (i : Fin d) (z : Fin d → Option (Fin S)) (b : Option (Fin S)) :
    remaskSamplerKernel S 1 u ℓ p0Hat i (optEmb ∘ z) (optEmb b) =
      optMaskSamplerKernel S u ℓ (fun i zM ↦ p0Hat i (optEmb ∘ zM)) i z b := by
  rw [remaskSamplerKernel_apply, optMaskSamplerKernel_apply,
    coordBayesKernel_apply, coordBayesKernel_apply]
  have herase : eraseCoord (optEmb ∘ z) i = optEmb ∘ eraseCoord z i := rfl
  rw [herase, Function.comp_apply,
    estTimeCondProb_remask_one_optEmb S hu (hp0_sum i _) b,
    estTimeCondProb_remask_one_optEmb S hℓ (hp0_sum i _) (z i)]
  have htr : remaskTransition S 1 (ℓ - u) (optEmb b) (optEmb (z i)) =
      optMaskTransition S (ℓ - u) b (z i) := by
    cases b with
    | some c =>
      rw [optEmb_some]
      exact remaskTransition_one_optEmb S (ℓ - u) c (z i)
    | none =>
      cases z i <;>
        simp [optEmb_none, optEmb_some, remaskTransition_mask_token, remaskTransition_mask_mask,
          optMaskTransition_none_some, optMaskTransition_none_none]
  rw [htr]

lemma remaskSamplerKernel_one_remask (S : ℕ) {u ℓ : ℝ} (hu : u ≠ 0)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) (z : Fin d → RemaskState S) :
    remaskSamplerKernel S 1 u ℓ p0Hat i z .remask = 0 := by
  rw [remaskSamplerKernel_apply, coordBayesKernel_apply, estTimeCondProb_apply,
    remaskTokenLift_remask, (remaskNu_of_pM_eq_one S hu).2.1]
  simp

private lemma exists_remask_of_not_optEmb_vec {S : ℕ} (x : Fin d → RemaskState S)
    (hnot : ∀ z : Fin d → Option (Fin S), optEmb ∘ z ≠ x) :
    ∃ i : Fin d, x i = .remask := by
  by_contra! hall
  let z : Fin d → Option (Fin S) := fun k ↦
    match x k with | .token c => some c | .mask => none | .remask => none
  refine hnot z (funext fun k ↦ ?_)
  have hk := hall k
  cases hxk : x k <;> simp [z, hxk, optEmb_some, optEmb_none] at hk ⊢

/-- Multi-step bridge at $p_M = 1$: when `pInit` vanishes on tuples containing `.remask`,
`samplerMultiStepDist pInit μ_remask k` vanishes on tuples containing `.remask` and agrees on
`optEmb ∘ z` with `samplerMultiStepDist (pInit ∘ (optEmb ∘ ·)) μ_opt k z`. -/
theorem samplerMultiStepDist_remask_one_eq_opt (S : ℕ)
    (pInit : (Fin d → RemaskState S) → ℝ)
    (hpInit_remask : ∀ x, (∃ i, x i = .remask) → pInit x = 0)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ) (hTN : t (Fin.last N) < T)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1) :
    let μRem : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S 1 (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    let μOpt : ℕ → Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ := fun k ↦
      optMaskSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k)
        (fun i zM ↦ p0Hat k i (optEmb ∘ zM))
    ∀ m ≤ N,
      (∀ x, (∃ i, x i = .remask) → samplerMultiStepDist pInit μRem m x = 0) ∧
      (∀ z : Fin d → Option (Fin S),
        samplerMultiStepDist pInit μRem m (optEmb ∘ z) =
          samplerMultiStepDist (fun z0 ↦ pInit (optEmb ∘ z0)) μOpt m z) := by
  intro μRem μOpt m hm
  induction m with
  | zero => exact ⟨hpInit_remask, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨ih_rem, ih_opt⟩ := ih (Nat.le_of_succ_le hm)
    let kFin : Fin N := ⟨k, hm⟩
    have hu_pos : 0 < T - gridTime t (k + 1) := by
      have h1 : gridTime t (k + 1) = t kFin.succ := gridTime_succ t kFin
      have hle : t kFin.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last kFin.succ)
      linarith
    have hℓ_pos : 0 < T - gridTime t k := by
      have h1 : gridTime t k = t kFin.castSucc := gridTime_castSucc t kFin
      have h2 : gridTime t (k + 1) = t kFin.succ := gridTime_succ t kFin
      linarith [ht_mono kFin]
    constructor
    · intro x ⟨i, hi⟩
      rw [samplerMultiStepDist_succ, samplerStepDist_def]
      refine sum_eq_zero fun xEll _ ↦ mul_eq_zero.mpr (Or.inr ?_)
      rw [samplerParallelKernel_apply]
      refine prod_eq_zero (mem_univ i) ?_
      rw [hi]
      exact remaskSamplerKernel_one_remask S hu_pos.ne' (p0Hat k) i xEll
    · intro z
      rw [samplerMultiStepDist_succ, samplerStepDist_def,
        samplerMultiStepDist_succ, samplerStepDist_def]
      let emb : (Fin d → Option (Fin S)) → (Fin d → RemaskState S) := fun z0 ↦ optEmb ∘ z0
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦
        funext fun i ↦ optEmb_injective (congrFun h i)
      have hsub : (∑ xEll : Fin d → RemaskState S,
            samplerMultiStepDist pInit μRem k xEll *
              samplerParallelKernel (μRem k) xEll (emb z)) =
          ∑ xEll ∈ univ.image emb,
            samplerMultiStepDist pInit μRem k xEll *
              samplerParallelKernel (μRem k) xEll (emb z) := by
        refine (sum_subset (subset_univ _) fun xEll _ hnot ↦ ?_).symm
        have hall : ∀ z0, emb z0 ≠ xEll := fun z0 hz ↦ hnot (mem_image.mpr ⟨z0, mem_univ z0, hz⟩)
        rw [ih_rem xEll (exists_remask_of_not_optEmb_vec xEll hall), zero_mul]
      rw [hsub, sum_image fun _ _ _ _ h ↦ hemb_inj h]
      refine sum_congr rfl fun zEll _ ↦ ?_
      rw [ih_opt zEll]
      congr 1
      rw [samplerParallelKernel_apply, samplerParallelKernel_apply]
      refine prod_congr rfl fun i _ ↦ ?_
      exact remaskSamplerKernel_one_optEmb S hu_pos.ne' hℓ_pos.ne' (p0Hat k) (hp0_sum k) i zEll
        (z i)

/-- KL divergence bridge at $p_M = 1$: when $q$ vanishes on tuples containing `.remask`,
`discreteKLDiv q p` equals `discreteKLDiv` of the restrictions to `Option (Fin S)`. -/
theorem discreteKLDiv_remask_one_eq_opt (S : ℕ)
    {q p : (Fin d → RemaskState S) → ℝ}
    (hq_rem : ∀ x, (∃ i, x i = .remask) → q x = 0) :
    discreteKLDiv q p =
      discreteKLDiv (fun z : Fin d → Option (Fin S) ↦ q (optEmb ∘ z))
        (fun z : Fin d → Option (Fin S) ↦ p (optEmb ∘ z)) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  let emb : (Fin d → Option (Fin S)) → (Fin d → RemaskState S) := fun z ↦ optEmb ∘ z
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦
    funext fun i ↦ optEmb_injective (congrFun h i)
  have hsub : (∑ x : Fin d → RemaskState S, q x * Real.log (q x / p x)) =
      ∑ x ∈ univ.image emb, q x * Real.log (q x / p x) := by
    refine (sum_subset (subset_univ _) fun x _ hnot ↦ ?_).symm
    have hall : ∀ z, emb z ≠ x := fun z hz ↦ hnot (mem_image.mpr ⟨z, mem_univ z, hz⟩)
    rw [hq_rem x (exists_remask_of_not_optEmb_vec x hall), zero_mul]
  rw [hsub, sum_image fun _ _ _ _ h ↦ hemb_inj h]

end MaskingSemigroupAndBridge

/-! ### 2. Error Decomposition at $p_M = 1$ ($q_0 > 0$) -/

section MaskingErrorDecomp

variable {d : ℕ}

lemma twoTimeLooJoint_optMask_pos (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0)
    {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (i : Fin d)
    (zMinus : {j : Fin d // j ≠ i} → Option (Fin S)) (b : Option (Fin S)) :
    0 < twoTimeLooJoint (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
      (fun _ ↦ optMaskTransition S (v - t)) i zMinus b := by
  have htv : optMaskTransition S t * optMaskTransition S (v - t) = optMaskTransition S v := by
    rw [optMaskTransition_mul, add_sub_cancel]
  rw [twoTimeLooJoint_def]
  have hsum : (∑ x0 : Fin d → Option (Fin S), optLiftDist q0 x0 *
        optMaskTransition S t (x0 i) b *
        ∏ j : {j : Fin d // j ≠ i},
          (optMaskTransition S t * optMaskTransition S (v - t)) (x0 j.1) (zMinus j)) =
      ∑ x0 : Fin d → Fin S, q0 x0 * optMaskTransition S t (some (x0 i)) b *
        ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S v (some (x0 j.1)) (zMinus j) := by
    simp_rw [htv, optLiftDist_def, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    rw [sum_eq_single (fun k ↦ some (x0 k))]
    · simp
    · intro z _ hne; simp [hne]
    · simp
  rw [hsum]
  let c0 : Fin S := ⟨0, NeZero.pos S⟩
  let x0Star : Fin d → Fin S := fun k ↦
    if h : k = i then match b with | some c => c | none => c0
    else match zMinus ⟨k, h⟩ with | some c => c | none => c0
  have hterm_pos : 0 < q0 x0Star * optMaskTransition S t (some (x0Star i)) b *
      ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S v (some (x0Star j.1)) (zMinus j) := by
    refine mul_pos (mul_pos (hq0_pos x0Star) ?_) (prod_pos fun j _ ↦ ?_)
    · cases b with
      | some c =>
        have hi : x0Star i = c := by simp [x0Star]
        rw [hi, optMaskTransition_some_some]; simp [Real.exp_pos]
      | none =>
        rw [optMaskTransition_some_none]
        exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    · cases hz : zMinus j with
      | some c =>
        have hj : x0Star j.1 = c := by simp [x0Star, j.2, hz]
        rw [hj, optMaskTransition_some_some]; simp [Real.exp_pos]
      | none =>
        rw [optMaskTransition_some_none]
        exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact lt_of_lt_of_le hterm_pos
    (single_le_sum (f := fun x0 : Fin d → Fin S ↦ q0 x0 * optMaskTransition S t (some (x0 i)) b *
        ∏ j : {j : Fin d // j ≠ i}, optMaskTransition S v (some (x0 j.1)) (zMinus j))
      (fun x0 _ ↦ mul_nonneg (mul_nonneg (hq0_pos x0).le (optMaskTransition_nonneg S ht.le _ _))
        (prod_nonneg fun j _ ↦ optMaskTransition_nonneg S hv.le _ _)) (mem_univ x0Star))

lemma optMask_twoTimeLooCondProb_eq (S : ℕ) [NeZero S]
    {q0 : (Fin d → Fin S) → ℝ} (hq0_pos : ∀ x0, 0 < q0 x0)
    {t v : ℝ} (hv : 0 < v) (i : Fin d)
    (zMinus : {j : Fin d // j ≠ i} → Option (Fin S)) (b : Option (Fin S)) :
    let p0True : Fin S → ℝ := fun c ↦
      twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S v)
        i zMinus (some c)
    twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ optMaskTransition S t)
      (fun _ ↦ optMaskTransition S (v - t)) i zMinus b =
      match b with
      | some c => p0True c * Real.exp (-t)
      | none => 1 - Real.exp (-t) := by
  intro p0True
  have hmul : ∀ j : Fin d, optMaskTransition S t * optMaskTransition S (v - t) =
      optMaskTransition S v := fun _ ↦ by rw [optMaskTransition_mul, add_sub_cancel]
  have hsum_opt : ∀ a : Option (Fin S),
      twoTimeLooCondProb (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S v) i zMinus a =
        optTokenLift p0True a := by
    intro a
    cases a with
    | some c => rfl
    | none =>
      rw [optTokenLift_none]
      rw [twoTimeLooCondProb_eq_div_looMarginal (optLiftDist q0) i
        (fun a ↦ by simp [Matrix.one_apply]) (sum_optMaskTransition_row S v) zMinus none]
      have hnum : twoTimeLooJoint (optLiftDist q0) (fun _ ↦ 1) (fun _ ↦ optMaskTransition S v)
          i zMinus none = 0 := by
        rw [twoTimeLooJoint_def]
        refine sum_eq_zero fun x0 _ ↦ ?_
        by_cases hx : ∃ y0 : Fin d → Fin S, x0 = fun k ↦ some (y0 k)
        · obtain ⟨y0, rfl⟩ := hx; simp
        · have h0 : optLiftDist q0 x0 = 0 := by
            rw [optLiftDist_def]
            exact sum_eq_zero fun y0 _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hx ⟨y0,
              h'⟩)
          simp [h0]
      rw [hnum, zero_div]
  have hsum_p0 : ∑ c : Fin S, p0True c = 1 := by
    have hloo_ne : looMarginal
        (forwardMarginal (optLiftDist q0) (fun _ ↦ (1 : Matrix (Option (Fin S)) _ ℝ) *
          optMaskTransition S v)) i zMinus ≠ 0 := by
      simp only [Matrix.one_mul]
      have hpos := optMask_marginal_pos S hq0_pos hv (insertCoord i zMinus none)
      have hle := le_looMarginal (fun z ↦ (optMask_marginal_pos S hq0_pos hv z).le)
        (insertCoord i zMinus none) i
      rw [eraseCoord_insertCoord] at hle
      exact (lt_of_lt_of_le hpos hle).ne'
    have htot := sum_twoTimeLooCondProb (optLiftDist q0) (Pt := fun _ ↦ 1)
      (PΔ := fun _ ↦ optMaskTransition S v) i (fun _ ↦ by simp [Matrix.one_apply])
      (sum_optMaskTransition_row S v) zMinus hloo_ne
    rw [Fintype.sum_option, hsum_opt none, optTokenLift_none, zero_add] at htot
    exact htot
  rw [twoTimeLooCondProb_eq_sum_one (optLiftDist q0) i hmul
    (sum_optMaskTransition_row S v) zMinus b]
  simp_rw [hsum_opt]
  exact sum_optTokenLift_mul_transition S t hsum_p0 b

lemma optMask_inflow_true_and_hat (S : ℕ)
    {p : Option (Fin S) → ℝ} (hp_sum : ∑ a : Option (Fin S), p a = 1) (b : Option (Fin S)) :
    ∑ a : Option (Fin S), optMaskQtok S a b * p a =
      match b with | some _ => 0 | none => 1 := by
  cases b with
  | some c => simp [optMaskQtok_apply_some]
  | none => simp [optMaskQtok_apply_none, hp_sum]

/-- **Proposition 2 at $p_M = 1$ ($q_0 > 0$)**:
multi-step KL error decomposition on `Option (Fin S)` for the pure masking process. -/
theorem thm_main_err_decomp_mask_pos (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_pos : ∀ x0, 0 < q0 x0)
    (pInit : (Fin d → Option (Fin S)) → ℝ) (hpInit_pos : ∀ z, 0 < pInit z)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Option (Fin S)) → Fin S → ℝ)
    (hp0Hat_pos : ∀ k i zMinus c, 0 < p0Hat k i zMinus c)
    (hp0Hat_sum : ∀ k i zMinus, ∑ c : Fin S, p0Hat k i zMinus c = 1) :
    let qOpt := optLiftDist q0
    let P := fun r (_ : Fin d) ↦ optMaskTransition S r
    let q := fun r ↦ forwardMarginal qOpt (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let sTrue := fun r ↦ concreteScore (q r)
    let pHat := fun k r i zM b ↦
      ∑ c : Option (Fin S), optTokenLift (p0Hat k i zM) c * optMaskTransition S r c b
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qOpt (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    let μ : ℕ → Fin d → (Fin d → Option (Fin S)) → Option (Fin S) → ℝ := fun k ↦
      optMaskSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      discreteKLDiv (q T) pInit +
        (∑ k : Fin N, approxErrStep (fun _ ↦ optMaskQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)) +
        (∑ k : Fin N, discrErrStep (fun _ ↦ optMaskQtok S) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc)) := by
  intro qOpt P q qJoint sTrue pHat sTilde sHat μ
  have hmain := thm_main_err_decomp_exp_multiStep (optMaskQtok S)
    (fun a b _ ↦ optMaskQtok_nonneg S a b) qOpt pInit hpInit_pos N T t ht0 ht_mono hTN
    (fun k i zM ↦ optTokenLift (p0Hat k i zM)) μ ?_ ?_ ?_ ?_ ?_ ?_
  · have hexp_eq : ∀ r : ℝ,
        NormedSpace.exp (r • coordRateMatrix (optMaskQtok S)) = optMaskTransition S r :=
      fun r ↦ (optMaskTransition_eq_exp S r).symm
    simp only [hexp_eq] at hmain
    exact hmain
  · intro r hr z
    rw [← optMaskTransition_eq_exp S r]
    exact optMask_marginal_pos S hq0_pos (lt_of_lt_of_le (sub_pos.mpr hTN) hr.1) z
  · intro k r hr i zM b
    have hr_pos : 0 < r := lt_of_lt_of_le (sub_pos.mpr (by
      have hle : t k.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
      linarith)) hr.1
    have hℓ_pos : 0 < T - t k.castSucc := lt_of_lt_of_le hr_pos hr.2
    simp_rw [← optMaskTransition_eq_exp S]
    exact twoTimeLooJoint_optMask_pos S hq0_pos hr_pos hℓ_pos i zM b
  · intro k r hr i zM b
    have hr_pos : 0 < r := lt_of_lt_of_le (sub_pos.mpr (by
      have hle : t k.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
      linarith)) hr.1
    simp_rw [← optMaskTransition_eq_exp S r]
    exact sum_optTokenLift_mul_transition_pos S hr_pos (hp0Hat_pos k i zM) (hp0Hat_sum k i zM) b
  · intro k a
    rw [← optMaskTransition_eq_exp S]
    cases a with
    | some c => rw [optMaskTransition_some_some]; simp [Real.exp_pos]
    | none => rw [optMaskTransition_none_none]; norm_num
  · intro s hs a b hs0 r
    rw [← optMaskTransition_eq_exp S s] at hs0
    rw [← optMaskTransition_eq_exp S r]
    cases a with
    | some c =>
      cases b with
      | some c' =>
        rw [optMaskTransition_some_some] at hs0 ⊢
        by_cases hcc : c = c'
        · subst hcc; simp only [↓reduceIte] at hs0; exact absurd hs0 (Real.exp_pos _).ne'
        · simp [hcc]
      | none =>
        rw [optMaskTransition_some_none] at hs0
        have hpos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        exact absurd hs0 hpos.ne'
    | none =>
      cases b with
      | some c' => rw [optMaskTransition_none_some]
      | none => rw [optMaskTransition_none_none] at hs0; norm_num at hs0
  · intro k i z b
    dsimp only [μ]
    rw [gridTime_succ, gridTime_castSucc, optMaskSamplerKernel_apply]
    simp_rw [optMaskTransition_eq_exp S]

end MaskingErrorDecomp

end Papers.arxiv_2608_23554
