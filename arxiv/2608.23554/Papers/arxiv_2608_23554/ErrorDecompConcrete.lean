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

public import Papers.arxiv_2608_23554.SamplerConcrete
public import Papers.arxiv_2608_23554.ApproximationExact

import Mathlib.Topology.Order.Compact

/-!
# Concrete Multi-Step KL Error Decomposition for Algorithm 1

This module connects Proposition 2 (`thm_main_err_decomp` in `KLDissipation.lean`) to the
concrete one-step and multi-step distributions `samplerStepDist` and `samplerMultiStepDist` of
Algorithm 1 (`Sampler.lean`, `SamplerConcrete.lean`) under standard Lean axioms:

1. **General exponential-semigroup one-step and multi-step error decomposition**
   (`thm_main_err_decomp_exp_step`, `thm_main_err_decomp_exp_multiStep`):
   discharges all continuity, Markov generator, positivity, conditional expectation
   (`prop_cond_exp`), and density-ratio domination hypotheses of `thm_main_err_decomp` via a shared
   transition-factor domination argument for any time-homogeneous coordinate rate matrix `qtok`.
2. **Concrete uniform and remasking multi-step error decompositions**
   (`thm_main_err_decomp_uniform`, `thm_main_err_decomp_remask`):
   specializes the multi-step bound to `uniformSamplerKernel` and `remaskSamplerKernel` ($0 < p_M
   < 1$) over any non-decreasing time grid $0 = t_0 \le t_1 \le \dots \le t_N < T$.

## Main declarations

- `Papers.arxiv_2608_23554.thm_main_err_decomp_exp_step`,
  `Papers.arxiv_2608_23554.thm_main_err_decomp_exp_multiStep`.
- `Papers.arxiv_2608_23554.thm_main_err_decomp_uniform`,
  `Papers.arxiv_2608_23554.thm_main_err_decomp_remask`.

## Source correspondence

- `results.tex`:
  - Proposition 2 (`\label{thm:main-err-decomp}`, lines 38–54).
- `appendix/proofs_main.tex`:
  - Section C.3 (lines 146–180).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InformationTheory MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

section ConcreteErrorDecomp

variable {V : Type*} {d : ℕ}

private lemma continuousOn_sum_finset' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuousOn_prod_finset' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_exp_entry [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (a b : V) :
    Continuous (fun r : ℝ ↦ NormedSpace.exp (r • Q) a b) := by
  open scoped Matrix.Norms.Operator in
  exact (continuous_apply_apply a b).comp (Matrix.continuous_exp_smul Q)

private lemma continuous_forwardMarginal_exp [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (x : Fin d → V) :
    Continuous (fun r : ℝ ↦
      forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok)) x) := by
  simp_rw [forwardMarginal_def, productTransition_apply]
  refine continuous_finsetSum _ fun x0 _ ↦ continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ ↦ continuous_exp_entry (coordRateMatrix qtok) (x0 i) (x i)

private lemma exp_coordRateMatrix_add [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (r₁ r₂ : ℝ) :
    NormedSpace.exp (r₁ • coordRateMatrix qtok) *
        NormedSpace.exp (r₂ • coordRateMatrix qtok) =
      NormedSpace.exp ((r₁ + r₂) • coordRateMatrix qtok) :=
  (Matrix.exp_add_smul (coordRateMatrix qtok) r₁ r₂).symm

/-- **One-step concrete KL error decomposition for any
time-homogeneous exponential transition semigroup**:
bridges `thm_main_err_decomp` directly to `samplerStepDist` driven by `coordBayesKernel`. -/
theorem thm_main_err_decomp_exp_step [Fintype V] [DecidableEq V] [Nonempty V]
    (qtok : Matrix V V ℝ)
    (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q0 : (Fin d → V) → ℝ)
    (pEll : (Fin d → V) → ℝ) (hpEll_pos : ∀ xEll, 0 < pEll xEll)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    (hq_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V,
      0 < forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (t • coordRateMatrix qtok)) x)
    (hjoint_pos : ∀ t ∈ Set.Icc u ℓ, ∀ (i : Fin d)
      (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < twoTimeLooJoint q0
        (fun _ : Fin d ↦ NormedSpace.exp (t • coordRateMatrix qtok))
        (fun _ : Fin d ↦ NormedSpace.exp ((ℓ - t) • coordRateMatrix qtok)) i xMinus b)
    (hpHat_pos : ∀ t ∈ Set.Icc u ℓ, ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < ∑ c : V, p0Hat i xMinus c * NormedSpace.exp (t • coordRateMatrix qtok) c b)
    (hP_diag_pos : ∀ a : V, 0 < NormedSpace.exp ((ℓ - u) • coordRateMatrix qtok) a a)
    (hP_zero_const : ∀ s > (0 : ℝ), ∀ a b : V,
      NormedSpace.exp (s • coordRateMatrix qtok) a b = 0 →
        ∀ r : ℝ, NormedSpace.exp (r • coordRateMatrix qtok) a b = 0) :
    let P : ℝ → Fin d → Matrix V V ℝ :=
      fun r _ ↦ NormedSpace.exp (r • coordRateMatrix qtok)
    let q : ℝ → (Fin d → V) → ℝ := fun r ↦ forwardMarginal q0 (P r)
    let qJoint : ℝ → (Fin d → V) → (Fin d → V) → ℝ :=
      fun t ↦ twoTimeJoint (q t) (P (ℓ - t))
    let sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ := fun t ↦ concreteScore (q t)
    let pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
      fun t i zMinus b ↦ ∑ c : V, p0Hat i zMinus c * P t i c b
    let sTilde : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ :=
      fun t xEll y x ↦ bayesOptScore q0 (P t) (P (ℓ - t)) xEll y x
    let sHat : ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ :=
      fun t xEll ↦ estScore (fun i _ ↦ pHat t i (eraseCoord xEll i))
    let μ : Fin d → (Fin d → V) → V → ℝ := fun i z b ↦
      coordBayesKernel (P (ℓ - u) i) (pHat u i (eraseCoord z i))
        (pHat ℓ i (eraseCoord z i)) (z i) b
    discreteKLDiv (q u) (samplerStepDist pEll μ) ≤
      discreteKLDiv (q ℓ) pEll +
        approxErrStep (fun _ ↦ qtok) qJoint sTilde sHat u ℓ +
        discrErrStep (fun _ ↦ qtok) qJoint sTrue sTilde u ℓ := by
  intro P q qJoint sTrue pHat sTilde sHat μ
  have hgen : (coordRateMatrix qtok).IsMarkovGenerator :=
    isRateMatrix_iff_isMarkovGenerator.mp (isRateMatrix_coordRateMatrix hqtok)
  have hP_nonneg : ∀ r ≥ (0 : ℝ), ∀ a b : V, 0 ≤ NormedSpace.exp (r • coordRateMatrix qtok) a b :=
    fun r hr a b ↦ (Matrix.isStochasticMatrix_exp_smul hgen hr).nonneg a b
  have hP_row : ∀ r : ℝ, ∀ a : V,
      ∑ b : V, NormedSpace.exp (r • coordRateMatrix qtok) a b = 1 := fun r a ↦ by
    rcases le_total 0 r with hr | hr
    · exact (Matrix.isStochasticMatrix_exp_smul hgen hr).row_sum a
    · have hrow0 : ∀ x : V, ∑ y : V, coordRateMatrix qtok x y = 0 := fun x ↦ by
        rw [← add_sum_erase univ (fun y ↦ coordRateMatrix qtok x y) (mem_univ x),
          coordRateMatrix_diag]
        have hoff : ∑ y ∈ univ.erase x, coordRateMatrix qtok x y =
            ∑ y ∈ univ.erase x, qtok x y :=
          sum_congr rfl fun y hy ↦ coordRateMatrix_offDiag qtok (ne_of_mem_erase hy).symm
        linarith
      let F : ℝ → ℝ := fun s ↦ ∑ b : V, NormedSpace.exp (s • coordRateMatrix qtok) a b
      have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
        have hd := HasDerivAt.fun_sum fun b (_ : b ∈ univ) ↦
          hasDerivAt_exp_smul_apply (coordRateMatrix qtok) s a b
        refine hd.congr_deriv ?_
        have hsum : (∑ b : V, (NormedSpace.exp (s • coordRateMatrix qtok) *
            coordRateMatrix qtok) a b) = 0 := by
          simp_rw [Matrix.mul_apply]
          rw [sum_comm]
          exact sum_eq_zero fun c _ ↦ by rw [← mul_sum, hrow0 c, mul_zero]
        exact hsum
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hF_deriv s).differentiableAt) (fun s ↦ (hF_deriv s).deriv) r 0
      simpa [F, NormedSpace.exp_zero, Matrix.one_apply] using hconst
  have hP_mul : ∀ t : ℝ, (fun j : Fin d ↦ P t j * P (ℓ - t) j) = P ℓ := fun t ↦
    funext fun _ ↦ by
      change NormedSpace.exp (t • coordRateMatrix qtok) *
          NormedSpace.exp ((ℓ - t) • coordRateMatrix qtok) =
        NormedSpace.exp (ℓ • coordRateMatrix qtok)
      rw [exp_coordRateMatrix_add, add_sub_cancel]
  have hP_mul_ℓ : (fun j : Fin d ↦ P ℓ j * P (ℓ - ℓ) j) = P ℓ := hP_mul ℓ
  have hℓ_icc : ℓ ∈ Set.Icc u ℓ := Set.right_mem_Icc.mpr huℓ
  have hu_icc : u ∈ Set.Icc u ℓ := Set.left_mem_Icc.mpr huℓ
  have hloo_pos : ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V),
      0 < looMarginal (q ℓ) i xMinus := by
    intro i xMinus
    obtain ⟨a0⟩ : Nonempty V := inferInstance
    rw [looMarginal_def]
    exact lt_of_lt_of_le (hq_pos ℓ hℓ_icc (insertCoord i xMinus a0))
      (single_le_sum (fun c _ ↦ (hq_pos ℓ hℓ_icc (insertCoord i xMinus c)).le) (mem_univ a0))
  let pCond : ℝ → (Fin d → V) → (Fin d → V) → ℝ := fun t xEll x ↦
    samplerParallelKernel (fun i z b ↦
      coordBayesKernel (P (ℓ - t) i) (pHat t i (eraseCoord z i))
        (pHat ℓ i (eraseCoord z i)) (z i) b) xEll x
  let sTildeP : ℝ → (Fin d → V) → Fin d → V → ℝ := fun t xEll i a ↦
    twoTimeLooCondProb q0 (P t) (P (ℓ - t)) i (eraseCoord xEll i) a
  let sHatP : ℝ → (Fin d → V) → Fin d → V → ℝ := fun t xEll i a ↦
    pHat t i (eraseCoord xEll i) a
  have hqEll_sum : ∀ t : ℝ, ∀ xEll : Fin d → V, (∑ x : Fin d → V, qJoint t x xEll) = q ℓ xEll := by
    intro t xEll
    change ∑ x : Fin d → V, twoTimeJoint (q t) (P (ℓ - t)) x xEll = q ℓ xEll
    rw [sum_twoTimeJoint_left, forwardMarginal_step]
    change forwardMarginal q0 (fun j ↦ P t j * P (ℓ - t) j) xEll = q ℓ xEll
    rw [hP_mul t]
  have hpHat_cont : ∀ (i : Fin d) (zMinus : {j : Fin d // j ≠ i} → V) (b : V),
      Continuous (fun r : ℝ ↦ pHat r i zMinus b) := fun i zMinus b ↦
    continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      (continuous_exp_entry (coordRateMatrix qtok) c b)
  have hpCond_cont_t : ∀ xEll x : Fin d → V, Continuous (fun r : ℝ ↦ pCond r xEll x) := by
    intro xEll x
    dsimp only [pCond]; simp_rw [samplerParallelKernel_apply]
    refine continuous_finsetProd _ fun i _ ↦ ?_
    simp_rw [coordBayesKernel_apply]
    exact (((continuous_exp_entry (coordRateMatrix qtok) (x i) (xEll i)).comp
      (continuous_const.sub continuous_id)).mul
      (hpHat_cont i (eraseCoord xEll i) (x i))).div_const _
  have hsTildeP_pos : ∀ t ∈ Set.Icc u ℓ, ∀ xEll i a, 0 < sTildeP t xEll i a := by
    intro t ht xEll i a
    dsimp only [sTildeP]
    rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (ℓ - t)), hP_mul t]
    exact div_pos (hjoint_pos t ht i (eraseCoord xEll i) a) (hloo_pos i (eraseCoord xEll i))
  have hsTildeP_cont : ∀ xEll i a, ContinuousOn (fun t ↦ sTildeP t xEll i a) (Set.Icc u ℓ) := by
    intro xEll i a
    have hfun : (fun t ↦ sTildeP t xEll i a) = fun t ↦
        twoTimeLooJoint q0 (P t) (P (ℓ - t)) i (eraseCoord xEll i) a /
          looMarginal (q ℓ) i (eraseCoord xEll i) := by
      ext t; dsimp only [sTildeP]
      rw [twoTimeLooCondProb_eq_div_looMarginal q0 i (hP_row t) (hP_row (ℓ - t)), hP_mul t]
    rw [hfun]
    refine ContinuousOn.div_const ?_ _
    have hj_fun : (fun t ↦ twoTimeLooJoint q0 (P t) (P (ℓ - t)) i (eraseCoord xEll i) a) =
        fun t ↦ ∑ x0 : Fin d → V, q0 x0 * P t i (x0 i) a *
          ∏ j : {j : Fin d // j ≠ i}, P ℓ j.1 (x0 j.1) (eraseCoord xEll i j) := by
      ext t; rw [twoTimeLooJoint_def]
      refine sum_congr rfl fun x0 _ ↦ ?_; congr 1
      refine prod_congr rfl fun j _ ↦ ?_
      have hmul_j : P t j.1 * P (ℓ - t) j.1 = P ℓ j.1 := congrFun (hP_mul t) j.1
      change (P t j.1 * P (ℓ - t) j.1) (x0 j.1) _ = P ℓ j.1 (x0 j.1) _
      rw [hmul_j]
    rw [hj_fun]
    refine continuousOn_sum_finset' _ _ _ fun x0 _ ↦ ?_
    exact (continuous_const.mul
      (continuous_exp_entry (coordRateMatrix qtok) (x0 i) a)).continuousOn.mul
      continuousOn_const
  have hmain := thm_main_err_decomp (fun _ ↦ qtok) qJoint pEll pCond sTrue sTildeP sHatP
    u ℓ huℓ (fun _ _ a b hab ↦ hqtok a b hab) ?_ ?_ ?_ hpEll_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hq_eq : (fun t x ↦ ∑ xEll : Fin d → V, qJoint t x xEll) = q := by
      ext t x; dsimp only [qJoint]
      exact sum_twoTimeJoint_right (q t) (fun _ ↦ hP_row (ℓ - t)) x
    have hp_u_eq : (fun x ↦ ∑ xEll : Fin d → V, pEll xEll * pCond u xEll x) =
        samplerStepDist pEll μ := rfl
    have hp_ℓ_eq : (fun x ↦ ∑ xEll : Fin d → V, pEll xEll * pCond ℓ xEll x) = pEll := by
      ext x
      have hℓ_diag : ∀ xEll : Fin d → V, pCond ℓ xEll x = if x = xEll then 1 else 0 := by
        intro xEll
        dsimp only [pCond]; simp_rw [samplerParallelKernel_apply, sub_self]
        have hP0 : NormedSpace.exp ((0 : ℝ) • coordRateMatrix qtok) = 1 := by
          rw [zero_smul, NormedSpace.exp_zero]
        have hcoord : ∀ i : Fin d,
            coordBayesKernel (P 0 i) (pHat ℓ i (eraseCoord xEll i))
              (pHat ℓ i (eraseCoord xEll i)) (xEll i) (x i) =
            if x i = xEll i then 1 else 0 := fun i ↦ by
          change coordBayesKernel (NormedSpace.exp ((0 : ℝ) • coordRateMatrix qtok)) _ _ _ _ = _
          rw [hP0]
          exact @coordBayesKernel_one V _ (pHat ℓ i (eraseCoord xEll i)) (xEll i)
            (hpHat_pos ℓ hℓ_icc i (eraseCoord xEll i) (xEll i)).ne' (x i)
        simp_rw [hcoord]
        by_cases hx : x = xEll
        · subst hx; simp
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          rw [ite_eq_right hx]
          exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      simp_rw [hℓ_diag]
      rw [sum_eq_single x (fun xEll _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ (h (mem_univ x)).elim)]
      simp
    have hsTilde_eq : (fun t xEll ↦ estScore (fun i _ ↦ sTildeP t xEll i)) = sTilde := by
      ext t xEll y x; rfl
    have hsHat_eq : (fun t xEll ↦ estScore (fun i _ ↦ sHatP t xEll i)) = sHat := rfl
    have hq_pt : ∀ t, (fun x ↦ ∑ xEll : Fin d → V, qJoint t x xEll) = q t :=
      fun t ↦ congr_fun hq_eq t
    dsimp only at hmain ⊢
    rw [hq_pt u, hq_pt ℓ, hp_u_eq, hp_ℓ_eq, hsTilde_eq, hsHat_eq] at hmain
    exact hmain
  · intro t _ xEll; rw [hqEll_sum t xEll, hqEll_sum ℓ xEll]
  · intro x xEll hne; dsimp only [qJoint, twoTimeJoint_def, P]
    have hP0 : NormedSpace.exp ((ℓ - ℓ) • coordRateMatrix qtok) = 1 := by
      rw [sub_self, zero_smul, NormedSpace.exp_zero]
    simp_rw [hP0, productTransition_one, Matrix.one_apply_ne hne, mul_zero]
  · intro t ht x xEll
    exact twoTimeJoint_nonneg (fun z ↦ (hq_pos t ht z).le)
      (fun _ a b ↦ hP_nonneg (ℓ - t) (sub_nonneg.mpr ht.2) a b) x xEll
  · intro xEll x
    dsimp only [pCond]; simp_rw [samplerParallelKernel_apply, sub_self]
    have hP0 : NormedSpace.exp ((0 : ℝ) • coordRateMatrix qtok) = 1 := by
      rw [zero_smul, NormedSpace.exp_zero]
    have hcoord : ∀ i : Fin d,
        coordBayesKernel (P 0 i) (pHat ℓ i (eraseCoord xEll i))
          (pHat ℓ i (eraseCoord xEll i)) (xEll i) (x i) =
        if x i = xEll i then 1 else 0 := fun i ↦ by
      change coordBayesKernel (NormedSpace.exp ((0 : ℝ) • coordRateMatrix qtok)) _ _ _ _ = _
      rw [hP0]
      exact @coordBayesKernel_one V _ (pHat ℓ i (eraseCoord xEll i)) (xEll i)
        (hpHat_pos ℓ hℓ_icc i (eraseCoord xEll i) (xEll i)).ne' (x i)
    simp_rw [hcoord]
    by_cases hx : x = xEll
    · subst hx; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [ite_eq_right hx]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  · intro t ht xEll x
    dsimp only [pCond]
    refine samplerParallelKernel_nonneg (fun i _ b ↦ coordBayesKernel_nonneg
      (hP_nonneg (ℓ - t) (sub_nonneg.mpr ht.2) b (xEll i))
      (hpHat_pos t ht i (eraseCoord xEll i) b).le
      (hpHat_pos ℓ hℓ_icc i (eraseCoord xEll i) (xEll i)).le) xEll x
  · intro x
    dsimp only [pCond]; rw [samplerParallelKernel_apply]
    refine prod_pos fun i _ ↦ ?_
    rw [coordBayesKernel_apply]
    exact div_pos
      (mul_pos (hP_diag_pos (x i)) (hpHat_pos u hu_icc i (eraseCoord x i) (x i)))
      (hpHat_pos ℓ hℓ_icc i (eraseCoord x i) (x i))
  · intro xEll _
    have hqℓ_pos : 0 < ∑ z : Fin d → V, qJoint ℓ z xEll := by
      rw [hqEll_sum ℓ xEll]; exact hq_pos ℓ hℓ_icc xEll
    let W : ℝ → (Fin d → V) → ℝ := fun t x ↦
      ∏ i : Fin d, (pHat t i (eraseCoord xEll i) (x i) /
        pHat ℓ i (eraseCoord xEll i) (xEll i))
    have hW_pos : ∀ t ∈ Set.Icc u ℓ, ∀ x : Fin d → V, 0 < W t x := fun t ht x ↦
      prod_pos fun i _ ↦ div_pos (hpHat_pos t ht i (eraseCoord xEll i) (x i))
        (hpHat_pos ℓ hℓ_icc i (eraseCoord xEll i) (xEll i))
    have hW_cont : ∀ x : Fin d → V, ContinuousOn (fun t ↦ W t x) (Set.Icc u ℓ) := fun x ↦
      continuousOn_prod_finset' univ _ _ fun i _ ↦
        (hpHat_cont i (eraseCoord xEll i) (x i)).continuousOn.div_const _
    have hratio_cont : ∀ x : Fin d → V,
        ContinuousOn (fun t ↦ (q t x / ∑ z : Fin d → V, qJoint ℓ z xEll) / W t x)
          (Set.Icc u ℓ) := fun x ↦
      ((continuous_forwardMarginal_exp qtok q0 x).continuousOn.div_const _).div
        (hW_cont x) (fun t ht ↦ (hW_pos t ht x).ne')
    have hCx : ∀ x : Fin d → V, ∃ C : ℝ, ∀ t ∈ Set.Icc u ℓ,
        (q t x / ∑ z : Fin d → V, qJoint ℓ z xEll) / W t x ≤ C := fun x ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hratio_cont x)
      exact ⟨C, fun t ht ↦ (le_abs_self _).trans (hC t ht)⟩
    choose Cx hCx using hCx
    let C : ℝ := 1 + ∑ x : Fin d → V, max 0 (Cx x)
    have hC1 : 1 ≤ C := by
      dsimp only [C]
      linarith [sum_nonneg (s := univ) (f := fun x : Fin d → V ↦ max 0 (Cx x))
        fun x _ ↦ le_max_left 0 (Cx x)]
    refine ⟨C, hC1, fun t ht x ↦ ?_⟩
    have hCx_le_C : Cx x ≤ C := by
      dsimp only [C]
      have hle := single_le_sum (s := univ) (f := fun y : Fin d → V ↦ max 0 (Cx y))
        (fun y _ ↦ le_max_left 0 (Cx y)) (mem_univ x)
      linarith [le_max_right 0 (Cx x)]
    have hq_le_CW : q t x / ∑ z : Fin d → V, qJoint ℓ z xEll ≤ C * W t x :=
      (div_le_iff₀ (hW_pos t ht x)).mp ((hCx x t ht).trans hCx_le_C)
    have hPΔ_nn : 0 ≤ productTransition (P (ℓ - t)) x xEll :=
      productTransition_nonneg (fun _ a b ↦ hP_nonneg (ℓ - t) (sub_nonneg.mpr ht.2) a b) x xEll
    have hqJ_eq : qJoint t x xEll / ∑ z : Fin d → V, qJoint ℓ z xEll =
        (q t x / ∑ z : Fin d → V, qJoint ℓ z xEll) * productTransition (P (ℓ - t)) x xEll := by
      dsimp only [qJoint, twoTimeJoint_def]; ring
    have hpC_eq : pCond t xEll x = productTransition (P (ℓ - t)) x xEll * W t x := by
      dsimp only [pCond, W]
      rw [samplerParallelKernel_apply, productTransition_apply, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [coordBayesKernel_apply]; ring
    calc qJoint t x xEll / ∑ z : Fin d → V, qJoint ℓ z xEll
        = (q t x / ∑ z : Fin d → V, qJoint ℓ z xEll) *
            productTransition (P (ℓ - t)) x xEll := hqJ_eq
      _ ≤ (C * W t x) * productTransition (P (ℓ - t)) x xEll :=
          mul_le_mul_of_nonneg_right hq_le_CW hPΔ_nn
      _ = C * pCond t xEll x := by rw [hpC_eq]; ring
  · intro xEll x
    refine ContinuousOn.div_const ?_ _
    refine ((continuous_forwardMarginal_exp qtok q0 x).comp
      (continuous_const.sub continuous_id)).continuousOn.mul ?_
    dsimp only [P]
    simp_rw [productTransition_apply, sub_sub_cancel]
    exact continuousOn_prod_finset' univ _ _ fun i _ ↦
      (continuous_exp_entry (coordRateMatrix qtok) (x i) (xEll i)).continuousOn
  · intro xEll x
    exact ((hpCond_cont_t xEll x).comp (continuous_const.sub continuous_id)).continuousOn
  · intro xEll _ s hs x
    have hmem : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hq_ne : ∀ y : Fin d → V, q (ℓ - s) y ≠ 0 := fun y ↦ (hq_pos (ℓ - s) hmem y).ne'
    have hd := (hasDerivAt_twoTimeJoint_reverse qtok q0 ℓ s x xEll hq_ne).div_const
      (∑ z : Fin d → V, qJoint ℓ z xEll)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [qJoint, q, P]; simp [sub_sub_cancel]
    · dsimp only [qJoint, q, sTrue, P]
      simp_rw [sub_sub_cancel, sum_div, div_mul_eq_mul_div]
  · intro xEll _ s hs x
    have hmem : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hpℓ_ne : ∀ i : Fin d,
        (∑ c : V, p0Hat i (eraseCoord xEll i) c *
          NormedSpace.exp (ℓ • coordRateMatrix qtok) c (xEll i)) ≠ 0 :=
      fun i ↦ (hpHat_pos ℓ hℓ_icc i (eraseCoord xEll i) (xEll i)).ne'
    obtain ⟨hprop1, _, _⟩ := prop_sampler qtok p0Hat ℓ u ℓ xEll hpℓ_ne
    have hne' : ∀ (i : Fin d) (b : V), pHat (ℓ - s) i (eraseCoord xEll i) b ≠ 0 :=
      fun i b ↦ (hpHat_pos (ℓ - s) hmem i (eraseCoord xEll i) b).ne'
    exact hprop1 s x hne'
  · intro xEll hqEll_pos s hs x hq0_eq
    have hq_mem : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hqJ0 : qJoint (ℓ - s) x xEll = 0 := by
      by_contra hne
      exact div_ne_zero hne hqEll_pos.ne' hq0_eq
    dsimp only [qJoint, twoTimeJoint_def, P] at hqJ0
    rw [sub_sub_cancel, mul_eq_zero] at hqJ0
    rcases hqJ0 with hq_zero | hprod_zero
    · exact absurd hq_zero (hq_pos (ℓ - s) hq_mem x).ne'
    · rw [productTransition_apply, prod_eq_zero_iff] at hprod_zero
      obtain ⟨i, _, hi0⟩ := hprod_zero
      have hall0 : ∀ r : ℝ, NormedSpace.exp (r • coordRateMatrix qtok) (x i) (xEll i) = 0 :=
        hP_zero_const s hs.1 (x i) (xEll i) hi0
      refine Filter.Eventually.of_forall fun r ↦ ?_
      dsimp only [qJoint, twoTimeJoint_def, P]
      rw [sub_sub_cancel, productTransition_apply, prod_eq_zero (mem_univ i) (hall0 r), mul_zero,
        zero_div]
  · intro t ht x i b
    dsimp only [sTrue, concreteScore_def]
    exact div_pos (hq_pos t ht (updateCoord x i b)) (hq_pos t ht x)
  · intro t ht x
    exact concreteScore_self (hq_pos t ht x).ne'
  · exact hsTildeP_pos
  · intro t ht xEll i a; exact hpHat_pos t ht i (eraseCoord xEll i) a
  · intro t ht xEll i a b
    have hqt_ne : ∀ xMinus : {j : Fin d // j ≠ i} → V, q t (insertCoord i xMinus a) ≠ 0 :=
      fun xMinus ↦ (hq_pos t ht (insertCoord i xMinus a)).ne'
    have hj_ne : twoTimeLooJoint q0 (P t) (P (ℓ - t)) i (eraseCoord xEll i) a ≠ 0 :=
      (hjoint_pos t ht i (eraseCoord xEll i) a).ne'
    have hm_ne : looMarginal (forwardMarginal q0 (fun j ↦ P t j * P (ℓ - t) j))
        i (eraseCoord xEll i) ≠ 0 := by
      rw [hP_mul t]; exact (hloo_pos i (eraseCoord xEll i)).ne'
    have hce := prop_cond_exp q0 i (hP_row t) (hP_row (ℓ - t)) (eraseCoord xEll i) a b
      hqt_ne hj_ne hm_ne
    have hmul_c := congrArg (· * P (ℓ - t) i a (xEll i)) hce
    have hjoint_fac : ∀ xMinus : {j : Fin d // j ≠ i} → V,
        qJoint t (insertCoord i xMinus a) xEll =
          (q t (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j)) *
          P (ℓ - t) i a (xEll i) := fun xMinus ↦ by
      dsimp only [qJoint]
      rw [twoTimeJoint_def, productTransition_eq_mul_erase _ _ _ i, insertCoord_same]
      have hprod_eq :
          (∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (insertCoord i xMinus a j.1) (xEll j.1)) =
          ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j) :=
        prod_congr rfl fun j _ ↦ by rw [insertCoord_other i xMinus a j.2]; rfl
      rw [hprod_eq]; ring
    simp_rw [hjoint_fac]
    have hlhs_eq :
        (∑ xMinus : {j : Fin d // j ≠ i} → V,
          (q t (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j)) *
            P (ℓ - t) i a (xEll i) *
          sTrue t (insertCoord i xMinus b) (insertCoord i xMinus a)) =
        (∑ xMinus : {j : Fin d // j ≠ i} → V,
          (q t (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j)) *
          concreteScore (q t) (updateCoord (insertCoord i xMinus a) i b)
            (insertCoord i xMinus a)) * P (ℓ - t) i a (xEll i) := by
      rw [sum_mul]; refine sum_congr rfl fun xMinus _ ↦ ?_
      rw [updateCoord_insertCoord]; dsimp only [sTrue]; ring
    have hrhs_eq :
        (∑ xMinus : {j : Fin d // j ≠ i} → V,
          (q t (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j)) *
            P (ℓ - t) i a (xEll i)) *
          (sTildeP t xEll i b / sTildeP t xEll i a) =
        ((∑ xMinus : {j : Fin d // j ≠ i} → V,
          q t (insertCoord i xMinus a) *
            ∏ j : {j : Fin d // j ≠ i}, P (ℓ - t) j.1 (xMinus j) (eraseCoord xEll i j)) *
          bayesOptCoordScore q0 (P t) (P (ℓ - t)) i (eraseCoord xEll i) a b) *
          P (ℓ - t) i a (xEll i) := by
      rw [← sum_mul]; dsimp only [sTildeP, bayesOptCoordScore_def, estCoordScore_apply]; ring
    rw [hlhs_eq, hrhs_eq]
    exact hmul_c
  · intro xEll
    refine continuousOn_sum_finset' _ _ _ fun x _ ↦ ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div_const ?_ _
      refine (continuous_forwardMarginal_exp qtok q0 x).continuousOn.mul ?_
      dsimp only [P]; simp_rw [productTransition_apply]
      exact continuousOn_prod_finset' univ _ _ fun i _ ↦
        ((continuous_exp_entry (coordRateMatrix qtok) (x i) (xEll i)).comp
          (continuous_const.sub continuous_id)).continuousOn
    · refine continuousOn_sum_finset' _ _ _ fun i _ ↦
        continuousOn_sum_finset' _ _ _ fun b _ ↦ ?_
      have hsTrue_cont : ContinuousOn (fun t ↦ sTrue t (updateCoord x i b) x) (Set.Icc u ℓ) :=
        (continuous_forwardMarginal_exp qtok q0 _).continuousOn.div
          (continuous_forwardMarginal_exp qtok q0 x).continuousOn
          fun t ht ↦ (hq_pos t ht x).ne'
      have hsTrue_pos' : ∀ t ∈ Set.Icc u ℓ, 0 < sTrue t (updateCoord x i b) x := fun t ht ↦
        div_pos (hq_pos t ht _) (hq_pos t ht x)
      have hsHat_upd_cont : ContinuousOn
          (fun t ↦ estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x) (Set.Icc u ℓ) := by
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact continuousOn_const
        · simp_rw [estScore_updateCoord _ x i hb]
          exact (hpHat_cont i (eraseCoord xEll i) b).continuousOn.div
            (hpHat_cont i (eraseCoord xEll i) (x i)).continuousOn
            fun t ht ↦ (hpHat_pos t ht i (eraseCoord xEll i) (x i)).ne'
      have hsHat_upd_pos : ∀ t ∈ Set.Icc u ℓ,
          0 < estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x := by
        intro t ht
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact zero_lt_one
        · rw [estScore_updateCoord _ x i hb]
          exact div_pos (hpHat_pos t ht i (eraseCoord xEll i) b)
            (hpHat_pos t ht i (eraseCoord xEll i) (x i))
      have hbreg_cont : ContinuousOn
          (fun t ↦ bregmanIS (estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x)
            (sTrue t (updateCoord x i b) x)) (Set.Icc u ℓ) := by
        simp_rw [bregmanIS_def]
        exact ((hsHat_upd_cont.div hsTrue_cont fun t ht ↦ (hsTrue_pos' t ht).ne').sub
          continuousOn_const).sub
          ((hsHat_upd_cont.div hsTrue_cont fun t ht ↦ (hsTrue_pos' t ht).ne').log
            fun t ht ↦ (div_pos (hsHat_upd_pos t ht) (hsTrue_pos' t ht)).ne')
      exact (continuousOn_const.mul hsTrue_cont).mul hbreg_cont
  · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le huℓ]
    refine continuousOn_sum_finset' _ _ _ fun x _ ↦
      continuousOn_sum_finset' _ _ _ fun xEll _ ↦ ContinuousOn.mul ?_ ?_
    · refine (continuous_forwardMarginal_exp qtok q0 x).continuousOn.mul ?_
      dsimp only [P]; simp_rw [productTransition_apply]
      exact continuousOn_prod_finset' univ _ _ fun i _ ↦
        ((continuous_exp_entry (coordRateMatrix qtok) (x i) (xEll i)).comp
          (continuous_const.sub continuous_id)).continuousOn
    · refine continuousOn_sum_finset' _ _ _ fun i _ ↦
        continuousOn_sum_finset' _ _ _ fun b _ ↦ ?_
      have hsTilde_upd_cont : ContinuousOn
          (fun t ↦ estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x) (Set.Icc u ℓ) := by
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact continuousOn_const
        · simp_rw [estScore_updateCoord _ x i hb]
          exact (hsTildeP_cont xEll i b).div (hsTildeP_cont xEll i (x i))
            fun t ht ↦ (hsTildeP_pos t ht xEll i (x i)).ne'
      have hsTilde_upd_pos : ∀ t ∈ Set.Icc u ℓ,
          0 < estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x := by
        intro t ht
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact zero_lt_one
        · rw [estScore_updateCoord _ x i hb]
          exact div_pos (hsTildeP_pos t ht xEll i b) (hsTildeP_pos t ht xEll i (x i))
      have hsHat_upd_cont : ContinuousOn
          (fun t ↦ estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x) (Set.Icc u ℓ) := by
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact continuousOn_const
        · simp_rw [estScore_updateCoord _ x i hb]
          exact (hpHat_cont i (eraseCoord xEll i) b).continuousOn.div
            (hpHat_cont i (eraseCoord xEll i) (x i)).continuousOn
            fun t ht ↦ (hpHat_pos t ht i (eraseCoord xEll i) (x i)).ne'
      have hsHat_upd_pos : ∀ t ∈ Set.Icc u ℓ,
          0 < estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x := by
        intro t ht
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact zero_lt_one
        · rw [estScore_updateCoord _ x i hb]
          exact div_pos (hpHat_pos t ht i (eraseCoord xEll i) b)
            (hpHat_pos t ht i (eraseCoord xEll i) (x i))
      have hbreg_cont : ContinuousOn
          (fun t ↦ bregmanIS (estScore (fun k _ ↦ sHatP t xEll k) (updateCoord x i b) x)
            (estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x)) (Set.Icc u ℓ) := by
        simp_rw [bregmanIS_def]
        exact ((hsHat_upd_cont.div hsTilde_upd_cont fun t ht ↦ (hsTilde_upd_pos t ht).ne').sub
          continuousOn_const).sub
          ((hsHat_upd_cont.div hsTilde_upd_cont fun t ht ↦ (hsTilde_upd_pos t ht).ne').log
            fun t ht ↦ (div_pos (hsHat_upd_pos t ht) (hsTilde_upd_pos t ht)).ne')
      exact (continuousOn_const.mul hsTilde_upd_cont).mul hbreg_cont
  · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le huℓ]
    refine continuousOn_sum_finset' _ _ _ fun x _ ↦
      continuousOn_sum_finset' _ _ _ fun xEll _ ↦ ContinuousOn.mul ?_ ?_
    · refine (continuous_forwardMarginal_exp qtok q0 x).continuousOn.mul ?_
      dsimp only [P]; simp_rw [productTransition_apply]
      exact continuousOn_prod_finset' univ _ _ fun i _ ↦
        ((continuous_exp_entry (coordRateMatrix qtok) (x i) (xEll i)).comp
          (continuous_const.sub continuous_id)).continuousOn
    · refine continuousOn_sum_finset' _ _ _ fun i _ ↦
        continuousOn_sum_finset' _ _ _ fun b _ ↦ ?_
      have hsTrue_cont : ContinuousOn (fun t ↦ sTrue t (updateCoord x i b) x) (Set.Icc u ℓ) :=
        (continuous_forwardMarginal_exp qtok q0 _).continuousOn.div
          (continuous_forwardMarginal_exp qtok q0 x).continuousOn
          fun t ht ↦ (hq_pos t ht x).ne'
      have hsTrue_pos' : ∀ t ∈ Set.Icc u ℓ, 0 < sTrue t (updateCoord x i b) x := fun t ht ↦
        div_pos (hq_pos t ht _) (hq_pos t ht x)
      have hsTilde_upd_cont : ContinuousOn
          (fun t ↦ estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x) (Set.Icc u ℓ) := by
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact continuousOn_const
        · simp_rw [estScore_updateCoord _ x i hb]
          exact (hsTildeP_cont xEll i b).div (hsTildeP_cont xEll i (x i))
            fun t ht ↦ (hsTildeP_pos t ht xEll i (x i)).ne'
      have hsTilde_upd_pos : ∀ t ∈ Set.Icc u ℓ,
          0 < estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x := by
        intro t ht
        by_cases hb : b = x i
        · subst hb; simp only [updateCoord_self, estScore_self]; exact zero_lt_one
        · rw [estScore_updateCoord _ x i hb]
          exact div_pos (hsTildeP_pos t ht xEll i b) (hsTildeP_pos t ht xEll i (x i))
      have hbreg_cont : ContinuousOn
          (fun t ↦ bregmanIS (estScore (fun k _ ↦ sTildeP t xEll k) (updateCoord x i b) x)
            (sTrue t (updateCoord x i b) x)) (Set.Icc u ℓ) := by
        simp_rw [bregmanIS_def]
        exact ((hsTilde_upd_cont.div hsTrue_cont fun t ht ↦ (hsTrue_pos' t ht).ne').sub
          continuousOn_const).sub
          ((hsTilde_upd_cont.div hsTrue_cont fun t ht ↦ (hsTrue_pos' t ht).ne').log
            fun t ht ↦ (div_pos (hsTilde_upd_pos t ht) (hsTrue_pos' t ht)).ne')
      exact (continuousOn_const.mul hsTrue_cont).mul hbreg_cont

/-- Extends a finite grid `t : Fin (N + 1) → ℝ` to `ℕ → ℝ` by clamping indices `≥ N` to
`Fin.last N`, aligning `Fin (N + 1)` schedules with `samplerMultiStepDist`. -/
@[expose] def gridTime {N : ℕ} (t : Fin (N + 1) → ℝ) (k : ℕ) : ℝ :=
  t ⟨min k N, Nat.lt_succ_of_le (min_le_right k N)⟩

@[simp, grind =]
lemma gridTime_castSucc {N : ℕ} (t : Fin (N + 1) → ℝ) (k : Fin N) :
    gridTime t (k : ℕ) = t k.castSucc := by
  simp only [gridTime, Nat.min_eq_left k.2.le]; rfl

@[simp, grind =]
lemma gridTime_succ {N : ℕ} (t : Fin (N + 1) → ℝ) (k : Fin N) :
    gridTime t ((k : ℕ) + 1) = t k.succ := by
  simp only [gridTime, Nat.min_eq_left k.2]; rfl

/-- **Multi-step concrete KL error decomposition for any
time-homogeneous exponential transition semigroup**:
telescopes `thm_main_err_decomp_exp_step` along `samplerMultiStepDist` over any non-decreasing
grid $0 = t_0 \le t_1 \le \dots \le t_N < T$. -/
theorem thm_main_err_decomp_exp_multiStep [Fintype V] [DecidableEq V] [Nonempty V]
    (qtok : Matrix V V ℝ)
    (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q0 : (Fin d → V) → ℝ)
    (pInit : (Fin d → V) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (μ : ℕ → Fin d → (Fin d → V) → V → ℝ)
    (hq_pos : ∀ r ∈ Set.Icc (T - t (Fin.last N)) T, ∀ x : Fin d → V,
      0 < forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok)) x)
    (hjoint_pos : ∀ k : Fin N, ∀ r ∈ Set.Icc (T - t k.succ) (T - t k.castSucc),
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < twoTimeLooJoint q0
        (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok))
        (fun _ : Fin d ↦ NormedSpace.exp (((T - t k.castSucc) - r) • coordRateMatrix qtok))
        i xMinus b)
    (hpHat_pos : ∀ k : Fin N, ∀ r ∈ Set.Icc (T - t k.succ) (T - t k.castSucc),
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → V) (b : V),
      0 < ∑ c : V, p0Hat k i xMinus c * NormedSpace.exp (r • coordRateMatrix qtok) c b)
    (hP_diag_pos : ∀ k : Fin N, ∀ a : V,
      0 < NormedSpace.exp (((T - t k.castSucc) - (T - t k.succ)) • coordRateMatrix qtok) a a)
    (hP_zero_const : ∀ s > (0 : ℝ), ∀ a b : V,
      NormedSpace.exp (s • coordRateMatrix qtok) a b = 0 →
        ∀ r : ℝ, NormedSpace.exp (r • coordRateMatrix qtok) a b = 0)
    (hμ_eq : ∀ k : Fin N, ∀ i z b,
      μ k i z b = coordBayesKernel
        (NormedSpace.exp (((T - t k.castSucc) - (T - t k.succ)) • coordRateMatrix qtok))
        (fun a ↦ ∑ c : V, p0Hat k i (eraseCoord z i) c *
          NormedSpace.exp ((T - t k.succ) • coordRateMatrix qtok) c a)
        (fun a ↦ ∑ c : V, p0Hat k i (eraseCoord z i) c *
          NormedSpace.exp ((T - t k.castSucc) • coordRateMatrix qtok) c a)
        (z i) b) :
    let P : ℝ → Fin d → Matrix V V ℝ :=
      fun r _ ↦ NormedSpace.exp (r • coordRateMatrix qtok)
    let q : ℝ → (Fin d → V) → ℝ := fun r ↦ forwardMarginal q0 (P r)
    let qJoint : Fin N → ℝ → (Fin d → V) → (Fin d → V) → ℝ :=
      fun k r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let sTrue : ℝ → (Fin d → V) → (Fin d → V) → ℝ := fun r ↦ concreteScore (q r)
    let pHat : ℕ → ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
      fun k r i zMinus b ↦ ∑ c : V, p0Hat k i zMinus c * P r i c b
    let sTilde : Fin N → ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ :=
      fun k r xEll y x ↦ bayesOptScore q0 (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat : ℕ → ℝ → (Fin d → V) → (Fin d → V) → (Fin d → V) → ℝ :=
      fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      discreteKLDiv (q T) pInit +
        (∑ k : Fin N, approxErrStep (fun _ ↦ qtok) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)) +
        (∑ k : Fin N, discrErrStep (fun _ ↦ qtok) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc)) := by
  intro P q qJoint sTrue pHat sTilde sHat
  have hgen : (coordRateMatrix qtok).IsMarkovGenerator :=
    isRateMatrix_iff_isMarkovGenerator.mp (isRateMatrix_coordRateMatrix hqtok)
  have hP_nonneg : ∀ r ≥ (0 : ℝ), ∀ a b : V, 0 ≤ NormedSpace.exp (r • coordRateMatrix qtok) a b :=
    fun r hr a b ↦ (Matrix.isStochasticMatrix_exp_smul hgen hr).nonneg a b
  have ht_le_last : ∀ m : ℕ, (hm : m ≤ N) → t ⟨m, Nat.lt_succ_of_le hm⟩ ≤ t (Fin.last N) :=
    fun m hm ↦ (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.mk_le_mk.mpr hm)
  have ht_pos_step : ∀ k : Fin N, 0 < T - t k.succ := fun k ↦ by
    have hle : t k.succ ≤ t (Fin.last N) :=
      (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
    linarith
  have hinv : ∀ m : ℕ, (hm : m ≤ N) →
      (∀ x : Fin d → V, 0 < samplerMultiStepDist pInit μ m x) ∧
      discreteKLDiv (q (T - t ⟨m, Nat.lt_succ_of_le hm⟩)) (samplerMultiStepDist pInit μ m) ≤
        discreteKLDiv (q T) pInit +
          (∑ k : Fin N, if (k : ℕ) < m then
            approxErrStep (fun _ ↦ qtok) (qJoint k) (sTilde k) (sHat k)
              (T - t k.succ) (T - t k.castSucc)
          else 0) +
          (∑ k : Fin N, if (k : ℕ) < m then
            discrErrStep (fun _ ↦ qtok) (qJoint k) sTrue (sTilde k)
              (T - t k.succ) (T - t k.castSucc)
          else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨hpInit_pos, ?_⟩
      change discreteKLDiv (q (T - t 0)) pInit ≤ _
      simp [ht0]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      obtain ⟨hp_pos_m, hkl_m⟩ := ih hm_le
      let k : Fin N := ⟨m, hm⟩
      have hk_cast : k.castSucc = ⟨m, Nat.lt_succ_of_le hm_le⟩ := rfl
      have hk_succ : k.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have hu_pos : 0 < T - t k.succ := ht_pos_step k
      have huℓ : T - t k.succ ≤ T - t k.castSucc := by linarith [ht_mono k]
      have hsub_icc : Set.Icc (T - t k.succ) (T - t k.castSucc) ⊆
          Set.Icc (T - t (Fin.last N)) T := by
        intro r hr
        have hk_last : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        have h0_k : t 0 ≤ t k.castSucc :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.zero_le k.castSucc)
        exact ⟨by linarith [hr.1, hk_last], by linarith [hr.2, h0_k, ht0]⟩
      have hp_pos_succ : ∀ x : Fin d → V, 0 < samplerMultiStepDist pInit μ (m + 1) x := by
        intro x
        rw [samplerMultiStepDist_succ, samplerStepDist_def]
        have hdiag_pos : 0 < samplerMultiStepDist pInit μ m x *
            samplerParallelKernel (μ m) x x := by
          refine mul_pos (hp_pos_m x) ?_
          rw [samplerParallelKernel_apply]
          refine prod_pos fun i _ ↦ ?_
          change 0 < μ k i x (x i)
          rw [hμ_eq k i x (x i), coordBayesKernel_apply]
          have hℓ_icc : T - t k.castSucc ∈ Set.Icc (T - t k.succ) (T - t k.castSucc) :=
            Set.right_mem_Icc.mpr huℓ
          have hu_icc : T - t k.succ ∈ Set.Icc (T - t k.succ) (T - t k.castSucc) :=
            Set.left_mem_Icc.mpr huℓ
          exact div_pos
            (mul_pos (hP_diag_pos k (x i))
              (hpHat_pos k (T - t k.succ) hu_icc i (eraseCoord x i) (x i)))
            (hpHat_pos k (T - t k.castSucc) hℓ_icc i (eraseCoord x i) (x i))
        have hterm_nn : ∀ xEll : Fin d → V,
            0 ≤ samplerMultiStepDist pInit μ m xEll *
              samplerParallelKernel (μ m) xEll x := by
          intro xEll
          refine mul_nonneg (hp_pos_m xEll).le ?_
          refine prod_nonneg fun i _ ↦ ?_
          rw [show m = (k : ℕ) from rfl, hμ_eq k i xEll (x i)]
          have hℓ_icc : T - t k.castSucc ∈ Set.Icc (T - t k.succ) (T - t k.castSucc) :=
            Set.right_mem_Icc.mpr huℓ
          have hu_icc : T - t k.succ ∈ Set.Icc (T - t k.succ) (T - t k.castSucc) :=
            Set.left_mem_Icc.mpr huℓ
          exact coordBayesKernel_nonneg
            (hP_nonneg ((T - t k.castSucc) - (T - t k.succ)) (sub_nonneg.mpr huℓ) (x i) (xEll i))
            (hpHat_pos k (T - t k.succ) hu_icc i (eraseCoord xEll i) (x i)).le
            (hpHat_pos k (T - t k.castSucc) hℓ_icc i (eraseCoord xEll i) (xEll i)).le
        exact lt_of_lt_of_le hdiag_pos (single_le_sum (fun z _ ↦ hterm_nn z) (mem_univ x))
      have hstep := thm_main_err_decomp_exp_step qtok hqtok q0
        (samplerMultiStepDist pInit μ m) hp_pos_m (p0Hat k) huℓ
        (fun r hr x ↦ hq_pos r (hsub_icc hr) x) (hjoint_pos k) (hpHat_pos k)
        (hP_diag_pos k) hP_zero_const
      dsimp only at hstep
      have hμ_fn : μ m = fun i z b ↦
          coordBayesKernel (P ((T - t k.castSucc) - (T - t k.succ)) i)
            (pHat k (T - t k.succ) i (eraseCoord z i))
            (pHat k (T - t k.castSucc) i (eraseCoord z i)) (z i) b := by
        ext i z b; exact hμ_eq k i z b
      refine ⟨hp_pos_succ, ?_⟩
      rw [samplerMultiStepDist_succ, hμ_fn]
      have hsplit_sum : ∀ f : Fin N → ℝ,
          (∑ j : Fin N, if (j : ℕ) < m + 1 then f j else 0) =
            (∑ j : Fin N, if (j : ℕ) < m then f j else 0) + f k := fun f ↦ by
        have hstep_term : ∀ j : Fin N,
            (if (j : ℕ) < m + 1 then f j else 0) =
              (if (j : ℕ) < m then f j else 0) + (if j = k then f j else 0) := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [k]
          · have hne : (j : ℕ) ≠ m := fun h ↦ hjk (Fin.ext h)
            have hiff : (j : ℕ) < m + 1 ↔ (j : ℕ) < m := by omega
            simp [hjk, hiff]
        simp_rw [hstep_term, sum_add_distrib]
        congr 1
        rw [sum_eq_single k (fun j _ hne ↦ ite_eq_right hne) (fun h ↦ (h (mem_univ k)).elim)]
        simp
      rw [hsplit_sum, hsplit_sum]
      change discreteKLDiv (q (T - t k.succ)) _ ≤ _
      rw [← hk_cast] at hkl_m
      linarith
  have hfin := (hinv N le_rfl).2
  have hlast_eq : (⟨N, Nat.lt_succ_of_le le_rfl⟩ : Fin (N + 1)) = Fin.last N := rfl
  simp only [Fin.is_lt, ↓reduceIte] at hfin
  rwa [hlast_eq] at hfin

/-- **Multi-step concrete KL error decomposition for the uniform
process**:
for any initial data distribution $q_0 \ge 0$ ($\sum q_0 = 1$), strictly positive initialization
$p_{\mathrm{init}} > 0$, non-negative denoiser $\widehat{p}_0$ ($\sum \widehat{p}_0 = 1$), and
grid $0 = t_0 \le t_1 \le \dots \le t_N < T$,
$$\mathrm{KL}(q_{T - t_N} \| p_{t_N}) \le \mathrm{KL}(q_T \| p_{\mathrm{init}}) +
  \sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{approx}}^{(k)} +
  \sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{discr}}^{(k)}.$$ -/
theorem thm_main_err_decomp_uniform (S : ℕ) [NeZero S]
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → Fin S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1) :
    let P := fun r (_ : Fin d) ↦ uniformTransition S r
    let q := fun r ↦ forwardMarginal q0 (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let sTrue := fun r ↦ concreteScore (q r)
    let pHat := fun k r i xMinus ↦ estTimeCondProb (p0Hat k i xMinus) (uniformNu S r) r
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore q0 (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    let μ : ℕ → Fin d → (Fin d → Fin S) → Fin S → ℝ := fun k ↦
      uniformSamplerKernel S (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      discreteKLDiv (q T) pInit +
        (∑ k : Fin N, approxErrStep (fun _ ↦ uniformQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)) +
        (∑ k : Fin N, discrErrStep (fun _ ↦ uniformQtok S) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc)) := by
  intro P q qJoint sTrue pHat sTilde sHat μ
  have hS_inv : 0 < (S : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne S)))
  have hpHat_pos : ∀ k : ℕ, ∀ r > (0 : ℝ),
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → Fin S) (b : Fin S),
      0 < ∑ c : Fin S, p0Hat k i xMinus c *
        NormedSpace.exp (r • coordRateMatrix (uniformQtok S)) c b := by
    intro k r hr i xMinus b
    simp_rw [← uniformTransition_eq_exp S r,
      uniformCondProb_eq_from_zero S r (hp0Hat_sum k i xMinus) b]
    have h1r : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hdiv : 0 < (S : ℝ)⁻¹ * (1 - Real.exp (-r)) := mul_pos hS_inv h1r
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hp0Hat_nn k i xMinus b) (Real.exp_pos _).le) hdiv
  have hmain := thm_main_err_decomp_exp_multiStep (uniformQtok S)
    (fun a b _ ↦ uniformQtok_nonneg S a b) q0 pInit hpInit_pos
    N T t ht0 ht_mono hTN p0Hat μ ?_ ?_ ?_ ?_ ?_ ?_
  · have hP_eq : ∀ r, (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix (uniformQtok S))) =
        P r := fun r ↦ funext fun _ ↦ (uniformTransition_eq_exp S r).symm
    have hpHat_eq : ∀ k r i xMinus b,
        (∑ c : Fin S, p0Hat k i xMinus c *
          NormedSpace.exp (r • coordRateMatrix (uniformQtok S)) c b) = pHat k r i xMinus b :=
      fun k r i xMinus b ↦ by
        simp_rw [← uniformTransition_eq_exp S r,
          uniformCondProb_eq_from_zero S r (hp0Hat_sum k i xMinus) b]
        dsimp only [pHat]
        rw [estTimeCondProb_apply, uniformNu_apply]
    have happrox_sum :
        (∑ k : Fin N, approxErrStep (fun _ ↦ uniformQtok S) (qJoint k) (sTilde k)
          (fun r xEll ↦ estScore (fun i _ b ↦ ∑ c : Fin S, p0Hat k i (eraseCoord xEll i) c *
            NormedSpace.exp (r • coordRateMatrix (uniformQtok S)) c b))
          (T - t k.succ) (T - t k.castSucc)) =
        ∑ k : Fin N, approxErrStep (fun _ ↦ uniformQtok S) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [approxErrStep_def, approxErrStep_def]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 2; ext xEll y x; dsimp only [sHat]; congr 1; ext i _ b; exact hpHat_eq k r i _ b
    dsimp only at hmain
    simp_rw [hP_eq] at hmain
    rw [happrox_sum] at hmain
    exact hmain
  · intro r hr x
    rw [← uniformTransition_eq_exp S r]
    exact forwardMarginal_uniform_pos S hq0_nn hq0_sum (lt_of_lt_of_le (sub_pos.mpr hTN) hr.1) x
  · intro k r hr i xMinus b
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (sub_pos.mpr (by
        have hle : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        linarith)) hr.1
    simp_rw [← uniformTransition_eq_exp S]
    exact twoTimeLooJoint_uniform_pos S hq0_nn hq0_sum hr_pos hr.2 i xMinus b
  · intro k r hr i xMinus b
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (sub_pos.mpr (by
        have hle : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        linarith)) hr.1
    exact hpHat_pos k r hr_pos i xMinus b
  · intro k a
    rw [← uniformTransition_eq_exp S]
    have hΔ_nn : 0 ≤ (T - t k.castSucc) - (T - t k.succ) := by linarith [ht_mono k]
    rw [uniformTransition_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    have hexp_pos : 0 < Real.exp (-((T - t k.castSucc) - (T - t k.succ))) := Real.exp_pos _
    have h1_nn : 0 ≤ 1 - Real.exp (-((T - t k.castSucc) - (T - t k.succ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hdiv_nn : 0 ≤ (1 - Real.exp (-((T - t k.castSucc) - (T - t k.succ)))) * (S : ℝ)⁻¹ :=
      mul_nonneg h1_nn hS_inv.le
    linarith
  · intro s hs a b hs0
    rw [← uniformTransition_eq_exp S s] at hs0
    exact absurd hs0 (uniformTransition_pos S hs a b).ne'
  · intro k i z b
    dsimp only [μ]
    rw [gridTime_succ, gridTime_castSucc,
      uniformSamplerKernel_eq_coordBayesKernel S _ _ (p0Hat k) (hp0Hat_sum k) i z b]
    simp_rw [uniformTransition_eq_exp S]

/-- **Multi-step concrete KL error decomposition for the remasking
process ($0 < p_M < 1$)**:
for any initial data distribution $q_0 \ge 0$ ($\sum q_0 = 1$), strictly positive initialization
$p_{\mathrm{init}} > 0$, non-negative denoiser $\widehat{p}_0$ ($\sum \widehat{p}_0 = 1$), and
grid $0 = t_0 \le t_1 \le \dots \le t_N < T$,
$$\mathrm{KL}(q_{T - t_N} \| p_{t_N}) \le \mathrm{KL}(q_T \| p_{\mathrm{init}}) +
  \sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{approx}}^{(k)} +
  \sum_{k=0}^{N-1} \mathcal{L}_{\mathrm{discr}}^{(k)}.$$ -/
theorem thm_main_err_decomp_remask (S : ℕ) [NeZero S] {pM : ℝ}
    (hp0 : 0 < pM) (hp1 : pM < 1)
    (q0 : (Fin d → Fin S) → ℝ) (hq0_nn : ∀ x0, 0 ≤ q0 x0)
    (hq0_sum : ∑ x0 : Fin d → Fin S, q0 x0 = 1)
    (pInit : (Fin d → RemaskState S) → ℝ) (hpInit_pos : ∀ x, 0 < pInit x)
    (N : ℕ) (T : ℝ) (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ)
    (hTN : t (Fin.last N) < T)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0Hat_nn : ∀ k i xMinus c, 0 ≤ p0Hat k i xMinus c)
    (hp0Hat_sum : ∀ k i xMinus, ∑ c : Fin S, p0Hat k i xMinus c = 1) :
    let qLift := remaskLiftDist q0
    let P := fun r (_ : Fin d) ↦ remaskTransition S pM r
    let q := fun r ↦ forwardMarginal qLift (P r)
    let qJoint := fun (k : Fin N) r ↦ twoTimeJoint (q r) (P ((T - t k.castSucc) - r))
    let sTrue := fun r ↦ concreteScore (q r)
    let pHat := fun k r i xMinus ↦
      estTimeCondProb (remaskTokenLift (p0Hat k i xMinus)) (remaskNu S pM r) r
    let sTilde := fun (k : Fin N) r xEll y x ↦
      bayesOptScore qLift (P r) (P ((T - t k.castSucc) - r)) xEll y x
    let sHat := fun k r xEll ↦ estScore (fun i _ ↦ pHat k r i (eraseCoord xEll i))
    let μ : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ := fun k ↦
      remaskSamplerKernel S pM (T - gridTime t (k + 1)) (T - gridTime t k) (p0Hat k)
    discreteKLDiv (q (T - t (Fin.last N))) (samplerMultiStepDist pInit μ N) ≤
      discreteKLDiv (q T) pInit +
        (∑ k : Fin N, approxErrStep (fun _ ↦ remaskQtok S pM) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc)) +
        (∑ k : Fin N, discrErrStep (fun _ ↦ remaskQtok S pM) (qJoint k) sTrue (sTilde k)
          (T - t k.succ) (T - t k.castSucc)) := by
  intro qLift P q qJoint sTrue pHat sTilde sHat μ
  have : Nonempty (RemaskState S) := ⟨.mask⟩
  have hpHat_pos : ∀ k : ℕ, ∀ r > (0 : ℝ),
      ∀ (i : Fin d) (xMinus : {j : Fin d // j ≠ i} → RemaskState S) (b : RemaskState S),
      0 < ∑ c : RemaskState S, remaskTokenLift (p0Hat k i xMinus) c *
        NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM)) c b := by
    intro k r hr i xMinus b
    simp_rw [← remaskTransition_eq_exp S hp1.le r]
    have hsum : ∑ c : RemaskState S, remaskTokenLift (p0Hat k i xMinus) c *
        remaskTransition S pM r c b = pHat k r i xMinus b := by
      rw [sum_remaskState]
      simp only [remaskTokenLift_remask, remaskTokenLift_mask, zero_mul, add_zero,
        remaskTokenLift_token]
      dsimp only [pHat]
      rw [estTimeCondProb_apply, remaskCondProb_eq_from_zero S pM hr.ne' (hp0Hat_sum k i xMinus) b]
      cases b <;> simp [remaskTokenLift_token, remaskTokenLift_mask, remaskTokenLift_remask]
    rw [hsum]; dsimp only [pHat]
    rw [estTimeCondProb_apply]
    have h1r : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (remaskTokenLift_nonneg (hp0Hat_nn k i xMinus) b) (Real.exp_pos _).le)
      (mul_pos (remaskNu_pos_of_lt_one_exact S hp0 hp1 hr b) h1r)
  have hmain := thm_main_err_decomp_exp_multiStep (remaskQtok S pM)
    (fun a b _ ↦ remaskQtok_nonneg S hp0.le hp1.le a b)
    qLift pInit hpInit_pos N T t ht0 ht_mono hTN
    (fun k i xMinus ↦ remaskTokenLift (p0Hat k i xMinus)) μ ?_ ?_ ?_ ?_ ?_ ?_
  · have hP_eq : ∀ r, (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM))) =
        P r := fun r ↦ funext fun _ ↦ (remaskTransition_eq_exp S hp1.le r).symm
    have hpHat_eq : ∀ k r i xMinus (hpos : r ≠ 0) b,
        (∑ c : RemaskState S, remaskTokenLift (p0Hat k i xMinus) c *
          NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM)) c b) = pHat k r i xMinus b :=
      fun k r i xMinus hr b ↦ by
        simp_rw [← remaskTransition_eq_exp S hp1.le r, sum_remaskState]
        simp only [remaskTokenLift_remask, remaskTokenLift_mask, zero_mul, add_zero,
          remaskTokenLift_token]
        dsimp only [pHat]
        rw [estTimeCondProb_apply, remaskCondProb_eq_from_zero S pM hr (hp0Hat_sum k i xMinus) b]
        cases b <;> simp [remaskTokenLift_token, remaskTokenLift_mask, remaskTokenLift_remask]
    have hsHat_congr : ∀ k : Fin N, ∀ r ∈ Set.Icc (T - t k.succ) (T - t k.castSucc),
        (fun xEll ↦ estScore (fun i _ b ↦ ∑ c : RemaskState S,
          remaskTokenLift (p0Hat k i (eraseCoord xEll i)) c *
            NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM)) c b)) = sHat k r := by
      intro k r hr
      have hr_pos : 0 < r :=
        lt_of_lt_of_le (sub_pos.mpr (by
          have hle : t k.succ ≤ t (Fin.last N) :=
            (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
          linarith)) hr.1
      ext xEll y x
      dsimp only [sHat]
      congr 1
      ext i _ b
      exact hpHat_eq k r i (eraseCoord xEll i) hr_pos.ne' b
    dsimp only at hmain
    simp_rw [hP_eq] at hmain
    have happrox_sum :
        (∑ k : Fin N, approxErrStep (fun _ ↦ remaskQtok S pM)
          (fun r ↦ twoTimeJoint (forwardMarginal qLift (P r)) (P (T - t k.castSucc - r)))
          (fun r xEll y x ↦ bayesOptScore qLift (P r) (P (T - t k.castSucc - r)) xEll y x)
          (fun r xEll ↦ estScore (fun i _ b ↦ ∑ c : RemaskState S,
            remaskTokenLift (p0Hat k i (eraseCoord xEll i)) c *
              NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM)) c b))
          (T - t k.succ) (T - t k.castSucc)) =
        ∑ k : Fin N, approxErrStep (fun _ ↦ remaskQtok S pM) (qJoint k) (sTilde k) (sHat k)
          (T - t k.succ) (T - t k.castSucc) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [approxErrStep_def, approxErrStep_def]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (by linarith [ht_mono k])] at hr
      rw [hsHat_congr k r hr]
    rw [happrox_sum] at hmain
    exact hmain
  · intro r hr x
    rw [← remaskTransition_eq_exp S hp1.le r]
    exact forwardMarginal_remaskLiftDist_pos S hp0 hp1 (lt_of_lt_of_le (sub_pos.mpr hTN) hr.1)
      hq0_nn hq0_sum x
  · intro k r hr i xMinus b
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (sub_pos.mpr (by
        have hle : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        linarith)) hr.1
    simp_rw [← remaskTransition_eq_exp S hp1.le]
    exact twoTimeLooJoint_remask_pos S hp0 hp1 hr_pos hr.2 hq0_nn hq0_sum i xMinus b
  · intro k r hr i xMinus b
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (sub_pos.mpr (by
        have hle : t k.succ ≤ t (Fin.last N) :=
          (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
        linarith)) hr.1
    exact hpHat_pos k r hr_pos i xMinus b
  · intro k a
    rw [← remaskTransition_eq_exp S hp1.le]
    cases a with
    | token c =>
      rw [remaskTransition_token_token]
      have h1 : 0 < Real.exp (-((T - t k.castSucc) - (T - t k.succ))) *
          (if c = c then (1 : ℝ) else 0) :=
        mul_pos (Real.exp_pos _) (by simp)
      have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (NeZero.pos S)
      have hcosh : 0 ≤ Real.cosh (((T - t k.castSucc) - (T - t k.succ)) *
          Real.sqrt (1 - pM)) - 1 := by
        rw [Real.cosh_eq]
        have h_pos := Real.add_one_le_exp
          (((T - t k.castSucc) - (T - t k.succ)) * Real.sqrt (1 - pM))
        have h_neg := Real.add_one_le_exp
          (-(((T - t k.castSucc) - (T - t k.succ)) * Real.sqrt (1 - pM)))
        linarith
      have h2 : 0 ≤ Real.exp (-((T - t k.castSucc) - (T - t k.succ))) / (S : ℝ) *
          (Real.cosh (((T - t k.castSucc) - (T - t k.succ)) * Real.sqrt (1 - pM)) - 1) := by
        positivity
      exact add_pos_of_pos_of_nonneg h1 h2
    | remask =>
      rw [remaskTransition_remask_remask]
      exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)
    | mask =>
      rw [remaskTransition_mask_mask]
      exact zero_lt_one
  · intro s hs a b hs0 r
    rw [← remaskTransition_eq_exp S hp1.le s] at hs0
    rw [← remaskTransition_eq_exp S hp1.le r]
    cases a with
    | token c =>
      exact absurd hs0 (remaskTransition_token_pos_of_lt_one S hp0 hp1 hs c b).ne'
    | remask =>
      have hρ_pos : 0 < Real.sqrt (1 - pM) := Real.sqrt_pos.mpr (by linarith)
      have hsinhDiv_pos : ∀ {t : ℝ}, 0 < t → 0 < sinhDiv t (Real.sqrt (1 - pM)) := by
        intro t ht
        have htρ_pos : 0 < t * Real.sqrt (1 - pM) := mul_pos ht hρ_pos
        have hsh_pos : 0 < Real.sinh (t * Real.sqrt (1 - pM)) := by
          rw [Real.sinh_eq]
          have h1 : 1 < Real.exp (t * Real.sqrt (1 - pM)) := Real.one_lt_exp_iff.mpr htρ_pos
          have h2 : Real.exp (-(t * Real.sqrt (1 - pM))) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        rw [sinhDiv_of_ne_zero t hρ_pos.ne']
        exact div_pos hsh_pos hρ_pos
      cases b with
      | token c =>
        rw [remaskTransition_remask_token] at hs0
        have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (NeZero.pos S)
        exfalso
        exact (mul_pos (div_pos (Real.exp_pos _) hS_pos) (hsinhDiv_pos hs)).ne' hs0
      | remask =>
        rw [remaskTransition_remask_remask] at hs0
        exfalso; exact (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne' hs0
      | mask =>
        exfalso
        have hs2 : 0 < s / 2 := half_pos hs
        have hmul : remaskTransition S pM s =
            remaskTransition S pM (s / 2) * remaskTransition S pM (s / 2) := by
          rw [remaskTransition_mul S hp1.le]; ring_nf
        have hpos_ms : 0 < remaskTransition S pM s .remask .mask := by
          rw [hmul, Matrix.mul_apply]
          let c0 : Fin S := ⟨0, NeZero.pos S⟩
          have hterm : 0 < remaskTransition S pM (s / 2) .remask (.token c0) *
              remaskTransition S pM (s / 2) (.token c0) .mask := by
            refine mul_pos ?_ (remaskTransition_token_pos_of_lt_one S hp0 hp1 hs2 c0 .mask)
            rw [remaskTransition_remask_token]
            have hS_pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (NeZero.pos S)
            exact mul_pos (div_pos (Real.exp_pos _) hS_pos) (hsinhDiv_pos hs2)
          exact lt_of_lt_of_le hterm (single_le_sum (fun y _ ↦ mul_nonneg
            (remaskTransition_nonneg_of_pos S hp0.le hp1.le hs2.le .remask y)
            (remaskTransition_nonneg_of_pos S hp0.le hp1.le hs2.le y .mask))
            (mem_univ (RemaskState.token c0)))
        exact hpos_ms.ne' hs0
    | mask =>
      cases b with
      | token c => rw [remaskTransition_mask_token]
      | remask => rw [remaskTransition_mask_remask]
      | mask =>
        rw [remaskTransition_mask_mask] at hs0
        norm_num at hs0
  · intro k i z b
    dsimp only [μ]
    have hu_pos : 0 < T - t k.succ := by
      have hk : t k.succ ≤ t (Fin.last N) :=
        (Fin.monotone_iff_le_succ.mpr ht_mono) (Fin.le_last k.succ)
      linarith
    have hℓ_pos : 0 < T - t k.castSucc := by linarith [ht_mono k, hu_pos]
    rw [gridTime_succ, gridTime_castSucc,
      remaskSamplerKernel_eq_coordBayesKernel S pM hu_pos.ne' hℓ_pos.ne' (p0Hat k)
        (hp0Hat_sum k) i z b]
    simp_rw [remaskTransition_eq_exp S hp1.le]

end ConcreteErrorDecomp

end Papers.arxiv_2608_23554
