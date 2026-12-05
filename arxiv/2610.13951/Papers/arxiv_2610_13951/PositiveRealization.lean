module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2610_13951.HoKalman

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Closure Dichotomy, Positive Realization Bound, and Depth-Zero Witness

Formalization under standard Lean axioms of Corollary `cor:closure`, Section 9
(`IsPositiveCompletion`, `positiveCompletionDim`, `eq:positive-bound`), and the Section 7.1
minimal-completion witness on `depthZeroChain` of Maxim V. Churilov, *Predictive Holonomy and
Minimal Completion of Coarse Dynamics* (`arXiv:2610.13951v1`).

## Main declarations

* `CoarseMarkovChain.closureDichotomy_tfae`: TFAE equivalence of `M.closureRank = 0`,
  `M.memKernel = 0`, `M.coarseProp t = exp (t • M.effGenK)`, and the semigroup law on `[0, ∞)`.
* `IsPositiveCompletion`, `CoarseMarkovChain.rank_projQ_eq_card_sub`,
  `CoarseMarkovChain.closureRank_le_sub_card_of_isPositiveCompletion`,
  `CoarseMarkovChain.positiveCompletionDim`,
  `CoarseMarkovChain.positiveCompletionDim_le_of_isPositiveCompletion`,
  `CoarseMarkovChain.exists_isPositiveCompletion_eq_positiveCompletionDim`,
  `CoarseMarkovChain.closureRank_le_positiveCompletionDim`: positive Markov realizations and
  the lower bound `r_cl ≤ r_+`.
* `depthZeroCompletion`, `depthZeroChain_closureRank`, `depthZeroChain_memoryDepth`,
  `depthZeroChain_minimalCompletion_witness`: concrete non-vacuity witness on `depthZeroChain`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`):
* Sec. 5.2: `closureDichotomy_tfae`.
* Sec. 9: `IsPositiveCompletion`, `positiveCompletionDim`,
  `closureRank_le_positiveCompletionDim`.
* Sec. 7.1: `depthZeroCompletion`, `depthZeroChain_closureRank`, `depthZeroChain_memoryDepth`,
  `depthZeroChain_minimalCompletion_witness`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

public section

namespace Papers.arxiv_2610_13951
noncomputable section

section DichotomyHelpers

private lemma hasDerivAt_matrix_iff {p q : Type*} {f : ℝ → Matrix p q ℝ} {f' : Matrix p q ℝ}
    {t : ℝ} : HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun u : ℝ ↦ f u i j) (f' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

private lemma hasDerivAt_mul_mat {p q r : Type*} [Fintype q] {f : ℝ → Matrix p q ℝ}
    {f' : Matrix p q ℝ} {g : ℝ → Matrix q r ℝ} {g' : Matrix q r ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u : ℝ ↦ f u * g u) (f' * g t + f t * g') t := by
  rw [hasDerivAt_matrix_iff] at hf hg ⊢; intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hf i k).mul (hg k j)

private lemma contDiff_exp_smul_entry {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (i j : q) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) := by
  induction n generalizing i j with
  | zero =>
    exact contDiff_zero.mpr ((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul X))
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦
      (hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t) i j).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) =
        fun t : ℝ ↦ ∑ c : q, NormedSpace.exp (t • X) i c * X c j := by
      ext t; simpa [Matrix.mul_apply] using
        (hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t) i j).deriv
    rw [hderiv]; exact ContDiff.sum fun c _ ↦ (ih i c).mul contDiff_const

private lemma iteratedDeriv_exp_smul_apply {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (i j : q) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) =
      fun t : ℝ ↦ (NormedSpace.exp (t • X) * X ^ n) i j := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext t
    have h' := hasDerivAt_matrix_iff.mp (Matrix.hasDerivAt_exp_smul X t)
    have hmul : HasDerivAt (fun u ↦ (NormedSpace.exp (u • X) * X ^ n) i j)
        ((NormedSpace.exp (t • X) * X * X ^ n) i j) t := by
      simpa [Matrix.mul_apply, Finset.sum_mul] using
        HasDerivAt.fun_sum fun c _ ↦ (h' i c).mul_const ((X ^ n) c j)
    simpa [Matrix.mul_assoc, pow_succ'] using hmul.deriv

private lemma exp_series_hasSum_mul {p q r : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) (X : Matrix q q ℝ) (B : Matrix q r ℝ) (a : p) (b : r) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A * X ^ k * B) a b)
      ((A * NormedSpace.exp X * B) a b) := by
  have hsum : ∀ i j : q, HasSum (fun k : ℕ ↦ A a i * ((k.factorial⁻¹ : ℚ) • (X ^ k) i j) * B j b)
      (A a i * NormedSpace.exp X i j * B j b) := fun i j ↦
    ((Matrix.exp_series_hasSum_exp_apply X i j).mul_left (A a i)).mul_right (B j b)
  have hsum2 := hasSum_sum (s := Finset.univ) fun j _ ↦
    hasSum_sum (s := Finset.univ) fun i _ ↦ hsum i j
  refine (hsum2.congr_fun fun k ↦ ?_).trans_eq ?_
  · simp only [Rat.smul_def, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  · simp [Matrix.mul_apply, Finset.sum_mul]

private lemma contDiffAt_coarseProp_entry {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (M : CoarseMarkovChain ι α) (a b : α) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ M.coarseProp t a b) 0 ∧
      iteratedDeriv n (fun t : ℝ ↦ M.coarseProp t a b) 0 = M.responseMoment n a b := by
  have hsum_eq : (fun t : ℝ ↦ M.coarseProp t a b) = fun t ↦
      ∑ p : ι × ι, (M.C a p.1 * M.R p.2 b) * NormedSpace.exp (t • M.L) p.1 p.2 := by
    ext t; simp only [CoarseMarkovChain.coarseProp_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_cd : ∀ p : ι × ι, ∀ m : ℕ,
      ContDiff ℝ m (fun t ↦ (M.C a p.1 * M.R p.2 b) * NormedSpace.exp (t • M.L) p.1 p.2) :=
    fun p m ↦ contDiff_const.mul (contDiff_exp_smul_entry M.L p.1 p.2 m)
  refine ⟨by rw [hsum_eq]; exact (ContDiff.sum fun p _ ↦ hT_cd p n).contDiffAt, ?_⟩
  rw [hsum_eq, iteratedDeriv_fun_sum fun p _ ↦ (hT_cd p n).contDiffAt]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_exp_smul_apply, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul]
  simp only [CoarseMarkovChain.responseMoment_def, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end DichotomyHelpers

/-! ### 1. Closure dichotomy (`cor:closure`) -/

namespace CoarseMarkovChain
section ClosureDichotomy

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- **Closure dichotomy**: `r_cl = 0`, vanishing memory kernel, `T_t = exp (t • K)`, and the
semigroup law `T_{s+t} = T_s T_t` for `s, t ≥ 0` are all equivalent. -/
theorem closureDichotomy_tfae :
    List.TFAE [
      M.closureRank = 0,
      M.memKernel = 0,
      ∀ t : ℝ, 0 ≤ t → M.coarseProp t = NormedSpace.exp (t • M.effGenK),
      ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → M.coarseProp (s + t) = M.coarseProp s * M.coarseProp t
    ] := by
  tfae_have 1 → 2 := fun h0 ↦ by
    have hm := M.closureRank_eq_zero_iff_forall_memoryMoment_zero.mp h0; ext t a b
    have hsum := exp_series_hasSum_mul M.returnOpA (t • M.hiddenGenH) M.exitOpB a b
    have hzero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
        (M.returnOpA * (t • M.hiddenGenH) ^ k * M.exitOpB) a b) = fun _ ↦ 0 := by
      funext k; rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, ← M.memoryMoment_def k, hm k]; simp
    rw [hzero] at hsum; simp only [Pi.zero_apply]; exact hsum.unique hasSum_zero
  tfae_have 2 → 3 := fun hker t ht ↦ by
    let U : ℝ → Matrix α α ℝ := fun u ↦ NormedSpace.exp (u • M.effGenK)
    have hU : ∀ u : ℝ, 0 ≤ u → HasDerivAt U
        (M.effGenK * U u + Matrix.matrixIntervalIntegral
          (fun τ ↦ M.memKernel τ * U (u - τ)) 0 u) u := fun u _ ↦ by
      have h0 : Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * U (u - τ)) 0 u = 0 := by
        ext a b; simp [hker]
      rw [h0, add_zero]; exact Matrix.hasDerivAt_exp_smul_left M.effGenK u
    exact (M.volterra_solution_unique_of_hasDerivAt (by simp [U]) hU t ht).symm
  tfae_have 3 → 4 := fun hexp s hs t ht ↦ by
    rw [hexp (s + t) (add_nonneg hs ht), hexp s hs, hexp t ht, Matrix.exp_add_smul]
  tfae_have 4 → 3 := fun hsemi t ht ↦ by
    have hdef_zero : ∀ u : ℝ, 0 ≤ u → M.returnOpA * M.hiddenBridge u = 0 := fun u hu ↦ by
      have hzero_on : Set.EqOn
          (fun s : ℝ ↦ M.coarseProp (s + u) - M.coarseProp s * M.coarseProp u)
          0 (Set.Ici 0) := fun s hs ↦ by simp [hsemi s hs u hu]
      have hd1 := (M.hasDerivAt_defect_left_zero u).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)
      have hd2 : derivWithin
          (fun s : ℝ ↦ M.coarseProp (s + u) - M.coarseProp s * M.coarseProp u)
          (Set.Ici 0) 0 = 0 := by
        rw [derivWithin_congr hzero_on (by simp)]; simp
      rw [← M.deriv_defect_left_zero_eq_memory u, (M.hasDerivAt_defect_left_zero u).deriv]
      exact hd1.symm.trans hd2
    let F : ℝ → Matrix α α ℝ := fun s ↦ NormedSpace.exp ((t - s) • M.effGenK) * M.coarseProp s
    have hF_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F 0 s := fun s hs ↦ by
      have hs0 : 0 ≤ s := by rw [Set.uIcc_of_le ht] at hs; exact hs.1
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • M.effGenK))
          (-(NormedSpace.exp ((t - s) • M.effGenK) * M.effGenK)) s := by
        rw [hasDerivAt_matrix_iff]; intro i j
        simpa [Function.comp_def] using ((hasDerivAt_matrix_iff.mp
          (Matrix.hasDerivAt_exp_smul M.effGenK (t - s))) i j).comp s
          ((hasDerivAt_id s).const_sub t)
      have h2 : HasDerivAt M.coarseProp (M.effGenK * M.coarseProp s) s := by
        simpa [hdef_zero s hs0] using M.hasDerivAt_coarseProp_coupled s
      have hprod := hasDerivAt_mul_mat h1 h2
      have halg : -(NormedSpace.exp ((t - s) • M.effGenK) * M.effGenK) * M.coarseProp s +
          NormedSpace.exp ((t - s) • M.effGenK) * (M.effGenK * M.coarseProp s) = 0 := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
      rwa [halg] at hprod
    have hint := Matrix.matrixIntervalIntegral_deriv_eq_sub_of_continuousOn hF_deriv
      continuousOn_const
    have h0 : Matrix.matrixIntervalIntegral (fun _ : ℝ ↦ (0 : Matrix α α ℝ)) 0 t = 0 := by
      ext a b; simp [Matrix.matrixIntervalIntegral_apply]
    rw [h0] at hint; simpa [F] using sub_eq_zero.mp hint.symm
  tfae_have 3 → 1 := fun hexp ↦ by
    have hpow : ∀ n : ℕ, M.responseMoment n = M.effGenK ^ n := fun n ↦ by
      ext a b; have ⟨hT_at, hT0⟩ := contDiffAt_coarseProp_entry M a b n
      have h1 : iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • M.effGenK) a b) 0 =
          (M.effGenK ^ n) a b := by
        rw [congrFun (iteratedDeriv_exp_smul_apply M.effGenK a b n) 0, zero_smul,
          NormedSpace.exp_zero, Matrix.one_mul]
      have h2 : iteratedDeriv n (fun t : ℝ ↦ M.coarseProp t a b) 0 =
          iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • M.effGenK) a b) 0 := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hT_at Set.self_mem_Ici,
          ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
            (contDiff_exp_smul_entry M.effGenK a b n).contDiffAt Set.self_mem_Ici]
        exact iteratedDerivWithin_congr (fun t ht ↦ congrFun (congrFun (hexp t ht) a) b)
          Set.self_mem_Ici
      rw [← hT0, h2, h1]
    exact M.closureRank_eq_zero_iff_forall_memoryMoment_zero.mpr fun k ↦
      (M.memoryMoment_unique_of_recurrence (fun _ ↦ 0) (fun n _ ↦ by
        rw [hpow (n + 1), hpow n, pow_succ']; simp) k).symm
  tfae_finish

/-- Vanishing of the real-analytic memory kernel on `[0, ∞)` is equivalent to `M.memKernel = 0`. -/
theorem memKernel_eq_zero_on_Ici_iff :
    (∀ t : ℝ, 0 ≤ t → M.memKernel t = 0) ↔ M.memKernel = 0 := by
  refine ⟨fun hIci ↦ ?_, fun h0 t _ ↦ congrFun h0 t⟩
  have hexp : ∀ t : ℝ, 0 ≤ t → M.coarseProp t = NormedSpace.exp (t • M.effGenK) := fun t ht ↦ by
    let U : ℝ → Matrix α α ℝ := fun u ↦ NormedSpace.exp (u • M.effGenK)
    have hU : ∀ u : ℝ, 0 ≤ u → HasDerivAt U
        (M.effGenK * U u + Matrix.matrixIntervalIntegral
          (fun τ ↦ M.memKernel τ * U (u - τ)) 0 u) u := fun u hu ↦ by
      have h0 : Matrix.matrixIntervalIntegral (fun τ ↦ M.memKernel τ * U (u - τ)) 0 u = 0 := by
        ext a b
        have hcongr : ∫ τ in (0 : ℝ)..u, (M.memKernel τ * U (u - τ)) a b =
            ∫ τ in (0 : ℝ)..u, (0 : ℝ) :=
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le hu] at hτ
            rw [hIci τ hτ.1, Matrix.zero_mul, Matrix.zero_apply]
        rw [Matrix.matrixIntervalIntegral_apply, Matrix.zero_apply, hcongr,
          intervalIntegral.integral_zero]
      rw [h0, add_zero]
      exact Matrix.hasDerivAt_exp_smul_left M.effGenK u
    exact (M.volterra_solution_unique_of_hasDerivAt (by simp [U]) hU t ht).symm
  exact (M.closureDichotomy_tfae.out 3 2).mp hexp

/-- **Strong lumpability (`C * L = K' * C`, Section 11.1)**: if `M.C` intertwines `M.L` with a
coarse matrix `K'`, then `K' = M.effGenK`, `M.returnOpA = 0`, `M.closureRank = 0`, and
`M.C * exp (t • M.L) = exp (t • M.effGenK) * M.C` for every `t : ℝ` (so the coarse Markov law is
independent of within-block preparation). -/
theorem closureRank_eq_zero_of_strong_lumpable {K' : Matrix α α ℝ}
    (hlump : M.C * M.L = K' * M.C) :
    K' = M.effGenK ∧ M.returnOpA = 0 ∧ M.closureRank = 0 ∧
      ∀ t : ℝ, M.C * NormedSpace.exp (t • M.L) = NormedSpace.exp (t • M.effGenK) * M.C := by
  have hK : K' = M.effGenK := by
    calc K' = K' * (M.C * M.R) := by rw [M.mulCR, Matrix.mul_one]
      _ = (K' * M.C) * M.R := by rw [Matrix.mul_assoc]
      _ = M.effGenK := by rw [← hlump, effGenK_def]
  subst hK
  have hA : M.returnOpA = 0 := by
    rw [returnOpA_def, hlump, Matrix.mul_assoc, M.mul_projQ_right, Matrix.mul_zero]
  have hcl : M.closureRank = 0 :=
    M.closureRank_eq_zero_iff_forall_memoryMoment_zero.mpr fun k ↦ by
      rw [memoryMoment_def, hA, Matrix.zero_mul, Matrix.zero_mul]
  have hpow : ∀ k : ℕ, M.C * M.L ^ k = M.effGenK ^ k * M.C := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc M.C * M.L ^ (k + 1) = (M.C * M.L ^ k) * M.L := by rw [pow_succ, Matrix.mul_assoc]
        _ = M.effGenK ^ k * (M.C * M.L) := by rw [ih, Matrix.mul_assoc]
        _ = M.effGenK ^ (k + 1) * M.C := by rw [hlump, ← Matrix.mul_assoc, ← pow_succ]
  refine ⟨rfl, hA, hcl, fun t ↦ ?_⟩
  ext a j
  have h1 := exp_series_hasSum_mul M.C (t • M.L) (1 : Matrix ι ι ℝ) a j
  have h2 := exp_series_hasSum_mul (1 : Matrix α α ℝ) (t • M.effGenK) M.C a j
  rw [Matrix.mul_one] at h1
  rw [Matrix.one_mul] at h2
  have heq :
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M.C * (t • M.L) ^ k * (1 : Matrix ι ι ℝ)) a j) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((1 : Matrix α α ℝ) * (t • M.effGenK) ^ k * M.C) a j := by
    funext k
    rw [Matrix.mul_one, Matrix.one_mul, smul_pow, smul_pow, Matrix.mul_smul, Matrix.smul_mul,
      hpow k]
  rw [heq] at h1
  exact h1.unique h2

end ClosureDichotomy
end CoarseMarkovChain

/-! ### 2. Positive realization bound (`eq:positive-bound`) -/

section PositiveRealization

/-- A coarse Markov chain `M'` over `ι'` is a **positive completion** of `M` if its exact
coarse propagator `M'.coarseProp t` agrees with `M.coarseProp t` for all `t ≥ 0`. -/
def IsPositiveCompletion {ι α ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype ι'] [DecidableEq ι'] (M : CoarseMarkovChain ι α) (M' : CoarseMarkovChain ι' α) :
    Prop := ∀ t : ℝ, 0 ≤ t → M'.coarseProp t = M.coarseProp t

/-- Definitional expansion of `IsPositiveCompletion`. -/
theorem isPositiveCompletion_def {ι α ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Fintype ι'] [DecidableEq ι'] (M : CoarseMarkovChain ι α)
    (M' : CoarseMarkovChain ι' α) :
    IsPositiveCompletion M M' ↔ ∀ t : ℝ, 0 ≤ t → M'.coarseProp t = M.coarseProp t := Iff.rfl

/-- Unfolding characterization of `IsPositiveCompletion`. -/
@[simp, grind =] theorem isPositiveCompletion_iff {ι α ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype ι'] [DecidableEq ι'] (M : CoarseMarkovChain ι α)
    (M' : CoarseMarkovChain ι' α) :
    IsPositiveCompletion M M' ↔ ∀ t : ℝ, 0 ≤ t → M'.coarseProp t = M.coarseProp t := Iff.rfl

namespace CoarseMarkovChain
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

private def reindex {ι' : Type*} [Fintype ι'] (M : CoarseMarkovChain ι α)
    (e : ι' ≃ ι) : CoarseMarkovChain ι' α where
  L := M.L.submatrix e e; C := M.C.submatrix id e; R := M.R.submatrix e id
  isGenL := ⟨fun _ _ hij ↦ M.isGenL.offDiag (e.injective.ne hij), fun j ↦ by
    simpa [Matrix.submatrix_apply] using
      (Fintype.sum_equiv e (fun i ↦ M.L (e i) (e j)) (fun i ↦ M.L i (e j))
        fun _ ↦ rfl).trans (M.isGenL.col_sum (e j))⟩
  isStochC := ⟨fun a j ↦ M.isStochC.nonneg a (e j), fun j ↦ M.isStochC.col_sum (e j)⟩
  isStochR := ⟨fun i b ↦ M.isStochR.nonneg (e i) b, fun b ↦ by
    simpa [Matrix.submatrix_apply] using
      (Fintype.sum_equiv e (fun i ↦ M.R (e i) b) (fun i ↦ M.R i b)
        fun _ ↦ rfl).trans (M.isStochR.col_sum b)⟩
  mulCR := by simpa [Matrix.submatrix_mul_equiv] using M.mulCR

private lemma coarseProp_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (M : CoarseMarkovChain ι α) (e : ι' ≃ ι) (t : ℝ) :
    (M.reindex e).coarseProp t = M.coarseProp t := by
  have hpow : ∀ k : ℕ, (M.reindex e).L ^ k = (M.L ^ k).submatrix e e := fun k ↦ by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; change (M.L ^ k).submatrix e e * M.L.submatrix e e = _
      rw [Matrix.submatrix_mul_equiv]
  have hexp : NormedSpace.exp (t • (M.reindex e).L) =
      (NormedSpace.exp (t • M.L)).submatrix e e := by
    ext i j
    have h1 := Matrix.exp_series_hasSum_exp_apply (t • (M.reindex e).L) i j
    have h2 := Matrix.exp_series_hasSum_exp_apply (t • M.L) (e i) (e j)
    have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • (M.reindex e).L) ^ k) i j) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((t • M.L) ^ k) (e i) (e j) := by
      funext k; rw [smul_pow, smul_pow, Matrix.smul_apply, Matrix.smul_apply, hpow k]; rfl
    rw [heq] at h1; exact h1.unique h2
  rw [coarseProp_def, coarseProp_def, hexp]
  change (M.C.submatrix id e * (NormedSpace.exp (t • M.L)).submatrix e e) * M.R.submatrix e id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- Dimension identity `rank Q = |ι| - |α|` for the unresolved complementary projection. -/
theorem rank_projQ_eq_card_sub (M : CoarseMarkovChain ι α) :
    M.projQ.rank = Fintype.card ι - Fintype.card α := by
  have hcompl : IsCompl (LinearMap.range M.projP.mulVecLin)
      (LinearMap.range M.projQ.mulVecLin) := by
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have h1 : M.projP *ᵥ x = x := by
        rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, M.projP_mul_projP]
      have h2 : M.projP *ᵥ x = 0 := by
        rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, M.projP_mul_projQ,
          Matrix.zero_mulVec]
      exact (Submodule.mem_bot ℝ).mpr (h1.symm.trans h2)
    · have hx : x = M.projP *ᵥ x + M.projQ *ᵥ x := by
        rw [← Matrix.add_mulVec, M.projP_add_projQ, Matrix.one_mulVec]
      rw [hx]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank, ← Matrix.rank] at hsum
  have hP : M.projP.rank = Fintype.card α := le_antisymm
    (by rw [projP_def]; exact (Matrix.rank_mul_le_right M.R M.C).trans M.C.rank_le_card_height)
    (calc Fintype.card α = (1 : Matrix α α ℝ).rank := (Matrix.rank_one).symm
      _ = (M.C * M.projP * M.R).rank := by rw [M.mul_projP_right, M.mulCR]
      _ ≤ (M.C * M.projP).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.projP.rank := Matrix.rank_mul_le_right _ _)
  omega

/-- Lower bound `r_cl ≤ |ι'| - |α|` for every positive Markov completion `M'` of `M`. -/
theorem closureRank_le_sub_card_of_isPositiveCompletion (M : CoarseMarkovChain ι α)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {M' : CoarseMarkovChain ι' α}
    (hpos : IsPositiveCompletion M M') :
    M.closureRank ≤ Fintype.card ι' - Fintype.card α := by
  have hK : M'.effGenK = M.effGenK := by
    have h1 := (M'.hasDerivAt_coarseProp_zero.hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    have h2 := (M.hasDerivAt_coarseProp_zero.hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    exact h1.symm.trans ((derivWithin_congr (s := Set.Ici (0 : ℝ)) hpos (hpos 0 le_rfl)).trans h2)
  obtain ⟨κ, _, _, hle, ⟨S'⟩⟩ := M'.exists_linearCompletion_card_le_rank_projQ
  let S : LinearCompletion M κ :=
    { A := S'.A, H := S'.H, B := S'.B
      reproduces := fun t ht ↦ by
        have h := S'.reproduces t ht; rw [hK] at h; exact h.trans (hpos t ht) }
  exact (M.closureRank_le_card_of_linearCompletion S).trans
    (hle.trans (M'.rank_projQ_eq_card_sub).le)

/-- **Positive completion dimension** `r_+`: minimum auxiliary dimension `n - |α|` among all
finite Markov realizations `M'` on `Fin n` reproducing `M.coarseProp t` for `t ≥ 0`. -/
def positiveCompletionDim (M : CoarseMarkovChain ι α) : ℕ :=
  sInf { r : ℕ | ∃ (n : ℕ) (M' : CoarseMarkovChain (Fin n) α),
    IsPositiveCompletion M M' ∧ r = n - Fintype.card α }

/-- Definitional expansion of `CoarseMarkovChain.positiveCompletionDim`. -/
theorem positiveCompletionDim_def (M : CoarseMarkovChain ι α) :
    M.positiveCompletionDim = sInf { r : ℕ | ∃ (n : ℕ) (M' : CoarseMarkovChain (Fin n) α),
      IsPositiveCompletion M M' ∧ r = n - Fintype.card α } := by rfl

private lemma positiveCompletionSet_nonempty (M : CoarseMarkovChain ι α) :
    { r : ℕ | ∃ (n : ℕ) (M' : CoarseMarkovChain (Fin n) α),
      IsPositiveCompletion M M' ∧ r = n - Fintype.card α }.Nonempty := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι - Fintype.card α, Fintype.card ι, M.reindex e,
    fun t _ ↦ M.coarseProp_reindex e t, rfl⟩

/-- Every positive completion `M'` satisfies `M.positiveCompletionDim ≤ |ι'| - |α|`. -/
theorem positiveCompletionDim_le_of_isPositiveCompletion (M : CoarseMarkovChain ι α)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {M' : CoarseMarkovChain ι' α}
    (hpos : IsPositiveCompletion M M') :
    M.positiveCompletionDim ≤ Fintype.card ι' - Fintype.card α := by
  let e : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
  refine Nat.sInf_le ⟨Fintype.card ι', M'.reindex e, fun t ht ↦ ?_, rfl⟩
  rw [M'.coarseProp_reindex e t, hpos t ht]

/-- Existence of a positive completion attaining `M.positiveCompletionDim`. -/
theorem exists_isPositiveCompletion_eq_positiveCompletionDim (M : CoarseMarkovChain ι α) :
    ∃ (n : ℕ) (M' : CoarseMarkovChain (Fin n) α),
      IsPositiveCompletion M M' ∧ n - Fintype.card α = M.positiveCompletionDim := by
  obtain ⟨n, M', hpos, hr⟩ := Nat.sInf_mem M.positiveCompletionSet_nonempty
  exact ⟨n, M', hpos, hr.symm⟩

/-- **Positive realization bound** `r_cl ≤ r_+`. -/
theorem closureRank_le_positiveCompletionDim (M : CoarseMarkovChain ι α) :
    M.closureRank ≤ M.positiveCompletionDim := by
  obtain ⟨n, M', hpos, hr⟩ := M.exists_isPositiveCompletion_eq_positiveCompletionDim
  simpa [hr] using M.closureRank_le_sub_card_of_isPositiveCompletion hpos

end CoarseMarkovChain
end PositiveRealization

/-! ### 3. Non-vacuity witness on `depthZeroChain` -/

section DepthZeroWitness
open CoarseMarkovChain

private lemma depthZero_hiddenGenH_mul_exitOpB :
    depthZeroChain.hiddenGenH * depthZeroChain.exitOpB =
      (-7 / 2 : ℝ) • depthZeroChain.exitOpB := by
  ext i j; fin_cases i <;> fin_cases j; all_goals
    (simp only [hiddenGenH_def, exitOpB_def, projQ_apply, projP_apply,
      depthZeroChain, depthZeroC, depthZeroL, depthZeroR, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.sum_univ_three, Fin.isValue]; norm_num)

private lemma depthZero_memoryMoment_eq (k : ℕ) :
    depthZeroChain.memoryMoment k =
      (-7 / 2 : ℝ) ^ k • Matrix.of ![![(1 / 4 : ℝ), 0], ![-1 / 4, 0]] := by
  have hpow : depthZeroChain.hiddenGenH ^ k * depthZeroChain.exitOpB =
      (-7 / 2 : ℝ) ^ k • depthZeroChain.exitOpB := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc depthZeroChain.hiddenGenH ^ (k + 1) * depthZeroChain.exitOpB
          = depthZeroChain.hiddenGenH ^ k *
              (depthZeroChain.hiddenGenH * depthZeroChain.exitOpB) := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = (-7 / 2 : ℝ) ^ (k + 1) • depthZeroChain.exitOpB := by
            rw [depthZero_hiddenGenH_mul_exitOpB, Matrix.mul_smul, ih, smul_smul, pow_succ']
  calc depthZeroChain.memoryMoment k
      = depthZeroChain.returnOpA * (depthZeroChain.hiddenGenH ^ k * depthZeroChain.exitOpB) := by
        rw [memoryMoment_def, Matrix.mul_assoc]
    _ = (-7 / 2 : ℝ) ^ k • depthZeroChain.memoryMoment 0 := by
        rw [hpow, Matrix.mul_smul, ← memoryMoment_zero]
    _ = (-7 / 2 : ℝ) ^ k • Matrix.of ![![(1 / 4 : ℝ), 0], ![-1 / 4, 0]] := by
        rw [memoryMoment_zero_depthZeroChain]

/-- Explicit 1-dimensional minimal completion of `depthZeroChain`. -/
def depthZeroCompletion : LinearCompletion depthZeroChain (Fin 1) where
  A := Matrix.of ![![(1 : ℝ)], ![-1]]
  H := Matrix.of ![![(-7 / 2 : ℝ)]]
  B := Matrix.of ![![(1 / 4 : ℝ), 0]]
  reproduces :=
    (LinearCompletion.reproduces_iff_memoryMoment_eq _ _ _).mpr fun k ↦ by
      have hH : (Matrix.of ![![(-7 / 2 : ℝ)]]) ^ k = Matrix.of ![![(-7 / 2 : ℝ) ^ k]] := by
        induction k with
        | zero => ext i j; fin_cases i; fin_cases j; simp
        | succ k ih =>
          rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]
      rw [hH, depthZero_memoryMoment_eq k]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring

/-- Exact closure rank `r_cl = 1` for `depthZeroChain`. -/
theorem depthZeroChain_closureRank : depthZeroChain.closureRank = 1 := by
  have hle : depthZeroChain.closureRank ≤ 1 := by
    simpa using depthZeroChain.closureRank_le_card_of_linearCompletion depthZeroCompletion
  have hne : depthZeroChain.closureRank ≠ 0 := fun h0 ↦ memoryMoment_zero_depthZeroChain_ne_zero
    ((depthZeroChain.closureRank_eq_zero_iff_forall_memoryMoment_zero.mp h0) 0)
  omega

/-- Exact memory depth `d_⋆ = 0` for `depthZeroChain`. -/
theorem depthZeroChain_memoryDepth : depthZeroChain.memoryDepth = 0 :=
  (depthZeroChain.memoryDepth_eq_coe_iff 0).mpr
    ⟨memoryMoment_zero_depthZeroChain_ne_zero, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩

private lemma depthZero_rank_blockHankel_eq_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (depthZeroChain.blockHankel p q).rank = depthZeroChain.closureRank := by
  refine le_antisymm (depthZeroChain.rank_blockHankel_le_closureRank p q) ?_
  rw [depthZeroChain_closureRank, Matrix.rank, Submodule.one_le_finrank_iff]
  intro hbot
  have hv : (depthZeroChain.blockHankel p q).mulVecLin (Pi.single (⟨0, hq⟩, (0 : Fin 2)) 1) = 0 :=
    (Submodule.mem_bot ℝ).mp (hbot ▸ ⟨_, rfl⟩)
  have h00 := congrFun hv (⟨0, hp⟩, (0 : Fin 2))
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
    Matrix.col_apply, blockHankel_apply, add_zero, Pi.zero_apply] at h00
  rw [memoryMoment_zero_depthZeroChain] at h00; norm_num at h00

/-- Combined non-vacuity witness on `depthZeroChain`: closure rank `1`, memory depth `0`,
explicit 1-dimensional completion, exact Ho–Kalman recovery at `(p, q) = (1, 1)`, and
positive completion bound. -/
theorem depthZeroChain_minimalCompletion_witness :
    depthZeroChain.closureRank = 1 ∧ depthZeroChain.memoryDepth = 0 ∧
      depthZeroCompletion.IsControllable ∧ depthZeroCompletion.IsObservable ∧
      ∃ (O : Matrix (Fin 1 × Fin 2) (Fin depthZeroChain.closureRank) ℝ)
        (C : Matrix (Fin depthZeroChain.closureRank) (Fin 1 × Fin 2) ℝ)
        (hpq : (depthZeroChain.blockHankel 1 1).rank = depthZeroChain.closureRank)
        (hp1q : (depthZeroChain.blockHankel 2 1).rank = depthZeroChain.closureRank)
        (hpq1 : (depthZeroChain.blockHankel 1 2).rank = depthZeroChain.closureRank)
        (hOC : depthZeroChain.blockHankel 1 1 = O * C),
        (depthZeroChain.hoKalmanCompletion O C hpq hp1q hpq1 hOC).A =
          Matrix.of (fun a _ ↦ if a = 0 then (1 : ℝ) else -1) ∧
        (depthZeroChain.hoKalmanCompletion O C hpq hp1q hpq1 hOC).H =
          Matrix.of (fun _ _ ↦ (-7 / 2 : ℝ)) ∧
        (depthZeroChain.hoKalmanCompletion O C hpq hp1q hpq1 hOC).B =
          Matrix.of (fun _ b ↦ if b = 0 then (1 / 4 : ℝ) else 0) ∧
        (depthZeroChain.hoKalmanCompletion O C hpq hp1q hpq1 hOC).IsControllable ∧
        (depthZeroChain.hoKalmanCompletion O C hpq hp1q hpq1 hOC).IsObservable ∧
        depthZeroChain.closureRank ≤ depthZeroChain.positiveCompletionDim := by
  have hc : depthZeroCompletion.IsControllable := by
    rw [LinearCompletion.isControllable_iff, eq_top_iff]; intro x _
    refine Submodule.mem_iSup_of_mem 0 ⟨fun j ↦ if j = 0 then 4 * x 0 else 0, ?_⟩
    ext i; fin_cases i; simp [depthZeroCompletion, Matrix.mulVec, dotProduct]
  have ho : depthZeroCompletion.IsObservable := by
    rw [LinearCompletion.isObservable_iff, eq_bot_iff]; intro x hx
    rw [Submodule.mem_iInf] at hx; have hx0 := congrFun (hx 0) 0
    ext i; fin_cases i; simpa [depthZeroCompletion, Matrix.mulVec, dotProduct] using hx0
  let e : Fin 1 ≃ Fin depthZeroChain.closureRank := finCongr depthZeroChain_closureRank.symm
  let O0 : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun x _ ↦ if x.2 = 0 then 1 else -1
  let C0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ :=
    Matrix.of fun _ y ↦ if y.2 = 0 then (1 / 4 : ℝ) else 0
  let O := O0.submatrix id e.symm; let C := C0.submatrix e.symm id
  have hOC : depthZeroChain.blockHankel 1 1 = O * C := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]; ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a <;> fin_cases b; all_goals
      (simp only [blockHankel_apply, Nat.zero_add, memoryMoment_zero_depthZeroChain];
       rw [Matrix.mul_apply, Fin.sum_univ_one]; simp [O0, C0])
    norm_num
  have h11 := depthZero_rank_blockHankel_eq_one (p := 1) (q := 1) Nat.one_pos Nat.one_pos
  have h21 := depthZero_rank_blockHankel_eq_one (p := 2) (q := 1) (by omega) Nat.one_pos
  have h12 := depthZero_rank_blockHankel_eq_one (p := 1) (q := 2) Nat.one_pos (by omega)
  have hA : (depthZeroChain.hoKalmanCompletion O C h11 h21 h12 hOC).A =
      Matrix.of fun a _ ↦ if a = 0 then (1 : ℝ) else -1 := by
    rw [depthZeroChain.hoKalmanCompletion_A Nat.one_pos O C h11 h21 h12 hOC]; ext a k
    fin_cases a <;> simp [O, O0]
  have hB : (depthZeroChain.hoKalmanCompletion O C h11 h21 h12 hOC).B =
      Matrix.of fun _ b ↦ if b = 0 then (1 / 4 : ℝ) else 0 := by
    rw [depthZeroChain.hoKalmanCompletion_B Nat.one_pos O C h11 h21 h12 hOC]; ext k b
    fin_cases b <;> simp [C, C0]
  have hH : (depthZeroChain.hoKalmanCompletion O C h11 h21 h12 hOC).H =
      Matrix.of fun _ _ ↦ (-7 / 2 : ℝ) := by
    have h1 := (depthZeroChain.hoKalmanCompletion O C h11 h21 h12 hOC).memoryMoment_eq 1
    rw [hA, hB, pow_one, depthZero_memoryMoment_eq 1] at h1
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h1
    let z : Fin depthZeroChain.closureRank := ⟨0, by rw [depthZeroChain_closureRank]; norm_num⟩
    have huniq : Unique (Fin depthZeroChain.closureRank) := by
      rw [depthZeroChain_closureRank]; infer_instance
    have huniv : ∀ i : Fin depthZeroChain.closureRank, i = z := fun i ↦
      (huniq.uniq i).trans (huniq.uniq z).symm
    have hsum1 : ∀ f : Fin depthZeroChain.closureRank → ℝ, ∑ i, f i = f z := fun f ↦
      Finset.sum_eq_single z (fun i _ hi ↦ absurd (huniv i) hi)
        (fun hz ↦ absurd (Finset.mem_univ z) hz)
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hsum1] at h00
    ext i j; rw [huniv i, huniv j]
    have h00' : (depthZeroChain.hoKalmanCompletion O C h11 h21 h12 hOC).H z z * (1 / 4 : ℝ) =
        (-7 / 2 : ℝ) * (1 / 4 : ℝ) := by simpa using h00
    simp only [Matrix.of_apply]; linarith
  exact ⟨depthZeroChain_closureRank, depthZeroChain_memoryDepth, hc, ho, O, C, h11, h21, h12, hOC,
    hA, hH, hB, depthZeroChain.hoKalmanCompletion_isControllable O C h11 h21 h12 hOC,
    depthZeroChain.hoKalmanCompletion_isObservable O C h11 h21 h12 hOC,
    depthZeroChain.closureRank_le_positiveCompletionDim⟩

end DepthZeroWitness

end
end Papers.arxiv_2610_13951
