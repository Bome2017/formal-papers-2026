module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Triloki Nath, Manohar Choudhary, Ram K.
   Pandey, "A Generalized $(k,m)$ Heron Problem:Optimality Conditions and Algorithm",
   arXiv:2601.11555, https://arxiv.org/abs/2601.11555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11555.Defs

import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2601_11555.ExistenceAndUniqueness
import Papers.arxiv_2601_11555.Preliminaries

/-!
# Projected Subgradient Algorithm for the Generalized `(k, m)`-Heron Problem

Formalization of the Projected Subgradient Algorithm (PSA), explicit subgradient selection and
uniform norm bound, iterate and best-value convergence, finite-step termination criterion, and
diminishing step-size verification from *A Generalized `(k, m)` Heron Problem: Optimality
Conditions and Algorithm* (`arXiv:2601.11555v1`, Nath, Choudhary, and Pandey):

1. **Explicit subgradient selection and uniform bound**: `heronSubgrad`, `xPart_heronSubgrad`,
   `yPart_heronSubgrad`, `heronSubgrad_mem_hilbertSubdiff`,
   `hilbertSubdiff_heronObjective_eq_singleton_of_ne`, `norm_sq_heronSubgrad_le`,
   `norm_heronSubgrad_le`, and `norm_mem_hilbertSubdiff_heronObjective_le`.
2. **Projected subgradient trajectories and best objective value**: `IsPsaSeq`, `IsPsaSeq.mem`,
   `psaAlgoSeq`, `isPsaSeq_psaAlgoSeq`, `psaAlgoSeq_mem`, and `heronBestValue` with boundary and
   monotonicity lemmas.
3. **Convergence of the Projected Subgradient Algorithm**: `psa_step_fejer_ineq`,
   `psa_sum_suboptimality_bound`, `psa_convergence_of_isHeronSolution` (establishing convergence of
   `heronBestValue`, full convergence of `heronObjective k m (Z t)` to `heronObjective k m ZStar`,
   and iterate convergence `Z t → ZBar` to an optimal solution via quasi-Fejér monotonicity and
   Bolzano–Weierstrass in `HeronVec n k m`), and `psaAlgoSeq_finite_stop`.
4. **Harmonic diminishing step size `1 / (t + 1)`**: positivity (`invSucc_pos`), divergence
   (`not_summable_invSucc`), square summability (`summable_invSucc_sq`), and vanishing
   (`tendsto_invSucc_nhds_zero`).

## Main declarations

- `Papers.arxiv_2601_11555.heronSubgrad`, `heronSubgrad_def`, `xPart_heronSubgrad`,
  `yPart_heronSubgrad`, `heronSubgrad_mem_hilbertSubdiff`,
  `hilbertSubdiff_heronObjective_eq_singleton_of_ne`, `norm_sq_heronSubgrad_le`,
  `norm_heronSubgrad_le`, `norm_mem_hilbertSubdiff_heronObjective_le`.
- `Papers.arxiv_2601_11555.IsPsaSeq`, `isPsaSeq_def`, `isPsaSeq_iff`, `IsPsaSeq.mem`,
  `psaAlgoSeq`, `isPsaSeq_psaAlgoSeq`, `psaAlgoSeq_mem`, `xPart_psaAlgoSeq_succ`,
  `yPart_psaAlgoSeq_succ`, `heronBestValue`, `heronBestValue_def`,
  `heronBestValue_succ`, `heronBestValue_le`.
- `Papers.arxiv_2601_11555.psa_step_fejer_ineq`, `psa_sum_suboptimality_bound`,
  `psa_convergence_of_isHeronSolution`, `Papers.arxiv_2601_11555.psa_convergence`,
  `isPsaSeq_step_abs_sub_heronObjective_le`, `psaAlgoSeq_finite_stop`,
  `psaAlgoSeq_finite_stop_of_summable_sq`, `psa_convergence_witness`.
- `Papers.arxiv_2601_11555.invSucc_pos`, `antitone_invSucc`, `not_summable_invSucc`,
  `summable_invSucc_sq`, `tendsto_invSucc_nhds_zero`.

## Source correspondence

Formalizes Section 4 (`rem:subgrad-bound`, `eq:PSA_update`, `thm:PSA_convergence`,
`convergence-equation`, `eq:basic-rec`, `eq:sum-bound`, and `alg:PSA_km`, lines 878–1062) and the
diminishing step-size condition (`1 / (t + 1)`) of `km-Heron-Manuscript-upload.tex`
(`arXiv:2601.11555v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open Filter Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Explicit subgradient formula and uniform norm bound -/

section SubgradientBound

private lemma norm_unitDir_le_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖@ite _ (u = v) (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
        ((‖u - v‖)⁻¹ • (u - v))‖ ≤ 1 := by
  by_cases h : u = v
  · simp [h]
  · rw [ite_eq_right h, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h))]

private lemma norm_sum_unitDir_sq_le {n r : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    ‖∑ idx : Fin r, @ite _ (u = v idx) (Classical.propDecidable _)
        (0 : EuclideanSpace ℝ (Fin n)) ((‖u - v idx‖)⁻¹ • (u - v idx))‖ ^ 2 ≤ (r : ℝ) ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ idx : Fin r, ‖@ite _ (u = v idx) (Classical.propDecidable _)
        (0 : EuclideanSpace ℝ (Fin n)) ((‖u - v idx‖)⁻¹ • (u - v idx))‖
      ≤ ∑ _idx : Fin r, (1 : ℝ) := Finset.sum_le_sum fun idx _ ↦ norm_unitDir_le_one u (v idx)
    _ = (r : ℝ) := by simp

private lemma unitDir_symm {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    @ite _ (v = u) (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
        ((‖v - u‖)⁻¹ • (v - u)) =
      -@ite _ (u = v) (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
        ((‖u - v‖)⁻¹ • (u - v)) := by
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, norm_sub_rev, ← smul_neg, neg_sub]

private lemma norm_sub_subgrad_ineq {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ‖a‖ + ⟪@ite _ (a = 0) (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
        ((‖a‖)⁻¹ • a), b - a⟫_ℝ ≤ ‖b‖ := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [ite_eq_right ha, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), one_mul]
    have hnorm : ‖(‖a‖)⁻¹ • a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
    have hcs : (‖a‖)⁻¹ * ⟪a, b⟫_ℝ ≤ ‖b‖ := by
      rw [← real_inner_smul_left]
      exact (real_inner_le_norm _ b).trans_eq (by rw [hnorm, one_mul])
    linarith

/-- Explicit piecewise subgradient `g(Z)` of `heronObjective k m` at `Z : HeronVec n k m`,
summing normalized difference vectors `(xᵢ - yⱼ) / ‖xᵢ - yⱼ‖` (and `0` when `xᵢ = yⱼ`) over all
paired indices. -/
noncomputable def heronSubgrad {n k m : ℕ} (Z : HeronVec n k m) : HeronVec n k m :=
  mkHeronVec
    (fun i ↦ ∑ j : Fin m, @ite _ (xPart Z i = yPart Z j) (Classical.propDecidable _)
      (0 : EuclideanSpace ℝ (Fin n)) ((‖xPart Z i - yPart Z j‖)⁻¹ • (xPart Z i - yPart Z j)))
    (fun j ↦ ∑ i : Fin k, @ite _ (yPart Z j = xPart Z i) (Classical.propDecidable _)
      (0 : EuclideanSpace ℝ (Fin n)) ((‖yPart Z j - xPart Z i‖)⁻¹ • (yPart Z j - xPart Z i)))

/-- Definitional unfolding of `heronSubgrad`. -/
theorem heronSubgrad_def {n k m : ℕ} (Z : HeronVec n k m) :
    heronSubgrad Z = mkHeronVec
      (fun i ↦ ∑ j : Fin m, @ite _ (xPart Z i = yPart Z j) (Classical.propDecidable _)
        (0 : EuclideanSpace ℝ (Fin n)) ((‖xPart Z i - yPart Z j‖)⁻¹ • (xPart Z i - yPart Z j)))
      (fun j ↦ ∑ i : Fin k, @ite _ (yPart Z j = xPart Z i) (Classical.propDecidable _)
        (0 : EuclideanSpace ℝ (Fin n)) ((‖yPart Z j - xPart Z i‖)⁻¹ • (yPart Z j - xPart Z i))) :=
  rfl

/-- `x`-block evaluation of `heronSubgrad Z`. -/
@[simp, grind =]
theorem xPart_heronSubgrad {n k m : ℕ} (Z : HeronVec n k m) (i : Fin k) :
    xPart (heronSubgrad Z) i = ∑ j : Fin m, @ite _ (xPart Z i = yPart Z j)
      (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
      ((‖xPart Z i - yPart Z j‖)⁻¹ • (xPart Z i - yPart Z j)) := rfl

/-- `y`-block evaluation of `heronSubgrad Z`. -/
@[simp, grind =]
theorem yPart_heronSubgrad {n k m : ℕ} (Z : HeronVec n k m) (j : Fin m) :
    yPart (heronSubgrad Z) j = ∑ i : Fin k, @ite _ (yPart Z j = xPart Z i)
      (Classical.propDecidable _) (0 : EuclideanSpace ℝ (Fin n))
      ((‖yPart Z j - xPart Z i‖)⁻¹ • (yPart Z j - xPart Z i)) := rfl

/-- The explicit vector `heronSubgrad Z` belongs to `Optimization.hilbertSubdiff` of
`heronObjective k m` at `Z`. -/
theorem heronSubgrad_mem_hilbertSubdiff {n k m : ℕ} (Z : HeronVec n k m) :
    heronSubgrad Z ∈ Optimization.hilbertSubdiff (heronObjective k m) Z := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro W
  let u : Fin k → Fin m → EuclideanSpace ℝ (Fin n) := fun i j ↦
    @ite _ (xPart Z i = yPart Z j) (Classical.propDecidable _) 0
      ((‖xPart Z i - yPart Z j‖)⁻¹ • (xPart Z i - yPart Z j))
  have hy_part : ∀ j : Fin m, yPart (heronSubgrad Z) j = ∑ i : Fin k, -u i j := fun j ↦ by
    rw [yPart_heronSubgrad]
    exact Finset.sum_congr rfl fun i _ ↦ unitDir_symm (xPart Z i) (yPart Z j)
  have hinner : ⟪heronSubgrad Z, W - Z⟫_ℝ =
      ∑ i : Fin k, ∑ j : Fin m,
        ⟪u i j, (xPart W i - yPart W j) - (xPart Z i - yPart Z j)⟫_ℝ := by
    rw [inner_heronVec]
    have hx_sum : (∑ i : Fin k, ⟪xPart (heronSubgrad Z) i, xPart (W - Z) i⟫_ℝ) =
        ∑ i : Fin k, ∑ j : Fin m, ⟪u i j, xPart W i - xPart Z i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [xPart_heronSubgrad, xPart_sub, sum_inner]
    have hy_sum : (∑ j : Fin m, ⟪yPart (heronSubgrad Z) j, yPart (W - Z) j⟫_ℝ) =
        ∑ i : Fin k, ∑ j : Fin m, -⟪u i j, yPart W j - yPart Z j⟫_ℝ := by
      have hrow : ∀ j : Fin m, ⟪yPart (heronSubgrad Z) j, yPart (W - Z) j⟫_ℝ =
          ∑ i : Fin k, -⟪u i j, yPart W j - yPart Z j⟫_ℝ := fun j ↦ by
        rw [hy_part j, yPart_sub, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ inner_neg_left _ _
      rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_comm]
    rw [hx_sum, hy_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_neg_right, ← inner_add_right]; congr 1; abel
  rw [heronObjective_def, heronObjective_def, hinner, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hineq := norm_sub_subgrad_ineq (xPart Z i - yPart Z j) (xPart W i - yPart W j)
  have heq_ite : @ite _ (xPart Z i - yPart Z j = 0) (Classical.propDecidable _)
      (0 : EuclideanSpace ℝ (Fin n))
      ((‖xPart Z i - yPart Z j‖)⁻¹ • (xPart Z i - yPart Z j)) = u i j := by
    by_cases h : xPart Z i = yPart Z j
    · simp [u, h]
    · simp [u, h, sub_eq_zero]
  rwa [heq_ite] at hineq

private lemma hasGradientAt_finset_sum {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Finset ι} {f : ι → H → ℝ} {g : ι → H} {x : H}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

/-- When all feasible and target components are pairwise distinct (`xPart Z i ≠ yPart Z j`), the
subdifferential of `heronObjective k m` at `Z` reduces to the singleton `{heronSubgrad Z}`. -/
theorem hilbertSubdiff_heronObjective_eq_singleton_of_ne {n k m : ℕ} {Z : HeronVec n k m}
    (hne : ∀ (i : Fin k) (j : Fin m), xPart Z i ≠ yPart Z j) :
    Optimization.hilbertSubdiff (heronObjective k m) Z = {heronSubgrad Z} := by
  have hg : ∀ idx : Fin k ⊕ Fin m,
      HasGradientAt (partialFun (heronObjective k m) Z idx) (heronSubgrad Z idx) (Z idx) := by
    rintro (i | j)
    · have hpart : partialFun (heronObjective k m) Z (Sum.inl i) =
          fun z : EuclideanSpace ℝ (Fin n) ↦ (∑ j : Fin m, ‖z - yPart Z j‖) +
            ∑ i' ∈ Finset.univ.erase i, ∑ j : Fin m, ‖xPart Z i' - yPart Z j‖ := by
        ext z; rw [partialFun_def, heronObjective_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [xPart_def, yPart_def]; dsimp
          rw [WithLp.ofLp_toLp, Function.update_self, Function.update_of_ne (by simp)]; rfl
        · refine Finset.sum_congr rfl fun i' hi' ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hne_i : (Sum.inl i' : Fin k ⊕ Fin m) ≠ Sum.inl i :=
            fun h ↦ Finset.ne_of_mem_erase hi' (Sum.inl.inj h)
          rw [xPart_def, yPart_def]; dsimp
          rw [WithLp.ofLp_toLp, Function.update_of_ne hne_i, Function.update_of_ne (by simp)]; rfl
      have hgrad_sum : HasGradientAt (fun z ↦ ∑ j : Fin m, ‖z - yPart Z j‖)
          (heronSubgrad Z (Sum.inl i)) (Z (Sum.inl i)) := by
        simpa [← xPart_def, xPart_heronSubgrad] using hasGradientAt_finset_sum fun j _ ↦ by
          rw [ite_eq_right (hne i j)]; exact hasGradientAt_norm_sub (hne i j)
      rw [hpart, hasGradientAt_iff_hasFDerivAt]; exact hgrad_sum.hasFDerivAt.add_const _
    · have hpart : partialFun (heronObjective k m) Z (Sum.inr j) =
          fun z : EuclideanSpace ℝ (Fin n) ↦ (∑ i : Fin k, ‖z - xPart Z i‖) +
            ∑ i : Fin k, ∑ j' ∈ Finset.univ.erase j, ‖xPart Z i - yPart Z j'‖ := by
        ext z; rw [partialFun_def, heronObjective_def]
        have hsplit : ∀ i : Fin k,
            (∑ j' : Fin m, ‖xPart (WithLp.toLp 2 (Function.update Z.ofLp (Sum.inr j) z)) i -
              yPart (WithLp.toLp 2 (Function.update Z.ofLp (Sum.inr j) z)) j'‖) =
            ‖z - xPart Z i‖ + ∑ j' ∈ Finset.univ.erase j, ‖xPart Z i - yPart Z j'‖ := fun i ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          congr 1
          · rw [xPart_def, yPart_def]; dsimp
            rw [WithLp.ofLp_toLp, Function.update_of_ne (by simp), Function.update_self,
              norm_sub_rev]; rfl
          · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
            have hne_j : (Sum.inr j' : Fin k ⊕ Fin m) ≠ Sum.inr j :=
              fun h ↦ Finset.ne_of_mem_erase hj' (Sum.inr.inj h)
            rw [xPart_def, yPart_def]; dsimp
            rw [WithLp.ofLp_toLp, Function.update_of_ne (by simp), Function.update_of_ne hne_j]; rfl
        simp_rw [hsplit, Finset.sum_add_distrib]
      have hgrad_sum : HasGradientAt (fun z ↦ ∑ i : Fin k, ‖z - xPart Z i‖)
          (heronSubgrad Z (Sum.inr j)) (Z (Sum.inr j)) := by
        simpa [← yPart_def, yPart_heronSubgrad] using hasGradientAt_finset_sum fun i _ ↦ by
          rw [ite_eq_right (hne i j).symm]; exact hasGradientAt_norm_sub (hne i j).symm
      rw [hpart, hasGradientAt_iff_hasFDerivAt]; exact hgrad_sum.hasFDerivAt.add_const _
  simpa using hilbertSubdiff_eq_singleton_pi_of_hasGradientAt (convexOn_heronObjective k m) hg

/-- Squared-norm bound `‖heronSubgrad Z‖ ^ 2 ≤ k * m * (m + k)` on the explicit subgradient. -/
theorem norm_sq_heronSubgrad_le {n k m : ℕ} (Z : HeronVec n k m) :
    ‖heronSubgrad Z‖ ^ 2 ≤ (k : ℝ) * m * (m + k) := by
  rw [norm_sq_heronVec]
  calc
    (∑ i : Fin k, ‖xPart (heronSubgrad Z) i‖ ^ 2) + ∑ j : Fin m, ‖yPart (heronSubgrad Z) j‖ ^ 2
      ≤ (∑ _i : Fin k, (m : ℝ) ^ 2) + ∑ _j : Fin m, (k : ℝ) ^ 2 :=
        add_le_add
          (Finset.sum_le_sum fun i _ ↦ by
            rw [xPart_heronSubgrad]; exact norm_sum_unitDir_sq_le (xPart Z i) (yPart Z))
          (Finset.sum_le_sum fun j _ ↦ by
            rw [yPart_heronSubgrad]; exact norm_sum_unitDir_sq_le (yPart Z j) (xPart Z))
    _ = (k : ℝ) * m * (m + k) := by simp; ring

/-- Uniform norm bound `‖heronSubgrad Z‖ ≤ √(k * m * (m + k))`. -/
theorem norm_heronSubgrad_le {n k m : ℕ} (Z : HeronVec n k m) :
    ‖heronSubgrad Z‖ ≤ Real.sqrt ((k : ℝ) * m * (m + k)) := by
  rw [← Real.sqrt_sq (norm_nonneg (heronSubgrad Z))]
  exact Real.sqrt_le_sqrt (norm_sq_heronSubgrad_le Z)

/-- Every global subgradient `g ∈ Optimization.hilbertSubdiff (heronObjective k m) Z` satisfies the
uniform norm bound `‖g‖ ≤ √(k * m * (m + k))`. -/
theorem norm_mem_hilbertSubdiff_heronObjective_le {n k m : ℕ} {Z g : HeronVec n k m}
    (hg : g ∈ Optimization.hilbertSubdiff (heronObjective k m) Z) :
    ‖g‖ ≤ Real.sqrt ((k : ℝ) * m * (m + k)) :=
  Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith
    (lipschitzWith_heronObjective (n := n) k m) Z (Set.mem_univ Z) g hg

end SubgradientBound

/-! ### 2. Projected subgradient sequences, algorithm trajectory, and best value -/

section PsaSequenceAndBestValue

/-- Predicate characterizing sequences `(Z, g)` generated by the Projected Subgradient Algorithm
`Z_{t+1} = proj_A(Z_t - α_t g_t)` from an initial feasible point `Z 0 ∈ heronFeasibleSet S C` with
`g t ∈ Optimization.hilbertSubdiff (heronObjective k m) (Z t)`. -/
def IsPsaSeq {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (Z g : ℕ → HeronVec n k m) : Prop :=
  Z 0 ∈ heronFeasibleSet S C ∧
    (∀ t : ℕ, g t ∈ Optimization.hilbertSubdiff (heronObjective k m) (Z t)) ∧
    ∀ t : ℕ, Z (t + 1) = Optimization.projSubgradStep (heronFeasibleSet S C) (α t) (g t) (Z t)

/-- Definitional unfolding of `IsPsaSeq`. -/
theorem isPsaSeq_def {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (Z g : ℕ → HeronVec n k m) :
    IsPsaSeq S C α Z g = (Z 0 ∈ heronFeasibleSet S C ∧
      (∀ t : ℕ, g t ∈ Optimization.hilbertSubdiff (heronObjective k m) (Z t)) ∧
      ∀ t : ℕ, Z (t + 1) =
        Optimization.projSubgradStep (heronFeasibleSet S C) (α t) (g t) (Z t)) := rfl

/-- Characterization of `IsPsaSeq`. -/
@[simp, grind =]
theorem isPsaSeq_iff {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} :
    IsPsaSeq S C α Z g ↔ Z 0 ∈ heronFeasibleSet S C ∧
      (∀ t : ℕ, g t ∈ Optimization.hilbertSubdiff (heronObjective k m) (Z t)) ∧
      ∀ t : ℕ, Z (t + 1) =
        Optimization.projSubgradStep (heronFeasibleSet S C) (α t) (g t) (Z t) := Iff.rfl

/-- Every iterate `Z t` of a projected subgradient sequence belongs to `heronFeasibleSet S C` when
all factor sets `S i` and `C j` are closed and convex. -/
theorem IsPsaSeq.mem {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZ : IsPsaSeq S C α Z g) (t : ℕ) : Z t ∈ heronFeasibleSet S C := by
  induction t with
  | zero => exact hZ.1
  | succ t _ht =>
    rw [hZ.2.2 t]
    exact Optimization.projSubgradStep_mem ⟨Z 0, hZ.1⟩ (isClosed_heronFeasibleSet hS_cl hC_cl)
      (convex_heronFeasibleSet hS_cv hC_cv) (α t) (g t) (Z t)

/-- Concrete iterate sequence generated by the Projected Subgradient Algorithm using the explicit
subgradient selector `heronSubgrad`. -/
noncomputable def psaAlgoSeq {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (Z₀ : HeronVec n k m) : ℕ → HeronVec n k m
  | 0 => Z₀
  | t + 1 =>
    let Zt := psaAlgoSeq S C α Z₀ t
    Optimization.projSubgradStep (heronFeasibleSet S C) (α t) (heronSubgrad Zt) Zt

/-- Initial iterate of `psaAlgoSeq`. -/
@[simp, grind =]
theorem psaAlgoSeq_zero {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (Z₀ : HeronVec n k m) : psaAlgoSeq S C α Z₀ 0 = Z₀ := rfl

/-- Recursive update of `psaAlgoSeq`. -/
@[simp, grind =]
theorem psaAlgoSeq_succ {n k m : ℕ}
    (S : Fin k → Set (EuclideanSpace ℝ (Fin n))) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (α : ℕ → ℝ) (Z₀ : HeronVec n k m) (t : ℕ) :
    psaAlgoSeq S C α Z₀ (t + 1) = Optimization.projSubgradStep (heronFeasibleSet S C) (α t)
      (heronSubgrad (psaAlgoSeq S C α Z₀ t)) (psaAlgoSeq S C α Z₀ t) := rfl

/-- The explicit algorithm trajectory `psaAlgoSeq S C α Z₀` satisfies `IsPsaSeq` whenever
`Z₀ ∈ heronFeasibleSet S C`. -/
theorem isPsaSeq_psaAlgoSeq {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (α : ℕ → ℝ) {Z₀ : HeronVec n k m} (hZ₀ : Z₀ ∈ heronFeasibleSet S C) :
    IsPsaSeq S C α (psaAlgoSeq S C α Z₀) (fun t ↦ heronSubgrad (psaAlgoSeq S C α Z₀ t)) :=
  ⟨hZ₀, fun _ ↦ heronSubgrad_mem_hilbertSubdiff _, fun _ ↦ rfl⟩

/-- Every iterate of `psaAlgoSeq S C α Z₀` remains in `heronFeasibleSet S C` when `Z₀` is feasible
and all factor sets `S i` and `C j` are closed and convex. -/
theorem psaAlgoSeq_mem {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (α : ℕ → ℝ) {Z₀ : HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZ₀ : Z₀ ∈ heronFeasibleSet S C) (t : ℕ) :
    psaAlgoSeq S C α Z₀ t ∈ heronFeasibleSet S C :=
  (isPsaSeq_psaAlgoSeq α hZ₀).mem hS_cl hS_cv hC_cl hC_cv t

/-- Coordinatewise `x`-block projection update for `psaAlgoSeq` (`alg:PSA_km`):
each `xᵢ^(t+1)` is the Euclidean projection onto `Sᵢ` of `xᵢ^(t) - α_t g_{xᵢ}^(t)`. -/
theorem xPart_psaAlgoSeq_succ {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (α : ℕ → ℝ) {Z₀ : HeronVec n k m}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j)) (t : ℕ) (i : Fin k) :
    xPart (psaAlgoSeq S C α Z₀ (t + 1)) i = Optimization.metricProj (S i)
      (xPart (psaAlgoSeq S C α Z₀ t) i - α t • xPart (heronSubgrad (psaAlgoSeq S C α Z₀ t)) i) := by
  rw [psaAlgoSeq_succ, Optimization.projSubgradStep_def,
    metricProj_heronFeasibleSet_xPart hS_ne hS_cl hS_cv hC_ne hC_cl hC_cv,
    xPart_sub, xPart_smul]

/-- Coordinatewise `y`-block projection update for `psaAlgoSeq` (`alg:PSA_km`):
each `yⱼ^(t+1)` is the Euclidean projection onto `Cⱼ` of `yⱼ^(t) - α_t g_{yⱼ}^(t)`. -/
theorem yPart_psaAlgoSeq_succ {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (α : ℕ → ℝ) {Z₀ : HeronVec n k m}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j)) (t : ℕ) (j : Fin m) :
    yPart (psaAlgoSeq S C α Z₀ (t + 1)) j = Optimization.metricProj (C j)
      (yPart (psaAlgoSeq S C α Z₀ t) j - α t • yPart (heronSubgrad (psaAlgoSeq S C α Z₀ t)) j) := by
  rw [psaAlgoSeq_succ, Optimization.projSubgradStep_def,
    metricProj_heronFeasibleSet_yPart hS_ne hS_cl hS_cv hC_ne hC_cl hC_cv,
    yPart_sub, yPart_smul]

/-- Best objective value `min_{0 ≤ t < N} F(Z t)` achieved over the first `N` iterations (totalized
to `0` at `N = 0`). -/
noncomputable def heronBestValue {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) (N : ℕ) : ℝ :=
  if h : 0 < N then
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 h.ne') (fun t ↦ heronObjective k m (Z t))
  else 0

/-- Definitional unfolding of `heronBestValue`. -/
theorem heronBestValue_def {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) (N : ℕ) :
    heronBestValue k m Z N = if h : 0 < N then
      (Finset.range N).inf' (Finset.nonempty_range_iff.2 h.ne') (fun t ↦ heronObjective k m (Z t))
    else 0 := rfl

@[simp, grind =]
theorem heronBestValue_zero {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) :
    heronBestValue k m Z 0 = 0 := by rw [heronBestValue_def, dite_eq_right (lt_irrefl 0)]

@[simp, grind =]
theorem heronBestValue_one {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) :
    heronBestValue k m Z 1 = heronObjective k m (Z 0) := by
  rw [heronBestValue_def, dite_eq_left zero_lt_one]; simp

/-- One-step recurrence for `heronBestValue` when `0 < N`. -/
theorem heronBestValue_succ {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) {N : ℕ} (hN : 0 < N) :
    heronBestValue k m Z (N + 1) = min (heronBestValue k m Z N) (heronObjective k m (Z N)) := by
  simp only [heronBestValue_def, Nat.succ_pos, dite_eq_left, hN, Finset.range_add_one, min_comm]
  exact Finset.inf'_insert (Finset.nonempty_range_iff.2 hN.ne') _

/-- Pointwise upper bound `heronBestValue k m Z N ≤ heronObjective k m (Z t)` for `t < N`. -/
theorem heronBestValue_le {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) {t N : ℕ} (ht : t < N) :
    heronBestValue k m Z N ≤ heronObjective k m (Z t) := by
  rw [heronBestValue_def, dite_eq_left (Nat.zero_lt_of_lt ht)]
  exact Finset.inf'_le (fun s ↦ heronObjective k m (Z s)) (Finset.mem_range.2 ht)

/-- Nonincreasing property of `heronBestValue` on positive horizons `0 < M ≤ N`. -/
theorem heronBestValue_le_of_le {n : ℕ} (k m : ℕ) (Z : ℕ → HeronVec n k m) {M N : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) : heronBestValue k m Z N ≤ heronBestValue k m Z M := by
  rw [heronBestValue_def, dite_eq_left (lt_of_lt_of_le hM hMN), heronBestValue_def, dite_eq_left hM]
  exact Finset.le_inf' _ _ fun t ht ↦ Finset.inf'_le (fun s ↦ heronObjective k m (Z s))
    (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 ht) hMN))

end PsaSequenceAndBestValue

/-! ### 3. Convergence of the Projected Subgradient Algorithm -/

section PsaConvergence

private lemma norm_sq_mem_hilbertSubdiff_le {n k m : ℕ} {Z g : HeronVec n k m}
    (hg : g ∈ Optimization.hilbertSubdiff (heronObjective k m) Z) :
    ‖g‖ ^ 2 ≤ (k : ℝ) * m * (m + k) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_mem_hilbertSubdiff_heronObjective_le hg) 2
  rwa [Real.sq_sqrt (by positivity)] at h

/-- Basic one-step quasi-Fejér inequality for any feasible reference `W ∈ heronFeasibleSet S C`
along a projected subgradient sequence with nonnegative step size `0 ≤ α t`. -/
theorem psa_step_fejer_ineq {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {W : HeronVec n k m}
    (hW : W ∈ heronFeasibleSet S C) (hZ : IsPsaSeq S C α Z g) {t : ℕ} (hα : 0 ≤ α t) :
    ‖Z (t + 1) - W‖ ^ 2 ≤
      ‖Z t - W‖ ^ 2 - 2 * α t * (heronObjective k m (Z t) - heronObjective k m W) +
        (α t) ^ 2 * ‖g t‖ ^ 2 := by
  have hproj : ‖Z (t + 1) - W‖ ≤ ‖Z t - α t • g t - W‖ := by
    rw [hZ.2.2 t]; exact Optimization.norm_projSubgradStep_sub_le (α t) (g t) (Z t) hW
  have hsq : ‖Z (t + 1) - W‖ ^ 2 ≤ ‖(Z t - W) - α t • g t‖ ^ 2 := by
    rw [show (Z t - W) - α t • g t = Z t - α t • g t - W by abel]
    exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have hexp : ‖(Z t - W) - α t • g t‖ ^ 2 =
      ‖Z t - W‖ ^ 2 - 2 * α t * ⟪Z t - W, g t⟫_ℝ + (α t) ^ 2 * ‖g t‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsubgrad : heronObjective k m (Z t) - heronObjective k m W ≤ ⟪Z t - W, g t⟫_ℝ := by
    have hmem := Optimization.mem_hilbertSubdiff_iff.1 (hZ.2.1 t) W
    have hcomm : ⟪g t, W - Z t⟫_ℝ = -⟪Z t - W, g t⟫_ℝ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsubgrad (by positivity : 0 ≤ 2 * α t)
  linarith

/-- Finite-horizon telescoping suboptimality bound along a projected subgradient sequence relative
to any feasible reference point `W ∈ heronFeasibleSet S C`. -/
theorem psa_sum_suboptimality_bound {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {W : HeronVec n k m}
    (hW : W ∈ heronFeasibleSet S C) (hZ : IsPsaSeq S C α Z g)
    (hα : ∀ t : ℕ, 0 ≤ α t) (N : ℕ) :
    ∑ t ∈ Finset.range N, α t * (heronObjective k m (Z t) - heronObjective k m W) ≤
      (1 / 2 : ℝ) * ‖Z 0 - W‖ ^ 2 +
        ((k : ℝ) * m * (m + k) / 2) * ∑ t ∈ Finset.range N, (α t) ^ 2 := by
  have hstep : ∀ t : ℕ,
      2 * α t * (heronObjective k m (Z t) - heronObjective k m W) ≤
        (‖Z t - W‖ ^ 2 - ‖Z (t + 1) - W‖ ^ 2) + (α t) ^ 2 * ((k : ℝ) * m * (m + k)) :=
    fun t ↦ by
      have hfejer := psa_step_fejer_ineq hW hZ (hα t)
      have hmul :=
        mul_le_mul_of_nonneg_left (norm_sq_mem_hilbertSubdiff_le (hZ.2.1 t)) (sq_nonneg (α t))
      linarith
  have hsum : 2 * ∑ t ∈ Finset.range N, α t * (heronObjective k m (Z t) - heronObjective k m W) ≤
      ‖Z 0 - W‖ ^ 2 + ((k : ℝ) * m * (m + k)) * ∑ t ∈ Finset.range N, (α t) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.range N, 2 * (α t * (heronObjective k m (Z t) - heronObjective k m W))
        ≤ ∑ t ∈ Finset.range N,
            ((‖Z t - W‖ ^ 2 - ‖Z (t + 1) - W‖ ^ 2) + (α t) ^ 2 * ((k : ℝ) * m * (m + k))) :=
          Finset.sum_le_sum fun t _ ↦ by simpa only [mul_assoc] using hstep t
      _ = (∑ t ∈ Finset.range N, (‖Z t - W‖ ^ 2 - ‖Z (t + 1) - W‖ ^ 2)) +
            ∑ t ∈ Finset.range N, (α t) ^ 2 * ((k : ℝ) * m * (m + k)) := Finset.sum_add_distrib
      _ = (‖Z 0 - W‖ ^ 2 - ‖Z N - W‖ ^ 2) +
            ((k : ℝ) * m * (m + k)) * ∑ t ∈ Finset.range N, (α t) ^ 2 := by
          rw [Finset.sum_range_sub' (fun t ↦ ‖Z t - W‖ ^ 2) N, ← Finset.sum_mul,
            mul_comm _ ((k : ℝ) * m * (m + k))]
      _ ≤ ‖Z 0 - W‖ ^ 2 + ((k : ℝ) * m * (m + k)) * ∑ t ∈ Finset.range N, (α t) ^ 2 := by
          linarith [sq_nonneg ‖Z N - W‖]
  linarith

private lemma sum_suboptimality_le_tsum_bound {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {ZStar : HeronVec n k m}
    (hZStar : ZStar ∈ heronFeasibleSet S C) (hZ : IsPsaSeq S C α Z g)
    (hα : ∀ t : ℕ, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2)) (N : ℕ) :
    ∑ t ∈ Finset.range N, α t * (heronObjective k m (Z t) - heronObjective k m ZStar) ≤
      (1 / 2 : ℝ) * ‖Z 0 - ZStar‖ ^ 2 +
        ((k : ℝ) * m * (m + k) / 2) * ∑' t : ℕ, (α t) ^ 2 := by
  have hle_tsum := hα_sq.sum_le_tsum (Finset.range N) fun t _ ↦ sq_nonneg (α t)
  have hkm_nn : 0 ≤ ((k : ℝ) * m * (m + k) / 2) := by positivity
  exact (psa_sum_suboptimality_bound hZStar hZ hα N).trans
    (by linarith [mul_le_mul_of_nonneg_left hle_tsum hkm_nn])

private lemma tendsto_heronBestValue_of_isHeronSolution {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {ZStar : HeronVec n k m}
    (hZ_mem : ∀ t : ℕ, Z t ∈ heronFeasibleSet S C)
    (hZStar : IsHeronSolution S C ZStar) (hZ : IsPsaSeq S C α Z g)
    (hα_pos : ∀ t : ℕ, 0 < α t) (hα_div : ¬ Summable α)
    (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2)) :
    Tendsto (heronBestValue k m Z) atTop (𝓝 (heronObjective k m ZStar)) := by
  let C₀ : ℝ := (1 / 2 : ℝ) * ‖Z 0 - ZStar‖ ^ 2 +
    ((k : ℝ) * m * (m + k) / 2) * ∑' t : ℕ, (α t) ^ 2
  have hsum_div : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, α t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t ↦ (hα_pos t).le).1 hα_div
  have hgap_lim : Tendsto (fun N : ℕ ↦ heronBestValue k m Z N - heronObjective k m ZStar)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C₀)).div_atTop hsum_div) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : 0 < N := hN
      rw [heronBestValue_def, dite_eq_left hN0]
      obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf'
        (Finset.nonempty_range_iff.2 hN0.ne') (fun t ↦ heronObjective k m (Z t))
      rw [ht₀]; exact sub_nonneg.2 (hZStar.2 (hZ_mem t₀))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hsum_pos : 0 < ∑ t ∈ Finset.range N, α t :=
        Finset.sum_pos' (fun t _ ↦ (hα_pos t).le) ⟨0, Finset.mem_range.2 hN, hα_pos 0⟩
      rw [le_div_iff₀ hsum_pos, mul_comm]
      calc
        (∑ t ∈ Finset.range N, α t) * (heronBestValue k m Z N - heronObjective k m ZStar)
          = ∑ t ∈ Finset.range N, α t * (heronBestValue k m Z N - heronObjective k m ZStar) :=
              Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ Finset.range N, α t * (heronObjective k m (Z t) - heronObjective k m ZStar) :=
              Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
                (sub_le_sub_right (heronBestValue_le k m Z (Finset.mem_range.1 ht)) _)
                (hα_pos t).le
        _ ≤ C₀ := sum_suboptimality_le_tsum_bound hZStar.1 hZ (fun t ↦ (hα_pos t).le) hα_sq N
  simpa using hgap_lim.add_const (heronObjective k m ZStar)

private lemma isPsaSeq_step_norm_le {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m}
    (hZ_mem : ∀ t : ℕ, Z t ∈ heronFeasibleSet S C)
    (hZ : IsPsaSeq S C α Z g) (t : ℕ) :
    ‖Z (t + 1) - Z t‖ ≤ |α t| * Real.sqrt ((k : ℝ) * m * (m + k)) := by
  have hlip : ‖Z (t + 1) - Z t‖ ≤ ‖(Z t - α t • g t) - Z t‖ := by
    rw [hZ.2.2 t, Optimization.projSubgradStep_def]
    simpa [dist_eq_norm, Optimization.metricProj_eq_self (hZ_mem t)] using
      (Optimization.lipschitzWith_one_metricProj (heronFeasibleSet S C)).dist_le_mul
        (Z t - α t • g t) (Z t)
  have hsmul : ‖(Z t - α t • g t) - Z t‖ = |α t| * ‖g t‖ := by
    rw [show (Z t - α t • g t) - Z t = -(α t • g t) by abel, norm_neg, norm_smul, Real.norm_eq_abs]
  exact hlip.trans (hsmul ▸ mul_le_mul_of_nonneg_left
    (norm_mem_hilbertSubdiff_heronObjective_le (hZ.2.1 t)) (abs_nonneg (α t)))

private lemma tendsto_heronObjective_of_isPsaSeq {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {ZStar : HeronVec n k m}
    (hZ_mem : ∀ t : ℕ, Z t ∈ heronFeasibleSet S C)
    (hZStar : IsHeronSolution S C ZStar) (hZ : IsPsaSeq S C α Z g)
    (hα_pos : ∀ t : ℕ, 0 < α t) (hα_div : ¬ Summable α)
    (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2)) :
    Tendsto (fun t ↦ heronObjective k m (Z t)) atTop (𝓝 (heronObjective k m ZStar)) := by
  let G : ℝ := Real.sqrt ((k : ℝ) * m * (m + k))
  by_cases hG : G = 0
  · have hconst : ∀ t : ℕ, heronObjective k m (Z t) = heronObjective k m ZStar := fun t ↦ by
      have hlip := (lipschitzWith_heronObjective (n := n) k m).dist_le_mul (Z t) ZStar
      change |heronObjective k m (Z t) - heronObjective k m ZStar| ≤ G * dist (Z t) ZStar at hlip
      rw [hG, zero_mul] at hlip; exact sub_eq_zero.1 (abs_nonpos_iff.1 hlip)
    simp_rw [hconst]; exact tendsto_const_nhds
  · have hG_pos : 0 < G := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hG)
    have hgap_nn : ∀ t : ℕ, 0 ≤ heronObjective k m (Z t) - heronObjective k m ZStar := fun t ↦
      sub_nonneg.2 (hZStar.2 (hZ_mem t))
    have hsumm :
        Summable (fun t : ℕ ↦ α t * (heronObjective k m (Z t) - heronObjective k m ZStar)) :=
      summable_of_sum_range_le (fun t ↦ mul_nonneg (hα_pos t).le (hgap_nn t))
        (sum_suboptimality_le_tsum_bound hZStar.1 hZ (fun t ↦ (hα_pos t).le) hα_sq)
    have hstep_obj : ∀ t : ℕ,
        heronObjective k m (Z t) - heronObjective k m (Z (t + 1)) ≤ G ^ 2 * α t := fun t ↦ by
      have hlip := (lipschitzWith_heronObjective (n := n) k m).dist_le_mul (Z t) (Z (t + 1))
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip
      have hstep := isPsaSeq_step_norm_le hZ_mem hZ t
      rw [abs_of_pos (hα_pos t)] at hstep
      have hle : G * ‖Z (t + 1) - Z t‖ ≤ G * (α t * G) := mul_le_mul_of_nonneg_left hstep hG_pos.le
      exact (le_abs_self _).trans (hlip.trans (hle.trans_eq (by ring)))
    have hsum_div : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, α t) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t ↦ (hα_pos t).le).1 hα_div
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
    let η : ℝ := δ ^ 2 / G ^ 2
    have hη : 0 < η := div_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hG_pos)
    let Ssum : ℕ → ℝ := fun N ↦
      ∑ t ∈ Finset.range N, α t * (heronObjective k m (Z t) - heronObjective k m ZStar)
    obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.1 hsumm.hasSum.tendsto_sum_nat.cauchySeq η hη
    refine ⟨T, fun t₀ ht₀ ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (hgap_nn t₀)]
    by_contra hge; push Not at hge
    have hge_2δ : 2 * δ ≤ heronObjective k m (Z t₀) - heronObjective k m ZStar := by
      dsimp [δ]; linarith
    have hIco_lb : ∀ {b : ℕ}, t₀ ≤ b →
        (∀ t ∈ Finset.Ico t₀ b, δ ≤ heronObjective k m (Z t) - heronObjective k m ZStar) →
        η / δ < ∑ t ∈ Finset.Ico t₀ b, α t → False := fun {b} htb hwin hsum_gt ↦ by
      have hd := hT b (le_trans ht₀ htb) t₀ ht₀
      rw [Real.dist_eq] at hd
      have hS_diff : Ssum b - Ssum t₀ < η := (le_abs_self _).trans_lt hd
      have hIco_ge : η < Ssum b - Ssum t₀ := by
        rw [← Finset.sum_Ico_eq_sub _ htb]
        calc
          η = δ * (η / δ) := by field_simp [hδ.ne']
          _ < δ * ∑ t ∈ Finset.Ico t₀ b, α t := mul_lt_mul_of_pos_left hsum_gt hδ
          _ = ∑ t ∈ Finset.Ico t₀ b, δ * α t := Finset.mul_sum _ _ _
          _ ≤ ∑ t ∈ Finset.Ico t₀ b, α t * (heronObjective k m (Z t) - heronObjective k m ZStar) :=
              Finset.sum_le_sum fun t ht ↦ by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hwin t ht) (hα_pos t).le
      linarith
    by_cases hnever : ∀ t : ℕ, t₀ ≤ t → δ ≤ heronObjective k m (Z t) - heronObjective k m ZStar
    · obtain ⟨N, hN_gt, hN_ge⟩ :=
        ((hsum_div.eventually_gt_atTop (η / δ + ∑ t ∈ Finset.range t₀, α t)).and
          (eventually_ge_atTop t₀)).exists
      exact hIco_lb hN_ge (fun t ht ↦ hnever t (Finset.mem_Ico.1 ht).1)
        (by rw [Finset.sum_Ico_eq_sub α hN_ge]; linarith)
    · push Not at hnever; classical
      let t₁ : ℕ := Nat.find hnever
      have ht₁_spec : t₀ ≤ t₁ ∧ heronObjective k m (Z t₁) - heronObjective k m ZStar < δ :=
        Nat.find_spec hnever
      have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_spec.1 fun heq ↦ by
        rw [← heq] at ht₁_spec; linarith [ht₁_spec.2, hge_2δ]
      have hwin : ∀ t ∈ Finset.Ico t₀ t₁,
          δ ≤ heronObjective k m (Z t) - heronObjective k m ZStar := fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hnever (Finset.mem_Ico.1 ht).2 ⟨(Finset.mem_Ico.1 ht).1, hlt⟩
      have htel : heronObjective k m (Z t₀) - heronObjective k m (Z t₁) =
          ∑ t ∈ Finset.Ico t₀ t₁, (heronObjective k m (Z t) - heronObjective k m (Z (t + 1))) := by
        rw [Finset.sum_Ico_eq_sub _ ht₀_lt.le,
          Finset.sum_range_sub' (fun t ↦ heronObjective k m (Z t)) t₁,
          Finset.sum_range_sub' (fun t ↦ heronObjective k m (Z t)) t₀]
        ring
      have hle_sum : heronObjective k m (Z t₀) - heronObjective k m (Z t₁) ≤
          G ^ 2 * ∑ t ∈ Finset.Ico t₀ t₁, α t := by
        rw [htel, Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hstep_obj t
      have heq_eta : η / δ = δ / G ^ 2 := by dsimp [η]; field_simp [hδ.ne', hG_pos.ne']
      exact hIco_lb ht₀_lt.le hwin
        (by rw [heq_eta, div_lt_iff₀ (sq_pos_of_pos hG_pos)]; linarith [ht₁_spec.2, hge_2δ])

/-- **Convergence of the Projected Subgradient Algorithm**: if all factor sets `S i` and `C j` are
closed and convex, `ZStar` is an optimal solution (`IsHeronSolution S C ZStar`), `(Z, g)` is a
projected subgradient sequence (`IsPsaSeq S C α Z g`), and the step sizes satisfy `0 < α t`,
`∑ α t = ∞`, and `∑ (α t) ^ 2 < ∞`, then:
1. `heronBestValue k m Z N → heronObjective k m ZStar`,
2. `heronObjective k m (Z t) → heronObjective k m ZStar`, and
3. `Z t` converges to an optimal solution `ZBar` (`IsHeronSolution S C ZBar`). -/
theorem psa_convergence_of_isHeronSolution {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m} {ZStar : HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZStar : IsHeronSolution S C ZStar) (hZ : IsPsaSeq S C α Z g)
    (hα_pos : ∀ t : ℕ, 0 < α t) (hα_div : ¬ Summable α)
    (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2)) :
    Tendsto (heronBestValue k m Z) atTop (𝓝 (heronObjective k m ZStar)) ∧
      Tendsto (fun t ↦ heronObjective k m (Z t)) atTop (𝓝 (heronObjective k m ZStar)) ∧
      ∃ ZBar : HeronVec n k m, IsHeronSolution S C ZBar ∧ Tendsto Z atTop (𝓝 ZBar) := by
  have hZ_mem : ∀ t : ℕ, Z t ∈ heronFeasibleSet S C := hZ.mem hS_cl hS_cv hC_cl hC_cv
  have hbest := tendsto_heronBestValue_of_isHeronSolution hZ_mem hZStar hZ hα_pos hα_div hα_sq
  have hobj := tendsto_heronObjective_of_isPsaSeq hZ_mem hZStar hZ hα_pos hα_div hα_sq
  refine ⟨hbest, hobj, ?_⟩
  let OptSet : Set (HeronVec n k m) := {W | IsHeronSolution S C W}
  have hqf : Optimization.IsQuasiFejerMonotone OptSet Z := by
    intro W hW
    refine ⟨fun t ↦ (α t) ^ 2 * ((k : ℝ) * m * (m + k)),
      fun t ↦ by positivity, hα_sq.mul_right _, fun t ↦ ?_⟩
    have hfejer := psa_step_fejer_ineq hW.1 hZ (hα_pos t).le
    have hmin_W : 0 ≤ heronObjective k m (Z t) - heronObjective k m W :=
      sub_nonneg.2 (hW.2 (hZ_mem t))
    have hmul_W : 0 ≤ 2 * α t * (heronObjective k m (Z t) - heronObjective k m W) := by
      have := (hα_pos t).le; positivity
    have hmul_g :=
      mul_le_mul_of_nonneg_left (norm_sq_mem_hilbertSubdiff_le (hZ.2.1 t)) (sq_nonneg (α t))
    linarith
  have hbdd : Bornology.IsBounded (Set.range Z) := hqf.isBounded_range ⟨ZStar, hZStar⟩
  have hfin : FiniteDimensional ℝ (HeronVec n k m) :=
    (WithLp.linearEquiv 2 ℝ
      (∀ _ : Fin k ⊕ Fin m, EuclideanSpace ℝ (Fin n))).symm.finiteDimensional
  have hproper : ProperSpace (HeronVec n k m) := FiniteDimensional.proper_real _
  obtain ⟨ZBar, -, φ, hφ, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd (fun t ↦ Set.mem_range_self t)
  have hZBar_mem : ZBar ∈ heronFeasibleSet S C :=
    (isClosed_heronFeasibleSet hS_cl hC_cl).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun r ↦ hZ_mem (φ r))
  have hZBar_val : heronObjective k m ZBar = heronObjective k m ZStar :=
    tendsto_nhds_unique ((continuous_heronObjective k m).continuousAt.tendsto.comp hφ_lim)
      (hobj.comp hφ.tendsto_atTop)
  have hZBar_sol : IsHeronSolution S C ZBar := ⟨hZBar_mem, fun W hW ↦ hZBar_val ▸ hZStar.2 hW⟩
  obtain ⟨l, -, hl⟩ := hqf.exists_tendsto_norm_sub hZBar_sol
  have hl_sub₂ : Tendsto (fun r ↦ ‖Z (φ r) - ZBar‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using (hφ_lim.sub_const ZBar).norm
  have hl_zero : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hl_sub₂
  rw [hl_zero] at hl
  exact ⟨ZBar, hZBar_sol, tendsto_iff_norm_sub_tendsto_zero.2 hl⟩

/-- **Convergence of the Projected Subgradient Algorithm** (`thm:PSA_convergence`):
if all factor sets `S i` and `C j` are nonempty, closed, and convex, at least one `S i` or `C j`
is bounded, `(Z, g)` is a projected subgradient sequence (`IsPsaSeq S C α Z g`), and the step
sizes satisfy `0 < α t`, `∑ α t = ∞`, and `∑ (α t) ^ 2 < ∞`, then there exists an optimal
solution `ZBar` (`IsHeronSolution S C ZBar`) such that:
1. `heronBestValue k m Z N → heronObjective k m ZBar`,
2. `heronObjective k m (Z t) → heronObjective k m ZBar`, and
3. `Z t → ZBar`. -/
theorem psa_convergence {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hbdd : (∃ i : Fin k, Bornology.IsBounded (S i)) ∨
      (∃ j : Fin m, Bornology.IsBounded (C j)))
    (hZ : IsPsaSeq S C α Z g)
    (hα_pos : ∀ t : ℕ, 0 < α t) (hα_div : ¬ Summable α)
    (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2)) :
    ∃ ZBar : HeronVec n k m, IsHeronSolution S C ZBar ∧
      Tendsto (heronBestValue k m Z) atTop (𝓝 (heronObjective k m ZBar)) ∧
      Tendsto (fun t ↦ heronObjective k m (Z t)) atTop (𝓝 (heronObjective k m ZBar)) ∧
      Tendsto Z atTop (𝓝 ZBar) := by
  obtain ⟨ZStar, hZStar⟩ := exists_isHeronSolution hS_ne hS_cl hC_ne hC_cl hbdd
  obtain ⟨hbest, hobj, ZBar, hZBar, hlim⟩ :=
    psa_convergence_of_isHeronSolution hS_cl hS_cv hC_cl hC_cv hZStar hZ hα_pos hα_div hα_sq
  have hval : heronObjective k m ZStar = heronObjective k m ZBar :=
    le_antisymm (hZStar.2 hZBar.1) (hZBar.2 hZStar.1)
  exact ⟨ZBar, hZBar, hval ▸ hbest, hval ▸ hobj, hlim⟩

/-- Stepwise objective difference bound `|F(Z (t + 1)) - F(Z t)| ≤ k * m * (m + k) * |α t|`
along any projected subgradient sequence on closed convex factor sets. -/
theorem isPsaSeq_step_abs_sub_heronObjective_le {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z g : ℕ → HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZ : IsPsaSeq S C α Z g) (t : ℕ) :
    |heronObjective k m (Z (t + 1)) - heronObjective k m (Z t)| ≤
      (k : ℝ) * m * (m + k) * |α t| := by
  have hstep := isPsaSeq_step_norm_le (hZ.mem hS_cl hS_cv hC_cl hC_cv) hZ t
  have hlip := (lipschitzWith_heronObjective (n := n) k m).dist_le_mul (Z (t + 1)) (Z t)
  rw [Real.dist_eq, dist_eq_norm] at hlip
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg ((k : ℝ) * m * (m + k)))
  calc
    |heronObjective k m (Z (t + 1)) - heronObjective k m (Z t)|
      ≤ Real.sqrt ((k : ℝ) * m * (m + k)) * ‖Z (t + 1) - Z t‖ := hlip
    _ ≤ Real.sqrt ((k : ℝ) * m * (m + k)) * Real.sqrt ((k : ℝ) * m * (m + k)) * |α t| := by
        linarith [hmul]
    _ = (k : ℝ) * m * (m + k) * |α t| := by
        rw [Real.mul_self_sqrt (by positivity)]

/-- Finite-step termination of `psaAlgoSeq` (`alg:PSA_km`): for any tolerance `ε > 0`, when
`α t → 0` and all factor sets `S i`, `C j` are closed and convex with feasible initial point `Z₀`,
there exists an iteration `t` where `|F(Z (t + 1)) - F(Z t)| < ε`. -/
theorem psaAlgoSeq_finite_stop {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z₀ : HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZ₀ : Z₀ ∈ heronFeasibleSet S C) (hα : Tendsto α atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, |heronObjective k m (psaAlgoSeq S C α Z₀ (t + 1)) -
      heronObjective k m (psaAlgoSeq S C α Z₀ t)| < ε := by
  have hlim : Tendsto (fun t : ℕ ↦ (k : ℝ) * m * (m + k) * |α t|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hα.abs.const_mul ((k : ℝ) * m * (m + k))
  obtain ⟨t, ht⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  exact ⟨t, (isPsaSeq_step_abs_sub_heronObjective_le hS_cl hS_cv hC_cl hC_cv
    (isPsaSeq_psaAlgoSeq α hZ₀) t).trans_lt ht⟩

/-- Finite-step termination of `psaAlgoSeq` (`alg:PSA_km`) under square-summable step sizes
`Summable (fun t ↦ (α t) ^ 2)`. -/
theorem psaAlgoSeq_finite_stop_of_summable_sq {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {α : ℕ → ℝ} {Z₀ : HeronVec n k m}
    (hS_cl : ∀ i : Fin k, IsClosed (S i)) (hS_cv : ∀ i : Fin k, Convex ℝ (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j)) (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hZ₀ : Z₀ ∈ heronFeasibleSet S C) (hα_sq : Summable (fun t : ℕ ↦ (α t) ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, |heronObjective k m (psaAlgoSeq S C α Z₀ (t + 1)) -
      heronObjective k m (psaAlgoSeq S C α Z₀ t)| < ε := by
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hα_sq.tendsto_atTop_zero
  exact psaAlgoSeq_finite_stop hS_cl hS_cv hC_cl hC_cv hZ₀ hα_lim hε

end PsaConvergence

/-! ### 4. Verification of the harmonic step size `1 / (t + 1)` -/

section DiminishingStepSize

/-- Strict positivity of the harmonic step size `((t : ℝ) + 1)⁻¹`. -/
theorem invSucc_pos (t : ℕ) : 0 < ((t : ℝ) + 1)⁻¹ := by positivity

/-- Monotone decreasing property (`α_{t+1} ≤ α_t`) of the harmonic step size `((t : ℝ) + 1)⁻¹`. -/
theorem antitone_invSucc : Antitone (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) := fun s t hst ↦
  inv_anti₀ (by positivity : (0 : ℝ) < (s : ℝ) + 1) (by gcongr)

/-- Divergence of the shifted harmonic series `∑' t, ((t : ℝ) + 1)⁻¹`. -/
theorem not_summable_invSucc : ¬ Summable (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) := by
  have h := mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).1
    Real.not_summable_natCast_inv
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Square summability of the shifted harmonic step sizes `∑' t, (((t : ℝ) + 1)⁻¹) ^ 2`. -/
theorem summable_invSucc_sq : Summable (fun t : ℕ ↦ (((t : ℝ) + 1)⁻¹) ^ 2) := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.2 one_lt_two)
  simpa only [Nat.cast_add, Nat.cast_one, inv_pow] using hs

/-- Vanishing of the harmonic step size `((t : ℝ) + 1)⁻¹ → 0` as `t → ∞`. -/
theorem tendsto_invSucc_nhds_zero :
    Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end DiminishingStepSize

section PsaWitness

/-- Non-degenerate joint-hypothesis witness (`n = 2, k = 2, m = 2`) for `psa_convergence` and
`psaAlgoSeq_finite_stop`: four unit discs in `ℝ²` with harmonic step size `α t = (t + 1)⁻¹`
and initial point `Z₀` at the disc centers satisfy every hypothesis and conclusion of
`psa_convergence` and `psaAlgoSeq_finite_stop`. -/
theorem psa_convergence_witness :
    let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (WithLp.toLp 2 ![-2, 3]) 1, Metric.closedBall (WithLp.toLp 2 ![2, 3]) 1]
    let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (WithLp.toLp 2 ![-2, -3]) 1,
        Metric.closedBall (WithLp.toLp 2 ![2, -3]) 1]
    let α : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
    let Z₀ : HeronVec 2 2 2 := mkHeronVec
      ![WithLp.toLp 2 ![-2, 3], WithLp.toLp 2 ![2, 3]]
      ![WithLp.toLp 2 ![-2, -3], WithLp.toLp 2 ![2, -3]]
    let Z : ℕ → HeronVec 2 2 2 := psaAlgoSeq S C α Z₀
    let g : ℕ → HeronVec 2 2 2 := fun t ↦ heronSubgrad (Z t)
    (∀ i, (S i).Nonempty) ∧ (∀ i, IsClosed (S i)) ∧ (∀ i, Convex ℝ (S i)) ∧
      (∀ j, (C j).Nonempty) ∧ (∀ j, IsClosed (C j)) ∧ (∀ j, Convex ℝ (C j)) ∧
      Bornology.IsBounded (S 0) ∧ IsPsaSeq S C α Z g ∧
      (∀ t, 0 < α t) ∧ (¬ Summable α) ∧ Summable (fun t ↦ (α t) ^ 2) ∧
      (∃ ZBar : HeronVec 2 2 2, IsHeronSolution S C ZBar ∧
        Tendsto (heronBestValue 2 2 Z) atTop (𝓝 (heronObjective 2 2 ZBar)) ∧
        Tendsto (fun t ↦ heronObjective 2 2 (Z t)) atTop (𝓝 (heronObjective 2 2 ZBar)) ∧
        Tendsto Z atTop (𝓝 ZBar)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ t : ℕ, |heronObjective 2 2 (Z (t + 1)) - heronObjective 2 2 (Z t)| < ε) := by
  intro S C α Z₀ Z g
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ by
    fin_cases i <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hS_cl : ∀ i, IsClosed (S i) := fun i ↦ by
    fin_cases i <;> exact Metric.isClosed_closedBall
  have hS_cv : ∀ i, Convex ℝ (S i) := fun i ↦ by
    fin_cases i <;> exact convex_closedBall _ _
  have hC_ne : ∀ j, (C j).Nonempty := fun j ↦ by
    fin_cases j <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hC_cl : ∀ j, IsClosed (C j) := fun j ↦ by
    fin_cases j <;> exact Metric.isClosed_closedBall
  have hC_cv : ∀ j, Convex ℝ (C j) := fun j ↦ by
    fin_cases j <;> exact convex_closedBall _ _
  have hbdd : Bornology.IsBounded (S 0) := Metric.isBounded_closedBall
  have hZ₀ : Z₀ ∈ heronFeasibleSet S C := mem_heronFeasibleSet_iff.mpr ⟨
    fun i ↦ by fin_cases i <;> exact Metric.mem_closedBall_self zero_le_one,
    fun j ↦ by fin_cases j <;> exact Metric.mem_closedBall_self zero_le_one⟩
  have hseq : IsPsaSeq S C α Z g := isPsaSeq_psaAlgoSeq α hZ₀
  have hconv := psa_convergence hS_ne hS_cl hS_cv hC_ne hC_cl hC_cv (Or.inl ⟨0, hbdd⟩)
    hseq invSucc_pos not_summable_invSucc summable_invSucc_sq
  have hstop : ∀ {ε : ℝ}, 0 < ε →
      ∃ t : ℕ, |heronObjective 2 2 (Z (t + 1)) - heronObjective 2 2 (Z t)| < ε := fun hε ↦
    psaAlgoSeq_finite_stop hS_cl hS_cv hC_cl hC_cv hZ₀ tendsto_invSucc_nhds_zero hε
  exact ⟨hS_ne, hS_cl, hS_cv, hC_ne, hC_cl, hC_cv, hbdd, hseq, invSucc_pos,
    not_summable_invSucc, summable_invSucc_sq, hconv, hstop⟩

end PsaWitness

end Papers.arxiv_2601_11555
