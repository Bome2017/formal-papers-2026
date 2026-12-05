module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ionel Popescu and Tushar Vaidya,
"Rank-One Fluctuations in Averaging-Learning Dynamics", arXiv:2607.18690 (v1),
https://arxiv.org/abs/2607.18690. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_18690.DobrushinContraction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Consensus Convergence, Rank-One Backward-Product Limits, and Dynamic Agreement Classes

Formalization of Section 3 and the pairwise Dobrushin geometry of Section 5 of Ionel Popescu and
Tushar Vaidya, *Rank-One Fluctuations in Averaging-Learning Dynamics* (`arXiv:2607.18690v1`),
covering deterministic agreement and consensus convergence for the unperturbed recursion, uniform
exponential convergence of backward products $B_{t:s}$ to rank-one limits $F_s = \mathbf{1}\nu_s$
with consistency $\nu_s = \nu_{s+1} B_s$, and pairwise Dobrushin distances $\Theta_{ij}(t, s)$
defining dynamically generated agreement classes.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_18690`.

* **Deterministic agreement and consensus convergence**:
  * `averagingLearningSeq_zero_perturbation`, `spanSeminorm_averagingLearningSeq_zero_le`
  * `tendsto_spanSeminorm_zero_of_tendsto_dobProd`
  * `exists_tendsto_consensus_of_rowStochastic`,
    `exists_tendsto_consensus_of_summable_dobProd`,
    `exists_tendsto_consensus_deterministic`
* **Rank-one backward-product limit**:
  * `limitRowWeight`, `limitBackwardMatrix`, `limitBackwardMatrix_eq_vecMulVec`
  * `exists_norm_backwardProd_sub_limitBackwardMatrix_le`,
    `tendsto_backwardProd_limitBackwardMatrix`
  * `sum_limitRowWeight_eq_one`, `limitRowWeight_dotProduct_one`,
    `limitBackwardMatrix_mulVec_one`, `eq_limitRowWeight_of_tendsto`
  * `limitBackwardMatrix_eq_mul`, `limitRowWeight_eq_vecMul`
* **Pairwise Dobrushin geometry and dynamic agreement classes**:
  * `pairwiseDobrushin`, `sup'_pairwiseDobrushin_eq_rowTvDobrushin`,
    `pairwiseDobrushin_le_dobProd`
  * `abs_backwardProd_mulVec_sub_le_pairwiseDobrushin`, `pairwiseDobrushin_eq_sSup`
  * `dynamicAgreeRel`, `equivalence_dynamicAgreeRel`, `dynamicAgreeSetoid`,
    `dynamicAgreeRel_iff_forall_tendsto_sub`
  * `abs_averagingLearningSeq_sub_le_pairwiseDobrushin`,
    `bddAbove_sum_pairwiseDobrushin`, `exists_pairwiseDobrushin_le_exp_neg`,
    `dynamicAgreeRel_of_hasUniformDobrushinSum`,
    `subsingleton_quotient_dynamicAgreeSetoid`

## Source correspondence

* Section 3, Theorem 3.1 and Eq. (3.1):
  `averagingLearningSeq_zero_perturbation`, `spanSeminorm_averagingLearningSeq_zero_le`,
  `tendsto_spanSeminorm_zero_of_tendsto_dobProd`,
  `exists_tendsto_consensus_of_rowStochastic`,
  `exists_tendsto_consensus_of_summable_dobProd`,
  `exists_tendsto_consensus_deterministic`.
* Section 3, Proposition 3.2 and Eqs. (3.3)–(3.4):
  `limitRowWeight`, `limitBackwardMatrix`, `limitBackwardMatrix_eq_vecMulVec`,
  `exists_norm_backwardProd_sub_limitBackwardMatrix_le`,
  `tendsto_backwardProd_limitBackwardMatrix`, `sum_limitRowWeight_eq_one`,
  `limitRowWeight_dotProduct_one`, `limitBackwardMatrix_mulVec_one`,
  `eq_limitRowWeight_of_tendsto`, `limitBackwardMatrix_eq_mul`, `limitRowWeight_eq_vecMul`.
* Section 5, Remark 5.4:
  `pairwiseDobrushin`, `sup'_pairwiseDobrushin_eq_rowTvDobrushin`,
  `pairwiseDobrushin_le_dobProd`, `abs_backwardProd_mulVec_sub_le_pairwiseDobrushin`,
  `pairwiseDobrushin_eq_sSup`, `dynamicAgreeRel`, `equivalence_dynamicAgreeRel`,
  `dynamicAgreeSetoid`, `dynamicAgreeRel_iff_forall_tendsto_sub`,
  `abs_averagingLearningSeq_sub_le_pairwiseDobrushin`, `bddAbove_sum_pairwiseDobrushin`,
  `exists_pairwiseDobrushin_le_exp_neg`, `dynamicAgreeRel_of_hasUniformDobrushinSum`,
  `subsingleton_quotient_dynamicAgreeSetoid`.
-/

@[expose] public section

open Filter Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2607_18690

/-! ### 1. Deterministic agreement and consensus convergence -/

section HomogeneousConsensus

variable {ι : Type*} [Fintype ι]

/-- With identically zero perturbations, `averagingLearningSeq B E X₀ 0 t` equals the backward
matrix-vector product `backwardProd B t 1 *ᵥ X₀`. -/
theorem averagingLearningSeq_zero_perturbation [DecidableEq ι]
    (B E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (t : ℕ) :
    averagingLearningSeq B E X₀ 0 t = backwardProd B t 1 *ᵥ X₀ := by
  rw [averagingLearningSeq_eq_backwardProd_add_sum]
  simp

/-- Oscillation contraction bound `spanSeminorm (X t) ≤ dobProd B t 1 * spanSeminorm X₀` along the
unperturbed recursion when every `B t` (`t ≥ 1`) has constant row sums. -/
theorem spanSeminorm_averagingLearningSeq_zero_le [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ t ≥ 1, HasConstRowSum (B t))
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) (t : ℕ) :
    spanSeminorm (averagingLearningSeq B E X₀ 0 t) ≤ dobProd B t 1 * spanSeminorm X₀ := by
  classical
  rw [averagingLearningSeq_zero_perturbation]
  exact spanSeminorm_backwardProd_mulVec_le_dobProd_mul (fun u hu _ ↦ hB u hu) X₀

/-- Asymptotic agreement for the unperturbed recursion: if every `B t` (`t ≥ 1`) has constant row
sums and `dobProd B t 1 → 0`, then `spanSeminorm (averagingLearningSeq B E X₀ 0 t) → 0`. -/
theorem tendsto_spanSeminorm_zero_of_tendsto_dobProd [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ t ≥ 1, HasConstRowSum (B t))
    (hD : Tendsto (fun t ↦ dobProd B t 1) atTop (𝓝 0))
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) :
    Tendsto (fun t ↦ spanSeminorm (averagingLearningSeq B E X₀ 0 t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t ↦ dobProd B t 1 * spanSeminorm X₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using hD.mul_const (spanSeminorm X₀)
  exact squeeze_zero (fun t ↦ spanSeminorm_nonneg _)
    (fun t ↦ spanSeminorm_averagingLearningSeq_zero_le hB E X₀ t) hmul

/-- Consensus convergence in the row-stochastic case: if every `B t` (`t ≥ 1`) is row-stochastic
and `dobProd B t 1 → 0`, then `averagingLearningSeq B E X₀ 0` converges to a scalar multiple of the
all-ones vector `1`. -/
theorem exists_tendsto_consensus_of_rowStochastic [DecidableEq ι] [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB : ∀ t ≥ 1, B t ∈ rowStochastic ℝ ι)
    (hD : Tendsto (fun t ↦ dobProd B t 1) atTop (𝓝 0))
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) :
    ∃ c : ℝ, Tendsto (averagingLearningSeq B E X₀ 0) atTop (𝓝 (c • (1 : ι → ℝ))) := by
  let X : ℕ → ι → ℝ := averagingLearningSeq B E X₀ 0
  let m : ℕ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (X t)
  let M : ℕ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (X t)
  have hstep : ∀ t : ℕ, X (t + 1) = B (t + 1) *ᵥ X t := fun t ↦ by
    dsimp only [X]
    rw [averagingLearningSeq_succ, Pi.zero_apply, mulVec_zero, add_zero]
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun t ↦ by
    have hBt := hB (t + 1) (Nat.succ_pos t)
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [hstep t, mulVec, dotProduct]
    calc
      m t = (∑ j : ι, B (t + 1) i j) * m t := by
        rw [sum_row_of_mem_rowStochastic hBt i, one_mul]
      _ = ∑ j : ι, B (t + 1) i j * m t := Finset.sum_mul _ _ _
      _ ≤ ∑ j : ι, B (t + 1) i j * X t j := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le (X t) (Finset.mem_univ j))
          (nonneg_of_mem_rowStochastic hBt)
  have hM_anti : Antitone M := antitone_nat_of_succ_le fun t ↦ by
    have hBt := hB (t + 1) (Nat.succ_pos t)
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [hstep t, mulVec, dotProduct]
    calc
      ∑ j : ι, B (t + 1) i j * X t j ≤ ∑ j : ι, B (t + 1) i j * M t :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (X t) (Finset.mem_univ j))
            (nonneg_of_mem_rowStochastic hBt)
      _ = (∑ j : ι, B (t + 1) i j) * M t := (Finset.sum_mul _ _ _).symm
      _ = M t := by rw [sum_row_of_mem_rowStochastic hBt i, one_mul]
  have hm_bdd : BddAbove (Set.range m) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨M 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ((Finset.inf'_le (X t) (Finset.mem_univ i₀)).trans
      (Finset.le_sup' (X t) (Finset.mem_univ i₀))).trans (hM_anti (Nat.zero_le t))
  have hm_conv : Tendsto m atTop (𝓝 (⨆ t, m t)) := tendsto_atTop_ciSup hm_mono hm_bdd
  have hosc : Tendsto (fun t ↦ spanSeminorm (X t)) atTop (𝓝 0) :=
    tendsto_spanSeminorm_zero_of_tendsto_dobProd
      (fun t ht ↦ HasConstRowSum.of_mem_rowStochastic (hB t ht)) hD E X₀
  refine ⟨⨆ t, m t, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  have hdiff : Tendsto (fun t ↦ X t i - m t) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ sub_nonneg.mpr (Finset.inf'_le (X t) (Finset.mem_univ i)))
      (fun t ↦ ?_) hosc
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (X t)
    dsimp only [m]
    rw [hj₀]
    exact sub_le_spanSeminorm (X t) i j₀
  simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, zero_add, sub_add_cancel] using
    hdiff.add hm_conv

private lemma add_sum_range_sub (m : ℕ → ℝ) (n : ℕ) :
    m 0 + ∑ k ∈ Finset.range n, (m (k + 1) - m k) = m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, add_sub_cancel]

/-- Consensus convergence under bounded system norms and summable Dobrushin products: if every
`B t` (`t ≥ 1`) fixes `1`, `HasBoundedSystemNorm B`, and `∑_{t ≥ 1} dobProd B t 1 < ∞`, then
`averagingLearningSeq B E X₀ 0` converges to a scalar multiple of `1`. -/
theorem exists_tendsto_consensus_of_summable_dobProd [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (hL : HasBoundedSystemNorm B) (hsum : Summable fun t : ℕ ↦ dobProd B (t + 1) 1)
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) :
    ∃ c : ℝ, Tendsto (averagingLearningSeq B E X₀ 0) atTop (𝓝 (c • (1 : ι → ℝ))) := by
  obtain ⟨L, hL0, hBL⟩ := hasBoundedSystemNorm_iff.mp hL
  have hBconst : ∀ t ≥ 1, HasConstRowSum (B t) := fun t ht ↦ HasConstRowSum.of_mulVec_one (hB1 t ht)
  let X : ℕ → ι → ℝ := averagingLearningSeq B E X₀ 0
  let m : ℕ → ℝ := fun t ↦ vecMean (X t)
  let R : ℕ → ι → ℝ := fun t ↦ disagreementPart (X t)
  have hR_le : ∀ t : ℕ, ‖R t‖ ≤ dobProd B t 1 * spanSeminorm X₀ := fun t ↦
    (norm_le_spanSeminorm_of_mem_disagreementSubspace
      (disagreementPart_mem_disagreementSubspace (X t))).trans
      ((spanSeminorm_disagreementPart (X t)).trans_le
        (spanSeminorm_averagingLearningSeq_zero_le hBconst E X₀ t))
  have hsum0 : Summable fun t : ℕ ↦ dobProd B t 1 := (summable_nat_add_iff 1).mp hsum
  have hdiff_le : ∀ t : ℕ, |m (t + 1) - m t| ≤
      L * (dobProd B t 1 * spanSeminorm X₀) + dobProd B (t + 1) 1 * spanSeminorm X₀ := fun t ↦ by
    have hinc := abs_vecMean_averagingLearningSeq_succ_sub_le (E := E) (X₀ := X₀)
      (γ := (0 : ℕ → ι → ℝ)) (t := t) (hB1 (t + 1) (Nat.succ_pos t))
    simp only [Pi.zero_apply, norm_zero, mul_zero, add_zero] at hinc
    calc
      |m (t + 1) - m t| ≤ ‖B (t + 1)‖ * ‖R t‖ + ‖R (t + 1)‖ := hinc
      _ ≤ L * (dobProd B t 1 * spanSeminorm X₀) + dobProd B (t + 1) 1 * spanSeminorm X₀ :=
        add_le_add (mul_le_mul (hBL (t + 1) (Nat.succ_pos t)) (hR_le t) (norm_nonneg _) hL0)
          (hR_le (t + 1))
  have hmaj : Summable fun t : ℕ ↦
      L * (dobProd B t 1 * spanSeminorm X₀) + dobProd B (t + 1) 1 * spanSeminorm X₀ :=
    ((hsum0.mul_right (spanSeminorm X₀)).mul_left L).add (hsum.mul_right (spanSeminorm X₀))
  have hsum_diff : Summable fun t : ℕ ↦ m (t + 1) - m t :=
    Summable.of_norm_bounded hmaj fun t ↦ by rw [Real.norm_eq_abs]; exact hdiff_le t
  let c : ℝ := m 0 + ∑' t : ℕ, (m (t + 1) - m t)
  have hm_tendsto : Tendsto m atTop (𝓝 c) := by
    have hpar := hsum_diff.hasSum.tendsto_sum_nat.const_add (m 0)
    simpa only [add_sum_range_sub m] using hpar
  have hD_zero : Tendsto (fun t ↦ dobProd B t 1) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hsum.tendsto_atTop_zero
  have hosc : Tendsto (fun t ↦ spanSeminorm (X t)) atTop (𝓝 0) :=
    tendsto_spanSeminorm_zero_of_tendsto_dobProd hBconst hD_zero E X₀
  have hR_zero : Tendsto R atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun t ↦ norm_nonneg _)
        (fun t ↦ (norm_le_spanSeminorm_of_mem_disagreementSubspace
          (disagreementPart_mem_disagreementSubspace (X t))).trans_eq
            (spanSeminorm_disagreementPart (X t)))
        hosc
  refine ⟨c, ?_⟩
  have hcomb : Tendsto (fun t ↦ m t • (1 : ι → ℝ) + R t) atTop (𝓝 (c • (1 : ι → ℝ) + 0)) :=
    (hm_tendsto.smul_const (1 : ι → ℝ)).add hR_zero
  have hX_eq : (fun t ↦ m t • (1 : ι → ℝ) + R t) = X :=
    funext fun t ↦ (eq_vecMean_smul_add_disagreementPart (X t)).symm
  rwa [hX_eq, add_zero] at hcomb

/-- Combined deterministic consensus convergence for the unperturbed recursion when every `B t`
(`t ≥ 1`) fixes `1`, under either row-stochasticity with `dobProd B t 1 → 0` or bounded system
norms with `∑_{t ≥ 1} dobProd B t 1 < ∞`. -/
theorem exists_tendsto_consensus_deterministic [DecidableEq ι] [Nonempty ι]
    {B : ℕ → Matrix ι ι ℝ} (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1)
    (h : ((∀ t ≥ 1, B t ∈ rowStochastic ℝ ι) ∧ Tendsto (fun t ↦ dobProd B t 1) atTop (𝓝 0)) ∨
      (HasBoundedSystemNorm B ∧ Summable fun t : ℕ ↦ dobProd B (t + 1) 1))
    (E : ℕ → Matrix ι ι ℝ) (X₀ : ι → ℝ) :
    ∃ c : ℝ, Tendsto (averagingLearningSeq B E X₀ 0) atTop (𝓝 (c • (1 : ι → ℝ))) := by
  rcases h with ⟨hBs, hD⟩ | ⟨hL, hsum⟩
  · exact exists_tendsto_consensus_of_rowStochastic hBs hD E X₀
  · exact exists_tendsto_consensus_of_summable_dobProd hB1 hL hsum E X₀

end HomogeneousConsensus

/-! ### 2. Rank-one backward-product limits -/

section RankOneLimitDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical limiting row-weight vector `ν_s` of the backward product `backwardProd B t s` as
`t → ∞`, with `j`-th entry defined as the coordinate mean of the limit of
`backwardProd B t s *ᵥ Pi.single j 1`. -/
noncomputable def limitRowWeight (B : ℕ → Matrix ι ι ℝ) (s : ℕ) : ι → ℝ :=
  fun j ↦ vecMean (limUnder atTop fun t ↦ backwardProd B t s *ᵥ Pi.single j 1)

theorem limitRowWeight_def (B : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    limitRowWeight B s =
      fun j ↦ vecMean (limUnder atTop fun t ↦ backwardProd B t s *ᵥ Pi.single j 1) := rfl

theorem limitRowWeight_apply (B : ℕ → Matrix ι ι ℝ) (s : ℕ) (j : ι) :
    limitRowWeight B s j =
      vecMean (limUnder atTop fun t ↦ backwardProd B t s *ᵥ Pi.single j 1) := rfl

/-- Canonical rank-one limiting matrix `F_s = Matrix.replicateRow ι (limitRowWeight B s)` with all
rows equal to `limitRowWeight B s`. -/
noncomputable def limitBackwardMatrix (B : ℕ → Matrix ι ι ℝ) (s : ℕ) : Matrix ι ι ℝ :=
  Matrix.replicateRow ι (limitRowWeight B s)

theorem limitBackwardMatrix_def (B : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    limitBackwardMatrix B s = Matrix.replicateRow ι (limitRowWeight B s) := rfl

@[simp, grind =]
theorem limitBackwardMatrix_apply (B : ℕ → Matrix ι ι ℝ) (s : ℕ) (i j : ι) :
    limitBackwardMatrix B s i j = limitRowWeight B s j := rfl

/-- Outer-product representation `limitBackwardMatrix B s = vecMulVec 1 (limitRowWeight B s)`. -/
theorem limitBackwardMatrix_eq_vecMulVec (B : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    limitBackwardMatrix B s = vecMulVec (1 : ι → ℝ) (limitRowWeight B s) :=
  (Matrix.one_vecMulVec (limitRowWeight B s)).symm

private lemma linfty_opNorm_le_card_mul_of_entry_le (M : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j : ι, |M i j| ≤ b) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * b := by
  rw [Matrix.linfty_opNorm_def]
  have hcb : 0 ≤ (Fintype.card ι : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb
  have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊) ≤
      Real.toNNReal ((Fintype.card ι : ℝ) * b) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hcb]
    calc
      ∑ j : ι, (‖M i j‖₊ : ℝ) = ∑ j : ι, |M i j| := by simp [coe_nnNorm, Real.norm_eq_abs]
      _ ≤ ∑ _j : ι, b := Finset.sum_le_sum fun j _ ↦ h i j
      _ = (Fintype.card ι : ℝ) * b := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hcb)

end RankOneLimitDefs

section RankOneLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma spanSeminorm_single_one_le_one (j : ι) :
    spanSeminorm (Pi.single j (1 : ℝ)) ≤ 1 := by
  rw [spanSeminorm_le_iff]
  intro a b
  have ha : (Pi.single j (1 : ℝ) : ι → ℝ) a ≤ 1 := by
    by_cases h : a = j <;> simp [h]
  have hb : 0 ≤ (Pi.single j (1 : ℝ) : ι → ℝ) b := by
    by_cases h : b = j <;> simp [h]
  linarith

private lemma abs_vecMean_mulVec_sub_le {M : Matrix ι ι ℝ} (hM1 : M *ᵥ 1 = 1) (x : ι → ℝ) :
    |vecMean (M *ᵥ x) - vecMean x| ≤
      ‖M‖ * ‖disagreementPart x‖ + ‖disagreementPart (M *ᵥ x)‖ := by
  have hMx : M *ᵥ x = vecMean x • (1 : ι → ℝ) + M *ᵥ disagreementPart x := by
    conv_lhs => rw [eq_vecMean_smul_add_disagreementPart x]
    rw [mulVec_add, mulVec_smul, hM1]
  have hdecomp : M *ᵥ x = vecMean (M *ᵥ x) • (1 : ι → ℝ) + disagreementPart (M *ᵥ x) :=
    eq_vecMean_smul_add_disagreementPart (M *ᵥ x)
  have hvec : (vecMean (M *ᵥ x) - vecMean x) • (1 : ι → ℝ) =
      M *ᵥ disagreementPart x - disagreementPart (M *ᵥ x) := by
    rw [sub_smul]
    ext i
    have hi := congrFun (hdecomp.symm.trans hMx) i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one] at hi ⊢
    linarith
  have hnorm : |vecMean (M *ᵥ x) - vecMean x| =
      ‖(vecMean (M *ᵥ x) - vecMean x) • (1 : ι → ℝ)‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
  rw [hnorm, hvec]
  exact (norm_sub_le _ _).trans (add_le_add (Matrix.linfty_opNorm_mulVec _ _) le_rfl)

/-- Uniform exponential convergence of backward products to their rank-one limits: when every `B t`
(`t ≥ 1`) fixes `1`, `HasUniformDobrushinSum B`, and `HasBoundedSystemNorm B`, there exist constants
`C > 0` and `c > 0` independent of `s` and `t` such that
`‖backwardProd B t s - limitBackwardMatrix B s‖ ≤ C * exp (-c * (t - s))` for all `1 ≤ s ≤ t`. -/
theorem exists_norm_backwardProd_sub_limitBackwardMatrix_le {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) :
    ∃ C > 0, ∃ c > 0, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      ‖backwardProd B t s - limitBackwardMatrix B s‖ ≤
        C * Real.exp (-c * ((t : ℝ) - s)) := by
  obtain ⟨C₀, hC₀, c, hc, hdecay⟩ := exists_dobProd_le_exp_neg hA
  obtain ⟨L, hL0, hBL⟩ := hasBoundedSystemNorm_iff.mp hL
  have hBconst : ∀ u ≥ 1, HasConstRowSum (B u) := fun u hu ↦ HasConstRowSum.of_mulVec_one (hB1 u hu)
  let r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  let C₁ : ℝ := (L + 1) * C₀ * (1 - r)⁻¹ + C₀
  have hC₁_pos : 0 < C₁ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (by linarith) hC₀.le) (inv_nonneg.mpr h1r_pos.le)) hC₀
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(Fintype.card ι : ℝ) * C₁, mul_pos hcard_pos hC₁_pos, c, hc,
    fun s t hs1 hst ↦ ?_⟩
  have hexp_shift : ∀ u k : ℕ,
      Real.exp (-c * (((u + k : ℕ) : ℝ) - s)) = Real.exp (-c * ((u : ℝ) - s)) * r ^ k := by
    intro u k
    have hlin : -c * (((u + k : ℕ) : ℝ) - s) = -c * ((u : ℝ) - s) + (k : ℝ) * (-c) := by
      push_cast; ring
    rw [hlin, Real.exp_add, Real.exp_nat_mul]
  have hentry : ∀ i j : ι,
      |(backwardProd B t s - limitBackwardMatrix B s) i j| ≤
        C₁ * Real.exp (-c * ((t : ℝ) - s)) := by
    intro i j
    let Y : ℕ → ι → ℝ := fun u ↦ backwardProd B u s *ᵥ Pi.single j 1
    let m : ℕ → ℝ := fun u ↦ vecMean (Y u)
    let R : ℕ → ι → ℝ := fun u ↦ disagreementPart (Y u)
    have hR_bd : ∀ u : ℕ, s ≤ u → ‖R u‖ ≤ C₀ * Real.exp (-c * ((u : ℝ) - s)) := fun u hsu ↦ by
      calc
        ‖R u‖ ≤ spanSeminorm (R u) :=
          norm_le_spanSeminorm_of_mem_disagreementSubspace
            (disagreementPart_mem_disagreementSubspace (Y u))
        _ = spanSeminorm (Y u) := spanSeminorm_disagreementPart (Y u)
        _ ≤ dobProd B u s * spanSeminorm (Pi.single j 1) :=
          spanSeminorm_backwardProd_mulVec_le_dobProd_mul
            (fun v hsv _ ↦ hBconst v (hs1.trans hsv)) (Pi.single j 1)
        _ ≤ dobProd B u s * 1 :=
          mul_le_mul_of_nonneg_left (spanSeminorm_single_one_le_one j) (dobProd_nonneg B u s)
        _ = dobProd B u s := mul_one _
        _ ≤ C₀ * Real.exp (-c * ((u : ℝ) - s)) := hdecay s u hs1 hsu
    have hm_step : ∀ u : ℕ, s ≤ u →
        |m (u + 1) - m u| ≤ (L + 1) * C₀ * Real.exp (-c * ((u : ℝ) - s)) := fun u hsu ↦ by
      have hYsucc : Y (u + 1) = B (u + 1) *ᵥ Y u := by
        dsimp only [Y]
        rw [backwardProd_succ_left B (Nat.le_succ_of_le hsu), mulVec_mulVec]
      have hu1_ge1 : 1 ≤ u + 1 := hs1.trans (Nat.le_succ_of_le hsu)
      have hinc : |m (u + 1) - m u| ≤ ‖B (u + 1)‖ * ‖R u‖ + ‖R (u + 1)‖ := by
        dsimp only [m, R]
        rw [hYsucc]
        exact abs_vecMean_mulVec_sub_le (hB1 (u + 1) hu1_ge1) (Y u)
      have hexp_le : Real.exp (-c * (((u + 1 : ℕ) : ℝ) - s)) ≤
          Real.exp (-c * ((u : ℝ) - s)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      calc
        |m (u + 1) - m u| ≤ ‖B (u + 1)‖ * ‖R u‖ + ‖R (u + 1)‖ := hinc
        _ ≤ L * (C₀ * Real.exp (-c * ((u : ℝ) - s))) +
              C₀ * Real.exp (-c * (((u + 1 : ℕ) : ℝ) - s)) :=
          add_le_add (mul_le_mul (hBL (u + 1) hu1_ge1) (hR_bd u hsu) (norm_nonneg _) hL0)
            (hR_bd (u + 1) (Nat.le_succ_of_le hsu))
        _ ≤ L * (C₀ * Real.exp (-c * ((u : ℝ) - s))) +
              C₀ * Real.exp (-c * ((u : ℝ) - s)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le hC₀.le)
        _ = (L + 1) * C₀ * Real.exp (-c * ((u : ℝ) - s)) := by ring
    let d : ℕ → ℝ := fun k ↦ m (t + k + 1) - m (t + k)
    let M_tail : ℝ := (L + 1) * C₀ * Real.exp (-c * ((t : ℝ) - s))
    have hd_bd : ∀ k : ℕ, ‖d k‖ ≤ M_tail * r ^ k := fun k ↦ by
      rw [Real.norm_eq_abs]
      calc
        |m (t + k + 1) - m (t + k)| ≤ (L + 1) * C₀ * Real.exp (-c * (((t + k : ℕ) : ℝ) - s)) :=
          hm_step (t + k) (hst.trans (Nat.le_add_right t k))
        _ = M_tail * r ^ k := by rw [hexp_shift t k]; ring
    have hgeom : HasSum (fun k : ℕ ↦ M_tail * r ^ k) (M_tail * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left M_tail
    have hd_sum : Summable d := Summable.of_norm_bounded hgeom.summable hd_bd
    let lam : ℝ := m t + ∑' k : ℕ, d k
    have hm_shift : Tendsto (fun k : ℕ ↦ m (t + k)) atTop (𝓝 lam) := by
      have hpar := hd_sum.hasSum.tendsto_sum_nat.const_add (m t)
      have htele : ∀ n : ℕ, m t + ∑ k ∈ Finset.range n, d k = m (t + n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp only [d]
          rw [Nat.add_assoc, add_sub_cancel]
      simpa only [htele] using hpar
    have hm_tendsto : Tendsto m atTop (𝓝 lam) :=
      (tendsto_add_atTop_iff_nat t).mp (by simpa only [Nat.add_comm] using hm_shift)
    have hR_shift : Tendsto (fun k : ℕ ↦ R (s + k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun k ↦ C₀ * r ^ k) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · calc
          ‖R (s + k)‖ ≤ C₀ * Real.exp (-c * (((s + k : ℕ) : ℝ) - s)) :=
            hR_bd (s + k) (Nat.le_add_right s k)
          _ = C₀ * r ^ k := by
            rw [hexp_shift s k, sub_self, mul_zero, Real.exp_zero, one_mul]
      · simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul C₀
    have hR_tendsto : Tendsto R atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat s).mp (by simpa only [Nat.add_comm] using hR_shift)
    have hY_tendsto : Tendsto Y atTop (𝓝 (lam • (1 : ι → ℝ))) := by
      have hcomb := (hm_tendsto.smul_const (1 : ι → ℝ)).add hR_tendsto
      have hY_eq : (fun u ↦ m u • (1 : ι → ℝ) + R u) = Y :=
        funext fun u ↦ (eq_vecMean_smul_add_disagreementPart (Y u)).symm
      rwa [hY_eq, add_zero] at hcomb
    have hnu_eq : limitRowWeight B s j = lam := by
      rw [limitRowWeight_apply, hY_tendsto.limUnder_eq, vecMean_smul, vecMean_one, mul_one]
    have htail_le : |m t - limitRowWeight B s j| ≤
        (L + 1) * C₀ * (1 - r)⁻¹ * Real.exp (-c * ((t : ℝ) - s)) := by
      rw [hnu_eq, abs_sub_comm]
      have hsub : lam - m t = ∑' k : ℕ, d k := add_sub_cancel_left (m t) (∑' k : ℕ, d k)
      rw [hsub, ← Real.norm_eq_abs]
      calc
        ‖∑' k : ℕ, d k‖ ≤ ∑' k : ℕ, ‖d k‖ := norm_tsum_le_tsum_norm hd_sum.norm
        _ ≤ ∑' k : ℕ, M_tail * r ^ k := hd_sum.norm.tsum_le_tsum hd_bd hgeom.summable
        _ = M_tail * (1 - r)⁻¹ := hgeom.tsum_eq
        _ = (L + 1) * C₀ * (1 - r)⁻¹ * Real.exp (-c * ((t : ℝ) - s)) := by
          dsimp only [M_tail]; ring
    have hY_entry : Y t i = backwardProd B t s i j := by
      dsimp only [Y]
      rw [mulVec, dotProduct_single_one]
    have hsplit : (backwardProd B t s - limitBackwardMatrix B s) i j =
        (m t - limitRowWeight B s j) + R t i := by
      rw [Matrix.sub_apply, limitBackwardMatrix_apply, ← hY_entry]
      have hYt := congrFun (eq_vecMean_smul_add_disagreementPart (Y t)) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hYt
      dsimp only [m, R]
      linarith
    rw [hsplit]
    calc
      |(m t - limitRowWeight B s j) + R t i|
          ≤ |m t - limitRowWeight B s j| + |R t i| := abs_add_le _ _
      _ ≤ |m t - limitRowWeight B s j| + ‖R t‖ :=
        add_le_add le_rfl (norm_le_pi_norm (R t) i)
      _ ≤ (L + 1) * C₀ * (1 - r)⁻¹ * Real.exp (-c * ((t : ℝ) - s)) +
            C₀ * Real.exp (-c * ((t : ℝ) - s)) := add_le_add htail_le (hR_bd t hst)
      _ = C₁ * Real.exp (-c * ((t : ℝ) - s)) := by dsimp only [C₁]; ring
  calc
    ‖backwardProd B t s - limitBackwardMatrix B s‖
        ≤ (Fintype.card ι : ℝ) * (C₁ * Real.exp (-c * ((t : ℝ) - s))) :=
      linfty_opNorm_le_card_mul_of_entry_le _
        (mul_nonneg hC₁_pos.le (Real.exp_nonneg _)) hentry
    _ = (Fintype.card ι : ℝ) * C₁ * Real.exp (-c * ((t : ℝ) - s)) := by ring

/-- Pointwise-in-`s` convergence `backwardProd B t s → limitBackwardMatrix B s` as `t → ∞` for each
`s ≥ 1`. -/
theorem tendsto_backwardProd_limitBackwardMatrix {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun t ↦ backwardProd B t s) atTop (𝓝 (limitBackwardMatrix B s)) := by
  obtain ⟨C, _, c, hc, hbd⟩ := exists_norm_backwardProd_sub_limitBackwardMatrix_le hB1 hA hL
  let r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hentry : ∀ i j : ι,
      Tendsto (fun t ↦ backwardProd B t s i j) atTop (𝓝 (limitBackwardMatrix B s i j)) := by
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat s]
    refine squeeze_zero (g := fun k ↦ C * r ^ k) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · calc
        ‖backwardProd B (k + s) s i j - limitBackwardMatrix B s i j‖
            = ‖(backwardProd B (k + s) s - limitBackwardMatrix B s) i j‖ := rfl
        _ ≤ ‖backwardProd B (k + s) s - limitBackwardMatrix B s‖ :=
          Matrix.norm_apply_le_linfty_opNorm _ i j
        _ ≤ C * Real.exp (-c * (((k + s : ℕ) : ℝ) - s)) :=
          hbd s (k + s) hs (Nat.le_add_left s k)
        _ = C * r ^ k := by
          have hlin : -c * (((k + s : ℕ) : ℝ) - s) = (k : ℝ) * (-c) := by push_cast; ring
          rw [hlin, Real.exp_nat_mul]
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul C
  have hpi : Tendsto (fun t : ℕ ↦ fun i j : ι ↦ backwardProd B t s i j) atTop
      (𝓝 fun i j : ι ↦ limitBackwardMatrix B s i j) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  have hcont : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (hcont.tendsto _).comp hpi

/-- For each `s ≥ 1`, the limiting row-weight vector `limitRowWeight B s` has coordinate sum `1`. -/
theorem sum_limitRowWeight_eq_one {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    ∑ j : ι, limitRowWeight B s j = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconv := tendsto_backwardProd_limitBackwardMatrix hB1 hA hL hs
  have hentry : ∀ j : ι,
      Tendsto (fun t ↦ backwardProd B t s i₀ j) atTop (𝓝 (limitRowWeight B s j)) := fun j ↦
    ((continuous_id.matrix_elem i₀ j).tendsto (limitBackwardMatrix B s)).comp hconv
  have hsum_tendsto :
      Tendsto (fun t ↦ ∑ j : ι, backwardProd B t s i₀ j) atTop
        (𝓝 (∑ j : ι, limitRowWeight B s j)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ hentry j
  have hev : (fun t ↦ ∑ j : ι, backwardProd B t s i₀ j) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop s] with t hst
    have h1 := congrFun (backwardProd_mulVec_one (B := B) (t := t) (s := s)
      (fun u hsu _ ↦ hB1 u (hs.trans hsu))) i₀
    simpa [mulVec, dotProduct] using h1
  exact tendsto_nhds_unique hsum_tendsto (tendsto_const_nhds.congr' hev.symm)

/-- Dot-product normalization `limitRowWeight B s ⬝ᵥ 1 = 1` for `s ≥ 1`. -/
theorem limitRowWeight_dotProduct_one {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    limitRowWeight B s ⬝ᵥ (1 : ι → ℝ) = 1 := by
  rw [dotProduct_one]; exact sum_limitRowWeight_eq_one hB1 hA hL hs

/-- The rank-one limiting matrix `limitBackwardMatrix B s` fixes the all-ones vector for `s ≥ 1`. -/
theorem limitBackwardMatrix_mulVec_one {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    limitBackwardMatrix B s *ᵥ 1 = 1 := by
  ext i; simp [mulVec, dotProduct, sum_limitRowWeight_eq_one hB1 hA hL hs]

/-- Uniqueness of the limiting row-weight vector: if `backwardProd B t s → Matrix.replicateRow ι ν'`
for `s ≥ 1`, then `ν' = limitRowWeight B s`. -/
theorem eq_limitRowWeight_of_tendsto {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) {ν' : ι → ℝ}
    (h : Tendsto (fun t ↦ backwardProd B t s) atTop (𝓝 (Matrix.replicateRow ι ν'))) :
    ν' = limitRowWeight B s := by
  have heq := tendsto_nhds_unique h (tendsto_backwardProd_limitBackwardMatrix hB1 hA hL hs)
  rw [limitBackwardMatrix_def] at heq; exact Matrix.replicateRow_injective heq

/-- Backward consistency `limitBackwardMatrix B s = limitBackwardMatrix B (s + 1) * B s`. -/
theorem limitBackwardMatrix_eq_mul {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    limitBackwardMatrix B s = limitBackwardMatrix B (s + 1) * B s := by
  have h1 := tendsto_backwardProd_limitBackwardMatrix hB1 hA hL hs
  have h2 := tendsto_backwardProd_limitBackwardMatrix hB1 hA hL (Nat.le_succ_of_le hs)
  have hmul : Tendsto (fun t ↦ backwardProd B t (s + 1) * B s) atTop
      (𝓝 (limitBackwardMatrix B (s + 1) * B s)) :=
    ((continuous_id.matrix_mul continuous_const).tendsto (limitBackwardMatrix B (s + 1))).comp h2
  have hev : (fun t ↦ backwardProd B t (s + 1) * B s) =ᶠ[atTop] fun t ↦ backwardProd B t s := by
    filter_upwards [eventually_ge_atTop s] with t hst; exact (backwardProd_mul_right B hst).symm
  exact tendsto_nhds_unique h1 (hmul.congr' hev)

/-- Row-weight consistency `limitRowWeight B s = limitRowWeight B (s + 1) ᵥ* B s` for `s ≥ 1`. -/
theorem limitRowWeight_eq_vecMul {B : ℕ → Matrix ι ι ℝ}
    (hB1 : ∀ t ≥ 1, B t *ᵥ 1 = 1) (hA : HasUniformDobrushinSum B)
    (hL : HasBoundedSystemNorm B) {s : ℕ} (hs : 1 ≤ s) :
    limitRowWeight B s = limitRowWeight B (s + 1) ᵥ* B s := by
  have hmat := limitBackwardMatrix_eq_mul hB1 hA hL hs
  rw [limitBackwardMatrix_def, limitBackwardMatrix_def, ← Matrix.replicateRow_vecMul] at hmat
  exact Matrix.replicateRow_injective hmat

end RankOneLimit

/-! ### 3. Pairwise Dobrushin geometry and dynamic agreement classes -/

section PairwiseDobrushin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairwise Dobrushin distance `Θ_{i, j}(t, s)` between rows `i` and `j` of the backward product
`backwardProd B t s`. -/
noncomputable def pairwiseDobrushin (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) : ℝ :=
  ProbabilityTheory.tvDistVec (backwardProd B t s i) (backwardProd B t s j)

theorem pairwiseDobrushin_def (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    pairwiseDobrushin B t s i j =
      ProbabilityTheory.tvDistVec (backwardProd B t s i) (backwardProd B t s j) := rfl

/-- Explicit half-`ℓ¹` row-difference formula for `pairwiseDobrushin`. -/
theorem pairwiseDobrushin_eq_half_sum_abs (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    pairwiseDobrushin B t s i j =
      (1 / 2 : ℝ) * ∑ k : ι, |backwardProd B t s i k - backwardProd B t s j k| :=
  ProbabilityTheory.tvDistVec_apply _ _

/-- The pairwise Dobrushin distance is nonnegative. -/
theorem pairwiseDobrushin_nonneg (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    0 ≤ pairwiseDobrushin B t s i j :=
  ProbabilityTheory.tvDistVec_nonneg _ _

@[simp, grind =]
theorem pairwiseDobrushin_self (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i : ι) :
    pairwiseDobrushin B t s i i = 0 :=
  ProbabilityTheory.tvDistVec_self _

/-- Symmetry of `pairwiseDobrushin` in its row indices. -/
theorem pairwiseDobrushin_comm (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    pairwiseDobrushin B t s i j = pairwiseDobrushin B t s j i :=
  ProbabilityTheory.tvDistVec_comm _ _

/-- Triangle inequality for `pairwiseDobrushin` across row indices. -/
theorem pairwiseDobrushin_triangle (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i k j : ι) :
    pairwiseDobrushin B t s i j ≤ pairwiseDobrushin B t s i k + pairwiseDobrushin B t s k j :=
  ProbabilityTheory.tvDistVec_triangle _ _ _

end PairwiseDobrushin

section PairwiseDobrushinNonempty

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Every pairwise Dobrushin distance is bounded above by the global row-TV Dobrushin coefficient
of `backwardProd B t s`. -/
theorem pairwiseDobrushin_le_rowTvDobrushin (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) (i j : ι) :
    pairwiseDobrushin B t s i j ≤ rowTvDobrushin (backwardProd B t s) :=
  tvDistVec_row_le_rowTvDobrushin (backwardProd B t s) i j

/-- Taking the maximum of `pairwiseDobrushin B t s` over all row pairs recovers
`rowTvDobrushin (backwardProd B t s)`. -/
theorem sup'_pairwiseDobrushin_eq_rowTvDobrushin (B : ℕ → Matrix ι ι ℝ) (t s : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ pairwiseDobrushin B t s p.1 p.2) =
      rowTvDobrushin (backwardProd B t s) := by
  rw [rowTvDobrushin_def]; rfl

/-- Pairwise Dobrushin distance is bounded above by `dobProd B t s` whenever every factor `B u`
with `s ≤ u ≤ t` has constant row sums. -/
theorem pairwiseDobrushin_le_dobProd {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hB : ∀ u : ℕ, s ≤ u → u ≤ t → HasConstRowSum (B u)) (i j : ι) :
    pairwiseDobrushin B t s i j ≤ dobProd B t s := by
  by_cases hst : s ≤ t
  · exact (pairwiseDobrushin_le_rowTvDobrushin B t s i j).trans
      (rowTvDobrushin_backwardProd_le_dobProd hB hst)
  · rw [pairwiseDobrushin_def, backwardProd_of_lt B (lt_of_not_ge hst),
      dobProd_of_lt B (lt_of_not_ge hst)]
    exact (tvDistVec_row_le_rowTvDobrushin (1 : Matrix ι ι ℝ) i j).trans
      (rowTvDobrushin_le_one_of_mem_rowStochastic (Submonoid.one_mem _))

/-- Pairwise contraction inequality: if `backwardProd B t s` has constant row sums, then
`|(backwardProd B t s *ᵥ x) i - (backwardProd B t s *ᵥ x) j| ≤
  pairwiseDobrushin B t s i j * spanSeminorm x`. -/
theorem abs_backwardProd_mulVec_sub_le_pairwiseDobrushin {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hQ : HasConstRowSum (backwardProd B t s)) (x : ι → ℝ) (i j : ι) :
    |(backwardProd B t s *ᵥ x) i - (backwardProd B t s *ᵥ x) j| ≤
      pairwiseDobrushin B t s i j * spanSeminorm x := by
  set Q := backwardProd B t s
  obtain ⟨c, hc⟩ := hasConstRowSum_iff.mp hQ
  set xmax := Finset.univ.sup' Finset.univ_nonempty x
  set xmin := Finset.univ.inf' Finset.univ_nonempty x
  let mid : ℝ := (xmin + xmax) / 2
  let z : ι → ℝ := fun k ↦ x k - mid
  have hz : ∀ k : ι, |z k| ≤ (1 / 2 : ℝ) * spanSeminorm x := fun k ↦ by
    have hk_le : x k ≤ xmax := Finset.le_sup' x (Finset.mem_univ k)
    have hk_ge : xmin ≤ x k := Finset.inf'_le x (Finset.mem_univ k)
    rw [spanSeminorm_def]
    change |x k - (xmin + xmax) / 2| ≤ (1 / 2 : ℝ) * (xmax - xmin)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdiff : (Q *ᵥ x) i - (Q *ᵥ x) j = ∑ k : ι, (Q i k - Q j k) * z k := by
    calc
      (Q *ᵥ x) i - (Q *ᵥ x) j = ∑ k : ι, (Q i k - Q j k) * x k := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      _ = ∑ k : ι, ((Q i k - Q j k) * mid + (Q i k - Q j k) * z k) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; ring
      _ = (∑ k : ι, Q i k - ∑ k : ι, Q j k) * mid + ∑ k : ι, (Q i k - Q j k) * z k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ k : ι, (Q i k - Q j k) * z k := by
        rw [hc i, hc j, sub_self, zero_mul, zero_add]
  rw [hdiff]
  calc
    |∑ k : ι, (Q i k - Q j k) * z k|
        ≤ ∑ k : ι, |(Q i k - Q j k) * z k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : ι, |Q i k - Q j k| * ((1 / 2 : ℝ) * spanSeminorm x) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz k) (abs_nonneg _)
    _ = pairwiseDobrushin B t s i j * spanSeminorm x := by
      rw [← Finset.sum_mul, pairwiseDobrushin_eq_half_sum_abs]; ring

/-- Boundedness above of the pairwise coordinate differences over the oscillation unit ball when
`backwardProd B t s` has constant row sums. -/
theorem bddAbove_image_abs_backwardProd_mulVec_sub {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hQ : HasConstRowSum (backwardProd B t s)) (i j : ι) :
    BddAbove ((fun x : ι → ℝ ↦
      |(backwardProd B t s *ᵥ x) i - (backwardProd B t s *ᵥ x) j|) ''
        {x : ι → ℝ | spanSeminorm x ≤ 1}) := by
  refine ⟨pairwiseDobrushin B t s i j, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_backwardProd_mulVec_sub_le_pairwiseDobrushin hQ x i j).trans
    ((mul_le_mul_of_nonneg_left hx (pairwiseDobrushin_nonneg B t s i j)).trans_eq (mul_one _))

/-- Variational `sSup` identity for `pairwiseDobrushin B t s i j` over `{x | spanSeminorm x ≤ 1}`
when `backwardProd B t s` has constant row sums. -/
theorem pairwiseDobrushin_eq_sSup {B : ℕ → Matrix ι ι ℝ} {t s : ℕ}
    (hQ : HasConstRowSum (backwardProd B t s)) (i j : ι) :
    pairwiseDobrushin B t s i j =
      sSup ((fun x : ι → ℝ ↦
        |(backwardProd B t s *ᵥ x) i - (backwardProd B t s *ᵥ x) j|) ''
          {x : ι → ℝ | spanSeminorm x ≤ 1}) := by
  set Q := backwardProd B t s
  refine le_antisymm ?_ ?_
  · let y : ι → ℝ := fun k ↦ if Q j k ≤ Q i k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hy : y ∈ {x : ι → ℝ | spanSeminorm x ≤ 1} := by
      change spanSeminorm y ≤ 1
      rw [spanSeminorm_le_iff]
      intro a b
      have ha : y a ≤ 1 / 2 := by dsimp [y]; split_ifs <;> norm_num
      have hb : -(1 / 2 : ℝ) ≤ y b := by dsimp [y]; split_ifs <;> norm_num
      linarith
    have hval : |(Q *ᵥ y) i - (Q *ᵥ y) j| = pairwiseDobrushin B t s i j := by
      have hraw : (Q *ᵥ y) i - (Q *ᵥ y) j = pairwiseDobrushin B t s i j := by
        rw [pairwiseDobrushin_eq_half_sum_abs]
        calc
          (Q *ᵥ y) i - (Q *ᵥ y) j = ∑ k : ι, (Q i k - Q j k) * y k := by
            simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
          _ = ∑ k : ι, (1 / 2 : ℝ) * |Q i k - Q j k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [y]; split_ifs with hle
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
            · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
          _ = (1 / 2 : ℝ) * ∑ k : ι, |Q i k - Q j k| := (Finset.mul_sum _ _ _).symm
      rw [hraw, abs_of_nonneg (pairwiseDobrushin_nonneg B t s i j)]
    exact hval ▸ le_csSup (bddAbove_image_abs_backwardProd_mulVec_sub hQ i j) ⟨y, hy, rfl⟩
  · have hne : ({x : ι → ℝ | spanSeminorm x ≤ 1}).Nonempty := ⟨0, by simp⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (abs_backwardProd_mulVec_sub_le_pairwiseDobrushin hQ x i j).trans
      ((mul_le_mul_of_nonneg_left hx (pairwiseDobrushin_nonneg B t s i j)).trans_eq (mul_one _))

end PairwiseDobrushinNonempty

section DynamicAgreeClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dynamic agreement relation `i ~_s j` at initial time `s`: `pairwiseDobrushin B t s i j → 0` as
`t → ∞`. -/
def dynamicAgreeRel (B : ℕ → Matrix ι ι ℝ) (s : ℕ) (i j : ι) : Prop :=
  Tendsto (fun t ↦ pairwiseDobrushin B t s i j) atTop (𝓝 0)

theorem dynamicAgreeRel_def (B : ℕ → Matrix ι ι ℝ) (s : ℕ) (i j : ι) :
    dynamicAgreeRel B s i j = Tendsto (fun t ↦ pairwiseDobrushin B t s i j) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem dynamicAgreeRel_iff {B : ℕ → Matrix ι ι ℝ} {s : ℕ} {i j : ι} :
    dynamicAgreeRel B s i j ↔ Tendsto (fun t ↦ pairwiseDobrushin B t s i j) atTop (𝓝 0) := Iff.rfl

/-- For every initial time `s`, `dynamicAgreeRel B s` is an equivalence relation on `ι`. -/
theorem equivalence_dynamicAgreeRel (B : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    Equivalence (dynamicAgreeRel B s) where
  refl i := by simp [dynamicAgreeRel_iff]
  symm {i j} h := by
    rw [dynamicAgreeRel_iff] at h ⊢
    simpa only [pairwiseDobrushin_comm B _ s j i] using h
  trans {i k j} hik hkj := by
    rw [dynamicAgreeRel_iff] at hik hkj ⊢
    have hsum : Tendsto (fun t ↦ pairwiseDobrushin B t s i k + pairwiseDobrushin B t s k j)
        atTop (𝓝 0) := by
      simpa only [add_zero] using hik.add hkj
    exact squeeze_zero (fun t ↦ pairwiseDobrushin_nonneg B t s i j)
      (fun t ↦ pairwiseDobrushin_triangle B t s i k j) hsum

/-- Setoid of dynamically generated agreement classes on `ι` at initial time `s`. -/
def dynamicAgreeSetoid (B : ℕ → Matrix ι ι ℝ) (s : ℕ) : Setoid ι :=
  ⟨dynamicAgreeRel B s, equivalence_dynamicAgreeRel B s⟩

theorem dynamicAgreeSetoid_def (B : ℕ → Matrix ι ι ℝ) (s : ℕ) :
    dynamicAgreeSetoid B s = ⟨dynamicAgreeRel B s, equivalence_dynamicAgreeRel B s⟩ := rfl

@[simp]
theorem dynamicAgreeSetoid_r {B : ℕ → Matrix ι ι ℝ} {s : ℕ} {i j : ι} :
    (dynamicAgreeSetoid B s).r i j ↔ dynamicAgreeRel B s i j := Iff.rfl

end DynamicAgreeClasses

section DynamicAgreeEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Two agents belong to the same dynamic agreement class at initial time `s` if and only if their
states along the homogeneous linear dynamics initialized at time `s` asymptotically agree for every
initial vector `x : ι → ℝ`. -/
theorem dynamicAgreeRel_iff_forall_tendsto_sub {B : ℕ → Matrix ι ι ℝ} {s : ℕ}
    (hB : ∀ u ≥ s, HasConstRowSum (B u)) (i j : ι) :
    dynamicAgreeRel B s i j ↔
      ∀ x : ι → ℝ, Tendsto
        (fun t ↦ (backwardProd B t s *ᵥ x) i - (backwardProd B t s *ᵥ x) j) atTop (𝓝 0) := by
  rw [dynamicAgreeRel_iff]
  refine ⟨fun h x ↦ ?_, fun hx ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul : Tendsto (fun t ↦ pairwiseDobrushin B t s i j * spanSeminorm x) atTop (𝓝 0) := by
      simpa only [zero_mul] using h.mul_const (spanSeminorm x)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hmul
    rw [Real.norm_eq_abs]
    exact abs_backwardProd_mulVec_sub_le_pairwiseDobrushin
      (hasConstRowSum_backwardProd fun u hsu _ ↦ hB u hsu) x i j
  · have hentry : ∀ k : ι,
        Tendsto (fun t ↦ |backwardProd B t s i k - backwardProd B t s j k|) atTop (𝓝 0) := by
      intro k
      have hk := hx (Pi.single k 1)
      have hval : (fun t ↦ (backwardProd B t s *ᵥ Pi.single k 1) i -
          (backwardProd B t s *ᵥ Pi.single k 1) j) =
          fun t ↦ backwardProd B t s i k - backwardProd B t s j k := by
        ext t
        simp [mulVec]
      rw [hval] at hk
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hk
    have hsum : Tendsto (fun t ↦ ∑ k : ι, |backwardProd B t s i k - backwardProd B t s j k|)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦ hentry k
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    simpa only [← pairwiseDobrushin_eq_half_sum_abs, mul_zero] using hhalf

/-- Pairwise disagreement bound along the perturbed averaging-learning recursion in terms of
`pairwiseDobrushin`, `spanSeminorm X₀`, and perturbation norms `‖γ ℓ‖`. -/
theorem abs_averagingLearningSeq_sub_le_pairwiseDobrushin
    {B E : ℕ → Matrix ι ι ℝ} {K : ℝ} {t : ℕ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hK0 : 0 ≤ K)
    (hE : ∀ ℓ ∈ Finset.Icc 1 t, ‖E ℓ‖ ≤ K)
    (X₀ : ι → ℝ) (γ : ℕ → ι → ℝ) (i j : ι) :
    |averagingLearningSeq B E X₀ γ t i - averagingLearningSeq B E X₀ γ t j| ≤
      pairwiseDobrushin B t 1 i j * spanSeminorm X₀ +
        2 * K * ∑ ℓ ∈ Finset.Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j * ‖γ ℓ‖ := by
  have hsplit : averagingLearningSeq B E X₀ γ t i - averagingLearningSeq B E X₀ γ t j =
      ((backwardProd B t 1 *ᵥ X₀) i - (backwardProd B t 1 *ᵥ X₀) j) +
        ∑ ℓ ∈ Finset.Icc 1 t,
          ((backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) i -
            (backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) j) := by
    rw [averagingLearningSeq_eq_backwardProd_add_sum]
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  calc
    |((backwardProd B t 1 *ᵥ X₀) i - (backwardProd B t 1 *ᵥ X₀) j) +
        ∑ ℓ ∈ Finset.Icc 1 t,
          ((backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) i -
            (backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) j)|
        ≤ |(backwardProd B t 1 *ᵥ X₀) i - (backwardProd B t 1 *ᵥ X₀) j| +
            |∑ ℓ ∈ Finset.Icc 1 t,
              ((backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) i -
                (backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) j)| := abs_add_le _ _
    _ ≤ pairwiseDobrushin B t 1 i j * spanSeminorm X₀ +
          ∑ ℓ ∈ Finset.Icc 1 t,
            |(backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) i -
              (backwardProd B t (ℓ + 1) *ᵥ (E ℓ *ᵥ γ ℓ)) j| :=
      add_le_add
        (abs_backwardProd_mulVec_sub_le_pairwiseDobrushin
          (hasConstRowSum_backwardProd fun u hu _ ↦ hB u hu) X₀ i j)
        (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ pairwiseDobrushin B t 1 i j * spanSeminorm X₀ +
          ∑ ℓ ∈ Finset.Icc 1 t,
            pairwiseDobrushin B t (ℓ + 1) i j * (2 * (K * ‖γ ℓ‖)) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
      have hQℓ : HasConstRowSum (backwardProd B t (ℓ + 1)) :=
        hasConstRowSum_backwardProd fun u hu _ ↦
          hB u ((Finset.mem_Icc.mp hℓ).1.trans (Nat.le_succ ℓ |>.trans hu))
      have hosc : spanSeminorm (E ℓ *ᵥ γ ℓ) ≤ 2 * (K * ‖γ ℓ‖) := by
        calc
          spanSeminorm (E ℓ *ᵥ γ ℓ) ≤ 2 * ‖E ℓ *ᵥ γ ℓ‖ := spanSeminorm_le_two_mul_norm _
          _ ≤ 2 * (‖E ℓ‖ * ‖γ ℓ‖) :=
            mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) zero_le_two
          _ ≤ 2 * (K * ‖γ ℓ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hE ℓ hℓ) le_rfl (norm_nonneg _) hK0)
              zero_le_two
      exact (abs_backwardProd_mulVec_sub_le_pairwiseDobrushin hQℓ (E ℓ *ᵥ γ ℓ) i j).trans
        (mul_le_mul_of_nonneg_left hosc (pairwiseDobrushin_nonneg B t (ℓ + 1) i j))
    _ = pairwiseDobrushin B t 1 i j * spanSeminorm X₀ +
          2 * K * ∑ ℓ ∈ Finset.Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j * ‖γ ℓ‖ := by
      rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Under `HasUniformDobrushinSum B`, the pairwise sums
`∑ ℓ ∈ Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j` are uniformly bounded above over `t ≥ 1`. -/
theorem bddAbove_sum_pairwiseDobrushin {B : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B) (i j : ι) :
    BddAbove ((Set.Ici 1).image fun t ↦
      ∑ ℓ ∈ Finset.Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j) := by
  obtain ⟨A, _, hAsum⟩ := hasUniformDobrushinSum_iff.mp hA
  refine ⟨A + 1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; change 1 ≤ t at ht
  have hterm : ∑ ℓ ∈ Finset.Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j ≤
      ∑ ℓ ∈ Finset.Icc 1 t, dobProd B t (ℓ + 1) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ pairwiseDobrushin_le_dobProd
      (fun u hu _ ↦ hB u ((Finset.mem_Icc.mp hℓ).1.trans (Nat.le_succ ℓ |>.trans hu))) i j
  have hicc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
  have hshift : ∑ ℓ ∈ Finset.Icc 1 (t - 1), dobProd B t (ℓ + 1) =
      ∑ k ∈ Finset.Icc 2 t, dobProd B t k := by
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    · intro ℓ₁ _ ℓ₂ _ h; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsub : Finset.Icc 2 t ⊆ Finset.Icc 1 t := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk ⊢; omega
  have h2t_le : ∑ k ∈ Finset.Icc 2 t, dobProd B t k ≤ ∑ k ∈ Finset.Icc 1 t, dobProd B t k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ dobProd_nonneg B t k
  calc
    ∑ ℓ ∈ Finset.Icc 1 t, pairwiseDobrushin B t (ℓ + 1) i j
        ≤ ∑ ℓ ∈ Finset.Icc 1 t, dobProd B t (ℓ + 1) := hterm
    _ = dobProd B t (t + 1) + ∑ ℓ ∈ Finset.Icc 1 (t - 1), dobProd B t (ℓ + 1) := by
      rw [hicc, Finset.sum_insert hmem]
    _ = 1 + ∑ k ∈ Finset.Icc 2 t, dobProd B t k := by
      rw [dobProd_of_lt B (Nat.lt_succ_self t), hshift]
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 t, dobProd B t k := add_le_add le_rfl h2t_le
    _ ≤ A + 1 := by linarith [hAsum t ht]

/-- Uniform exponential decay of `pairwiseDobrushin B t s i j` across all `1 ≤ s ≤ t` and all row
pairs `i, j` under `HasUniformDobrushinSum B`. -/
theorem exists_pairwiseDobrushin_le_exp_neg {B : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B) :
    ∃ C > 0, ∃ c > 0, ∀ s t : ℕ, 1 ≤ s → s ≤ t → ∀ i j : ι,
      pairwiseDobrushin B t s i j ≤ C * Real.exp (-c * ((t : ℝ) - s)) := by
  obtain ⟨C, hC, c, hc, hdecay⟩ := exists_dobProd_le_exp_neg hA
  refine ⟨C, hC, c, hc, fun s t hs1 hst i j ↦ ?_⟩
  exact (pairwiseDobrushin_le_dobProd (fun u hsu _ ↦ hB u (hs1.trans hsu)) i j).trans
    (hdecay s t hs1 hst)

/-- Under `HasUniformDobrushinSum B`, every pair of agents `i, j` satisfies
`dynamicAgreeRel B s i j` for every initial time `s ≥ 1`. -/
theorem dynamicAgreeRel_of_hasUniformDobrushinSum {B : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    {s : ℕ} (hs : 1 ≤ s) (i j : ι) :
    dynamicAgreeRel B s i j := by
  obtain ⟨C, _, c, hc, hbd⟩ := exists_pairwiseDobrushin_le_exp_neg hB hA
  rw [dynamicAgreeRel_iff, ← tendsto_add_atTop_iff_nat s]
  let r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine squeeze_zero (g := fun k ↦ C * r ^ k)
    (fun k ↦ pairwiseDobrushin_nonneg B (k + s) s i j) (fun k ↦ ?_) ?_
  · calc
      pairwiseDobrushin B (k + s) s i j
          ≤ C * Real.exp (-c * (((k + s : ℕ) : ℝ) - s)) :=
        hbd s (k + s) hs (Nat.le_add_left s k) i j
      _ = C * r ^ k := by
        have hlin : -c * (((k + s : ℕ) : ℝ) - s) = (k : ℝ) * (-c) := by push_cast; ring
        rw [hlin, Real.exp_nat_mul]
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul C

/-- Under `HasUniformDobrushinSum B`, all dynamically generated agreement classes at initial time
`s ≥ 1` collapse into a single equivalence class (`Subsingleton` quotient). -/
theorem subsingleton_quotient_dynamicAgreeSetoid {B : ℕ → Matrix ι ι ℝ}
    (hB : ∀ u ≥ 1, HasConstRowSum (B u)) (hA : HasUniformDobrushinSum B)
    {s : ℕ} (hs : 1 ≤ s) :
    Subsingleton (Quotient (dynamicAgreeSetoid B s)) :=
  ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun i j ↦
    Quotient.sound (dynamicAgreeRel_of_hasUniformDobrushinSum hB hA hs i j)⟩

end DynamicAgreeEstimates

end Papers.arxiv_2607_18690
