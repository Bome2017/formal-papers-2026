module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding: Placement and Coding Schemes

Formalizes the distributed gradient descent (DGD), gradient coding (GC), and pipelined gradient
coding (PGC) placement, encoding, and decoding constructions for both fractional repetition (FR)
and cyclic repetition (CR) from `arXiv:2607.20739v1` (Sections III, IV-A, V-A, and V-B).

## Main declarations

* `Papers.arxiv_2607_20739.empiricalObjective`,
  `Papers.arxiv_2607_20739.hasFDerivAt_empiricalObjective`,
  `Papers.arxiv_2607_20739.gdStep`, `Papers.arxiv_2607_20739.dgdGrad`,
  `Papers.arxiv_2607_20739.hasFDerivAt_avg_eq_dgdGrad`,
  `Papers.arxiv_2607_20739.gcPartCount`: empirical risk objective, gradient descent parameter
  update, distributed gradient descent aggregation with Fréchet gradient bridges, and gradient
  coding partition replication count `c = s + 1`.
* `Papers.arxiv_2607_20739.frGroup`, `Papers.arxiv_2607_20739.frPartitionIdx`,
  `Papers.arxiv_2607_20739.gcFrWorkerGrad`,
  `Papers.arxiv_2607_20739.exists_nonStraggler_in_frGroup`,
  `Papers.arxiv_2607_20739.gcFrGroupSum_eq_full_sum`,
  `Papers.arxiv_2607_20739.gcFr_exists_exact_recovery`,
  `Papers.arxiv_2607_20739.fig2a_gcFr_exact_recovery`: fractional repetition placement,
  per-group pigeonhole straggler tolerance for up to `s = c - 1` stragglers, exact gradient
  recovery, and wired exact recovery for Figure 2a (`n = 4, s = 1, c = 2`).
* `Papers.arxiv_2607_20739.crPartitionIdx`, `Papers.arxiv_2607_20739.gcCrWorkerGrad`,
  `Papers.arxiv_2607_20739.gcCrDecode`, `Papers.arxiv_2607_20739.gcCrEffCoeff`,
  `Papers.arxiv_2607_20739.fig2bCoeff`,
  `Papers.arxiv_2607_20739.fig2b_gcCr_exact_recovery`,
  `Papers.arxiv_2607_20739.naivePgcCrWorkerGrad`,
  `Papers.arxiv_2607_20739.fig5_naivePgcCr_decode`: cyclic repetition placement, general
  linear decoder, wired exact recovery for Figure 2b (`n = 4, c = 2`), and staleness amplification
  in the naive pipelined cyclic repetition example of Figure 5.
* `Papers.arxiv_2607_20739.pgcSlot_zero_eq`,
  `Papers.arxiv_2607_20739.pgcFrWorkerGrad`, `Papers.arxiv_2607_20739.pgcFrEvalStep`,
  `Papers.arxiv_2607_20739.pgcFrEvalStep_zero`, `Papers.arxiv_2607_20739.pgcFrEvalStep_fresh`,
  `Papers.arxiv_2607_20739.pgcFrWorkerGrad_zero_step`,
  `Papers.arxiv_2607_20739.pgcFrEstimator`,
  `Papers.arxiv_2607_20739.pgcFrDecode_eq_pgcFrEstimator`,
  `Papers.arxiv_2607_20739.pgcFrDecode_zero_step_eq_dgdGrad`,
  `Papers.arxiv_2607_20739.pgcFr_exists_decode_eq_estimator`: pipelined gradient coding under
  fractional repetition (PGC-FR) using signed integer modulo wrap-around (`Int.emod`) across all
  steps `t : ℕ`, evaluation timestamp map `s(t, i)`, fresh-slot and `t = 0` warmup identities,
  and group decoding identity.
* `Papers.arxiv_2607_20739.pgcCrMu`, `Papers.arxiv_2607_20739.pgcCrEvalStep_zero`,
  `Papers.arxiv_2607_20739.pgcCrEvalStep_fresh`,
  `Papers.arxiv_2607_20739.pgcCrWorkerGradByHolder`,
  `Papers.arxiv_2607_20739.pgcCrWorkerGradByHolder_zero_step`,
  `Papers.arxiv_2607_20739.pgcCrWorkerGrad`,
  `Papers.arxiv_2607_20739.pgcCrWorkerGrad_zero_step`,
  `Papers.arxiv_2607_20739.pgcCrDecodedGrad`,
  `Papers.arxiv_2607_20739.pgcCrDecodedGradByHolder`,
  `Papers.arxiv_2607_20739.pgcCr_full_worker_sum_eq`,
  `Papers.arxiv_2607_20739.pgcCr_unbiased_over_stragglers`,
  `Papers.arxiv_2607_20739.pgcCr_expected_partitionWeight_eq_one`,
  `Papers.arxiv_2607_20739.pgcCrPartitionCount`,
  `Papers.arxiv_2607_20739.pgcCrPartitionWeight_lt_two`: pipelined gradient coding under cyclic
  repetition (PGC-CR), `t = 0` warmup and fresh-slot identities, full-worker sum identity for all
  `t : ℕ`, exact uniform `Finset.powersetCard` unbiasedness and expected partition weight over
  `(n - s)`-subsets of non-stragglers, and strict per-partition weight bound
  `(1 / μ) |N_k^{(t)}| < 2`.

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section III (, lines 87–125, and Figure 2 ):
  `empiricalObjective`, `hasFDerivAt_empiricalObjective`, `gdStep`, `dgdGrad`,
  `hasFDerivAt_avg_eq_dgdGrad`, `gcPartCount`, `frGroup`, `frPartitionIdx`, `gcFrWorkerGrad`,
  `exists_nonStraggler_in_frGroup`, `gcFrGroupSum_eq_full_sum`, `gcFrDecode_eq_dgdGrad`,
  `gcFr_exists_exact_recovery`, `fig2a_gcFr_exact_recovery`, `crPartitionIdx`, `gcCrWorkerGrad`,
  `gcCrDecode`, `gcCrEffCoeff`, `fig2bCoeff`, `fig2b_gcCr_exact_recovery`.
* Section IV-A (, lines 131–138):
  `pgcSlot_zero_eq`, `pgcFrWorkerGrad`, `pgcFrEvalStep`, `pgcFrEvalStep_zero`,
  `pgcFrEvalStep_mem_Icc`, `pgcFrEvalStep_fresh`, `pgcFrWorkerGrad_eq_sum_evalStep`,
  `pgcFrWorkerGrad_eq_gcFrWorkerGrad_of_current`, `pgcFrWorkerGrad_zero_step`, `pgcFrEstimator`,
  `pgcFrDecode_eq_pgcFrEstimator`, `pgcFrDecode_zero_step_eq_dgdGrad`,
  `pgcFr_exists_decode_eq_estimator`.
* Section V-A (, lines 179–201, and Figure 5 ):
  `naivePgcCrWorkerGrad`, `fig5_naivePgcCr_decode`, `fig5_naivePgcCr_partition1_staleness`.
* Section V-B (lines 202–219, , ):
  `pgcCrMu`, `pgcCrEvalStep`, `pgcCrEvalStep_zero`, `pgcCrEvalStep_fresh`,
  `pgcCrWorkerGradByHolder`, `pgcCrWorkerGradByHolder_zero_step`, `pgcCrWorkerGrad`,
  `pgcCrWorkerGrad_zero_step`, `pgcCrByHolder_full_worker_sum_eq`, `pgcCr_full_worker_sum_eq`,
  `pgcCrAvgGradByHolder`, `pgcCrAvgGrad`, `pgcCrDecodedGradByHolder`, `pgcCrDecodedGrad`,
  `sampleMean`, `sampleMean_unbiased`, `pgcCrByHolder_unbiased_over_stragglers`,
  `pgcCr_unbiased_over_stragglers`, `pgcCrPartitionCount`, `sum_pgcCrPartitionCount_eq`,
  `pgcCrPartitionCount_le_min`, `avg_pgcCrPartitionWeight_eq_one`,
  `pgcCr_expected_partitionWeight_eq_one`, `pgcCrPartitionWeight_nonneg`,
  `pgcCrPartitionWeight_lt_two`.

## Source notes

None in the placement and coding constructions of Sections III, IV-A, V-A, and V-B.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset

/-! ### Section III: Empirical Risk, Gradient Descent Step, DGD, and GC Placement -/

section EmpiricalRisk

variable {E : Type*}

/-- Empirical risk objective `(1 / d) * ∑_{i=0}^{d-1} f_i(β)` over `d` dataset samples. -/
noncomputable def empiricalObjective (d : ℕ) (f : Fin d → E → ℝ) (β : E) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, f i β

theorem empiricalObjective_def (d : ℕ) (f : Fin d → E → ℝ) (β : E) :
    empiricalObjective d f β = (d : ℝ)⁻¹ * ∑ i : Fin d, f i β := by
  rfl

@[simp, grind =]
theorem empiricalObjective_zero (f : Fin 0 → E → ℝ) (β : E) :
    empiricalObjective 0 f β = 0 := by
  simp [empiricalObjective_def]

end EmpiricalRisk

section EmpiricalRiskDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of the empirical risk objective `empiricalObjective d f`: if each sample
loss `f i` has gradient `gradf i` at `β`, then `empiricalObjective d f` has gradient
`(d : ℝ)⁻¹ • ∑ i : Fin d, gradf i` at `β` (`preprint.tex:90`). -/
theorem hasFDerivAt_empiricalObjective {d : ℕ} {f : Fin d → E → ℝ} {gradf : Fin d → E} {β : E}
    (hf : ∀ i : Fin d, HasFDerivAt (f i) (innerSL ℝ (gradf i)) β) :
    HasFDerivAt (empiricalObjective d f)
      (innerSL ℝ ((d : ℝ)⁻¹ • ∑ i : Fin d, gradf i)) β := by
  have hsum :
      HasFDerivAt (fun x ↦ ∑ i : Fin d, f i x) (∑ i : Fin d, innerSL ℝ (gradf i)) β :=
    HasFDerivAt.fun_sum fun i _ ↦ hf i
  have hfun : empiricalObjective d f = fun x ↦ (d : ℝ)⁻¹ • ∑ i : Fin d, f i x := by
    funext x
    rw [empiricalObjective_def, smul_eq_mul]
  have hsmul :
      HasFDerivAt (empiricalObjective d f) ((d : ℝ)⁻¹ • ∑ i : Fin d, innerSL ℝ (gradf i)) β := by
    rw [hfun]
    exact hsum.fun_const_smul (d : ℝ)⁻¹
  have hlin :
      innerSL ℝ ((d : ℝ)⁻¹ • ∑ i : Fin d, gradf i) =
        (d : ℝ)⁻¹ • ∑ i : Fin d, innerSL ℝ (gradf i) := by
    rw [map_smul, map_sum]
  rwa [hlin]

end EmpiricalRiskDeriv

section GDStepAndDGD

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Gradient descent parameter update `β^{(t+1)} = β^{(t)} - η • g^{(t)}`. -/
def gdStep (η : ℝ) (β g : E) : E :=
  β - η • g

theorem gdStep_def (η : ℝ) (β g : E) : gdStep η β g = β - η • g := by
  rfl

@[simp, grind =]
theorem gdStep_zero_lr (β g : E) : gdStep 0 β g = β := by
  simp [gdStep_def]

@[simp, grind =]
theorem gdStep_zero_grad (η : ℝ) (β : E) : gdStep η β 0 = β := by
  simp [gdStep_def]

/-- Distributed gradient descent (DGD) aggregated gradient `(1 / n) • ∑_{i=0}^{n-1} g_i^{(t)}`. -/
noncomputable def dgdGrad (n : ℕ) (g : ℕ → E) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, g i

theorem dgdGrad_def (n : ℕ) (g : ℕ → E) :
    dgdGrad n g = (n : ℝ)⁻¹ • ∑ i ∈ range n, g i := by
  rfl

@[simp, grind =]
theorem dgdGrad_zero (g : ℕ → E) : dgdGrad 0 g = 0 := by
  simp [dgdGrad_def]

end GDStepAndDGD

section DGDDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If each worker partition objective `F_part i` (`i < n`) has gradient `g i` at `β`, then the
averaged objective `(1 / n) ∑_{i=0}^{n-1} F_part i` has gradient `dgdGrad n g` at `β`
(`preprint.tex:90`). -/
theorem hasFDerivAt_avg_eq_dgdGrad {n : ℕ} {F_part : ℕ → E → ℝ} {g : ℕ → E} {β : E}
    (hF : ∀ i ∈ range n, HasFDerivAt (F_part i) (innerSL ℝ (g i)) β) :
    HasFDerivAt (fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, F_part i x)
      (innerSL ℝ (dgdGrad n g)) β := by
  have hsum :
      HasFDerivAt (fun x ↦ ∑ i ∈ range n, F_part i x) (∑ i ∈ range n, innerSL ℝ (g i)) β :=
    HasFDerivAt.fun_sum hF
  have hfun :
      (fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, F_part i x) =
        fun x ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, F_part i x := by
    funext x
    rw [smul_eq_mul]
  have hsmul :
      HasFDerivAt (fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, F_part i x)
        ((n : ℝ)⁻¹ • ∑ i ∈ range n, innerSL ℝ (g i)) β := by
    rw [hfun]
    exact hsum.fun_const_smul (n : ℝ)⁻¹
  have hlin :
      innerSL ℝ (dgdGrad n g) = (n : ℝ)⁻¹ • ∑ i ∈ range n, innerSL ℝ (g i) := by
    rw [dgdGrad_def, map_smul, map_sum]
  rwa [hlin]

end DGDDeriv

/-! ### Fractional Repetition (FR) Placement and Exact Recovery -/

/-- Number of dataset partitions `c = s + 1` assigned to each worker in gradient coding to
tolerate `s` stragglers. -/
def gcPartCount (s : ℕ) : ℕ :=
  s + 1

theorem gcPartCount_def (s : ℕ) : gcPartCount s = s + 1 := by
  rfl

@[simp, grind =]
theorem gcPartCount_zero : gcPartCount 0 = 1 := by
  rfl

theorem gcPartCount_pos (s : ℕ) : 0 < gcPartCount s :=
  Nat.succ_pos s

/-- Group index `j = ⌊i / c⌋` of worker `W_i` under fractional repetition with replication factor
`c`. -/
def frGroup (c i : ℕ) : ℕ :=
  i / c

theorem frGroup_def (c i : ℕ) : frGroup c i = i / c := by
  rfl

/-- Index `j * c + l` (where `j = ⌊i / c⌋`) of the `l`-th dataset partition assigned to worker
`W_i` under fractional repetition. -/
def frPartitionIdx (c i l : ℕ) : ℕ :=
  (i / c) * c + l

theorem frPartitionIdx_def (c i l : ℕ) : frPartitionIdx c i l = (i / c) * c + l := by
  rfl

@[simp, grind =]
theorem frPartitionIdx_zero_slot (c i : ℕ) : frPartitionIdx c i 0 = (i / c) * c := by
  simp [frPartitionIdx_def]

/-- Pigeonhole straggler resilience of fractional repetition: if `n = m * c` with `c = s + 1`,
then any subset `J ⊆ range n` of at least `n - s` non-straggling workers contains at least one
worker in every group `j < m`. -/
theorem exists_nonStraggler_in_frGroup {m s : ℕ} {J : Finset ℕ}
    (hJ_sub : J ⊆ range (m * gcPartCount s))
    (hJ_card : m * gcPartCount s - s ≤ J.card) {j : ℕ} (hj : j < m) :
    ∃ i ∈ J, frGroup (gcPartCount s) i = j := by
  set c := gcPartCount s
  have hc_pos : 0 < c := gcPartCount_pos s
  let groupSet : Finset ℕ :=
    (range c).map ⟨fun l ↦ j * c + l, fun a b hab ↦ Nat.add_left_cancel hab⟩
  have hgroup_sub : groupSet ⊆ range (m * c) := by
    intro x hx
    rcases mem_map.1 hx with ⟨l, hl, rfl⟩
    rw [mem_range] at hl ⊢
    calc j * c + l < j * c + c := Nat.add_lt_add_left hl (j * c)
      _ = (j + 1) * c := by ring
      _ ≤ m * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hj)
  have hgroup_card : groupSet.card = c := by simp [groupSet]
  have hnot_sub : ¬ J ⊆ range (m * c) \ groupSet := by
    intro hsub
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hgroup_sub, card_range, hgroup_card] at hle
    have hmc : c ≤ m * c := by
      simpa using Nat.mul_le_mul_right c (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hj))
    dsimp [c] at hle hJ_card hmc
    rw [gcPartCount_def] at hle hJ_card hmc
    omega
  rcases not_subset.1 hnot_sub with ⟨i, hiJ, hi_not⟩
  have hi_range : i ∈ range (m * c) := hJ_sub hiJ
  have hi_group : i ∈ groupSet := by
    by_contra hng
    exact hi_not (mem_sdiff.2 ⟨hi_range, hng⟩)
  rcases mem_map.1 hi_group with ⟨l, hl, rfl⟩
  rw [mem_range] at hl
  refine ⟨j * c + l, hiJ, ?_⟩
  rw [frGroup_def, mul_comm j c, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hl, add_zero]

section FRGradients

variable {E : Type*} [AddCommMonoid E]

private lemma sum_range_mul_add (m c : ℕ) (f : ℕ → E) :
    ∑ j ∈ range m, ∑ l ∈ range c, f (j * c + l) = ∑ k ∈ range (m * c), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- Coded gradient `∑_{l=0}^{c-1} g_{j c + l}^{(t)}` uploaded by worker `W_i` in group
`j = ⌊i / c⌋` under standard gradient coding with fractional repetition (GC-FR). -/
def gcFrWorkerGrad (c : ℕ) (g : ℕ → E) (i : ℕ) : E :=
  ∑ l ∈ range c, g (frPartitionIdx c i l)

theorem gcFrWorkerGrad_def (c : ℕ) (g : ℕ → E) (i : ℕ) :
    gcFrWorkerGrad c g i = ∑ l ∈ range c, g (frPartitionIdx c i l) := by
  rfl

@[simp, grind =]
theorem gcFrWorkerGrad_zero (g : ℕ → E) (i : ℕ) : gcFrWorkerGrad 0 g i = 0 := by
  simp [gcFrWorkerGrad_def]

/-- Workers in the same fractional-repetition group upload identical coded gradients. -/
theorem gcFrWorkerGrad_eq_of_same_group {c i₁ i₂ : ℕ} (g : ℕ → E)
    (hgroup : frGroup c i₁ = frGroup c i₂) :
    gcFrWorkerGrad c g i₁ = gcFrWorkerGrad c g i₂ := by
  simp only [frGroup_def] at hgroup
  simp [gcFrWorkerGrad_def, frPartitionIdx_def, hgroup]

/-- Summing one representative worker's GC-FR coded gradient from each of the `m` groups recovers
the exact full gradient sum `∑_{k=0}^{m c - 1} g_k`. -/
theorem gcFrGroupSum_eq_full_sum {m c : ℕ} (g : ℕ → E) (w : ℕ → ℕ)
    (hw : ∀ j < m, frGroup c (w j) = j) :
    ∑ j ∈ range m, gcFrWorkerGrad c g (w j) = ∑ k ∈ range (m * c), g k := by
  have hrew :
      ∑ j ∈ range m, gcFrWorkerGrad c g (w j) =
        ∑ j ∈ range m, ∑ l ∈ range c, g (j * c + l) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hgj : w j / c = j := hw j (mem_range.1 hj)
    simp [gcFrWorkerGrad_def, frPartitionIdx_def, hgj]
  rw [hrew, sum_range_mul_add]

end FRGradients

section FRDecode

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Dividing the GC-FR group sum by `n = m * c` recovers the exact DGD aggregated gradient. -/
theorem gcFrDecode_eq_dgdGrad {m c : ℕ} (g : ℕ → E) (w : ℕ → ℕ)
    (hw : ∀ j < m, frGroup c (w j) = j) :
    ((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m, gcFrWorkerGrad c g (w j) = dgdGrad (m * c) g := by
  rw [dgdGrad_def, gcFrGroupSum_eq_full_sum g w hw]

/-- Existential GC-FR straggler-tolerant recovery: for any non-straggling subset `J ⊆ range (m * c)`
of size at least `m * c - s` (`c = s + 1`), there exist group representatives `w j ∈ J` whose
decoded average equals `dgdGrad (m * c) g`. -/
theorem gcFr_exists_exact_recovery {m s : ℕ} {J : Finset ℕ}
    (hJ_sub : J ⊆ range (m * gcPartCount s))
    (hJ_card : m * gcPartCount s - s ≤ J.card) (g : ℕ → E) :
    ∃ w : ℕ → ℕ, (∀ j < m, w j ∈ J ∧ frGroup (gcPartCount s) (w j) = j) ∧
      ((m * gcPartCount s : ℕ) : ℝ)⁻¹ •
        ∑ j ∈ range m, gcFrWorkerGrad (gcPartCount s) g (w j) =
        dgdGrad (m * gcPartCount s) g := by
  classical
  let w : ℕ → ℕ := fun j ↦
    if hj : j < m then
      Classical.choose (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)
    else 0
  refine ⟨w, fun j hj ↦ ?_, gcFrDecode_eq_dgdGrad g w fun j hj ↦ ?_⟩
  · simp only [w, hj, ↓reduceDIte]
    exact Classical.choose_spec (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)
  · simp only [w, hj, ↓reduceDIte]
    exact (Classical.choose_spec (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)).2

/-- Wired exact recovery for Figure 2a (`n = 4, s = 1, c = 2`): with non-stragglers
`J = {0, 2, 3}` (since `W_1` straggles) and representatives `w 0 = 0`, `w 1 = 2`, `w` selects one
non-straggling worker per group, recovers `∑_{k=0}^{3} g_k`, and yields `dgdGrad 4 g`
(`preprint.tex:96-103`, ). -/
theorem fig2a_gcFr_exact_recovery (g : ℕ → E) :
    let J : Finset ℕ := {0, 2, 3}
    let w : ℕ → ℕ := fun j ↦ if j = 0 then 0 else 2
    J ⊆ range (2 * gcPartCount 1) ∧ 2 * gcPartCount 1 - 1 ≤ J.card ∧
      (∀ j < 2, w j ∈ J ∧ frGroup (gcPartCount 1) (w j) = j) ∧
      ∑ j ∈ range 2, gcFrWorkerGrad (gcPartCount 1) g (w j) = ∑ k ∈ range 4, g k ∧
      (4 : ℝ)⁻¹ • ∑ j ∈ range 2, gcFrWorkerGrad (gcPartCount 1) g (w j) = dgdGrad 4 g := by
  intro J w
  have hJ_sub : J ⊆ range (2 * gcPartCount 1) := by decide
  have hJ_card : 2 * gcPartCount 1 - 1 ≤ J.card := by decide
  have hw : ∀ j < 2, w j ∈ J ∧ frGroup (gcPartCount 1) (w j) = j := by
    intro j hj
    interval_cases j <;> simp [w, J, frGroup_def, gcPartCount_def]
  have hsum :
      ∑ j ∈ range 2, gcFrWorkerGrad (gcPartCount 1) g (w j) = ∑ k ∈ range 4, g k :=
    gcFrGroupSum_eq_full_sum g w fun j hj ↦ (hw j hj).2
  have hdgd :
      (4 : ℝ)⁻¹ • ∑ j ∈ range 2, gcFrWorkerGrad (gcPartCount 1) g (w j) = dgdGrad 4 g := by
    rw [dgdGrad_def, hsum, Nat.cast_ofNat]
  exact ⟨hJ_sub, hJ_card, hw, hsum, hdgd⟩

end FRDecode

/-! ### Cyclic Repetition (CR) Placement and Figure 2b Exact Recovery -/

/-- Index `(i + l) mod n` of the `l`-th dataset partition assigned to worker `W_i` under cyclic
repetition with `n` workers. -/
def crPartitionIdx (n i l : ℕ) : ℕ :=
  (i + l) % n

theorem crPartitionIdx_def (n i l : ℕ) : crPartitionIdx n i l = (i + l) % n := by
  rfl

@[simp, grind =]
theorem crPartitionIdx_zero_slot (n i : ℕ) : crPartitionIdx n i 0 = i % n := by
  simp [crPartitionIdx_def]

section CRGradients

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted coded gradient `∑_{l=0}^{c-1} c_{j, l} • g_{(j + l) mod n}^{(t)}` uploaded by worker
`W_j` under gradient coding with cyclic repetition (GC-CR). -/
def gcCrWorkerGrad (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (g : ℕ → E) (j : ℕ) : E :=
  ∑ l ∈ range c, coeff j l • g (crPartitionIdx n j l)

theorem gcCrWorkerGrad_def (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (g : ℕ → E) (j : ℕ) :
    gcCrWorkerGrad n c coeff g j =
      ∑ l ∈ range c, coeff j l • g (crPartitionIdx n j l) := by
  rfl

/-- Linear GC-CR decoder `∑_{j ∈ J} d_j • g_j^{(t)}` combining received workers `J` with
decoding weights `d`. -/
def gcCrDecode (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (J : Finset ℕ) (d : ℕ → ℝ) (g : ℕ → E) : E :=
  ∑ j ∈ J, d j • gcCrWorkerGrad n c coeff g j

theorem gcCrDecode_def (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (J : Finset ℕ) (d : ℕ → ℝ) (g : ℕ → E) :
    gcCrDecode n c coeff J d g = ∑ j ∈ J, d j • gcCrWorkerGrad n c coeff g j := by
  rfl

/-- Effective coefficient on partition `D_k` under linear GC-CR decoding `∑_{j ∈ J} d_j • ˆg_j`.
-/
def gcCrEffCoeff (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (J : Finset ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ J, ∑ l ∈ range c, if crPartitionIdx n j l = k then d j * coeff j l else 0

theorem gcCrEffCoeff_def (n c : ℕ) (coeff : ℕ → ℕ → ℝ) (J : Finset ℕ) (d : ℕ → ℝ) (k : ℕ) :
    gcCrEffCoeff n c coeff J d k =
      ∑ j ∈ J, ∑ l ∈ range c, if crPartitionIdx n j l = k then d j * coeff j l else 0 := by
  rfl

/-- Expansion of a linear GC-CR decoder `gcCrDecode` in terms of effective per-partition
coefficients `gcCrEffCoeff`. -/
theorem gcCrDecode_eq_sum_effCoeff {n c : ℕ} (hn : 0 < n) (coeff : ℕ → ℕ → ℝ)
    (J : Finset ℕ) (d : ℕ → ℝ) (g : ℕ → E) :
    gcCrDecode n c coeff J d g = ∑ k ∈ range n, gcCrEffCoeff n c coeff J d k • g k := by
  simp only [gcCrDecode_def, gcCrWorkerGrad_def, gcCrEffCoeff_def, smul_sum, smul_smul,
    sum_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  have hmem : crPartitionIdx n j l ∈ range n := mem_range.2 (Nat.mod_lt _ hn)
  simp [ite_smul, sum_ite_eq, hmem]

/-- If every partition `k < n` has effective weight `gcCrEffCoeff = 1`, linear GC-CR decoding
recovers the exact full gradient sum `∑_{k < n} g k`. -/
theorem gcCrDecode_eq_full_sum_of_effCoeff {n c : ℕ} (hn : 0 < n) (coeff : ℕ → ℕ → ℝ)
    (J : Finset ℕ) (d : ℕ → ℝ) (g : ℕ → E)
    (heff : ∀ k ∈ range n, gcCrEffCoeff n c coeff J d k = 1) :
    gcCrDecode n c coeff J d g = ∑ k ∈ range n, g k := by
  rw [gcCrDecode_eq_sum_effCoeff hn]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [heff k hk, one_smul]

/-- Encoding coefficients for the `n = 4, c = 2` cyclic-repetition code of Figure 2b:
`W_0: -g_0 + g_1`, `W_1: (straggling)`, `W_2: g_2 + (1/3) g_3`, `W_3: (2/3) g_3 + 2 g_0`. -/
noncomputable def fig2bCoeff (j l : ℕ) : ℝ :=
  match j, l with
  | 0, 0 => -1
  | 0, 1 => 1
  | 1, 0 => 0
  | 1, 1 => 0
  | 2, 0 => 1
  | 2, 1 => 1 / 3
  | 3, 0 => 2 / 3
  | 3, 1 => 2
  | _, _ => 0

theorem fig2bCoeff_def (j l : ℕ) :
    fig2bCoeff j l = match j, l with
      | 0, 0 => -1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 0
      | 2, 0 => 1
      | 2, 1 => 1 / 3
      | 3, 0 => 2 / 3
      | 3, 1 => 2
      | _, _ => 0 := by
  rfl

/-- Wired exact recovery for Figure 2b (`n = 4, c = 2`): summing the GC-CR coded gradients of
non-stragglers `{0, 2, 3}` using `fig2bCoeff` recovers `∑_{k=0}^{3} g_k`. -/
theorem fig2b_gcCr_exact_recovery (g : ℕ → E) :
    gcCrDecode 4 2 fig2bCoeff {0, 2, 3} (fun _ ↦ 1) g = ∑ k ∈ range 4, g k := by
  refine gcCrDecode_eq_full_sum_of_effCoeff (by omega) fig2bCoeff {0, 2, 3} (fun _ ↦ 1) g ?_
  intro k hk
  rw [mem_range] at hk
  interval_cases k <;>
    simp [gcCrEffCoeff_def, crPartitionIdx_def, fig2bCoeff_def, sum_range_succ] <;>
    norm_num

/-- Explicit four-vector form of Figure 2b exact recovery. -/
theorem fig2b_gcCr_exact_recovery_explicit (g₀ g₁ g₂ g₃ : E) :
    ((-1 : ℝ) • g₀ + (1 : ℝ) • g₁) +
      ((1 : ℝ) • g₂ + (1 / 3 : ℝ) • g₃) +
      ((2 / 3 : ℝ) • g₃ + (2 : ℝ) • g₀) =
      g₀ + g₁ + g₂ + g₃ := by
  module

end CRGradients

/-! ### Section IV-A: Pipelined Gradient Coding with Fractional Repetition (PGC-FR) -/

/-- Pipeline slot index `(((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)).toNat` computed with Euclidean
integer modulo so wrap-around remains exact during warmup (`t < c`) as well as steady state
(`c ≤ t`). -/
def pgcSlot (c t l : ℕ) : ℕ :=
  (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)).toNat

theorem pgcSlot_def (c t l : ℕ) :
    pgcSlot c t l = (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)).toNat := by
  rfl

private lemma pgcSlot_lt {c : ℕ} (hc : 0 < c) (t l : ℕ) : pgcSlot c t l < c := by
  rw [pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have hnonneg : 0 ≤ ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hc_pos.ne'
  have hlt : ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hc_pos
  omega

private lemma pgcSlot_modEq {c : ℕ} (hc : 0 < c) (t l : ℕ) :
    Int.ModEq (c : ℤ) ((pgcSlot c t l : ℕ) : ℤ) ((t : ℤ) - 1 - (l : ℤ)) := by
  rw [pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have hnonneg : 0 ≤ ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hc_pos.ne'
  rw [Int.toNat_of_nonneg hnonneg]
  exact Int.mod_modEq _ _

private lemma pgcSlot_inv {c : ℕ} {t l : ℕ} (hl : l < c) : pgcSlot c t (pgcSlot c t l) = l := by
  have hc : 0 < c := Nat.zero_lt_of_lt hl
  have hme : Int.ModEq (c : ℤ) ((pgcSlot c t l : ℕ) : ℤ) ((t : ℤ) - 1 - (l : ℤ)) :=
    pgcSlot_modEq hc t l
  have hme2 : Int.ModEq (c : ℤ) ((t : ℤ) - 1 - (pgcSlot c t l : ℤ)) (l : ℤ) := by
    simpa [Int.ModEq, sub_sub_cancel] using (Int.ModEq.refl ((t : ℤ) - 1)).sub hme
  have hltz : (l : ℤ) < (c : ℤ) := by exact_mod_cast hl
  have hmod :
      ((t : ℤ) - 1 - (pgcSlot c t l : ℤ)) % (c : ℤ) = (l : ℤ) := by
    rw [show ((t : ℤ) - 1 - (pgcSlot c t l : ℤ)) % (c : ℤ) = (l : ℤ) % (c : ℤ) from hme2]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg l) hltz
  rw [pgcSlot_def, hmod, Int.toNat_natCast]

private lemma pgcSlot_inj {c t l₁ l₂ : ℕ} (hl₁ : l₁ < c) (hl₂ : l₂ < c)
    (heq : pgcSlot c t l₁ = pgcSlot c t l₂) : l₁ = l₂ := by
  have h1 := pgcSlot_inv (t := t) hl₁
  have h2 := pgcSlot_inv (t := t) hl₂
  rw [heq] at h1
  exact h1.symm.trans h2

/-- At step `t > 0`, the fresh pipeline slot `l = 0` maps to `(t - 1) % c`
(`preprint.tex:135, 206`). -/
theorem pgcSlot_zero_eq {c t : ℕ} (hc : 0 < c) (ht : 0 < t) :
    pgcSlot c t 0 = (t - 1) % c := by
  have hsub : (t : ℤ) - 1 - ((0 : ℕ) : ℤ) = ((t - 1 : ℕ) : ℤ) := by omega
  have hme : ((pgcSlot c t 0 : ℕ) : ℤ) % (c : ℤ) = ((t - 1 : ℕ) : ℤ) % (c : ℤ) := by
    have hmod := pgcSlot_modEq hc t 0
    rwa [hsub] at hmod
  have hnat : pgcSlot c t 0 % c = (t - 1) % c := by exact_mod_cast hme
  rwa [Nat.mod_eq_of_lt (pgcSlot_lt hc t 0)] at hnat

/-- Evaluation step `s(t, k) = t - (((t : ℤ) - 1 - (k % c : ℤ)) % c).toNat` at which partition
`D_k`'s gradient contributing to the PGC-FR update at step `t` was evaluated. -/
def pgcFrEvalStep (c t k : ℕ) : ℕ :=
  t - pgcSlot c t (k % c)

theorem pgcFrEvalStep_def (c t k : ℕ) :
    pgcFrEvalStep c t k = t - pgcSlot c t (k % c) := by
  rfl

@[simp, grind =]
theorem pgcFrEvalStep_zero (c k : ℕ) : pgcFrEvalStep c 0 k = 0 := by
  rw [pgcFrEvalStep_def, Nat.zero_sub]

theorem pgcFrEvalStep_le (c t k : ℕ) : pgcFrEvalStep c t k ≤ t := by
  rw [pgcFrEvalStep_def]
  exact Nat.sub_le _ _

theorem pgcFrEvalStep_ge_sub {c : ℕ} (hc : 0 < c) (t k : ℕ) :
    t - (c - 1) ≤ pgcFrEvalStep c t k := by
  rw [pgcFrEvalStep_def]
  have hlt := pgcSlot_lt hc t (k % c)
  omega

/-- For `0 < c` and `c ≤ t`, the PGC-FR evaluation step `s(t, k)` lies in `[t - c + 1, t]`. -/
theorem pgcFrEvalStep_mem_Icc {c t k : ℕ} (hc : 0 < c) (ht : c ≤ t) :
    t - c + 1 ≤ pgcFrEvalStep c t k ∧ pgcFrEvalStep c t k ≤ t := by
  have hge := pgcFrEvalStep_ge_sub hc t k
  have hle := pgcFrEvalStep_le c t k
  omega

/-- At step `t > 0`, a partition `D_k` matching the active slot `k % c = (t - 1) % c` is evaluated
freshly at step `t` (`preprint.tex:135`). -/
theorem pgcFrEvalStep_fresh {c t k : ℕ} (hc : 0 < c) (ht : 0 < t)
    (hk : k % c = (t - 1) % c) : pgcFrEvalStep c t k = t := by
  rw [pgcFrEvalStep_def, hk, ← pgcSlot_zero_eq hc ht, pgcSlot_inv hc, Nat.sub_zero]

private lemma recover_of_add_mod {n a r : ℕ} (ha : a < n) :
    ((a + r) % n + (n - r % n)) % n = a := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  have hr : r % n < n := Nat.mod_lt r hn
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  have hsum : a + r + (n - r % n) = a + n * (r / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma eq_of_add_mod_eq {n a b r : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + r) % n = (b + r) % n) : a = b := by
  have h1 := recover_of_add_mod (r := r) ha
  have h2 := recover_of_add_mod (r := r) hb
  rw [h] at h1
  exact h1.symm.trans h2

section PGCFRWorker

variable {E : Type*} [AddCommMonoid E]

/-- Pipelined coded gradient `ˆg_i^{(t)} = ∑_{l=0}^{c-1} g_{j c + pgcSlot c t l}^{(t - l)}`
uploaded by worker `W_i` (in group `j = ⌊i / c⌋`) at step `t` under PGC-FR. -/
def pgcFrWorkerGrad (c t : ℕ) (g : ℕ → ℕ → E) (i : ℕ) : E :=
  ∑ l ∈ range c, g (t - l) ((i / c) * c + pgcSlot c t l)

theorem pgcFrWorkerGrad_def (c t : ℕ) (g : ℕ → ℕ → E) (i : ℕ) :
    pgcFrWorkerGrad c t g i =
      ∑ l ∈ range c, g (t - l) ((i / c) * c + pgcSlot c t l) := by
  rfl

@[simp, grind =]
theorem pgcFrWorkerGrad_zero_part (t : ℕ) (g : ℕ → ℕ → E) (i : ℕ) :
    pgcFrWorkerGrad 0 t g i = 0 := by
  simp [pgcFrWorkerGrad_def]

/-- Grouping identity for a single worker's PGC-FR coded gradient across all steps `t : ℕ`
(both warmup `t < c` and steady state `c ≤ t`): summing over pipeline lags `l ∈ range c` is a
bijective reindexing of the `c` partitions in group `j = ⌊i / c⌋` evaluated at
`pgcFrEvalStep c t (j * c + r)`. -/
theorem pgcFrWorkerGrad_eq_sum_evalStep {c t : ℕ} (hc : 0 < c)
    (g : ℕ → ℕ → E) (i : ℕ) :
    pgcFrWorkerGrad c t g i =
      ∑ r ∈ range c, g (pgcFrEvalStep c t ((i / c) * c + r)) ((i / c) * c + r) := by
  rw [pgcFrWorkerGrad_def]
  refine sum_bij (fun l _ ↦ pgcSlot c t l) ?_ ?_ ?_ ?_
  · intro l _
    exact mem_range.2 (pgcSlot_lt hc t l)
  · intro l₁ hl₁ l₂ hl₂ heq
    exact pgcSlot_inj (mem_range.1 hl₁) (mem_range.1 hl₂) heq
  · intro r hr
    exact ⟨pgcSlot c t r, mem_range.2 (pgcSlot_lt hc t r), pgcSlot_inv (mem_range.1 hr)⟩
  · intro l hl
    have hl_lt : l < c := mem_range.1 hl
    have hr : pgcSlot c t l < c := pgcSlot_lt hc t l
    have hmod_r : ((i / c) * c + pgcSlot c t l) % c = pgcSlot c t l := by
      rw [mul_comm (i / c) c, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [pgcFrEvalStep_def, hmod_r, pgcSlot_inv hl_lt]

/-- When all gradient evaluations in the pipeline window coincide with current-step gradients,
the PGC-FR coded gradient coincides with the standard GC-FR coded gradient. -/
theorem pgcFrWorkerGrad_eq_gcFrWorkerGrad_of_current {c t : ℕ} (hc : 0 < c)
    (g : ℕ → ℕ → E) (i : ℕ)
    (hcur : ∀ r < c, g (pgcFrEvalStep c t ((i / c) * c + r)) ((i / c) * c + r) =
      g t ((i / c) * c + r)) :
    pgcFrWorkerGrad c t g i = gcFrWorkerGrad c (g t) i := by
  rw [pgcFrWorkerGrad_eq_sum_evalStep hc, gcFrWorkerGrad_def]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [frPartitionIdx_def, hcur r (mem_range.1 hr)]

/-- At the warmup step `t = 0`, each worker's PGC-FR coded gradient coincides with the unpipelined
GC-FR coded gradient `gcFrWorkerGrad c (g 0) i` (`preprint.tex:137`). -/
theorem pgcFrWorkerGrad_zero_step {c : ℕ} (hc : 0 < c) (g : ℕ → ℕ → E) (i : ℕ) :
    pgcFrWorkerGrad c 0 g i = gcFrWorkerGrad c (g 0) i :=
  pgcFrWorkerGrad_eq_gcFrWorkerGrad_of_current hc g i fun r _ ↦ by
    rw [pgcFrEvalStep_zero]

end PGCFRWorker

section PGCFREstimator

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Decoded PGC-FR aggregated gradient estimator `ˆg^{(t)} = (1 / n) • ∑_{i=0}^{n-1} g_i^{(s(t,i))}`
analyzed in Section IV-B. -/
noncomputable def pgcFrEstimator (n : ℕ) (s : ℕ → ℕ) (g : ℕ → ℕ → E) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, g (s i) i

theorem pgcFrEstimator_def (n : ℕ) (s : ℕ → ℕ) (g : ℕ → ℕ → E) :
    pgcFrEstimator n s g = (n : ℝ)⁻¹ • ∑ i ∈ range n, g (s i) i := by
  rfl

@[simp, grind =]
theorem pgcFrEstimator_zero (s : ℕ → ℕ) (g : ℕ → ℕ → E) :
    pgcFrEstimator 0 s g = 0 := by
  simp [pgcFrEstimator_def]

/-- Selecting one non-straggling worker `w j` per group `j < m` (with `n = m * c`), summing their
PGC-FR coded gradients, and dividing by `n` produces `pgcFrEstimator (m * c) (pgcFrEvalStep c t) g`
for all steps `t : ℕ`. -/
theorem pgcFrDecode_eq_pgcFrEstimator {m c t : ℕ} (hc : 0 < c)
    (g : ℕ → ℕ → E) (w : ℕ → ℕ) (hw : ∀ j < m, frGroup c (w j) = j) :
    ((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m, pgcFrWorkerGrad c t g (w j) =
      pgcFrEstimator (m * c) (pgcFrEvalStep c t) g := by
  rw [pgcFrEstimator_def]
  congr 1
  have hrew :
      ∑ j ∈ range m, pgcFrWorkerGrad c t g (w j) =
        ∑ j ∈ range m, ∑ r ∈ range c, g (pgcFrEvalStep c t (j * c + r)) (j * c + r) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hgj : w j / c = j := hw j (mem_range.1 hj)
    rw [pgcFrWorkerGrad_eq_sum_evalStep hc, hgj]
  rw [hrew]
  exact sum_range_mul_add m c (fun k ↦ g (pgcFrEvalStep c t k) k)

/-- At the warmup step `t = 0`, decoding one non-straggling worker `w j` per group `j < m` under
PGC-FR recovers the exact DGD gradient `dgdGrad (m * c) (g 0)` (`preprint.tex:137`). -/
theorem pgcFrDecode_zero_step_eq_dgdGrad {m c : ℕ} (hc : 0 < c)
    (g : ℕ → ℕ → E) (w : ℕ → ℕ) (hw : ∀ j < m, frGroup c (w j) = j) :
    ((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m, pgcFrWorkerGrad c 0 g (w j) =
      dgdGrad (m * c) (g 0) := by
  have hsum :
      ∑ j ∈ range m, pgcFrWorkerGrad c 0 g (w j) =
        ∑ j ∈ range m, gcFrWorkerGrad c (g 0) (w j) :=
    sum_congr rfl fun j _ ↦ pgcFrWorkerGrad_zero_step hc g (w j)
  rw [hsum, gcFrDecode_eq_dgdGrad (g 0) w hw]

/-- Existential PGC-FR straggler-tolerant recovery: for any non-straggling subset
`J ⊆ range (m * gcPartCount s)` of size at least `m * gcPartCount s - s`, there exist
representatives `w j ∈ J` whose decoded average equals `pgcFrEstimator`. -/
theorem pgcFr_exists_decode_eq_estimator {m s t : ℕ} {J : Finset ℕ}
    (hJ_sub : J ⊆ range (m * gcPartCount s))
    (hJ_card : m * gcPartCount s - s ≤ J.card) (g : ℕ → ℕ → E) :
    ∃ w : ℕ → ℕ, (∀ j < m, w j ∈ J ∧ frGroup (gcPartCount s) (w j) = j) ∧
      ((m * gcPartCount s : ℕ) : ℝ)⁻¹ •
        ∑ j ∈ range m, pgcFrWorkerGrad (gcPartCount s) t g (w j) =
        pgcFrEstimator (m * gcPartCount s) (pgcFrEvalStep (gcPartCount s) t) g := by
  classical
  let w : ℕ → ℕ := fun j ↦
    if hj : j < m then
      Classical.choose (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)
    else 0
  refine ⟨w, fun j hj ↦ ?_, pgcFrDecode_eq_pgcFrEstimator (gcPartCount_pos s) g w fun j hj ↦ ?_⟩
  · simp only [w, hj, ↓reduceDIte]
    exact Classical.choose_spec (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)
  · simp only [w, hj, ↓reduceDIte]
    exact (Classical.choose_spec (exists_nonStraggler_in_frGroup hJ_sub hJ_card hj)).2

/-! ### Section V-A: Naive PGC-CR Staleness Amplification (Figure 5) -/

/-- Naive pipelined cyclic-repetition worker gradient using linear GC-CR encoding coefficients
`coeff j l` on slot `l ∈ range c` evaluated at step `t - (c - 1 - l)`. -/
def naivePgcCrWorkerGrad (n c t : ℕ) (coeff : ℕ → ℕ → ℝ) (g : ℕ → ℕ → E) (j : ℕ) : E :=
  ∑ l ∈ range c, coeff j l • g (t - (c - 1 - l)) (crPartitionIdx n j l)

theorem naivePgcCrWorkerGrad_def (n c t : ℕ) (coeff : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → E) (j : ℕ) :
    naivePgcCrWorkerGrad n c t coeff g j =
      ∑ l ∈ range c, coeff j l • g (t - (c - 1 - l)) (crPartitionIdx n j l) := by
  rfl

/-- Wired decoded gradient expression in naive PGC-CR for `n = 4, c = 2` (Figure 5) when
worker `W_1` straggles at `t`, amplifying the staleness error on partition `D_0` (1-based `D_1`).
-/
theorem fig5_naivePgcCr_decode (g : ℕ → ℕ → E) (t : ℕ) :
    ∑ j ∈ ({0, 2, 3} : Finset ℕ), (1 : ℝ) • naivePgcCrWorkerGrad 4 2 t fig2bCoeff g j =
      ((-1 : ℝ) • g (t - 1) 0 + (2 : ℝ) • g t 0) + g t 1 + g (t - 1) 2 +
        ((2 / 3 : ℝ) • g (t - 1) 3 + (1 / 3 : ℝ) • g t 3) := by
  have hmem0 : (0 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hmem2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  rw [sum_insert hmem0, sum_insert hmem2, sum_singleton]
  simp [naivePgcCrWorkerGrad_def, crPartitionIdx_def, fig2bCoeff_def, sum_range_succ]
  module

/-- Decomposition of partition `D_0`'s (1-based `D_1` in Figure 5, Section V-A) decoded term
`-g_1^{(t-1)} + 2 g_1^{(t)}` in naive PGC-CR: the decoding coefficients `-1` and `2` sum to `1`,
recovering `g_1^{(t)}` when `g_1^{(t-1)} = g_1^{(t)}`, while amplifying the staleness error
`g_1^{(t-1)} - g_1^{(t)}` by `-1`. -/
theorem fig5_naivePgcCr_partition1_staleness (g₁_prev g₁_curr : E) :
    (-1 : ℝ) • g₁_prev + (2 : ℝ) • g₁_curr = g₁_curr - (g₁_prev - g₁_curr) := by
  module

end PGCFREstimator

/-! ### Section V-B: Pipelined Gradient Coding with Cyclic Repetition (PGC-CR) -/

/-- Expected partition multiplicity `μ = (n - s) c / n` across `n - s` non-straggling workers in
PGC-CR. -/
noncomputable def pgcCrMu (n s c : ℕ) : ℝ :=
  ((n - s : ℕ) : ℝ) * (c : ℝ) / (n : ℝ)

theorem pgcCrMu_def (n s c : ℕ) :
    pgcCrMu n s c = ((n - s : ℕ) : ℝ) * (c : ℝ) / (n : ℝ) := by
  rfl

@[simp, grind =]
theorem pgcCrMu_zero_part (n s : ℕ) : pgcCrMu n s 0 = 0 := by
  simp [pgcCrMu_def]

theorem pgcCrMu_pos {n s c : ℕ} (hs : s < n) (hc : 0 < c) : 0 < pgcCrMu n s c := by
  rw [pgcCrMu_def]
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  positivity

/-- Identity `1 / (n * μ) = 1 / ((n - s) * c)` used in Section V-B. -/
theorem one_div_mul_pgcCrMu {n s c : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) * pgcCrMu n s c) = 1 / (((n - s : ℕ) : ℝ) * (c : ℝ)) := by
  rw [pgcCrMu_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [mul_div_cancel₀ _ hn']

/-- Evaluation step `s(t, i, r) = t - pgcSlot c t r` at which the `r`-th cyclic copy (`0 ≤ r < c`)
of partition `D_i`'s gradient used at step `t` in PGC-CR was evaluated. -/
def pgcCrEvalStep (c t : ℕ) (_i r : ℕ) : ℕ :=
  t - pgcSlot c t r

theorem pgcCrEvalStep_def (c t i r : ℕ) :
    pgcCrEvalStep c t i r = t - pgcSlot c t r := by
  rfl

@[simp, grind =]
theorem pgcCrEvalStep_zero (c i r : ℕ) : pgcCrEvalStep c 0 i r = 0 := by
  rw [pgcCrEvalStep_def, Nat.zero_sub]

theorem pgcCrEvalStep_le (c t i r : ℕ) : pgcCrEvalStep c t i r ≤ t := by
  rw [pgcCrEvalStep_def]
  exact Nat.sub_le _ _

theorem pgcCrEvalStep_ge_sub {c : ℕ} (hc : 0 < c) (t i r : ℕ) :
    t - (c - 1) ≤ pgcCrEvalStep c t i r := by
  rw [pgcCrEvalStep_def]
  have hlt := pgcSlot_lt hc t r
  omega

/-- For `0 < c` and `c ≤ t`, the PGC-CR evaluation step `s(t, i, r)` lies in `[t - c + 1, t]`. -/
theorem pgcCrEvalStep_mem_Icc {c t i r : ℕ} (hc : 0 < c) (ht : c ≤ t) :
    t - c + 1 ≤ pgcCrEvalStep c t i r ∧ pgcCrEvalStep c t i r ≤ t := by
  have hge := pgcCrEvalStep_ge_sub hc t i r
  have hle := pgcCrEvalStep_le c t i r
  omega

/-- At step `t > 0`, the freshly evaluated cyclic copy `r = (t - 1) % c` has evaluation timestamp
`pgcCrEvalStep c t i r = t` (`preprint.tex:206`). -/
theorem pgcCrEvalStep_fresh {c t i r : ℕ} (hc : 0 < c) (ht : 0 < t)
    (hr : r = (t - 1) % c) : pgcCrEvalStep c t i r = t := by
  rw [pgcCrEvalStep_def, hr, ← pgcSlot_zero_eq hc ht, pgcSlot_inv hc, Nat.sub_zero]

private lemma exists_add_mod_eq {n r i : ℕ} (hi : i < n) :
    ∃ j ∈ range n, (j + r) % n = i := by
  have hn : 0 < n := Nat.zero_lt_of_lt hi
  let j := (i + (n - r % n)) % n
  refine ⟨j, mem_range.2 (Nat.mod_lt _ hn), ?_⟩
  have hr : r % n < n := Nat.mod_lt r hn
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  have hmod : (j + r) % n = (i + (n - r % n) + r) % n := by
    dsimp [j]
    rw [Nat.mod_add_mod]
  have hsum : i + (n - r % n) + r = i + n * (r / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hmod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

section PGCCRWorker

variable {E : Type*} [AddCommMonoid E]

/-- Holder-indexed pipelined coded gradient uploaded by worker `W_j` at step `t` under PGC-CR,
tracking the cyclic copy slot `r = pgcSlot c t l` so distinct copies can carry independent
stochastic samples even during warmup (`t < c`). -/
def pgcCrWorkerGradByHolder (n c t : ℕ) (g : ℕ → ℕ → ℕ → E) (j : ℕ) : E :=
  ∑ l ∈ range c, let r := pgcSlot c t l; g (t - l) ((j + r) % n) r

theorem pgcCrWorkerGradByHolder_def (n c t : ℕ) (g : ℕ → ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGradByHolder n c t g j =
      ∑ l ∈ range c, let r := pgcSlot c t l; g (t - l) ((j + r) % n) r := by
  rfl

@[simp, grind =]
theorem pgcCrWorkerGradByHolder_zero_part (n t : ℕ) (g : ℕ → ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGradByHolder n 0 t g j = 0 := by
  simp [pgcCrWorkerGradByHolder_def]

/-- Pipelined coded gradient
`ˆg_j^{(t)} = ∑_{l=0}^{c-1} g_{(j + pgcSlot c t l) mod n}^{(t - l)}`
uploaded by worker `W_j` at step `t` under PGC-CR, with all encoding coefficients equal to `1`. -/
def pgcCrWorkerGrad (n c t : ℕ) (g : ℕ → ℕ → E) (j : ℕ) : E :=
  pgcCrWorkerGradByHolder n c t (fun s i _ ↦ g s i) j

theorem pgcCrWorkerGrad_def (n c t : ℕ) (g : ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGrad n c t g j =
      ∑ l ∈ range c, g (t - l) ((j + pgcSlot c t l) % n) := by
  rfl

@[simp, grind =]
theorem pgcCrWorkerGrad_zero_part (n t : ℕ) (g : ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGrad n 0 t g j = 0 := by
  simp [pgcCrWorkerGrad_def]

/-- At the warmup step `t = 0`, `pgcCrWorkerGradByHolder` evaluates all `c` cyclic partitions of
worker `W_j` at step `0` (`preprint.tex:137, 206`). -/
theorem pgcCrWorkerGradByHolder_zero_step {n c : ℕ} (hc : 0 < c)
    (g : ℕ → ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGradByHolder n c 0 g j = ∑ r ∈ range c, g 0 ((j + r) % n) r := by
  rw [pgcCrWorkerGradByHolder_def]
  refine sum_bij (fun l _ ↦ pgcSlot c 0 l) ?_ ?_ ?_ ?_
  · intro l _
    exact mem_range.2 (pgcSlot_lt hc 0 l)
  · intro l₁ hl₁ l₂ hl₂ heq
    exact pgcSlot_inj (mem_range.1 hl₁) (mem_range.1 hl₂) heq
  · intro r hr
    exact ⟨pgcSlot c 0 r, mem_range.2 (pgcSlot_lt hc 0 r), pgcSlot_inv (mem_range.1 hr)⟩
  · intro l _
    rw [Nat.zero_sub]

/-- **Equation (1), holder-indexed form:** for all `t : ℕ`, summing
`pgcCrWorkerGradByHolder` across all `n` workers reproduces each `(i, r)` term evaluated at step
`pgcCrEvalStep c t i r`. -/
theorem pgcCrByHolder_full_worker_sum_eq {n c t : ℕ} (hn : 0 < n) (hc : 0 < c)
    (g : ℕ → ℕ → ℕ → E) :
    ∑ j ∈ range n, pgcCrWorkerGradByHolder n c t g j =
      ∑ i ∈ range n, ∑ r ∈ range c, g (pgcCrEvalStep c t i r) i r := by
  have hworker :
      ∀ j ∈ range n,
        pgcCrWorkerGradByHolder n c t g j =
          ∑ r ∈ range c, g (t - pgcSlot c t r) ((j + r) % n) r := by
    intro j _
    rw [pgcCrWorkerGradByHolder_def]
    refine sum_bij (fun l _ ↦ pgcSlot c t l) ?_ ?_ ?_ ?_
    · intro l _
      exact mem_range.2 (pgcSlot_lt hc t l)
    · intro l₁ hl₁ l₂ hl₂ heq
      exact pgcSlot_inj (mem_range.1 hl₁) (mem_range.1 hl₂) heq
    · intro r hr
      exact ⟨pgcSlot c t r, mem_range.2 (pgcSlot_lt hc t r), pgcSlot_inv (mem_range.1 hr)⟩
    · intro l hl
      dsimp only
      rw [pgcSlot_inv (mem_range.1 hl)]
  rw [sum_congr rfl hworker, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  refine sum_bij (fun j _ ↦ (j + r) % n) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_range.2 (Nat.mod_lt _ hn)
  · intro j₁ hj₁ j₂ hj₂ heq
    exact eq_of_add_mod_eq (mem_range.1 hj₁) (mem_range.1 hj₂) heq
  · intro i hi
    rcases exists_add_mod_eq (r := r) (mem_range.1 hi) with ⟨j, hj, hjr⟩
    exact ⟨j, hj, hjr⟩
  · intro j _
    rfl

/-- **Equation (1):** Summing the PGC-CR coded gradients across all `n`
workers reproduces each partition `D_i`'s gradient once for each of its `c` cyclic holders at its
evaluation step `pgcCrEvalStep c t i r`:
`∑_{j=0}^{n-1} ˆg_j^{(t)} = ∑_{i=0}^{n-1} ∑_{r=0}^{c-1} g_i^{(s(t, i, r))}` for all `t : ℕ`. -/
theorem pgcCr_full_worker_sum_eq {n c t : ℕ} (hn : 0 < n) (hc : 0 < c)
    (g : ℕ → ℕ → E) :
    ∑ j ∈ range n, pgcCrWorkerGrad n c t g j =
      ∑ i ∈ range n, ∑ r ∈ range c, g (pgcCrEvalStep c t i r) i :=
  pgcCrByHolder_full_worker_sum_eq hn hc (fun s i _ ↦ g s i)

end PGCCRWorker

section PGCCRAvg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At the warmup step `t = 0`, each worker's PGC-CR coded gradient coincides with the unpipelined
GC-CR coded gradient with unit coefficients `1` (`preprint.tex:137, 206`). -/
theorem pgcCrWorkerGrad_zero_step {n c : ℕ} (hc : 0 < c) (g : ℕ → ℕ → E) (j : ℕ) :
    pgcCrWorkerGrad n c 0 g j = gcCrWorkerGrad n c (fun _ _ ↦ 1) (g 0) j := by
  have h : pgcCrWorkerGrad n c 0 g j =
      pgcCrWorkerGradByHolder n c 0 (fun s i _ ↦ g s i) j := rfl
  rw [h, pgcCrWorkerGradByHolder_zero_step hc, gcCrWorkerGrad_def]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [crPartitionIdx_def, one_smul]

/-- Holder-indexed averaged stale-gradient estimator `¯g^{(t)}` for PGC-CR. -/
noncomputable def pgcCrAvgGradByHolder (n c : ℕ) (s : ℕ → ℕ → ℕ)
    (g : ℕ → ℕ → ℕ → E) : E :=
  ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ r ∈ range c, g (s i r) i r

theorem pgcCrAvgGradByHolder_def (n c : ℕ) (s : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → E) :
    pgcCrAvgGradByHolder n c s g =
      ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ r ∈ range c, g (s i r) i r := by
  rfl

/-- Averaged stale-gradient estimator `¯g^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{r=0}^{c-1}
g_i^{(s(t, i, r))}` for PGC-CR. -/
noncomputable def pgcCrAvgGrad (n c : ℕ) (s : ℕ → ℕ → ℕ) (g : ℕ → ℕ → E) : E :=
  pgcCrAvgGradByHolder n c s (fun step i _ ↦ g step i)

theorem pgcCrAvgGrad_def (n c : ℕ) (s : ℕ → ℕ → ℕ) (g : ℕ → ℕ → E) :
    pgcCrAvgGrad n c s g =
      ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ r ∈ range c, g (s i r) i := by
  rfl

@[simp, grind =]
theorem pgcCrAvgGrad_zero_workers (c : ℕ) (s : ℕ → ℕ → ℕ) (g : ℕ → ℕ → E) :
    pgcCrAvgGrad 0 c s g = 0 := by
  simp [pgcCrAvgGrad_def]

@[simp, grind =]
theorem pgcCrAvgGrad_zero_parts (n : ℕ) (s : ℕ → ℕ → ℕ) (g : ℕ → ℕ → E) :
    pgcCrAvgGrad n 0 s g = 0 := by
  simp [pgcCrAvgGrad_def]

/-- Decoded PGC-CR gradient `ˆg^{(t)}(J) = (1 / (n μ)) • ∑_{j ∈ J} ˆg_j^{(t)}` (holder-indexed)
formed from the received subset `J` of `n - s` non-straggling workers. -/
noncomputable def pgcCrDecodedGradByHolder (n s c t : ℕ) (J : Finset ℕ)
    (g : ℕ → ℕ → ℕ → E) : E :=
  (1 / ((n : ℝ) * pgcCrMu n s c)) • ∑ j ∈ J, pgcCrWorkerGradByHolder n c t g j

theorem pgcCrDecodedGradByHolder_def (n s c t : ℕ) (J : Finset ℕ) (g : ℕ → ℕ → ℕ → E) :
    pgcCrDecodedGradByHolder n s c t J g =
      (1 / ((n : ℝ) * pgcCrMu n s c)) • ∑ j ∈ J, pgcCrWorkerGradByHolder n c t g j := by
  rfl

/-- Decoded PGC-CR gradient `ˆg^{(t)}(J) = (1 / (n μ)) • ∑_{j ∈ J} ˆg_j^{(t)}` formed from the
received subset `J` of `n - s` non-straggling workers. -/
noncomputable def pgcCrDecodedGrad (n s c t : ℕ) (J : Finset ℕ) (g : ℕ → ℕ → E) : E :=
  pgcCrDecodedGradByHolder n s c t J (fun step i _ ↦ g step i)

theorem pgcCrDecodedGrad_def (n s c t : ℕ) (J : Finset ℕ) (g : ℕ → ℕ → E) :
    pgcCrDecodedGrad n s c t J g =
      (1 / ((n : ℝ) * pgcCrMu n s c)) • ∑ j ∈ J, pgcCrWorkerGrad n c t g j := by
  rfl

/-- Combinatorial subset-inclusion identity: a fixed index `j < n` belongs to `(n - s) / n` of the
`(n - s)`-element subsets of `range n`. -/
lemma choose_singleton_prob {n s : ℕ} (hs : s < n) (j : ℕ) (hj : j ∈ range n) :
    (((range n).powersetCard (n - s)).filter (fun J ↦ j ∈ J)).card * n =
      (n - s) * ((range n).powersetCard (n - s)).card := by
  have hsub : {j} ⊆ range n := singleton_subset_iff.2 hj
  have hle : ({j} : Finset ℕ).card ≤ n - s := by
    rw [card_singleton]
    omega
  have hfilt :
      ((range n).powersetCard (n - s)).filter (fun J ↦ j ∈ J) =
        ((range n).powersetCard (n - s)).filter (fun J ↦ {j} ⊆ J) := by
    ext J
    simp [singleton_subset_iff]
  rw [hfilt, card_filter_powersetCard_subset _ _ _ hsub hle, card_singleton, card_range,
    card_powersetCard, card_range]
  have hrec := Nat.add_one_mul_choose_eq (n - 1) (n - s - 1)
  have hn_eq : n - 1 + 1 = n := by omega
  have hk_eq : n - s - 1 + 1 = n - s := by omega
  rw [hn_eq, hk_eq] at hrec
  linarith [hrec]

/-- Uniform sample mean `((n - s)⁻¹) • ∑_{j ∈ J} w j` over `J ∈ (range n).powersetCard (n - s)`.
-/
noncomputable def sampleMean (n s : ℕ) (w : ℕ → E) (J : Finset ℕ) : E :=
  ((n - s : ℕ) : ℝ)⁻¹ • ∑ j ∈ J, w j

theorem sampleMean_def (n s : ℕ) (w : ℕ → E) (J : Finset ℕ) :
    sampleMean n s w J = ((n - s : ℕ) : ℝ)⁻¹ • ∑ j ∈ J, w j := by
  rfl

/-- Expresses `pgcCrDecodedGradByHolder` as the `sampleMean` of rescaled worker coded gradients
`(c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t g j`. -/
theorem pgcCrDecodedGradByHolder_eq_sampleMean {n s c t : ℕ} (hn : 0 < n) (J : Finset ℕ)
    (g : ℕ → ℕ → ℕ → E) :
    pgcCrDecodedGradByHolder n s c t J g =
      sampleMean n s (fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t g j) J := by
  rw [pgcCrDecodedGradByHolder_def, sampleMean_def, one_div_mul_pgcCrMu hn, ← smul_sum, smul_smul]
  congr 1
  rw [one_div, mul_inv]

/-- Uniform expectation of `sampleMean n s w J` over `J ∈ (range n).powersetCard (n - s)`
equals the population mean `(1 / n) • ∑_{j=0}^{n-1} w j`. -/
theorem sampleMean_unbiased {n s : ℕ} (hs : s < n) (w : ℕ → E) :
    let S := (range n).powersetCard (n - s)
    (S.card : ℝ)⁻¹ • ∑ J ∈ S, sampleMean n s w J = (n : ℝ)⁻¹ • ∑ j ∈ range n, w j := by
  intro S
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hScard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos (Nat.sub_le n s)
  have hsum :
      ∑ J ∈ S, ∑ j ∈ J, w j =
        ∑ j ∈ range n, ((S.filter (fun J ↦ j ∈ J)).card : ℝ) • w j := by
    have hrew :
        ∑ J ∈ S, ∑ j ∈ J, w j =
          ∑ J ∈ S, ∑ j ∈ range n, if j ∈ J then w j else 0 := by
      refine sum_congr rfl fun J hJ ↦ ?_
      have hJ_sub : J ⊆ range n := (mem_powersetCard.1 hJ).1
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hJ_sub]
    rw [hrew, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, Nat.cast_smul_eq_nsmul]
  calc (S.card : ℝ)⁻¹ • ∑ J ∈ S, sampleMean n s w J
      = ((S.card : ℝ)⁻¹ * ((n - s : ℕ) : ℝ)⁻¹) • ∑ J ∈ S, ∑ j ∈ J, w j := by
        simp only [sampleMean_def, ← smul_sum, smul_smul]
    _ = ((S.card : ℝ)⁻¹ * ((n - s : ℕ) : ℝ)⁻¹) •
          ∑ j ∈ range n, ((S.filter (fun J ↦ j ∈ J)).card : ℝ) • w j := by rw [hsum]
    _ = ∑ j ∈ range n,
          (((S.card : ℝ)⁻¹ * ((n - s : ℕ) : ℝ)⁻¹) *
            ((S.filter (fun J ↦ j ∈ J)).card : ℝ)) • w j := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ ↦ by rw [smul_smul]
    _ = ∑ j ∈ range n, (n : ℝ)⁻¹ • w j := by
        refine sum_congr rfl fun j hj ↦ ?_
        congr 1
        have hreal :
            ((S.filter (fun J ↦ j ∈ J)).card : ℝ) * (n : ℝ) =
              ((n - s : ℕ) : ℝ) * (S.card : ℝ) := by
          exact_mod_cast choose_singleton_prob hs j hj
        have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hScard_pos.ne'
        have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns.ne'
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        field_simp
        linarith
    _ = (n : ℝ)⁻¹ • ∑ j ∈ range n, w j := by rw [← smul_sum]

/-- **Equation (2), real uniform `powersetCard` version (by holder):**
the uniform average of `pgcCrDecodedGradByHolder n s c t J g` over all `(n - s)`-element
non-straggling worker subsets `J ∈ (range n).powersetCard (n - s)` equals
`pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) g`. -/
theorem pgcCrByHolder_unbiased_over_stragglers {n s c t : ℕ} (hs : s < n) (hc : 0 < c)
    (g : ℕ → ℕ → ℕ → E) :
    let S := (range n).powersetCard (n - s)
    (S.card : ℝ)⁻¹ • ∑ J ∈ S, pgcCrDecodedGradByHolder n s c t J g =
      pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) g := by
  intro S
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hrew :
      ∑ J ∈ S, pgcCrDecodedGradByHolder n s c t J g =
        ∑ J ∈ S, sampleMean n s (fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t g j) J := by
    refine sum_congr rfl fun J _ ↦ pgcCrDecodedGradByHolder_eq_sampleMean hn J g
  rw [hrew, sampleMean_unbiased hs, ← smul_sum, smul_smul,
    pgcCrByHolder_full_worker_sum_eq hn hc, pgcCrAvgGradByHolder_def, Nat.cast_mul, mul_inv]

/-- **Equation (2), real uniform `powersetCard` version:**
the uniform average of `pgcCrDecodedGrad n s c t J g` over all `(n - s)`-element subsets
`J ∈ (range n).powersetCard (n - s)` equals `pgcCrAvgGrad n c (pgcCrEvalStep c t) g`. -/
theorem pgcCr_unbiased_over_stragglers {n s c t : ℕ} (hs : s < n) (hc : 0 < c)
    (g : ℕ → ℕ → E) :
    let S := (range n).powersetCard (n - s)
    (S.card : ℝ)⁻¹ • ∑ J ∈ S, pgcCrDecodedGrad n s c t J g =
      pgcCrAvgGrad n c (pgcCrEvalStep c t) g :=
  pgcCrByHolder_unbiased_over_stragglers hs hc (fun step i _ ↦ g step i)

end PGCCRAvg

/-! ### Partition Multiplicity `|N_k^{(t)}|` and Weight Bound `0 ≤ (1 / μ) |N_k^{(t)}| < 2` -/

/-- Number of times `|N_k^{(t)}(J)|` that partition `D_k` appears across the coded gradients of a
received worker subset `J` under cyclic repetition with replication factor `c` and `n` workers. -/
def pgcCrPartitionCount (n c : ℕ) (J : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ J, ((range c).filter (fun l ↦ (j + l) % n = k)).card

theorem pgcCrPartitionCount_def (n c : ℕ) (J : Finset ℕ) (k : ℕ) :
    pgcCrPartitionCount n c J k =
      ∑ j ∈ J, ((range c).filter (fun l ↦ (j + l) % n = k)).card := by
  rfl

@[simp, grind =]
theorem pgcCrPartitionCount_empty (n c k : ℕ) :
    pgcCrPartitionCount n c ∅ k = 0 := by
  simp [pgcCrPartitionCount_def]

/-- Total partition appearances across all `n` partitions for any received worker subset `J` equals
`|J| * c` (and in particular `(n - s) * c` when `|J| = n - s`). -/
theorem sum_pgcCrPartitionCount_eq {n c : ℕ} (hn : 0 < n) (J : Finset ℕ) :
    ∑ k ∈ range n, pgcCrPartitionCount n c J k = J.card * c := by
  simp only [pgcCrPartitionCount_def]
  rw [sum_comm]
  have hworker :
      ∀ j ∈ J,
        ∑ k ∈ range n, ((range c).filter (fun l ↦ (j + l) % n = k)).card = c := by
    intro j _
    have hmaps : ∀ l ∈ range c, (j + l) % n ∈ range n := fun l _ ↦
      mem_range.2 (Nat.mod_lt _ hn)
    have hfib := sum_card_fiberwise_eq_card_filter (s := range c) (t := range n)
      (g := fun l ↦ (j + l) % n)
    rw [hfib, filter_true_of_mem hmaps, card_range]
  rw [sum_congr rfl hworker, sum_const, smul_eq_mul]

/-- When `c ≤ n`, each worker `j` holds each partition `k` at most once among its `c` cyclic slots.
-/
theorem pgcCrWorker_slot_card_le_one {n c j k : ℕ} (hcn : c ≤ n) :
    ((range c).filter (fun l ↦ (j + l) % n = k)).card ≤ 1 := by
  refine card_le_one.2 ?_
  intro l₁ hl₁ l₂ hl₂
  rw [mem_filter, mem_range] at hl₁ hl₂
  have hmod : (l₁ + j) % n = (l₂ + j) % n := by
    rw [add_comm l₁ j, add_comm l₂ j, hl₁.2, hl₂.2]
  exact eq_of_add_mod_eq (lt_of_lt_of_le hl₁.1 hcn) (lt_of_lt_of_le hl₂.1 hcn) hmod

/-- Across all `n` workers (`J = range n`), every partition `k < n` appears exactly `c` times. -/
theorem pgcCrPartitionCount_range_eq {n c k : ℕ} (hk : k < n) :
    pgcCrPartitionCount n c (range n) k = c := by
  rw [pgcCrPartitionCount_def]
  have hswap :
      ∑ j ∈ range n, ((range c).filter (fun l ↦ (j + l) % n = k)).card =
        ∑ l ∈ range c, ((range n).filter (fun j ↦ (j + l) % n = k)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap]
  have hslot :
      ∀ l ∈ range c, ((range n).filter (fun j ↦ (j + l) % n = k)).card = 1 := by
    intro l _
    rcases exists_add_mod_eq (r := l) hk with ⟨j₀, hj₀, hj₀_eq⟩
    refine card_eq_one.2 ⟨j₀, eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · exact mem_filter.2 ⟨hj₀, hj₀_eq⟩
    · intro j hj
      rw [mem_filter] at hj
      exact eq_of_add_mod_eq (mem_range.1 hj.1) (mem_range.1 hj₀) (hj.2.trans hj₀_eq.symm)
  rw [sum_congr rfl hslot, sum_const, card_range, smul_eq_mul, mul_one]

/-- For any received worker subset `J ⊆ range n` with `c ≤ n` and `k < n`, the partition count
`|N_k^{(t)}(J)|` is bounded above by `min(c, |J|)` (and hence by `min(c, n - s)` when
`|J| = n - s`). -/
theorem pgcCrPartitionCount_le_min {n c k : ℕ} {J : Finset ℕ}
    (hJ_sub : J ⊆ range n) (hcn : c ≤ n) (hk : k < n) :
    pgcCrPartitionCount n c J k ≤ min c J.card := by
  refine le_min ?_ ?_
  · calc pgcCrPartitionCount n c J k
        ≤ pgcCrPartitionCount n c (range n) k := by
          simp only [pgcCrPartitionCount_def]
          exact sum_le_sum_of_subset hJ_sub
      _ = c := pgcCrPartitionCount_range_eq hk
  · calc pgcCrPartitionCount n c J k
        = ∑ j ∈ J, ((range c).filter (fun l ↦ (j + l) % n = k)).card := rfl
      _ ≤ ∑ _j ∈ J, 1 := sum_le_sum fun j _ ↦ pgcCrWorker_slot_card_le_one hcn
      _ = J.card := by simp

/-- Averaging the rescaled partition weight `(1 / μ) |N_k^{(t)}(J)|` over all `n` partitions for
any received subset `J` of cardinality `n - s` equals `1`. -/
theorem avg_pgcCrPartitionWeight_eq_one {n s c : ℕ} {J : Finset ℕ}
    (hs : s < n) (hc : 0 < c) (hJ_card : J.card = n - s) :
    (n : ℝ)⁻¹ * ∑ k ∈ range n, (pgcCrPartitionCount n c J k : ℝ) / pgcCrMu n s c = 1 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hμ : pgcCrMu n s c ≠ 0 := (pgcCrMu_pos hs hc).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  rw [← sum_div]
  have hsum :
      (∑ k ∈ range n, (pgcCrPartitionCount n c J k : ℝ)) =
        ((n - s : ℕ) : ℝ) * (c : ℝ) := by
    rw [← Nat.cast_sum, sum_pgcCrPartitionCount_eq hn J, hJ_card, Nat.cast_mul]
  rw [hsum, pgcCrMu_def]
  field_simp

/-- Uniform expectation of the rescaled partition weight `(1 / μ) |N_k^{(t)}(J)|` over all
`(n - s)`-element non-straggling worker subsets `J ∈ (range n).powersetCard (n - s)` equals `1`
for every partition `k < n` (`preprint.tex:204`). -/
theorem pgcCr_expected_partitionWeight_eq_one {n s c k : ℕ} (hs : s < n) (hc : 0 < c)
    (hk : k < n) :
    let S := (range n).powersetCard (n - s)
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, (pgcCrPartitionCount n c J k : ℝ) / pgcCrMu n s c = 1 := by
  intro S
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hScard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos (Nat.sub_le n s)
  have hsum_count :
      ∑ J ∈ S, pgcCrPartitionCount n c J k =
        ∑ j ∈ range n,
          (S.filter (fun J ↦ j ∈ J)).card *
            ((range c).filter (fun l ↦ (j + l) % n = k)).card := by
    have hrew :
        ∑ J ∈ S, pgcCrPartitionCount n c J k =
          ∑ J ∈ S, ∑ j ∈ range n,
            if j ∈ J then ((range c).filter (fun l ↦ (j + l) % n = k)).card else 0 := by
      refine sum_congr rfl fun J hJ ↦ ?_
      have hJ_sub : J ⊆ range n := (mem_powersetCard.1 hJ).1
      rw [pgcCrPartitionCount_def, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hJ_sub]
    rw [hrew, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rw [← sum_div, ← Nat.cast_sum, hsum_count]
  have hnat :
      (∑ j ∈ range n,
        (S.filter (fun J ↦ j ∈ J)).card *
          ((range c).filter (fun l ↦ (j + l) % n = k)).card) * n =
        (n - s) * S.card * c := by
    calc (∑ j ∈ range n,
          (S.filter (fun J ↦ j ∈ J)).card *
            ((range c).filter (fun l ↦ (j + l) % n = k)).card) * n
        = ∑ j ∈ range n,
            ((S.filter (fun J ↦ j ∈ J)).card * n) *
              ((range c).filter (fun l ↦ (j + l) % n = k)).card := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ range n,
            ((n - s) * S.card) *
              ((range c).filter (fun l ↦ (j + l) % n = k)).card := by
          refine sum_congr rfl fun j hj ↦ ?_
          rw [choose_singleton_prob hs j hj]
      _ = ((n - s) * S.card) * pgcCrPartitionCount n c (range n) k := by
          rw [pgcCrPartitionCount_def, ← mul_sum]
      _ = (n - s) * S.card * c := by rw [pgcCrPartitionCount_range_eq hk]
  have hreal :
      (∑ j ∈ range n,
        (#(S.filter (fun J ↦ j ∈ J)) : ℝ) *
          (#((range c).filter (fun l ↦ (j + l) % n = k)) : ℝ)) * (n : ℝ) =
        ((n - s : ℕ) : ℝ) * (S.card : ℝ) * (c : ℝ) := by
    exact_mod_cast hnat
  push_cast
  rw [pgcCrMu_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hScard_pos.ne'
  field_simp
  linarith [hreal, show ((n - s : ℕ) : ℝ) * (S.card : ℝ) * (c : ℝ) =
    (S.card : ℝ) * ((n - s : ℕ) : ℝ) * (c : ℝ) by ring]

/-- The rescaled partition weight `(1 / μ) |N_k^{(t)}(J)|` in PGC-CR is always nonnegative. -/
theorem pgcCrPartitionWeight_nonneg {n s c k : ℕ} (hs : s < n) (hc : 0 < c) (J : Finset ℕ) :
    0 ≤ (pgcCrPartitionCount n c J k : ℝ) / pgcCrMu n s c :=
  div_nonneg (Nat.cast_nonneg _) (pgcCrMu_pos hs hc).le

/-- **Section V-B partition weight upper bound (`(1 / μ) |N_k^{(t)}| < 2`):** For any `s < n` with
`c = s + 1`, any received subset `J ⊆ range n` of `n - s` non-straggling workers, and any partition
`k < n`, the effective partition weight satisfies `(1 / μ) |N_k^{(t)}(J)| < 2`. -/
theorem pgcCrPartitionWeight_lt_two {n s k : ℕ} {J : Finset ℕ}
    (hs : s < n) (hJ_sub : J ⊆ range n) (hJ_card : J.card = n - s) (hk : k < n) :
    (pgcCrPartitionCount n (gcPartCount s) J k : ℝ) / pgcCrMu n s (gcPartCount s) < 2 := by
  set c := gcPartCount s
  have hc_eq : c = s + 1 := gcPartCount_def s
  have hc_pos : 0 < c := gcPartCount_pos s
  have hcn : c ≤ n := hs
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hns_pos : 0 < n - s := Nat.sub_pos_of_lt hs
  have hμ_pos : 0 < pgcCrMu n s c := pgcCrMu_pos hs hc_pos
  have hmin := pgcCrPartitionCount_le_min hJ_sub hcn hk
  rw [hJ_card] at hmin
  by_cases hcase : 2 * s ≤ n - 1
  · have hN_nat : pgcCrPartitionCount n c J k ≤ c := hmin.trans (min_le_left c (n - s))
    have hN_le_c : (pgcCrPartitionCount n c J k : ℝ) ≤ (c : ℝ) := Nat.cast_le.2 hN_nat
    have hc_div : (c : ℝ) / pgcCrMu n s c = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
      rw [pgcCrMu_def]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns_pos.ne'
      have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc_pos.ne'
      field_simp
    have hlt2 : (n : ℝ) / ((n - s : ℕ) : ℝ) < 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hns_pos)]
      have hnat : n < 2 * (n - s) := by omega
      exact_mod_cast hnat
    calc (pgcCrPartitionCount n c J k : ℝ) / pgcCrMu n s c
        ≤ (c : ℝ) / pgcCrMu n s c := div_le_div_of_nonneg_right hN_le_c hμ_pos.le
      _ = (n : ℝ) / ((n - s : ℕ) : ℝ) := hc_div
      _ < 2 := hlt2
  · have hN_nat : pgcCrPartitionCount n c J k ≤ n - s := hmin.trans (min_le_right c (n - s))
    have hN_le_ns : (pgcCrPartitionCount n c J k : ℝ) ≤ ((n - s : ℕ) : ℝ) :=
      Nat.cast_le.2 hN_nat
    have hns_div : ((n - s : ℕ) : ℝ) / pgcCrMu n s c = (n : ℝ) / (c : ℝ) := by
      rw [pgcCrMu_def]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns_pos.ne'
      have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc_pos.ne'
      field_simp
    have hlt2 : (n : ℝ) / (c : ℝ) < 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hc_pos)]
      have hnat : n < 2 * c := by omega
      exact_mod_cast hnat
    calc (pgcCrPartitionCount n c J k : ℝ) / pgcCrMu n s c
        ≤ ((n - s : ℕ) : ℝ) / pgcCrMu n s c := div_le_div_of_nonneg_right hN_le_ns hμ_pos.le
      _ = (n : ℝ) / (c : ℝ) := hns_div
      _ < 2 := hlt2

end Papers.arxiv_2607_20739
