module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2610_33687.MomentGraphReduction

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_33687.GraphCombinatorics
import Papers.arxiv_2610_33687.NormMoments

/-!
# Sample Covariance Matrices from Large Fold Tensor Vectors: Exact Moment Calculation
Exact closed-walk and single-factor moment formulas for non-crossing canonical sequences,
consecutive-block deletion recursion, vertex-sum bounds for non-vanishing closed-walk expectations,
polynomial bounds on crossing single-factor moments, and the exact decomposition of normalized
trace moments into leading non-crossing terms plus the crossing remainder.
## Main declarations
- `walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph`,
  `walkEntryMoment_eq_zero_of_not_isBalancedMomentGraph`,
  `walkEntryMoment_of_mem_leadingCanonicalSeqFinset`,
  `walkEntryMoment_of_isOffDiagMixedMomentZero`,
  `singleFactorMoment_eq_sum_filter_isBalancedMomentGraph`: closed-walk moment
  evaluation on balanced and unbalanced moment graphs and filtered sum representation of
  $S_n(\alpha)$.
- `singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset`,
  `singleFactorMoment_eq_prod_integral_of_mem_leadingCanonicalSeqFinset`,
  `singleFactorMoment_deleteBlockCanonicalSeq`,
  `singleFactorMoment_eq_integral_div_mul_deleteBlock`: exact product formula
  $S_n(\alpha) = n^{1 - s} \prod_{a=1}^s H_n(\deg_a(\alpha))$ for
  $\alpha \in \mathcal{C}_{s,p}^{(1)}$ and the consecutive-block deletion recursion.
- `vertex_sum_le_succ_of_walkEntryMoment_ne_zero`,
  `isLeadingTreeMomentGraph_of_walkEntryMoment_ne_zero_of_vertex_sum_eq`,
  `vertex_sum_le_of_isCrossingSeq_of_walkEntryMoment_ne_zero`,
  `add_two_le_of_isCrossingSeq`,
  `isBalancedMomentGraph_of_isOffDiagMixedMomentZero_of_ne_zero`: vertex-sum and
  sequence-length bounds for non-vanishing walk moments and crossing sequences.
- `crossingMomentBoundConst`, `one_le_crossingMomentBoundConst`,
  `norm_singleFactorMoment_le_crossingMomentBoundConst`,
  `norm_singleFactorMoment_le_of_mem_sdiff_leadingCanonicalSeqFinset`,
  `exists_norm_singleFactorMoment_le_of_isCrossingSeq`: explicit constant $C_p$
  and crossing single-factor bound $|S_n(\alpha)| \le C_p n^{p - s}$.
- `integral_trace_tensorSampleCov_pow_eq_leading_add_remainder`,
  `integral_re_trace_tensorSampleCov_pow_eq_leading_add_remainder`,
  `zpow_sub_sub_one_eq_pow_of_mem_sdiff_leadingCanonicalSeqFinset`,
  `norm_crossingMomentRemainder_le`,
  `norm_crossingMomentRemainder_le_pow`,
  `exists_norm_crossingMomentRemainder_le`: exact normalized trace moment
  decomposition and crossing remainder bounds.
## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 3: `\label{lem-E-noncrossing}`, `\label{thm-normalized-moment}`.
## Formalization notes
None.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_33687

/-! ### Non-Crossing Closed-Walk Expectations -/

private lemma integral_conj_pow_mul_pow_eq_absMoment {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → ℂ) (P : Measure Ω) (e : ℕ) :
    ∫ ω, star (ξ ω) ^ e * ξ ω ^ e ∂P = ((absMoment ξ P (2 * e) : ℝ) : ℂ) := by
  have hpt : ∀ ω : Ω, star (ξ ω) ^ e * ξ ω ^ e = ((‖ξ ω‖ ^ (2 * e) : ℝ) : ℂ) := fun ω ↦ by
    calc
      star (ξ ω) ^ e * ξ ω ^ e = (ξ ω * star (ξ ω)) ^ e := by rw [← mul_pow, mul_comm]
      _ = (((‖ξ ω‖ ^ 2 : ℝ) : ℂ)) ^ e := by
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      _ = ((‖ξ ω‖ ^ (2 * e) : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, ← pow_mul]
  simp_rw [hpt]; rw [integral_complex_ofReal, ← absMoment_def]

section NoncrossingWalkMoments

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- On any balanced moment graph $g(i, \alpha) \in \Delta^{(1)}(p; \alpha)$ under a probability
measure $P$, the closed-walk expectation $E(i, \alpha)$ equals the product of even absolute moments
$\prod_{a, b} m_{2 e(a, b)}$. -/
theorem walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph {p m n : ℕ}
    {i : Fin p → Fin n} {α : Fin p → Fin m} (hbal : IsBalancedMomentGraph i α) :
    walkEntryMoment ξ P i α =
      (((∏ a : Fin m, ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i α a b)) : ℝ) : ℂ) := by
  rw [walkEntryMoment_eq_prod, Complex.ofReal_prod]; refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [← hbal.reducedEdgeMult_eq_downEdgeMult a b, ← reducedEdgeMult_def i α a b,
    integral_conj_pow_mul_pow_eq_absMoment]
/-- Under admissible base entries and vanishing unit-difference mixed moments, for any leading
canonical sequence $\alpha \in \mathcal{C}_{s,p}^{(1)}$ and any $i : \mathrm{Fin}\, p \to
\mathrm{Fin}\, r$ whose moment graph is not balanced, $E(i, \alpha) = 0$. -/
theorem walkEntryMoment_eq_zero_of_not_isBalancedMomentGraph (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {s r p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) {i : Fin p → Fin r}
    (hnbal : ¬ IsBalancedMomentGraph i α) : walkEntryMoment ξ P i α = 0 := by
  rcases dichotomy_of_mem_leadingCanonicalSeqFinset hα i with hbal | ⟨a, b, habs⟩
  · exact absurd hbal hnbal
  · rw [walkEntryMoment_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    rw [abs_sub_comm] at habs
    exact hξ.integral_conj_pow_mul_pow_eq_zero_of_abs_sub_eq_one hmix habs
/-- Piecewise evaluation of $E(i, \alpha)$ for $\alpha \in \mathcal{C}_{s,p}^{(1)}$ under admissible
base entries and vanishing unit-difference mixed moments: $E(i, \alpha) = \prod_{a,b} m_{2e(a,b)}$
when $g(i, \alpha)$ is balanced, and $0$ otherwise. -/
theorem walkEntryMoment_of_mem_leadingCanonicalSeqFinset (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {s r p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) (i : Fin p → Fin r) :
    walkEntryMoment ξ P i α = if IsBalancedMomentGraph i α then
      (((∏ a : Fin s, ∏ b : Fin r, absMoment ξ P (2 * reducedEdgeMult i α a b)) : ℝ) : ℂ)
      else 0 := by
  by_cases hbal : IsBalancedMomentGraph i α
  · rw [ite_eq_left hbal, walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph hbal]
  · rw [ite_eq_right hbal, walkEntryMoment_eq_zero_of_not_isBalancedMomentGraph hξ hmix hα hbal]
/-- Under the off-diagonal mixed-moment vanishing condition $\mathbb{E}[\xi^p \overline{\xi}^q] = 0$
($p \neq q$) on a probability space, $E(i, \alpha)$ equals $\prod_{a,b} m_{2e(a,b)}$ if
$g(i, \alpha)$ is balanced and $0$ otherwise, for arbitrary sequences $i$ and $\alpha$. -/
theorem walkEntryMoment_of_isOffDiagMixedMomentZero (hoff : IsOffDiagMixedMomentZero ξ P)
    {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    walkEntryMoment ξ P i α = if IsBalancedMomentGraph i α then
      (((∏ a : Fin m, ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i α a b)) : ℝ) : ℂ)
      else 0 := by
  by_cases hbal : IsBalancedMomentGraph i α
  · rw [ite_eq_left hbal, walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph hbal]
  · rw [ite_eq_right hbal, walkEntryMoment_eq_prod]
    rw [isBalancedMomentGraph_iff] at hbal; push Not at hbal; obtain ⟨a, b, hne⟩ := hbal
    refine Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    simpa only [mul_comm] using isOffDiagMixedMomentZero_iff.mp hoff _ _ hne
/-- For $\alpha \in \mathcal{C}_{s,p}^{(1)}$ under admissible base entries and vanishing
unit-difference mixed moments, $S_n(\alpha)$ restricts to index sequences $i \in [n]^p$ forming a
balanced moment graph $g(i, \alpha) \in \Delta^{(1)}(p; \alpha)$. -/
theorem singleFactorMoment_eq_sum_filter_isBalancedMomentGraph (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (n : ℕ) {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    singleFactorMoment ξ P n α =
      ∑ i ∈ (Finset.univ : Finset (Fin p → Fin n)).filter (fun i ↦ IsBalancedMomentGraph i α),
        walkEntryMoment ξ P i α := by
  obtain ⟨hs, hsp, -⟩ := bounds_of_mem_leadingCanonicalSeqFinset hα
  rw [singleFactorMoment_eq_sum_walkEntryMoment hξ (hs.trans hsp) α]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
  rw [Finset.mem_filter] at hi
  exact walkEntryMoment_eq_zero_of_not_isBalancedMomentGraph hξ hmix hα
    (fun hbal ↦ hi ⟨Finset.mem_univ i, hbal⟩)

end NoncrossingWalkMoments

/-! ### Block-Deletion Recursion and Exact Non-Crossing Single-Factor Moments -/

section BlockInsertionCombinatorics

private lemma uPrev_lt_sub_interval {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v) :
    (u : ℕ) - 1 < p - ((v : ℕ) + 1 - (u : ℕ)) := by
  have := card_sub_interval_pos hu1 huv; have := Fin.le_iff_val_le_val.mp huv; omega
private def insertBlockSeq {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β) (mid : Fin ((v : ℕ) - (u : ℕ)) → β)
    (t : Fin p) : β :=
  have := card_sub_interval_pos hu1 huv; have := Fin.le_iff_val_le_val.mp huv
  if _ht1 : (t : ℕ) < (u : ℕ) then i' ⟨(t : ℕ), by omega⟩
  else if _ht2 : (t : ℕ) < (v : ℕ) then mid ⟨(t : ℕ) - (u : ℕ), by omega⟩
  else if _ht3 : (t : ℕ) = (v : ℕ) then i' ⟨(u : ℕ) - 1, by omega⟩
  else i' ⟨(t : ℕ) - ((v : ℕ) + 1 - (u : ℕ)), by omega⟩
private lemma insertBlockSeq_apply_v {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ))
    (huv : u ≤ v) (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β)
    (mid : Fin ((v : ℕ) - (u : ℕ)) → β) :
    insertBlockSeq u v hu1 huv i' mid v = i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩ := by
  have := Fin.le_iff_val_le_val.mp huv; dsimp [insertBlockSeq]
  rw [dite_eq_right (by omega), dite_eq_right (lt_irrefl _), dite_eq_left rfl]
private lemma insertBlockSeq_apply_uPrev {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ))
    (huv : u ≤ v) (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β)
    (mid : Fin ((v : ℕ) - (u : ℕ)) → β) :
    insertBlockSeq u v hu1 huv i' mid ⟨(u : ℕ) - 1, by omega⟩ =
      i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩ := by
  dsimp [insertBlockSeq]; rw [dite_eq_left (Nat.sub_lt hu1 Nat.zero_lt_one)]
private lemma deleteBlockSeq_insertBlockSeq {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ))
    (huv : u ≤ v) (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β)
    (mid : Fin ((v : ℕ) - (u : ℕ)) → β) :
    deleteBlockSeq u v (insertBlockSeq u v hu1 huv i' mid) = i' := by
  have := Fin.le_iff_val_le_val.mp huv; ext k; have hk := k.isLt
  rw [deleteBlockSeq_apply]; dsimp [insertBlockSeq]
  by_cases hku : (k : ℕ) < (u : ℕ)
  · have hval : (skipInterval u v k : ℕ) = (k : ℕ) := by simp [val_skipInterval, hku]
    rw [dite_eq_left (hval ▸ hku)]; congr 1; exact Fin.ext hval
  · have hval : (skipInterval u v k : ℕ) = (k : ℕ) + ((v : ℕ) + 1 - (u : ℕ)) := by
      rw [val_skipInterval, ite_eq_right hku]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)
private lemma extractMidSeq_insertBlockSeq {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ))
    (huv : u ≤ v) (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β)
    (mid : Fin ((v : ℕ) - (u : ℕ)) → β) :
    (fun j : Fin ((v : ℕ) - (u : ℕ)) ↦
      insertBlockSeq u v hu1 huv i' mid ⟨(u : ℕ) + (j : ℕ), by omega⟩) = mid := by
  ext j; dsimp [insertBlockSeq]; have hj := j.isLt
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
private lemma insertBlockSeq_deleteBlockSeq {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ))
    (huv : u ≤ v) {i : Fin p → β} (hiv : i v = i ⟨(u : ℕ) - 1, by omega⟩) :
    insertBlockSeq u v hu1 huv (deleteBlockSeq u v i)
      (fun j ↦ i ⟨(u : ℕ) + (j : ℕ), by omega⟩) = i := by
  have := Fin.le_iff_val_le_val.mp huv; ext t; dsimp [insertBlockSeq]; split_ifs with ht1 ht2 ht3
  · rw [deleteBlockSeq_apply]; congr 1; ext; simp [val_skipInterval, ht1]
  · congr 1; ext; dsimp; omega
  · have hskip : skipInterval u v ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩ =
        ⟨(u : ℕ) - 1, by omega⟩ := by
      ext; rw [val_skipInterval]; dsimp; rw [ite_eq_left (Nat.sub_lt hu1 Nat.zero_lt_one)]
    rw [deleteBlockSeq_apply, hskip, ← hiv, Fin.ext ht3]
  · rw [deleteBlockSeq_apply]; congr 1; ext; rw [val_skipInterval]; dsimp
    rw [ite_eq_right (by omega)]; omega
private def insertBlockEquiv {β : Type*} {p : ℕ} (u v : Fin p) (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v) :
    ((Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β) × (Fin ((v : ℕ) - (u : ℕ)) → β)) ≃
      {i : Fin p → β // i v = i ⟨(u : ℕ) - 1, by omega⟩} where
  toFun pm := ⟨insertBlockSeq u v hu1 huv pm.1 pm.2,
    (insertBlockSeq_apply_v u v hu1 huv pm.1 pm.2).trans
      (insertBlockSeq_apply_uPrev u v hu1 huv pm.1 pm.2).symm⟩
  invFun i := (deleteBlockSeq u v i.1, fun j ↦ i.1 ⟨(u : ℕ) + (j : ℕ), by omega⟩)
  left_inv pm := Prod.ext (deleteBlockSeq_insertBlockSeq u v hu1 huv pm.1 pm.2)
    (extractMidSeq_insertBlockSeq u v hu1 huv pm.1 pm.2)
  right_inv i := Subtype.ext (insertBlockSeq_deleteBlockSeq u v hu1 huv i.2)
private lemma prod_norm_sq_eq_prod_seqDeg_aux {Ω : Type*} (ξ : Ω → ℂ) {n d : ℕ}
    (f : Fin d → Fin n) (ω : Fin n → Ω) :
    (∏ j : Fin d, ‖ξ (ω (f j))‖ ^ 2) = ∏ b : Fin n, ‖ξ (ω b)‖ ^ (2 * seqDeg b f) := by
  rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin d))) f (fun j ↦ ‖ξ (ω (f j))‖ ^ 2)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hcon : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ f j = b), ‖ξ (ω (f j))‖ ^ 2) =
      ∏ _j ∈ Finset.univ.filter (fun j : Fin d ↦ f j = b), ‖ξ (ω b)‖ ^ 2 :=
    Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcon, Finset.prod_const, ← pow_mul, ← seqDeg_def]
private lemma isNoncrossingSeq_finCast {q r₁ r₂ : ℕ} (h : r₁ = r₂) {β : Fin q → Fin r₁}
    (hnc : IsNoncrossingSeq β) : IsNoncrossingSeq (fun k ↦ Fin.cast h (β k)) := by
  subst h; exact hnc
private lemma isBalancedMomentGraph_embedSeq_iff {q r m n : ℕ} (emb : Fin r ↪ Fin m)
    (i' : Fin q → Fin n) (β : Fin q → Fin r) :
    IsBalancedMomentGraph i' (embedSeq emb β) ↔ IsBalancedMomentGraph i' β := by
  rw [isBalancedMomentGraph_iff, isBalancedMomentGraph_iff]; constructor
  · intro h a' b
    have hu := upEdgeMult_embedSeq (Function.Embedding.refl (Fin n)) emb i' β a' b
    have hd := downEdgeMult_embedSeq (Function.Embedding.refl (Fin n)) emb i' β a' b
    rw [embedSeq_refl, Function.Embedding.refl_apply] at hu hd
    exact hu.symm.trans ((h (emb a') b).trans hd)
  · intro h c b
    by_cases hc : c ∈ (Finset.univ : Finset (Fin r)).map emb
    · obtain ⟨a', -, rfl⟩ := Finset.mem_map.mp hc
      have hu := upEdgeMult_embedSeq (Function.Embedding.refl (Fin n)) emb i' β a' b
      have hd := downEdgeMult_embedSeq (Function.Embedding.refl (Fin n)) emb i' β a' b
      rw [embedSeq_refl, Function.Embedding.refl_apply] at hu hd
      exact hu.trans ((h a' b).trans hd.symm)
    · have hu0 := upEdgeMult_embedSeq_eq_zero_of_notMem (Function.Embedding.refl (Fin n)) emb i' β
        (b := b) (Or.inl hc)
      have hd0 := downEdgeMult_embedSeq_eq_zero_of_notMem (Function.Embedding.refl (Fin n)) emb i' β
        (b := b) (Or.inl hc)
      rw [embedSeq_refl] at hu0 hd0; rw [hu0, hd0]
private lemma downEdgeMult_insertBlockSeq_block_eq {p m n : ℕ} {α : Fin p → Fin m} {a : Fin m}
    {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v)
    (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → Fin n) (mid : Fin ((v : ℕ) - (u : ℕ)) → Fin n)
    (b : Fin n) : downEdgeMult (insertBlockSeq u v hu1 huv i' mid) α a b =
      seqDeg b (Fin.cons (i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩) mid :
        Fin (((v : ℕ) - (u : ℕ)) + 1) → Fin n) := by
  let i := insertBlockSeq u v hu1 huv i' mid
  let cseq : Fin (((v : ℕ) - (u : ℕ)) + 1) → Fin n :=
    Fin.cons (i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩) mid
  let g : Fin (((v : ℕ) - (u : ℕ)) + 1) → Fin p :=
    Fin.cons v (fun j : Fin ((v : ℕ) - (u : ℕ)) ↦ ⟨(u : ℕ) + (j : ℕ), by omega⟩)
  have hg_val : ∀ x : Fin (((v : ℕ) - (u : ℕ)) + 1), i (g x) = cseq x := fun x ↦
    Fin.cases (insertBlockSeq_apply_v u v hu1 huv i' mid) (fun j ↦ by
      simp only [g, cseq, Fin.cons_succ]
      exact congrFun (extractMidSeq_insertBlockSeq u v hu1 huv i' mid) j) x
  change downEdgeMult i α a b = seqDeg b cseq; rw [downEdgeMult_def, seqDeg_def]
  refine (Finset.card_bij (fun x _ ↦ g x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ hgx ↦ ?_)
    (fun t ht ↦ ?_)).symm
  · have hmem : g x ∈ Finset.Icc u v := Fin.cases
      (by simp only [g, Fin.cons_zero]; exact Finset.mem_Icc.mpr ⟨huv, le_rfl⟩)
      (fun j ↦ by
        simp only [g, Fin.cons_succ]
        rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
        have := j.isLt; dsimp; omega) x
    rw [← hblock, Finset.mem_filter] at hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmem.2, (hg_val x).trans (Finset.mem_filter.mp hx).2⟩
  · refine Fin.cases (fun hgx ↦ Fin.cases (fun _ ↦ rfl) (fun j₂ hgx ↦ ?_) x₂ hgx)
      (fun j₁ hgx ↦ Fin.cases (fun hgx ↦ ?_) (fun j₂ hgx ↦ ?_) x₂ hgx) x₁ hgx
    · simp only [g, Fin.cons_zero, Fin.cons_succ] at hgx
      have hv := congrArg Fin.val hgx; have := j₂.isLt; dsimp at hv; omega
    · simp only [g, Fin.cons_zero, Fin.cons_succ] at hgx
      have hv := congrArg Fin.val hgx; have := j₁.isLt; dsimp at hv; omega
    · simp only [g, Fin.cons_succ] at hgx
      have hv := congrArg Fin.val hgx; dsimp at hv; exact congrArg Fin.succ (Fin.ext (by omega))
  · obtain ⟨hαt, hit⟩ := (Finset.mem_filter.mp ht).2
    have ht_mem : t ∈ Finset.Icc u v := hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαt⟩
    rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val] at ht_mem
    rcases eq_or_lt_of_le ht_mem.2 with htv | htv
    · have hg0 : g 0 = t := by simp [g, Fin.ext htv]
      exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hg_val 0, hg0]; exact hit⟩, hg0⟩
    · let j : Fin ((v : ℕ) - (u : ℕ)) := ⟨(t : ℕ) - (u : ℕ), by omega⟩
      have hgj : g j.succ = t := by
        simp only [g, Fin.cons_succ]; exact Fin.ext (by dsimp [j]; omega)
      exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [← hg_val j.succ, hgj]; exact hit⟩, hgj⟩
private lemma isBalancedMomentGraph_insertBlockSeq_iff {p m n : ℕ} {α : Fin p → Fin m} {a : Fin m}
    {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v)
    (i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → Fin n) (mid : Fin ((v : ℕ) - (u : ℕ)) → Fin n) :
    IsBalancedMomentGraph (insertBlockSeq u v hu1 huv i' mid) α ↔
      IsBalancedMomentGraph i' (deleteBlockSeq u v α) := by
  let i := insertBlockSeq u v hu1 huv i' mid
  have hiv : i v = i ⟨(u : ℕ) - 1, by omega⟩ :=
    (insertBlockSeq_apply_v u v hu1 huv i' mid).trans
      (insertBlockSeq_apply_uPrev u v hu1 huv i' mid).symm
  have hdel : deleteBlockSeq u v i = i' := deleteBlockSeq_insertBlockSeq u v hu1 huv i' mid
  have ha_up0 : ∀ b : Fin n, upEdgeMult i' (deleteBlockSeq u v α) a b = 0 := fun b ↦ by
    rw [upEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk; rw [deleteBlockSeq_apply] at hk
    exact skipInterval_notMem_Icc huv (finRotate _ k)
      (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩)
  have ha_dn0 : ∀ b : Fin n, downEdgeMult i' (deleteBlockSeq u v α) a b = 0 := fun b ↦ by
    rw [downEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk; rw [deleteBlockSeq_apply] at hk
    exact skipInterval_notMem_Icc huv k (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩)
  change IsBalancedMomentGraph i α ↔ IsBalancedMomentGraph i' (deleteBlockSeq u v α)
  rw [isBalancedMomentGraph_iff, isBalancedMomentGraph_iff]; constructor <;> intro h c b
  · rcases eq_or_ne c a with rfl | hca
    · rw [ha_up0 b, ha_dn0 b]
    · rw [← hdel, upEdgeMult_deleteBlockSeq_eq i α hu1 huv hblock hca hiv b,
        downEdgeMult_deleteBlockSeq_eq i α huv hblock hca b]; exact h c b
  · rcases eq_or_ne c a with rfl | hca
    · have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc i α hu1 huv hblock b
      rw [hiv] at htel; omega
    · rw [← upEdgeMult_deleteBlockSeq_eq i α hu1 huv hblock hca hiv b,
        ← downEdgeMult_deleteBlockSeq_eq i α huv hblock hca b, hdel]; exact h c b
private lemma singleFactorMoment_cast {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    (n : ℕ) {p₁ p₂ s₁ s₂ : ℕ} (hp : p₁ = p₂) (hs : s₁ = s₂) (α : Fin p₁ → Fin s₁) :
    singleFactorMoment ξ P n (fun k : Fin p₂ ↦ Fin.cast hs (α (Fin.cast hp.symm k))) =
      singleFactorMoment ξ P n α := by subst hp; subst hs; rfl
private lemma seqDeg_cast_seq {p₁ p₂ s₁ s₂ : ℕ} (hp : p₁ = p₂) (hs : s₁ = s₂)
    (α : Fin p₁ → Fin s₁) (b : Fin s₂) :
    seqDeg b (fun k : Fin p₂ ↦ Fin.cast hs (α (Fin.cast hp.symm k))) =
      seqDeg (Fin.cast hs.symm b) α := by subst hp; subst hs; rfl
private lemma prod_deleteBlock_eq_prod_erase {M : Type*} [CommMonoid M] {s p : ℕ}
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (huv : u ≤ v) (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v)
    (f : ℕ → M) :
    (∏ b : Fin (s - 1), f (seqDeg b (fun k : Fin (p - seqDeg a α) ↦
        Fin.cast (card_image_deleteBlockSeq_eq hα huv hblock)
          (deleteBlockCanonicalSeq u v α
            (Fin.cast (by rw [seqDeg_eq_of_filter_eq_Icc hblock]) k))))) =
      ∏ c ∈ (Finset.univ : Finset (Fin s)).erase a, f (seqDeg c α) := by
  have hcard := card_image_deleteBlockSeq_eq hα huv hblock
  have hdeg := seqDeg_eq_of_filter_eq_Icc hblock
  let φDel := canonicalizeEmbedding (deleteBlockSeq u v α)
  let emb : Fin (s - 1) ↪ Fin s := (Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans φDel
  have himg : (Finset.univ : Finset (Fin (s - 1))).map emb =
      (Finset.univ : Finset (Fin s)).erase a := by
    rw [← image_deleteBlockSeq_eq_erase hα huv hblock]
    ext c; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image]; constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨k, hk⟩ := (isCanonicalSeq_iff.mp
        (isCanonicalSeq_deleteBlockCanonicalSeq u v α)).1 (Fin.cast hcard.symm b)
      refine ⟨k, ?_⟩; change deleteBlockSeq u v α k = φDel (Fin.cast hcard.symm b)
      rw [← hk, deleteBlockCanonicalSeq_def, canonicalizeEmbedding_canonicalizeSeq]
    · rintro ⟨k, rfl⟩; refine ⟨Fin.cast hcard (deleteBlockCanonicalSeq u v α k), ?_⟩
      have hcast_k : Fin.cast hcard.symm (Fin.cast hcard (deleteBlockCanonicalSeq u v α k)) =
          deleteBlockCanonicalSeq u v α k := Fin.ext rfl
      change φDel (Fin.cast hcard.symm (Fin.cast hcard (deleteBlockCanonicalSeq u v α k))) = _
      rw [hcast_k, deleteBlockCanonicalSeq_def, canonicalizeEmbedding_canonicalizeSeq]
  rw [← himg, Finset.prod_map]; refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hca : emb b ≠ a := (Finset.mem_erase.mp
    (himg ▸ Finset.mem_map_of_mem emb (Finset.mem_univ b))).1
  rw [seqDeg_cast_seq (by rw [hdeg]) hcard (deleteBlockCanonicalSeq u v α) b,
    deleteBlockCanonicalSeq_def, ← seqDeg_canonicalizeEmbedding (deleteBlockSeq u v α)]
  exact congrArg f (seqDeg_deleteBlockSeq_eq huv hblock hca)
private lemma zpow_mul_prod_eq_div_mul_deleteBlock {n s p : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (huv : u ≤ v) (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v)
    (g : ℕ → ℝ) :
    (n : ℝ) ^ (1 - (s : ℤ)) * ∏ c : Fin s, g (seqDeg c α) =
      (g (seqDeg a α) / (n : ℝ)) * ((n : ℝ) ^ (1 - ((s - 1 : ℕ) : ℤ)) *
        ∏ b : Fin (s - 1), g (seqDeg b (fun k : Fin (p - seqDeg a α) ↦
          Fin.cast (card_image_deleteBlockSeq_eq hα huv hblock)
            (deleteBlockCanonicalSeq u v α
              (Fin.cast (by rw [seqDeg_eq_of_filter_eq_Icc hblock]) k))))) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hzpow : ((n : ℝ))⁻¹ * (n : ℝ) ^ (1 - ((s - 1 : ℕ) : ℤ)) = (n : ℝ) ^ (1 - (s : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hn0]; congr 1; omega
  have herase_mul := Finset.mul_prod_erase (Finset.univ : Finset (Fin s))
    (fun c : Fin s ↦ g (seqDeg c α)) (Finset.mem_univ a)
  rw [prod_deleteBlock_eq_prod_erase hα huv hblock g, ← herase_mul, ← hzpow, div_eq_mul_inv]; ring

end BlockInsertionCombinatorics

section NoncrossingRecursionAndExact

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma normMomentSum_eq_sum_fun_absMoment (hξ : IsAdmissibleBaseEntry ξ P) (n d : ℕ) :
    normMomentSum (absMoment ξ P) n d =
      ∑ f : Fin d → Fin n, ∏ b : Fin n, absMoment ξ P (2 * seqDeg b f) := by
  rw [normMomentSum_eq_integral_sum_norm_sq_pow hξ n d]
  have hexp : ∀ ω : Fin n → Ω, (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ d =
      ∑ f : Fin d → Fin n, ∏ b : Fin n, ‖ξ (ω b)‖ ^ (2 * seqDeg b f) := fun ω ↦ by
    rw [Fintype.sum_pow]; exact Finset.sum_congr rfl fun f _ ↦ prod_norm_sq_eq_prod_seqDeg_aux ξ f ω
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ ↦
    Integrable.fintype_prod_dep (E := fun _ ↦ Ω) (μ := fun _ ↦ P)
      (f := fun b x ↦ ‖ξ x‖ ^ (2 * seqDeg b f)) fun b ↦ hξ.integrable_norm_pow (2 * seqDeg b f)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ Ω)
    (μ := fun _ ↦ P) (fun b x ↦ ‖ξ x‖ ^ (2 * seqDeg b f))]
  exact Finset.prod_congr rfl fun b _ ↦ (absMoment_def ξ P (2 * seqDeg b f)).symm
private lemma sum_mid_prod_absMoment_cons_eq_div (hξ : IsAdmissibleBaseEntry ξ P) {n : ℕ}
    (hn : 1 ≤ n) (mLen : ℕ) (b₀ : Fin n) :
    (∑ mid : Fin mLen → Fin n,
        ∏ b : Fin n, absMoment ξ P (2 * seqDeg b (Fin.cons b₀ mid : Fin (mLen + 1) → Fin n))) =
      normMomentSum (absMoment ξ P) n (mLen + 1) / (n : ℝ) := by
  let F : Fin n → ℝ := fun x ↦ ∑ mid : Fin mLen → Fin n,
    ∏ b : Fin n, absMoment ξ P (2 * seqDeg b (Fin.cons x mid : Fin (mLen + 1) → Fin n))
  have hF_const : ∀ b₁ : Fin n, F b₁ = F b₀ := fun b₁ ↦ by
    let σ : Equiv.Perm (Fin n) := Equiv.swap b₀ b₁; dsimp only [F]
    rw [← (Equiv.arrowCongr (Equiv.refl (Fin mLen)) σ).sum_comp]
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [← Equiv.prod_comp σ]; refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hcons : (Fin.cons b₁ (Equiv.arrowCongr (Equiv.refl (Fin mLen)) σ mid) :
          Fin (mLen + 1) → Fin n) =
        fun j : Fin (mLen + 1) ↦ σ ((Fin.cons b₀ mid : Fin (mLen + 1) → Fin n) j) := by
      ext j; exact Fin.cases (by simp [σ]) (fun _ ↦ by simp [Equiv.arrowCongr]) j
    rw [hcons, show seqDeg (σ b) (fun j ↦ σ ((Fin.cons b₀ mid : Fin (mLen + 1) → Fin n) j)) =
      seqDeg b (Fin.cons b₀ mid : Fin (mLen + 1) → Fin n) by simp [seqDeg_def, σ.injective.eq_iff]]
  have hsum_F : ∑ b₁ : Fin n, F b₁ = normMomentSum (absMoment ξ P) n (mLen + 1) := by
    rw [normMomentSum_eq_sum_fun_absMoment hξ n (mLen + 1),
      ← (Fin.consEquiv fun _ : Fin (mLen + 1) ↦ Fin n).sum_comp, Fintype.sum_prod_type]; rfl
  have hn_mul : (n : ℝ) * F b₀ = normMomentSum (absMoment ξ P) n (mLen + 1) := by
    rw [← hsum_F, Finset.sum_congr rfl fun b₁ _ ↦ hF_const b₁, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact eq_div_of_mul_eq (by exact_mod_cast (by omega : n ≠ 0)) (by rwa [mul_comm])
private lemma walkEntryMoment_insertBlockSeq_eq_mul {p m n : ℕ} {α : Fin p → Fin m} {a : Fin m}
    {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v)
    {i' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → Fin n}
    (hbal' : IsBalancedMomentGraph i' (deleteBlockSeq u v α))
    (mid : Fin ((v : ℕ) - (u : ℕ)) → Fin n) :
    walkEntryMoment ξ P (insertBlockSeq u v hu1 huv i' mid) α =
      (((∏ b : Fin n, absMoment ξ P
          (2 * seqDeg b (Fin.cons (i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩) mid :
            Fin (((v : ℕ) - (u : ℕ)) + 1) → Fin n))) : ℝ) : ℂ) *
        walkEntryMoment ξ P i' (deleteBlockSeq u v α) := by
  let i := insertBlockSeq u v hu1 huv i' mid
  have hbal := (isBalancedMomentGraph_insertBlockSeq_iff hu1 huv hblock i' mid).mpr hbal'
  have hiv := (insertBlockSeq_apply_v u v hu1 huv i' mid).trans
    (insertBlockSeq_apply_uPrev u v hu1 huv i' mid).symm
  have hdel := deleteBlockSeq_insertBlockSeq u v hu1 huv i' mid
  change walkEntryMoment ξ P i α = _
  rw [walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph hbal,
    walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph hbal', ← Complex.ofReal_mul]; congr 1
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) _ (Finset.mem_univ a)]
  have ha_i : (∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i α a b)) =
      ∏ b : Fin n, absMoment ξ P
        (2 * seqDeg b (Fin.cons (i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩) mid :
          Fin (((v : ℕ) - (u : ℕ)) + 1) → Fin n)) := Finset.prod_congr rfl fun b _ ↦ by
    rw [hbal.reducedEdgeMult_eq_downEdgeMult a b,
      downEdgeMult_insertBlockSeq_block_eq hu1 huv hblock i' mid b]
  have ha_del : (∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i' (deleteBlockSeq u v α) a b)) =
      1 := Finset.prod_eq_one fun b _ ↦ by
    have h0 : downEdgeMult i' (deleteBlockSeq u v α) a b = 0 := by
      rw [downEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk; rw [deleteBlockSeq_apply] at hk
      exact skipInterval_notMem_Icc huv k (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩)
    rw [hbal'.reducedEdgeMult_eq_downEdgeMult, h0, mul_zero, absMoment_zero]
  have herase : (∏ c ∈ (Finset.univ : Finset (Fin m)).erase a,
        ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i α c b)) =
      ∏ c ∈ (Finset.univ : Finset (Fin m)).erase a,
        ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i' (deleteBlockSeq u v α) c b) :=
    Finset.prod_congr rfl fun c hc ↦ Finset.prod_congr rfl fun b _ ↦ by
      rw [reducedEdgeMult_def, reducedEdgeMult_def, ← hdel,
        upEdgeMult_deleteBlockSeq_eq i α hu1 huv hblock (Finset.mem_erase.mp hc).1 hiv b]
  rw [ha_i, herase, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun c ↦ ∏ b : Fin n, absMoment ξ P (2 * reducedEdgeMult i' (deleteBlockSeq u v α) c b))
    (Finset.mem_univ a), ha_del, one_mul]
private lemma singleFactorMoment_interior_deleteBlockCanonicalSeq (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {n s p : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    singleFactorMoment ξ P n α =
      ((normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) : ℝ) : ℂ) *
        singleFactorMoment ξ P n (deleteBlockCanonicalSeq u v α) := by
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  have huv_nat : (u : ℕ) ≤ (v : ℕ) := Fin.le_iff_val_le_val.mp huv
  have hdeg := seqDeg_eq_of_filter_eq_Icc hblock
  have hcard := card_image_deleteBlockSeq_eq hcan huv hblock
  let q := p - ((v : ℕ) + 1 - (u : ℕ)); let mLen := (v : ℕ) - (u : ℕ)
  let αSub : Fin q → Fin (s - 1) := fun k ↦ Fin.cast hcard (deleteBlockCanonicalSeq u v α k)
  have hαSub : αSub ∈ leadingCanonicalSeqFinset (s - 1) q :=
    (mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq (by omega)).mpr
      ⟨mem_canonicalSeqFinset.mpr ((isCanonicalSeq_deleteBlockCanonicalSeq u v α).finCast hcard),
        isNoncrossingSeq_finCast hcard
          ((bounds_of_mem_leadingCanonicalSeqFinset hα).2.2.deleteBlockCanonicalSeq u v)⟩
  let φDel := canonicalizeEmbedding (deleteBlockSeq u v α)
  have hemb_can : embedSeq φDel (deleteBlockCanonicalSeq u v α) = deleteBlockSeq u v α :=
    funext fun k ↦ by
      rw [embedSeq_apply, deleteBlockCanonicalSeq_def, canonicalizeEmbedding_canonicalizeSeq]
  let emb : Fin (s - 1) ↪ Fin s := (Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans φDel
  have hemb_sub : embedSeq emb αSub = deleteBlockSeq u v α := funext fun k ↦ by
    rw [embedSeq_apply]
    have hcast_k : Fin.cast hcard.symm (αSub k) = deleteBlockCanonicalSeq u v α k := Fin.ext rfl
    change φDel (Fin.cast hcard.symm (αSub k)) = deleteBlockSeq u v α k
    rw [hcast_k, ← embedSeq_apply, hemb_can]
  let S' := (Finset.univ : Finset (Fin q → Fin n)).filter
    (fun i' ↦ IsBalancedMomentGraph i' (deleteBlockSeq u v α))
  have hSn_del : singleFactorMoment ξ P n (deleteBlockCanonicalSeq u v α) =
      ∑ i' ∈ S', walkEntryMoment ξ P i' (deleteBlockSeq u v α) := by
    have hSn_eq : singleFactorMoment ξ P n (deleteBlockSeq u v α) =
        singleFactorMoment ξ P n αSub := by
      rw [← hemb_sub, singleFactorMoment_embedSeq hξ n emb αSub]
    rw [← singleFactorMoment_embedSeq hξ n φDel (deleteBlockCanonicalSeq u v α), hemb_can,
      hSn_eq, singleFactorMoment_eq_sum_filter_isBalancedMomentGraph hξ hmix n hαSub]
    refine (Finset.sum_congr ?_ fun i' _ ↦ ?_).symm
    · ext i'; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, ← hemb_sub,
        isBalancedMomentGraph_embedSeq_iff]
    · have hw := walkEntryMoment_embedSeq ξ P (Function.Embedding.refl (Fin n)) emb i' αSub
      rwa [embedSeq_refl, hemb_sub] at hw
  have hiv_of_bal : ∀ {i : Fin p → Fin n}, IsBalancedMomentGraph i α →
      i v = i ⟨(u : ℕ) - 1, by omega⟩ := fun {i} hbal ↦ by
    let uPrev : Fin p := ⟨(u : ℕ) - 1, by omega⟩
    have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc i α hu1 huv hblock (i uPrev)
    have heq := (isBalancedMomentGraph_iff.mp hbal) a (i uPrev)
    by_contra hne; rw [ite_eq_left rfl, ite_eq_right hne] at htel; omega
  rw [singleFactorMoment_eq_sum_filter_isBalancedMomentGraph hξ hmix n hα]
  have hbij : (∑ i ∈ (Finset.univ : Finset (Fin p → Fin n)).filter
        (fun i ↦ IsBalancedMomentGraph i α), walkEntryMoment ξ P i α) =
      ∑ pm ∈ S' ×ˢ (Finset.univ : Finset (Fin mLen → Fin n)),
        walkEntryMoment ξ P (insertBlockSeq u v hu1 huv pm.1 pm.2) α := by
    refine (Finset.sum_nbij
      (i := fun pm : (Fin q → Fin n) × (Fin mLen → Fin n) ↦ insertBlockSeq u v hu1 huv pm.1 pm.2)
      (s := S' ×ˢ (Finset.univ : Finset (Fin mLen → Fin n)))
      (t := (Finset.univ : Finset (Fin p → Fin n)).filter (fun i ↦ IsBalancedMomentGraph i α))
      (fun pm hpm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isBalancedMomentGraph_insertBlockSeq_iff hu1 huv hblock pm.1 pm.2).mpr
          (Finset.mem_filter.mp (Finset.mem_product.mp hpm).1).2⟩)
      (fun _ _ _ _ h ↦ (insertBlockEquiv u v hu1 huv).injective (Subtype.ext h))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hbal : IsBalancedMomentGraph i α := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    let pm := (insertBlockEquiv u v hu1 huv).symm ⟨i, hiv_of_bal hbal⟩
    have hpm_eq : insertBlockSeq u v hu1 huv pm.1 pm.2 = i :=
      congrArg Subtype.val ((insertBlockEquiv u v hu1 huv).apply_symm_apply ⟨i, hiv_of_bal hbal⟩)
    exact ⟨pm, Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isBalancedMomentGraph_insertBlockSeq_iff hu1 huv hblock pm.1 pm.2).mp (hpm_eq.symm ▸ hbal)⟩,
      Finset.mem_univ _⟩), hpm_eq⟩
  rw [hbij, Finset.sum_product]
  have hinner : ∀ i' ∈ S', (∑ mid : Fin mLen → Fin n,
        walkEntryMoment ξ P (insertBlockSeq u v hu1 huv i' mid) α) =
      ((normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) : ℝ) : ℂ) *
        walkEntryMoment ξ P i' (deleteBlockSeq u v α) := fun i' hi' ↦ by
    have hbal' : IsBalancedMomentGraph i' (deleteBlockSeq u v α) := (Finset.mem_filter.mp hi').2
    rw [Finset.sum_congr rfl fun mid _ ↦ walkEntryMoment_insertBlockSeq_eq_mul hu1 huv hblock
      hbal' mid, ← Finset.sum_mul, ← Complex.ofReal_sum,
      sum_mid_prod_absMoment_cons_eq_div hξ hn mLen
        (i' ⟨(u : ℕ) - 1, uPrev_lt_sub_interval u v hu1 huv⟩),
      show mLen + 1 = seqDeg a α by dsimp [mLen]; omega]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hSn_del]

/-- Exact product formula $S_n(\alpha) = n^{1 - s} \prod_{a=1}^s H_n(\deg_a(\alpha))$ for every
leading non-crossing canonical sequence $\alpha \in \mathcal{C}_{s,p}^{(1)}$ and $n \ge 1$ under
admissible base entries and vanishing unit-difference mixed moments. -/
theorem singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {n s p : ℕ} (hn : 1 ≤ n) {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    singleFactorMoment ξ P n α =
      (((n : ℝ) ^ (1 - (s : ℤ)) *
        ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α) : ℝ) : ℂ) := by
  have hs1 : 1 ≤ s := (bounds_of_mem_leadingCanonicalSeqFinset hα).1
  induction s, hs1 using Nat.le_induction generalizing p with
  | base =>
    have h1p : 1 ≤ p := (bounds_of_mem_leadingCanonicalSeqFinset hα).2.1
    have hbal_all : ∀ i : Fin p → Fin n, IsBalancedMomentGraph i α := fun i ↦ by
      rw [isBalancedMomentGraph_iff]; intro a b; rw [upEdgeMult_def, downEdgeMult_def]; congr 1
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
      exact fun _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    have hred_eq : ∀ (i : Fin p → Fin n) (b : Fin n),
        reducedEdgeMult i α 0 b = seqDeg b i := fun i b ↦ by
      rw [(hbal_all i).reducedEdgeMult_eq_downEdgeMult, downEdgeMult_def, seqDeg_def]; congr 1
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Subsingleton.elim (α t) 0, h⟩⟩
    have hdeg0 : seqDeg (0 : Fin 1) α = p := by simpa only [Fin.sum_univ_one] using sum_seqDeg_eq α
    rw [singleFactorMoment_eq_sum_walkEntryMoment hξ h1p α]
    have hterms : ∀ i : Fin p → Fin n, walkEntryMoment ξ P i α =
        (((∏ b : Fin n, absMoment ξ P (2 * seqDeg b i)) : ℝ) : ℂ) := fun i ↦ by
      rw [walkEntryMoment_eq_prod_absMoment_of_isBalancedMomentGraph (hbal_all i),
        Fin.prod_univ_one]
      exact congrArg Complex.ofReal (Finset.prod_congr rfl fun b _ ↦ by rw [hred_eq i b])
    simp_rw [hterms, ← Complex.ofReal_sum, ← normMomentSum_eq_sum_fun_absMoment hξ n p,
      Fin.prod_univ_one, hdeg0]; norm_num
  | succ s hs ih =>
    obtain ⟨a, u, v, hu1, huv, hblock⟩ :=
      exists_consecutive_block_of_mem_leadingCanonicalSeqFinset (by omega) hα
    have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset (s + 1) p hα
    have hdeg := seqDeg_eq_of_filter_eq_Icc hblock
    have hcard := card_image_deleteBlockSeq_eq hcan huv hblock
    have hα' := deleteBlock_mem_leadingCanonicalSeqFinset (by omega) hα huv hblock
    rw [singleFactorMoment_interior_deleteBlockCanonicalSeq hξ hmix (by omega) hn hα hu1 huv hblock,
      ← singleFactorMoment_cast ξ P n (p₂ := p - seqDeg a α) (by rw [hdeg]) hcard
        (deleteBlockCanonicalSeq u v α),
      ih hα', ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal
      (zpow_mul_prod_eq_div_mul_deleteBlock (by omega) hn hcan huv hblock
        (fun d ↦ normMomentSum (absMoment ξ P) n d)).symm
/-- Exact Euclidean norm-moment product formula
$S_n(\alpha) = n^{1 - s} \prod_{a=1}^s \mathbb{E}[\|y\|^{2\deg_a(\alpha)}]$ for every
$\alpha \in \mathcal{C}_{s,p}^{(1)}$ and $n \ge 1$ under admissible base entries and vanishing
unit-difference mixed moments. -/
theorem singleFactorMoment_eq_prod_integral_of_mem_leadingCanonicalSeqFinset
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P) {n s p : ℕ}
    (hn : 1 ≤ n) {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) :
    singleFactorMoment ξ P n α =
      (((n : ℝ) ^ (1 - (s : ℤ)) * ∏ a : Fin s, ∫ ω : Fin n → Ω,
        (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ seqDeg a α ∂Measure.pi (fun _ ↦ P) : ℝ) : ℂ) := by
  rw [singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset hξ hmix hn hα]
  simp_rw [← normMomentSum_eq_integral_sum_norm_sq_pow hξ n]
/-- Consecutive-block deletion recursion $S_n(\alpha) = \frac{H_n(\deg_a(\alpha))}{n} S_n(\alpha')$
for any consecutive occurrence block $\{t : \alpha_t = a\} = [u, v]$ ($u \le v$) of a leading
canonical sequence $\alpha \in \mathcal{C}_{s,p}^{(1)}$ with $s \ge 2$ and $n \ge 1$. -/
theorem singleFactorMoment_deleteBlockCanonicalSeq (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {n s p : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (huv : u ≤ v) (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    singleFactorMoment ξ P n α =
      ((normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) : ℝ) : ℂ) *
        singleFactorMoment ξ P n (deleteBlockCanonicalSeq u v α) := by
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  have hdeg := seqDeg_eq_of_filter_eq_Icc hblock
  have hcard := card_image_deleteBlockSeq_eq hcan huv hblock
  have hα' := deleteBlock_mem_leadingCanonicalSeqFinset hs hα huv hblock
  rw [← singleFactorMoment_cast ξ P n (p₂ := p - seqDeg a α) (by rw [hdeg]) hcard
      (deleteBlockCanonicalSeq u v α),
    singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset hξ hmix hn hα,
    singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset hξ hmix hn hα', ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal
    (zpow_mul_prod_eq_div_mul_deleteBlock (by omega) hn hcan huv hblock
      (fun d ↦ normMomentSum (absMoment ξ P) n d))
/-- Consecutive-block deletion recursion written in terms of the Euclidean norm moment
$\mathbb{E}[\|y\|^{2\deg_a(\alpha)}]$ and the canonically typed sequence in
$\mathcal{C}_{s-1, p-\deg_a(\alpha)}^{(1)}$ for any consecutive block $\{t : \alpha_t = a\} =
[u, v]$ ($u \le v$), $s \ge 2$, and $n \ge 1$. -/
theorem singleFactorMoment_eq_integral_div_mul_deleteBlock (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {n s p : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (huv : u ≤ v) (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    singleFactorMoment ξ P n α =
      (((∫ ω : Fin n → Ω, (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ seqDeg a α ∂Measure.pi (fun _ ↦ P)) /
        (n : ℝ) : ℝ) : ℂ) *
        singleFactorMoment ξ P n (fun k : Fin (p - seqDeg a α) ↦
          Fin.cast (card_image_deleteBlockSeq_eq
            (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) huv hblock)
            (deleteBlockCanonicalSeq u v α
              (Fin.cast (by rw [seqDeg_eq_of_filter_eq_Icc hblock]) k))) := by
  rw [singleFactorMoment_cast ξ P n (by rw [seqDeg_eq_of_filter_eq_Icc hblock])
    (card_image_deleteBlockSeq_eq
      (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) huv hblock)
    (deleteBlockCanonicalSeq u v α),
    ← normMomentSum_eq_integral_sum_norm_sq_pow hξ n (seqDeg a α),
    singleFactorMoment_deleteBlockCanonicalSeq hξ hmix hs hn hα huv hblock]

end NoncrossingRecursionAndExact

/-! ### Non-Vanishing Walk Vertex Bounds and Crossing Single-Factor Bounds -/

/-- Every crossing canonical sequence $\alpha \in \mathcal{C}_{s,p}$ satisfies $s + 2 \le p$. -/
theorem add_two_le_of_isCrossingSeq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) (hcr : IsCrossingSeq α) : s + 2 ≤ p := by
  obtain ⟨j₁, j₂, j₃, j₄, h12, h23, h34, he13, hne12, he24⟩ := isCrossingSeq_iff.mp hcr
  have hsurj : Function.Surjective α := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1
  have hdeg_ge1 : ∀ a : Fin s, 1 ≤ seqDeg a α := fun a ↦ by
    obtain ⟨t, rfl⟩ := hsurj a; rw [seqDeg_def, Finset.one_le_card]
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
  have hdeg1 : 2 ≤ seqDeg (α j₁) α := by
    rw [seqDeg_def, ← Finset.card_pair (h12.trans h23).ne]; refine Finset.card_le_card fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he13.symm⟩
  have hdeg2 : 2 ≤ seqDeg (α j₂) α := by
    rw [seqDeg_def, ← Finset.card_pair (h23.trans h34).ne]; refine Finset.card_le_card fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he24.symm⟩
  have hs2 : 1 < s := by
    simpa only [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨α j₁, α j₂, hne12⟩
  let R := ((Finset.univ : Finset (Fin s)).erase (α j₁)).erase (α j₂)
  have hmem2 : α j₂ ∈ (Finset.univ : Finset (Fin s)).erase (α j₁) :=
    Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
  have hcard_R : #R = s - 2 := by
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  have hsum_R : s - 2 ≤ ∑ a ∈ R, seqDeg a α :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_R] : s - 2 = ∑ _a ∈ R, 1).trans_le
      (Finset.sum_le_sum fun a _ ↦ hdeg_ge1 a)
  have hp_eq : p = seqDeg (α j₁) α + (seqDeg (α j₂) α + ∑ a ∈ R, seqDeg a α) := by
    dsimp only [R]; rw [Finset.add_sum_erase _ (fun a ↦ seqDeg a α) hmem2,
      Finset.add_sum_erase _ (fun a ↦ seqDeg a α) (Finset.mem_univ (α j₁)), sum_seqDeg_eq]
  omega
/-- For $s \ge 1$, the complement $\mathcal{C}_{s,p} \setminus \mathcal{C}_{s,p}^{(1)}$ consists
precisely of the crossing canonical sequences in $\mathcal{C}_{s,p}$. -/
theorem mem_sdiff_leadingCanonicalSeqFinset_iff {s p : ℕ} (hs : 1 ≤ s) {α : Fin p → Fin s} :
    α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p ↔
      α ∈ canonicalSeqFinset s p ∧ IsCrossingSeq α := by
  rw [Finset.mem_sdiff, mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq hs, isNoncrossingSeq_iff]
  tauto
/-- Explicit finite constant $C_p \ge 1$ depending only on $p$ and $m_1, \dots, m_{2p}$ that bounds
$|S_n(\alpha)| \le C_p n^{p - s}$ for all crossing canonical sequences
$\alpha \in \mathcal{C}_{s,p}$. -/
noncomputable def crossingMomentBoundConst (mSeq : ℕ → ℝ) (p : ℕ) : ℝ :=
  1 + (∑ r ∈ Finset.Icc 1 p, (#(canonicalSeqFinset r p) : ℝ)) *
    (1 + ∑ q ∈ Finset.Icc 1 (2 * p), |mSeq q|) ^ (2 * p)
theorem crossingMomentBoundConst_def (mSeq : ℕ → ℝ) (p : ℕ) :
    crossingMomentBoundConst mSeq p =
      1 + (∑ r ∈ Finset.Icc 1 p, (#(canonicalSeqFinset r p) : ℝ)) *
        (1 + ∑ q ∈ Finset.Icc 1 (2 * p), |mSeq q|) ^ (2 * p) := by rfl
/-- The crossing single-factor bound constant satisfies $1 \le C_p$ for all $m$ and $p$. -/
theorem one_le_crossingMomentBoundConst (mSeq : ℕ → ℝ) (p : ℕ) :
    1 ≤ crossingMomentBoundConst mSeq p := by
  rw [crossingMomentBoundConst_def]
  have h1 : 0 ≤ ∑ r ∈ Finset.Icc 1 p, (#(canonicalSeqFinset r p) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2 : 0 ≤ (1 + ∑ q ∈ Finset.Icc 1 (2 * p), |mSeq q|) ^ (2 * p) :=
    pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _
  linarith [mul_nonneg h1 h2]
private lemma norm_walkEntryMoment_le_edgeFactor_pow {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → ℂ) (P : Measure Ω) [IsProbabilityMeasure P] {p r s : ℕ}
    (i : Fin p → Fin r) (α : Fin p → Fin s) :
    ‖walkEntryMoment ξ P i α‖ ≤
      (1 + ∑ q ∈ Finset.Icc 1 (2 * p), |absMoment ξ P q|) ^ (2 * p) := by
  let B : ℝ := 1 + ∑ q ∈ Finset.Icc 1 (2 * p), |absMoment ξ P q|
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (2 * p)) fun q _ ↦ abs_nonneg (absMoment ξ P q)]
  let A : Finset (Fin s × Fin r) :=
    {ab : Fin s × Fin r | 0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2}
  have hsumA : ∑ ab ∈ A, (downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2) = 2 * p := by
    have hsub := Finset.sum_subset (s₁ := A) (Finset.subset_univ _)
      (f := fun ab : Fin s × Fin r ↦ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2)
      (fun ab _ hab ↦ by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hab; omega)
    rw [hsub, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
      sum_downEdgeMult_eq, sum_upEdgeMult_eq, two_mul]
  have hcardA : #A ≤ 2 * p :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_one] : #A = ∑ _ab ∈ A, 1).trans_le
      ((Finset.sum_le_sum fun ab hab ↦ (Finset.mem_filter.mp hab).2).trans_eq hsumA)
  rw [walkEntryMoment_eq_prod, ← Fintype.prod_prod_type (fun ab : Fin s × Fin r ↦
    ∫ ω, star (ξ ω) ^ downEdgeMult i α ab.1 ab.2 * ξ ω ^ upEdgeMult i α ab.1 ab.2 ∂P)]
  have hprod_sub : (∏ ab : Fin s × Fin r,
        ∫ ω, star (ξ ω) ^ downEdgeMult i α ab.1 ab.2 * ξ ω ^ upEdgeMult i α ab.1 ab.2 ∂P) =
      ∏ ab ∈ A,
        ∫ ω, star (ξ ω) ^ downEdgeMult i α ab.1 ab.2 * ξ ω ^ upEdgeMult i α ab.1 ab.2 ∂P := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun ab _ hab ↦ ?_).symm
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rw [show downEdgeMult i α ab.1 ab.2 = 0 by omega, show upEdgeMult i α ab.1 ab.2 = 0 by omega]
    simp
  rw [hprod_sub, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ab hab ↦ ?_).trans
    ((Finset.prod_const B).trans_le (pow_le_pow_right₀ hB1 hcardA))
  let q := downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2
  have hq_mem : q ∈ Finset.Icc 1 (2 * p) := Finset.mem_Icc.mpr
    ⟨(Finset.mem_filter.mp hab).2, hsumA ▸ Finset.single_le_sum
      (f := fun ab : Fin s × Fin r ↦ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2)
      (fun _ _ ↦ Nat.zero_le _) hab⟩
  have hnorm_le : ‖∫ ω, star (ξ ω) ^ downEdgeMult i α ab.1 ab.2 *
        ξ ω ^ upEdgeMult i α ab.1 ab.2 ∂P‖ ≤ absMoment ξ P q := by
    rw [absMoment_def]; exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [q, pow_add]))
  have habs_le := Finset.single_le_sum (f := fun q' ↦ |absMoment ξ P q'|)
    (fun _ _ ↦ abs_nonneg _) hq_mem
  dsimp only [B]; linarith [le_abs_self (absMoment ξ P q)]

section CrossingMomentBounds

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma abs_upEdgeMult_sub_downEdgeMult_ne_one_of_walkEntryMoment_ne_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P) {p r s : ℕ}
    {α : Fin p → Fin s} {i : Fin p → Fin r} (hne : walkEntryMoment ξ P i α ≠ 0)
    (a : Fin s) (b : Fin r) :
    |(upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)| ≠ 1 := fun habs ↦ hne <| by
  rw [walkEntryMoment_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
  rw [abs_sub_comm] at habs
  exact hξ.integral_conj_pow_mul_pow_eq_zero_of_abs_sub_eq_one hmix habs
/-- Under admissible base entries and vanishing unit-difference mixed moments, any canonical pair
$\alpha \in \mathcal{C}_{s,p}$ and $i \in \mathcal{C}_{r,p}$ with $E(i, \alpha) \neq 0$ satisfies
$r + s \le p + 1$. -/
theorem vertex_sum_le_succ_of_walkEntryMoment_ne_zero (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {p r s : ℕ} {α : Fin p → Fin s}
    {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p) (hi : i ∈ canonicalSeqFinset r p)
    (hne : walkEntryMoment ξ P i α ≠ 0) : r + s ≤ p + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := le_of_mem_canonicalSeqFinset hα; have := le_of_mem_canonicalSeqFinset hi; omega
  · by_cases hbal : IsBalancedMomentGraph i α
    · exact vertex_sum_le_succ_of_isBalancedMomentGraph hp hα hi hbal
    · have hle := vertex_sum_le_of_isUnbalancedMomentGraph hp hα hi
        (isUnbalancedMomentGraph_iff.mpr hbal)
        (abs_upEdgeMult_sub_downEdgeMult_ne_one_of_walkEntryMoment_ne_zero hξ hmix hne)
      omega
/-- Under admissible base entries and vanishing unit-difference mixed moments, if
$\alpha \in \mathcal{C}_{s,p}$ and $i \in \mathcal{C}_{r,p}$ satisfy $E(i, \alpha) \neq 0$ and
$r + s = p + 1$, then $g(i, \alpha) \in \Delta_0^{(1)}(p; \alpha)$ is a leading tree moment
graph. -/
theorem isLeadingTreeMomentGraph_of_walkEntryMoment_ne_zero_of_vertex_sum_eq
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P) {p r s : ℕ}
    {α : Fin p → Fin s} {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p)
    (hi : i ∈ canonicalSeqFinset r p) (hne : walkEntryMoment ξ P i α ≠ 0)
    (hsum : r + s = p + 1) : IsLeadingTreeMomentGraph i α := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := le_of_mem_canonicalSeqFinset hα; have := le_of_mem_canonicalSeqFinset hi; omega
  · by_cases hbal : IsBalancedMomentGraph i α
    · exact (isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph hp hα hi).mp
        ⟨hbal, hsum⟩
    · have hle := vertex_sum_le_of_isUnbalancedMomentGraph hp hα hi
        (isUnbalancedMomentGraph_iff.mpr hbal)
        (abs_upEdgeMult_sub_downEdgeMult_ne_one_of_walkEntryMoment_ne_zero hξ hmix hne)
      omega
/-- Under admissible base entries and vanishing unit-difference mixed moments, if $\alpha \in
\mathcal{C}_{s,p}$ is crossing and $i \in \mathcal{C}_{r,p}$ has $E(i, \alpha) \neq 0$, then
$r + s \le p$. -/
theorem vertex_sum_le_of_isCrossingSeq_of_walkEntryMoment_ne_zero (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) {p r s : ℕ} {α : Fin p → Fin s} {i : Fin p → Fin r}
    (hα : α ∈ canonicalSeqFinset s p) (hi : i ∈ canonicalSeqFinset r p) (hcr : IsCrossingSeq α)
    (hne : walkEntryMoment ξ P i α ≠ 0) : r + s ≤ p := by
  have hle := vertex_sum_le_succ_of_walkEntryMoment_ne_zero hξ hmix hα hi hne
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact False.elim (not_isLeadingTreeMomentGraph_of_isCrossingSeq hcr
      (isLeadingTreeMomentGraph_of_walkEntryMoment_ne_zero_of_vertex_sum_eq hξ hmix hα hi hne heq))
  · omega
/-- Under the off-diagonal mixed-moment vanishing condition $\mathbb{E}[\xi^p \overline{\xi}^q] = 0$
($p \neq q$) on a probability space, $E(i, \alpha) \neq 0$ implies that $g(i, \alpha)$ is a
balanced moment graph. -/
theorem isBalancedMomentGraph_of_isOffDiagMixedMomentZero_of_ne_zero
    (hoff : IsOffDiagMixedMomentZero ξ P) {p m n : ℕ} {i : Fin p → Fin n}
    {α : Fin p → Fin m} (hne : walkEntryMoment ξ P i α ≠ 0) : IsBalancedMomentGraph i α := by
  by_contra hnbal; apply hne
  rw [walkEntryMoment_of_isOffDiagMixedMomentZero hoff i α, ite_eq_right hnbal]
/-- Under admissible base entries and vanishing unit-difference mixed moments, for every crossing
canonical sequence $\alpha \in \mathcal{C}_{s,p}$, $|S_n(\alpha)| \le C_p n^{p - s}$ where
$C_p = \mathrm{crossingMomentBoundConst}\, m\, p$ depends only on $p$ and $m_1, \dots, m_{2p}$. -/
theorem norm_singleFactorMoment_le_crossingMomentBoundConst (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (n : ℕ) {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) (hcr : IsCrossingSeq α) :
    ‖singleFactorMoment ξ P n α‖ ≤
      crossingMomentBoundConst (absMoment ξ P) p * (n : ℝ) ^ (p - s) := by
  have hs2 : s + 2 ≤ p := add_two_le_of_isCrossingSeq hα hcr
  let B : ℝ := (1 + ∑ q ∈ Finset.Icc 1 (2 * p), |absMoment ξ P q|) ^ (2 * p)
  have hB_nn : 0 ≤ B := pow_nonneg (add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _
  rw [singleFactorMoment_eq_sum_canonicalSeq hξ (by omega) α]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun r ↦ (#(canonicalSeqFinset r p) : ℝ) * (B * (n : ℝ) ^ (p - s))) fun r hr ↦ ?_).trans
      ?_)
  · have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [Finset.mul_sum, ← nsmul_eq_mul (a := B * (n : ℝ) ^ (p - s)), ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hne : walkEntryMoment ξ P i α = 0
    · rw [hne, norm_zero, mul_zero]; exact mul_nonneg hB_nn (pow_nonneg (Nat.cast_nonneg n) _)
    · have hrs := vertex_sum_le_of_isCrossingSeq_of_walkEntryMoment_ne_zero hξ hmix hα hi hcr hne
      have hdesc_le : (Nat.descFactorial n r : ℝ) ≤ (n : ℝ) ^ (p - s) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one.mpr hr1
          simp [Nat.descFactorial_succ, zero_pow (by omega : p - s ≠ 0)]
        · exact (Nat.cast_le.mpr (Nat.descFactorial_le_pow n r)).trans
            ((Nat.cast_pow n r).trans_le (pow_le_pow_right₀ (by exact_mod_cast hn_pos) (by omega)))
      rw [mul_comm B]
      exact mul_le_mul hdesc_le (norm_walkEntryMoment_le_edgeFactor_pow ξ P i α)
        (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg n) _)
  · rw [← Finset.sum_mul, ← mul_assoc, crossingMomentBoundConst_def]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg n) _)
/-- Single-factor crossing bound $|S_n(\alpha)| \le C_p n^{p - s}$ stated directly for
$\alpha \in \mathcal{C}_{s,p} \setminus \mathcal{C}_{s,p}^{(1)}$ with $s \ge 1$. -/
theorem norm_singleFactorMoment_le_of_mem_sdiff_leadingCanonicalSeqFinset
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P) (n : ℕ)
    {s p : ℕ} (hs : 1 ≤ s) {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p) :
    ‖singleFactorMoment ξ P n α‖ ≤
      crossingMomentBoundConst (absMoment ξ P) p * (n : ℝ) ^ (p - s) := by
  obtain ⟨hcan, hcr⟩ := (mem_sdiff_leadingCanonicalSeqFinset_iff hs).mp hα
  exact norm_singleFactorMoment_le_crossingMomentBoundConst hξ hmix n hcan hcr
/-- Existential form of the crossing single-factor bound: for every $p \in \mathbb{N}$, there exists
$C_p \ge 1$ depending only on $p$ and $(\xi, P)$ such that $|S_n(\alpha)| \le C_p n^{p - s}$ for all
$n, s$ and all crossing canonical sequences $\alpha \in \mathcal{C}_{s,p}$. -/
theorem exists_norm_singleFactorMoment_le_of_isCrossingSeq (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (p : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (n s : ℕ) (α : Fin p → Fin s),
      α ∈ canonicalSeqFinset s p → IsCrossingSeq α →
        ‖singleFactorMoment ξ P n α‖ ≤ C * (n : ℝ) ^ (p - s) :=
  ⟨crossingMomentBoundConst (absMoment ξ P) p, one_le_crossingMomentBoundConst _ p,
    fun n _ _ hα hcr ↦ norm_singleFactorMoment_le_crossingMomentBoundConst hξ hmix n hα hcr⟩

end CrossingMomentBounds

/-! ### Exact Normalized Moment Formula and Crossing Remainder Bound -/

/-- For every crossing sequence $\alpha \in \mathcal{C}_{s,p} \setminus \mathcal{C}_{s,p}^{(1)}$
with $s \ge 1$, $p - s - 1 \ge 1$ is nonnegative, so the integer power
$n^{(p : \mathbb{Z}) - s - 1}$ coincides with the natural-number power $n^{p - s - 1}$. -/
theorem zpow_sub_sub_one_eq_pow_of_mem_sdiff_leadingCanonicalSeqFinset {s p : ℕ}
    (hs : 1 ≤ s) {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p) (n : ℕ) :
    (n : ℝ) ^ ((p : ℤ) - (s : ℤ) - 1) = (n : ℝ) ^ (p - s - 1) := by
  obtain ⟨hcan, hcr⟩ := (mem_sdiff_leadingCanonicalSeqFinset_iff hs).mp hα
  have hs2 : s + 2 ≤ p := add_two_le_of_isCrossingSeq hcan hcr
  rw [show (p : ℤ) - (s : ℤ) - 1 = ((p - s - 1 : ℕ) : ℤ) by omega, zpow_natCast]

section NormalizedMomentDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact decomposition of the normalized raw trace moment $n^{-k} \mathbb{E}[\mathrm{Tr}\,
M_{n,k,m}^p]$ ($n \ge 1$, $p \ge 1$) into the leading non-crossing sum over
$\mathcal{C}_{s,p}^{(1)}$ plus the crossing remainder $R_{n,k,m}^{(p)}$. -/
theorem integral_trace_tensorSampleCov_pow_eq_leading_add_remainder
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    {n k m p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (τ : ℕ → ℝ)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℂ) ^ k)) * ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P =
      (1 / ((n : ℂ) ^ k)) * (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) *
          ((((n : ℝ) ^ (1 - (s : ℤ)) *
            ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k : ℝ) : ℂ)) +
        crossingMomentRemainder ξ P τ n k m p := by
  rw [integral_trace_tensorSampleCov_pow_eq_sum_canonicalSeq hξ hp τ hy,
    crossingMomentRemainder_def, ← one_div ((n : ℂ) ^ k), ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sdiff (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p), add_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun α hα ↦ ?_)
  rw [singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset hξ hmix hn hα, ← Complex.ofReal_pow]
/-- Real-valued exact decomposition of $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, M_{n,k,m}^p]$
($n \ge 1$, $p \ge 1$) into the leading non-crossing sum plus $\mathrm{Re}\, R_{n,k,m}^{(p)}$. -/
theorem integral_re_trace_tensorSampleCov_pow_eq_leading_add_remainder
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    {n k m p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (τ : ℕ → ℝ)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℝ) ^ k)) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P =
      (1 / ((n : ℝ) ^ k)) * (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))) *
          ((n : ℝ) ^ (1 - (s : ℤ)) *
            ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k) +
        (crossingMomentRemainder ξ P τ n k m p).re := by
  have hmain := congrArg Complex.re
    (integral_trace_tensorSampleCov_pow_eq_leading_add_remainder hξ hmix hn hp τ hy)
  have htr : (∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P) =
      ((∫ ω, ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (coe_re_trace_tensorSampleCov_pow τ (fun α l b ↦ y α l b ω) p).symm)]
    exact integral_complex_ofReal
  have hlhs : ((1 / ((n : ℂ) ^ k)) *
      ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P).re =
      (1 / ((n : ℝ) ^ k)) *
        ∫ ω, ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P := by
    rw [htr, show (1 / ((n : ℂ) ^ k)) = ((1 / ((n : ℝ) ^ k) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.add_re, hlhs, show ((1 / ((n : ℂ) ^ k)) *
      (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) *
          ((((n : ℝ) ^ (1 - (s : ℤ)) *
            ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k : ℝ) : ℂ))) =
      (((1 / ((n : ℝ) ^ k)) * (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))) *
          ((n : ℝ) ^ (1 - (s : ℤ)) *
            ∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re] at hmain
  exact hmain
/-- Upper bound on the crossing remainder $R_{n,k,m}^{(p)}$ for $n \ge 1$ under admissible base
entries and vanishing unit-difference mixed moments, with integer exponent
$(p : \mathbb{Z}) - s - 1$. -/
theorem norm_crossingMomentRemainder_le (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (τ : ℕ → ℝ) {n k m p : ℕ} (hn : 1 ≤ n) :
    ‖crossingMomentRemainder ξ P τ n k m p‖ ≤
      ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
        |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
          (crossingMomentBoundConst (absMoment ξ P) p * (n : ℝ) ^ ((p : ℤ) - (s : ℤ) - 1)) ^ k := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [crossingMomentRemainder_def, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _)) (by positivity)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs_mem ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α hα ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_mem).1
  have hwt : ‖∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)‖ =
      |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| := by
    rw [show (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) =
      ((∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_pow, hwt]
  have hSn := norm_singleFactorMoment_le_of_mem_sdiff_leadingCanonicalSeqFinset hξ hmix n hs1 hα
  have hzpow : ((n : ℝ))⁻¹ * (n : ℝ) ^ (p - s) = (n : ℝ) ^ ((p : ℤ) - (s : ℤ) - 1) := by
    obtain ⟨hcan, hcr⟩ := (mem_sdiff_leadingCanonicalSeqFinset_iff hs1).mp hα
    have hs2 : s + 2 ≤ p := add_two_le_of_isCrossingSeq hcan hcr
    rw [← zpow_neg_one, ← zpow_natCast (n : ℝ) (p - s), ← zpow_add₀ hn0]; congr 1; omega
  calc
    ((n : ℝ) ^ k)⁻¹ * (|∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
        ‖singleFactorMoment ξ P n α‖ ^ k)
      = |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
          ((((n : ℝ))⁻¹ * ‖singleFactorMoment ξ P n α‖) ^ k) := by rw [mul_pow, inv_pow]; ring
    _ ≤ |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
          ((((n : ℝ))⁻¹ *
            (crossingMomentBoundConst (absMoment ξ P) p * (n : ℝ) ^ (p - s))) ^ k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hSn (by positivity)) k) (abs_nonneg _)
    _ = |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
          (crossingMomentBoundConst (absMoment ξ P) p *
            (n : ℝ) ^ ((p : ℤ) - (s : ℤ) - 1)) ^ k := by
        congr 2; rw [← mul_assoc, mul_comm ((n : ℝ))⁻¹, mul_assoc, hzpow]
/-- Upper bound on the crossing remainder $R_{n,k,m}^{(p)}$ for $n \ge 1$ written with natural
exponent $p - s - 1$. -/
theorem norm_crossingMomentRemainder_le_pow (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (τ : ℕ → ℝ) {n k m p : ℕ} (hn : 1 ≤ n) :
    ‖crossingMomentRemainder ξ P τ n k m p‖ ≤
      ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
        |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
          (crossingMomentBoundConst (absMoment ξ P) p * (n : ℝ) ^ (p - s - 1)) ^ k := by
  refine (norm_crossingMomentRemainder_le hξ hmix τ hn).trans (Finset.sum_le_sum fun s hs_mem ↦
    Finset.sum_le_sum fun α hα ↦ ?_)
  rw [zpow_sub_sub_one_eq_pow_of_mem_sdiff_leadingCanonicalSeqFinset (Finset.mem_Icc.mp hs_mem).1
    hα n]
/-- Existential form of the crossing remainder bound: for every $p \in \mathbb{N}$, there exists
$C_p \ge 1$ depending only on $p$ and $(\xi, P)$ bounding $\|R_{n,k,m}^{(p)}\|$ for all weights
$\tau$ and dimensions $n \ge 1$, $k, m$. -/
theorem exists_norm_crossingMomentRemainder_le (hξ : IsAdmissibleBaseEntry ξ P)
    (hmix : IsUnitDiffMixedMomentZero ξ P) (p : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (τ : ℕ → ℝ) (n k m : ℕ), 1 ≤ n →
      ‖crossingMomentRemainder ξ P τ n k m p‖ ≤
        ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqFinset s p \ leadingCanonicalSeqFinset s p,
          |∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, τ (φ (α t))| *
            (C * (n : ℝ) ^ ((p : ℤ) - (s : ℤ) - 1)) ^ k :=
  ⟨crossingMomentBoundConst (absMoment ξ P) p, one_le_crossingMomentBoundConst _ p,
    fun τ _ _ _ hn ↦ norm_crossingMomentRemainder_le hξ hmix τ hn⟩

end NormalizedMomentDecomposition

end Papers.arxiv_2610_33687
