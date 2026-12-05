module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Soft GRAND under Channel
   Switching and Drift", arXiv:2608.22685 (v2), https://arxiv.org/abs/2608.22685. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_22685.RankCollision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Basic
/-! # Finite-Block Reliability under Posterior Mismatch and Reused-Codebook Corollaries
Formalizes Section III and Section VI (`\mathcal{E}_n(Q, p; r^n)`, `\Delta P_{\mathrm{e}}^\pi`)
of Behrooz Razeghi, *Soft GRAND under Channel Switching and Drift* (`arXiv:2608.22685v2`,
`main_arXiv_v2.tex` lines `171, 178, 185, 188, 199, 222, 236, 561–574`).

## Main definitions & results
`codebookSize`, `queryBudget`, `falseAcceptCollisionBound`, `condEnsembleError`,
`excessEnsembleError`, `timeAvgBlockError`, `allCodebooks`, `codebookEnsembleAvg`,
`condCodebookError`, `blockCodebookError`, `timeAvgEnsembleCodebookError_le_dynamic_bound`,
`tendsto_timeAvgEnsembleCodebookError_zero`, `condCodebookError_eq_likelihood_ratio`,
`blockCodebookError_eq_likelihood_ratio`, `reusedCodebook_ensemble_timeAvgBlockError_le`,
`exists_reusedCodebook_timeAvgBlockError_le`, `dynamicReliability_nonvacuity_witness`. -/
public section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory

namespace Papers.arxiv_2608_22685

/-! ### 1. Random-subset codebook size $M_n$ and GRANDAB query budget $\tau_n$ -/
section CodebookAndBudget
/-- Random-subset codebook size $M_n = \lfloor a^{nR} \rfloor$. -/
@[expose] def codebookSize (a n : ℕ) (R : ℝ) : ℕ := ⌊(a : ℝ) ^ ((n : ℝ) * R)⌋₊
lemma codebookSize_def (a n : ℕ) (R : ℝ) : codebookSize a n R = ⌊(a : ℝ) ^ ((n : ℝ) * R)⌋₊ := by rfl
/-- GRANDAB query budget $\tau_n = \lfloor a^{n\gamma} \rfloor$. -/
@[expose] def queryBudget (a n : ℕ) (γ : ℝ) : ℕ := ⌊(a : ℝ) ^ ((n : ℝ) * γ)⌋₊
lemma queryBudget_def (a n : ℕ) (γ : ℝ) : queryBudget a n γ = ⌊(a : ℝ) ^ ((n : ℝ) * γ)⌋₊ := by rfl
/-- The floor `(codebookSize a n R : ℝ)` is bounded above by `a ^ (n * R)`. -/
theorem codebookSize_le_rpow (a n : ℕ) (R : ℝ) :
    (codebookSize a n R : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * R) := by
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg a) _)
/-- The floor `(queryBudget a n γ : ℝ)` is bounded above by `a ^ (n * γ)`. -/
theorem queryBudget_le_rpow (a n : ℕ) (γ : ℝ) :
    (queryBudget a n γ : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * γ) := by
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg a) _)
/-- For `1 ≤ a` and `0 ≤ R`, the codebook size satisfies `1 ≤ codebookSize a n R`. -/
theorem one_le_codebookSize {a n : ℕ} {R : ℝ} (ha : 1 ≤ a) (hR : 0 ≤ R) :
    1 ≤ codebookSize a n R := by
  exact Nat.le_floor <| by
    simpa using Real.one_le_rpow (by exact_mod_cast ha) (mul_nonneg (Nat.cast_nonneg n) hR)
/-- For `1 ≤ a` and `0 ≤ γ`, the query budget satisfies `1 ≤ queryBudget a n γ`. -/
theorem one_le_queryBudget {a n : ℕ} {γ : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) :
    1 ≤ queryBudget a n γ := by exact one_le_codebookSize ha hγ
/-- For `1 ≤ a` and `R ≤ 1`, the codebook size satisfies `codebookSize a n R ≤ a ^ n`. -/
theorem codebookSize_le_pow {a n : ℕ} {R : ℝ} (ha : 1 ≤ a) (hR : R ≤ 1) :
    codebookSize a n R ≤ a ^ n := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hle : (codebookSize a n R : ℝ) ≤ ((a ^ n : ℕ) : ℝ) :=
    (codebookSize_le_rpow a n R).trans <| (Real.rpow_le_rpow_of_exponent_le ha1
      (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n))).trans_eq
      (by rw [mul_one, Real.rpow_natCast, Nat.cast_pow])
  exact_mod_cast hle
/-- If `G > queryBudget a n γ = ⌊a ^ (n * γ)⌋₊`, then `a ^ (n * γ) < G`. -/
theorem rpow_lt_of_queryBudget_lt {a n G : ℕ} {γ : ℝ} (h : queryBudget a n γ < G) :
    (a : ℝ) ^ ((n : ℝ) * γ) < (G : ℝ) := by exact Nat.lt_of_floor_lt h
/-- Integer-floor log-rank step: `G > τ_n → n * γ < log_a G`. -/
theorem mul_lt_logb_of_queryBudget_lt {a n G : ℕ} {γ : ℝ} (ha : 2 ≤ a)
    (h : queryBudget a n γ < G) : (n : ℝ) * γ < Real.logb a (G : ℝ) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by positivity
  exact (Real.logb_rpow ha0 ha1.ne').symm.trans_lt
    (Real.logb_lt_logb ha1 (Real.rpow_pos_of_pos ha0 _) (rpow_lt_of_queryBudget_lt h))
/-- Abandonment event decomposition. -/
theorem selfInfo_gt_or_mismatch_gt_of_queryBudget_lt {a n G : ℕ} {γ h δ J Δ : ℝ}
    (ha : 2 ≤ a) (hG : queryBudget a n γ < G) (hrank : Real.logb a (G : ℝ) ≤ J + Δ) :
    (n : ℝ) * (h + δ) < J ∨ (n : ℝ) * (γ - h - δ) < Δ := by
  have hlog := mul_lt_logb_of_queryBudget_lt ha hG; by_contra! hnot; linarith
end CodebookAndBudget

/-! ### 2. Exact conditional random-subset decoding-error functional and codebook averaging -/
section ConditionalEnsembleError
/-- False-acceptance collision bound `(M - 1) * (τ - 1) / (a ^ n - 1)`. -/
@[expose] def falseAcceptCollisionBound (a n M τ : ℕ) : ℝ :=
  ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((a ^ n - 1 : ℕ) : ℝ)
lemma falseAcceptCollisionBound_def (a n M τ : ℕ) : falseAcceptCollisionBound a n M τ =
    ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((a ^ n - 1 : ℕ) : ℝ) := by rfl
@[simp] theorem falseAcceptCollisionBound_nonneg (a n M τ : ℕ) :
    0 ≤ falseAcceptCollisionBound a n M τ := by rw [falseAcceptCollisionBound_def]; positivity
variable {E : Type*} [Fintype E]
/-- Section VI exact conditional random-subset decoding-error functional (`\mathcal{E}_n`). -/
def condEnsembleError (M τ : ℕ) (Q p : E → ℝ) : ℝ :=
  ∑ e : E, p e * subEnsembleErrProb (Fintype.card E) M (queryRank Q e) τ
lemma condEnsembleError_def (M τ : ℕ) (Q p : E → ℝ) : condEnsembleError M τ Q p =
    ∑ e : E, p e * subEnsembleErrProb (Fintype.card E) M (queryRank Q e) τ := by rfl
/-- Policy excess decoding-error functional (`\Delta P_{\mathrm{e}}^\pi`, Section VI). -/
def excessEnsembleError (M τ : ℕ) (Q p : E → ℝ) : ℝ :=
  condEnsembleError M τ Q p - condEnsembleError M τ p p
lemma excessEnsembleError_def (M τ : ℕ) (Q p : E → ℝ) :
    excessEnsembleError M τ Q p = condEnsembleError M τ Q p - condEnsembleError M τ p p := by rfl
@[simp, grind =] theorem excessEnsembleError_self (M τ : ℕ) (p : E → ℝ) :
    excessEnsembleError M τ p p = 0 := by rw [excessEnsembleError_def, sub_self]
/-- Nonnegativity of `condEnsembleError M τ Q p` when `p` is nonnegative. -/
theorem condEnsembleError_nonneg (M τ : ℕ) (Q : E → ℝ) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) :
    0 ≤ condEnsembleError M τ Q p := by
  rw [condEnsembleError_def]; exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (hp e) (subEnsembleErrProb_nonneg (Fintype.card E) M (one_le_queryRank Q e) τ)
/-- Upper bound `condEnsembleError M τ Q p ≤ 1` when `p` is a nonnegative sub-probability law. -/
theorem condEnsembleError_le_one (M τ : ℕ) (Q : E → ℝ) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hsum : (∑ e : E, p e) ≤ 1) : condEnsembleError M τ Q p ≤ 1 := by
  rw [condEnsembleError_def]; exact (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (subEnsembleErrProb_le_one _ M _ τ) (hp e)).trans (by simpa)
/-- Decomposition of `condEnsembleError` into abandonment plus false-acceptance collision ratio. -/
theorem condEnsembleError_le_abandonProb_add {M τ : ℕ} (hN : 2 ≤ Fintype.card E)
    (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card E) (Q : E → ℝ) {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hsum : (∑ e : E, p e) ≤ 1) :
    condEnsembleError M τ Q p ≤
      (∑ e : E, p e * (if τ < queryRank Q e then (1 : ℝ) else 0)) +
        ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((Fintype.card E - 1 : ℕ) : ℝ) := by
  let c : ℝ := ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((Fintype.card E - 1 : ℕ) : ℝ)
  have hc : 0 ≤ c := by positivity
  calc condEnsembleError M τ Q p
      ≤ ∑ e : E, p e * ((if τ < queryRank Q e then (1 : ℝ) else 0) + c) :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
          (subEnsembleErrProb_le_ite_add hN hM1 hMN (one_le_queryRank Q e)) (hp e)
    _ = (∑ e : E, p e * (if τ < queryRank Q e then (1 : ℝ) else 0)) + (∑ e : E, p e) * c := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (∑ e : E, p e * (if τ < queryRank Q e then (1 : ℝ) else 0)) + 1 * c :=
        add_le_add_right (mul_le_mul_of_nonneg_right hsum hc) _
    _ = (∑ e : E, p e * (if τ < queryRank Q e then (1 : ℝ) else 0)) + c := by rw [one_mul]
variable {A R : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
/-- Deterministic-codebook GRANDAB decoding-error indicator (`1` if abandonment or false accept). -/
def codewordGrandabErr [DecidableEq A] (C : Finset (Fin n → A)) (h : R → (Fin n → A)) (r : R)
    (Q : (Fin n → A) → ℝ) (τ : ℕ) (x : Fin n → A) : ℝ :=
  have _ : Decidable (τ < queryRank Q (x - h r) ∨
    ∃ x' ∈ C.erase x, queryRank Q (x' - h r) < queryRank Q (x - h r)) := Classical.propDecidable _
  if τ < queryRank Q (x - h r) ∨
      ∃ x' ∈ C.erase x, queryRank Q (x' - h r) < queryRank Q (x - h r) then 1 else 0
/-- Nonnegativity of `codewordGrandabErr`. -/
theorem codewordGrandabErr_nonneg [DecidableEq A] (C : Finset (Fin n → A)) (h : R → (Fin n → A))
    (r : R) (Q : (Fin n → A) → ℝ) (τ : ℕ) (x : Fin n → A) :
    0 ≤ codewordGrandabErr C h r Q τ x := by
  unfold codewordGrandabErr; split_ifs <;> norm_num
private def strictlyPrecedingWords (h : R → (Fin n → A)) (r : R) (Q : (Fin n → A) → ℝ)
    (x : Fin n → A) : Finset (Fin n → A) :=
  Finset.univ.filter fun x' : Fin n → A ↦ queryRank Q (x' - h r) < queryRank Q (x - h r)
private lemma strictlyPrecedingWords_subset_erase [DecidableEq A] (h : R → (Fin n → A)) (r : R)
    (Q : (Fin n → A) → ℝ) (x : Fin n → A) :
    strictlyPrecedingWords h r Q x ⊆ Finset.univ.erase x := fun x' hx' ↦ by
  simp only [strictlyPrecedingWords, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
  exact Finset.mem_erase.mpr ⟨fun hEq ↦ hx'.ne (by rw [hEq]), Finset.mem_univ x'⟩
private lemma card_strictlyPrecedingWords (h : R → (Fin n → A)) (r : R)
    (Q : (Fin n → A) → ℝ) (x : Fin n → A) :
    (strictlyPrecedingWords h r Q x).card = queryRank Q (x - h r) - 1 := by
  classical
  have hbij : (strictlyPrecedingWords h r Q x).card =
      ((queryPrefixFinset Q (x - h r)).erase (x - h r)).card := by
    refine Finset.card_bij (fun x' _ ↦ x' - h r) ?_ (fun _ _ _ _ hEq ↦ sub_left_injective hEq) ?_
    · intro x' hx'
      simp only [strictlyPrecedingWords, Finset.mem_filter, Finset.mem_univ, true_and,
        queryRank_lt_iff] at hx'
      exact Finset.mem_erase.mpr ⟨hx'.2, mem_queryPrefixFinset.mpr hx'.1⟩
    · intro u hu; rcases Finset.mem_erase.mp hu with ⟨hne, hmem⟩; refine ⟨h r + u, ?_, by abel⟩
      simp only [strictlyPrecedingWords, Finset.mem_filter, Finset.mem_univ, true_and,
        add_sub_cancel_left]
      exact (queryRank_lt_iff Q u (x - h r)).mpr ⟨mem_queryPrefixFinset.mp hmem, hne⟩
  have he_mem := mem_queryPrefixFinset.mpr (queryPrecedes_refl Q (x - h r))
  rw [hbij, Finset.card_erase_of_mem he_mem, queryRank_def]
/-- Averaging `codewordGrandabErr C h r Q τ x` over all $M$-codebooks containing `x` yields
`subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q (x -
  h r)) τ`. -/
theorem avg_codebooksContaining_codewordGrandabErr [DecidableEq A] {M : ℕ} (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) (h : R → (Fin n → A)) (r : R) (Q : (Fin n → A) → ℝ)
    (τ : ℕ) (x : Fin n → A) :
    (∑ C ∈ codebooksContaining M x, codewordGrandabErr C h r Q τ x) /
        ((codebooksContaining M x).card : ℝ) =
      subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q (x - h r)) τ := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hMN' : M ≤ Fintype.card (Fin n → A) := by rwa [hcardW]
  have hcard_pos : 0 < (codebooksContaining M x).card := by
    rw [card_codebooksContaining hM1 x]; exact Nat.choose_pos (Nat.sub_le_sub_right hMN' 1)
  have hcard_ne : ((codebooksContaining M x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  by_cases hd : queryRank Q (x - h r) ≤ τ
  · let B := strictlyPrecedingWords h r Q x
    rw [← hcardW, subEnsembleErrProb_eq_card_ratio hM1 hMN' (one_le_queryRank Q (x - h r)) hd x
      (strictlyPrecedingWords_subset_erase h r Q x) (card_strictlyPrecedingWords h r Q x)]; congr 1
    have hPoint : ∀ C ∈ codebooksContaining M x, codewordGrandabErr C h r Q τ x =
        1 - if C ∈ codebooksContainingNoFalseAccept M x B then (1 : ℝ) else 0 := fun C hC ↦ by
      have hdisj : (∃ x' ∈ C.erase x, queryRank Q (x' - h r) < queryRank Q (x - h r)) ↔
          ¬ Disjoint (C.erase x) B := by
        rw [Finset.not_disjoint_iff]; simp [B, strictlyPrecedingWords]
      simp only [codewordGrandabErr, not_lt.mpr hd, false_or, hdisj,
        mem_codebooksContainingNoFalseAccept, hC, true_and]
      by_cases hD : Disjoint (C.erase x) B <;> simp [hD]
    rw [Finset.sum_congr rfl hPoint, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_boole]; congr 2
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (codebooksContainingNoFalseAccept_subset M x B)]
  · have hgt : τ < queryRank Q (x - h r) := not_le.mp hd
    have hPoint : ∀ C ∈ codebooksContaining M x, codewordGrandabErr C h r Q τ x = 1 :=
      fun C _ ↦ by simp [codewordGrandabErr, hgt]
    rw [Finset.sum_congr rfl hPoint, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self hcard_ne, subEnsembleErrProb_of_gt hgt]
/-- Weighted by `w x r`, conditional expectation equals `condEnsembleError` at
`correctionPosterior`. -/
theorem sum_correctionPosterior_subEnsembleErrProb (w : (Fin n → A) → R → ℝ)
    (h : R → (Fin n → A)) (r : R) (Q : (Fin n → A) → ℝ) (M τ : ℕ) :
    condEnsembleError M τ Q (correctionPosterior w h r) =
      (∑ x : Fin n → A,
        w x r * subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q (x - h r)) τ) /
        (∑ u : Fin n → A, w (h r + u) r) := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  simp_rw [condEnsembleError_def, hcardW, correctionPosterior_def, div_mul_eq_mul_div,
    ← Finset.sum_div]; congr 1
  rw [← Equiv.sum_comp (correctionEquiv h r)
    (fun e ↦ w (h r + e) r * subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q e) τ)]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [correctionEquiv_apply]
end ConditionalEnsembleError

/-! ### 3. Single-block Markov abandonment bound -/
section AbandonmentBound
/-- Strict-tail Markov inequality: for `0 < ε`, `μ.real {ω | ε < f ω} ≤ (∫ ω, f ω ∂μ) / ε`. -/
theorem measureReal_gt_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) : μ.real {ω | ε < f ω} ≤ (∫ ω, f ω ∂μ) / ε := by
  have hmono : μ.real {ω | ε < f ω} ≤ μ.real {ω | ε ≤ f ω} :=
    measureReal_mono fun _ (hlt : ε < f _) ↦ le_of_lt hlt
  exact hmono.trans ((le_div_iff₀' hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf_nonneg) hf_int ε))
/-- **Measure-theoretic single-block abandonment bound**. -/
theorem abandonProb_le_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a n : ℕ} (ha : 2 ≤ a) (hn : 0 < n) {γ h δ : ℝ}
    (hgap : 0 < γ - h - δ) {G : Ω → ℕ} {J Δ : Ω → ℝ}
    (hrank : ∀ ω, Real.logb a (G ω : ℝ) ≤ J ω + Δ ω)
    (hΔ_nonneg : ∀ ω, 0 ≤ Δ ω) (hΔ_int : Integrable Δ μ) :
    μ.real {ω | queryBudget a n γ < G ω} ≤
      μ.real {ω | (n : ℝ) * (h + δ) < J ω} + (∫ ω, Δ ω ∂μ) / ((n : ℝ) * (γ - h - δ)) := by
  have hsub : {ω | queryBudget a n γ < G ω} ⊆
      {ω | (n : ℝ) * (h + δ) < J ω} ∪ {ω | (n : ℝ) * (γ - h - δ) < Δ ω} := fun ω hω ↦
    selfInfo_gt_or_mismatch_gt_of_queryBudget_lt ha hω (hrank ω)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add_right
    (measureReal_gt_le_integral_div hΔ_nonneg hΔ_int (mul_pos (Nat.cast_pos.mpr hn) hgap)) _))
/-- **Concrete random-variable single-block abandonment bound**. -/
theorem block_abandonProb_le_measureReal {Ω A R H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [Fintype A] {n : ℕ} (ha : 2 ≤ Fintype.card A) (hn : 0 < n)
    {γ h δ : ℝ} (hgap : 0 < γ - h - δ) (p : R → (Fin n → A) → ℝ)
    (Q : R → H → (Fin n → A) → ℝ) (R_b : Ω → R) (H_prev : Ω → H) (E_b : Ω → (Fin n → A))
    (hQ_nonneg : ∀ ω u, 0 ≤ Q (R_b ω) (H_prev ω) u)
    (hQ_sum : ∀ ω, (∑ u : Fin n → A, Q (R_b ω) (H_prev ω) u) ≤ 1)
    (hp_pos : ∀ ω, 0 < p (R_b ω) (E_b ω)) (hQ_pos : ∀ ω, 0 < Q (R_b ω) (H_prev ω) (E_b ω))
    (hΔ_int : Integrable (fun ω ↦
      posLogMismatch (Fintype.card A) (p (R_b ω)) (Q (R_b ω) (H_prev ω)) (E_b ω)) μ) :
    μ.real {ω | queryBudget (Fintype.card A) n γ < queryRank (Q (R_b ω) (H_prev ω)) (E_b ω)} ≤
      μ.real {ω | (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p (R_b ω)) (E_b ω)} +
        (∫ ω, posLogMismatch (Fintype.card A) (p (R_b ω)) (Q (R_b ω) (H_prev ω)) (E_b ω) ∂μ) /
          ((n : ℝ) * (γ - h - δ)) := by
  exact abandonProb_le_measureReal μ ha hn hgap
    (fun ω ↦ logb_queryRank_le_selfInfo_add_posLogMismatch (by exact_mod_cast ha)
      (hQ_nonneg ω) (hQ_sum ω) (hp_pos ω) (hQ_pos ω))
    (fun ω ↦ posLogMismatch_nonneg _ _ _ _) hΔ_int
/-- **Conditional PMF abandonment bound**. -/
theorem condAbandonProb_le {E : Type*} [Fintype E] {a n : ℕ} (ha : 2 ≤ a) (hn : 0 < n)
    {γ h δ : ℝ} (hgap : 0 < γ - h - δ) {p Q : E → ℝ}
    (hp_nonneg : ∀ e, 0 ≤ p e) (hQ_nonneg : ∀ e, 0 ≤ Q e) (hQ_sum : (∑ e : E, Q e) ≤ 1)
    (hQ_supp : ∀ e, 0 < p e → 0 < Q e) :
    (∑ e : E, p e * (if queryBudget a n γ < queryRank Q e then (1 : ℝ) else 0)) ≤
      (∑ e : E, p e * (if (n : ℝ) * (h + δ) < selfInfo a p e then (1 : ℝ) else 0)) +
        (∑ e : E, p e * posLogMismatch a p Q e) / ((n : ℝ) * (γ - h - δ)) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hε : 0 < (n : ℝ) * (γ - h - δ) := mul_pos (Nat.cast_pos.mpr hn) hgap
  rw [Finset.sum_div, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun e _ ↦ ?_
  rcases eq_or_lt_of_le (hp_nonneg e) with hpe0 | hpe_pos
  · simp [← hpe0]
  · have hΔ : 0 ≤ posLogMismatch a p Q e := posLogMismatch_nonneg a p Q e
    by_cases hG : queryBudget a n γ < queryRank Q e
    · have hrank := logb_queryRank_le_selfInfo_add_posLogMismatch ha1 hQ_nonneg hQ_sum
        hpe_pos (hQ_supp e hpe_pos)
      rcases selfInfo_gt_or_mismatch_gt_of_queryBudget_lt (h := h) (δ := δ) ha hG hrank with
        hJ | hM
      · simp only [hG, hJ, ↓reduceIte]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hpe_pos.le hΔ) hε.le)
      · simp only [hG, ↓reduceIte]
        have h1 : p e * 1 ≤ p e * posLogMismatch a p Q e / ((n : ℝ) * (γ - h - δ)) := by
          rw [le_div_iff₀ hε, mul_one]; exact mul_le_mul_of_nonneg_left hM.le hpe_pos.le
        exact h1.trans (le_add_of_nonneg_left (by positivity))
    · simp only [hG, ↓reduceIte, mul_zero]; positivity
/-- Single-observation conditional ensemble error bound. -/
theorem condEnsembleError_le_dynamic_bound {E : Type*} [Fintype E] {a n M : ℕ}
    (ha : 2 ≤ a) (hn : 0 < n) (hN : 2 ≤ Fintype.card E)
    (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card E) {γ h δ : ℝ} (hgap : 0 < γ - h - δ) {p Q : E → ℝ}
    (hp_nonneg : ∀ e, 0 ≤ p e) (hp_sum : (∑ e : E, p e) ≤ 1)
    (hQ_nonneg : ∀ e, 0 ≤ Q e) (hQ_sum : (∑ e : E, Q e) ≤ 1) (hQ_supp : ∀ e, 0 < p e → 0 < Q e) :
    condEnsembleError M (queryBudget a n γ) Q p ≤
      (∑ e : E, p e * (if (n : ℝ) * (h + δ) < selfInfo a p e then (1 : ℝ) else 0)) +
        (∑ e : E, p e * posLogMismatch a p Q e) / ((n : ℝ) * (γ - h - δ)) +
        ((M - 1 : ℕ) : ℝ) * ((queryBudget a n γ - 1 : ℕ) : ℝ) /
          ((Fintype.card E - 1 : ℕ) : ℝ) := by
  exact (condEnsembleError_le_abandonProb_add hN hM1 hMN Q hp_nonneg hp_sum).trans
    (add_le_add_left (condAbandonProb_le ha hn hgap hp_nonneg hQ_nonneg hQ_sum hQ_supp) _)
end AbandonmentBound

/-! ### 4. Theorem 1 (`\label{thm:dynamic}`: Finite-Block Reliability under Posterior Mismatch) -/
section Theorem1DynamicReliability
/-- Time-averaged self-information upper-tail probability (`A_n`). -/
@[expose] def timeAvgTailProb (B : ℕ) (tailProb : ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range B, tailProb b) / (B : ℝ)
lemma timeAvgTailProb_def (B : ℕ) (tailProb : ℕ → ℝ) :
    timeAvgTailProb B tailProb = (∑ b ∈ Finset.range B, tailProb b) / (B : ℝ) := by rfl
/-- Time- and blocklength-normalized expected positive log-posterior mismatch. -/
@[expose] def timeAvgMismatch (B n : ℕ) (expMismatch : ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range B, expMismatch b) / ((B : ℝ) * (n : ℝ))
lemma timeAvgMismatch_def (B n : ℕ) (expMismatch : ℕ → ℝ) :
    timeAvgMismatch B n expMismatch =
      (∑ b ∈ Finset.range B, expMismatch b) / ((B : ℝ) * (n : ℝ)) := by rfl
/-- Time-averaged block decoding-error probability $B^{-1} \sum_{b=0}^{B-1} P_{e,b}$. -/
@[expose] def timeAvgBlockError (B : ℕ) (blockErr : ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range B, blockErr b) / (B : ℝ)
lemma timeAvgBlockError_def (B : ℕ) (blockErr : ℕ → ℝ) :
    timeAvgBlockError B blockErr = (∑ b ∈ Finset.range B, blockErr b) / (B : ℝ) := by rfl
/-- Nonnegativity of `timeAvgBlockError` when each block error is nonnegative. -/
theorem timeAvgBlockError_nonneg (B : ℕ) {blockErr : ℕ → ℝ}
    (h : ∀ b ∈ Finset.range B, 0 ≤ blockErr b) : 0 ≤ timeAvgBlockError B blockErr := by
  exact div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg B)
variable {Ω A R H : Type*} [MeasurableSpace Ω] [Fintype A]
/-- Block-$b$ marginal ensemble decoding-error probability on $(\Omega, \mu)$. -/
def blockEnsembleError {n : ℕ} (μ : Measure Ω) (M τ : ℕ) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ) : ℝ :=
  ∫ ω, condEnsembleError M τ (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) ∂μ
/-- Block-$b$ self-information upper-tail probability. -/
def blockSelfInfoTailProb (μ : Measure Ω) (a n : ℕ) (h δ : ℝ) (p : ℕ → R → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (b : ℕ) : ℝ :=
  ∫ ω, (∑ e : Fin n → A, p b (R_b b ω) e *
    (if (n : ℝ) * (h + δ) < selfInfo a (p b (R_b b ω)) e then (1 : ℝ) else 0)) ∂μ
/-- Block-$b$ expected positive log-posterior mismatch. -/
def blockExpectedMismatch {n : ℕ} (μ : Measure Ω) (a : ℕ) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ) : ℝ :=
  ∫ ω, (∑ e : Fin n → A, p b (R_b b ω) e *
    posLogMismatch a (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) ∂μ
/-- Nonnegativity of `blockEnsembleError` when `p b (R_b b ω)` is nonnegative. -/
theorem blockEnsembleError_nonneg {n : ℕ} (μ : Measure Ω) (M τ : ℕ) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ)
    (hp : ∀ ω e, 0 ≤ p b (R_b b ω) e) : 0 ≤ blockEnsembleError μ M τ p Q R_b H_prev b := by
  exact integral_nonneg fun ω ↦ condEnsembleError_nonneg M τ _ (hp ω)
/-- Single-block marginal ensemble decoding-error bound on $(\Omega, \mu)$. -/
theorem blockEnsembleError_le_dynamic_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {n M : ℕ}
    (ha : 2 ≤ Fintype.card A) (hn : 0 < n) (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card A ^ n)
    {γ h δ : ℝ} (hgap : 0 < γ - h - δ) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ)
    (hp_nonneg : ∀ ω e, 0 ≤ p b (R_b b ω) e) (hp_sum : ∀ ω, (∑ e : Fin n → A, p b (R_b b ω) e) ≤ 1)
    (hQ_nonneg : ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e)
    (hQ_sum : ∀ ω, (∑ e : Fin n → A, Q b (R_b b ω) (H_prev b ω) e) ≤ 1)
    (hQ_supp : ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e)
    (hint_err : Integrable (fun ω ↦ condEnsembleError M (queryBudget (Fintype.card A) n γ)
      (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω))) μ)
    (hint_tail : Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) μ) :
    blockEnsembleError μ M (queryBudget (Fintype.card A) n γ) p Q R_b H_prev b ≤
      blockSelfInfoTailProb μ (Fintype.card A) n h δ p R_b b +
        blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev b / ((n : ℝ) * (γ - h - δ)) +
        falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ) := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hN : 2 ≤ Fintype.card (Fin n → A) := by
    rw [hcardW]; exact (Nat.pow_le_pow_right (by omega) hn).trans (Nat.pow_le_pow_left ha n)
  let c := falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ)
  let f_tail : Ω → ℝ := fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
    (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)
  let f_div : Ω → ℝ := fun ω ↦ (∑ e : Fin n → A, p b (R_b b ω) e *
    posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) /
      ((n : ℝ) * (γ - h - δ))
  have hpt : ∀ ω, condEnsembleError M (queryBudget (Fintype.card A) n γ)
      (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) ≤ (f_tail ω + f_div ω) + c := fun ω ↦ by
    simpa only [hcardW, falseAcceptCollisionBound_def, c, f_tail, f_div] using
      condEnsembleError_le_dynamic_bound ha hn hN hM1 (by rwa [hcardW]) hgap
        (hp_nonneg ω) (hp_sum ω) (hQ_nonneg ω) (hQ_sum ω) (hQ_supp ω)
  have hint_div := hint_mismatch.div_const ((n : ℝ) * (γ - h - δ))
  have hmono := integral_mono hint_err ((hint_tail.add hint_div).add (integrable_const c)) hpt
  have h12 := integral_add hint_tail hint_div
  have h12c := integral_add (hint_tail.add hint_div) (integrable_const c)
  simp only [Pi.add_apply] at h12c
  rw [h12, integral_div, integral_const, probReal_univ, one_smul] at h12c
  exact hmono.trans_eq h12c
private theorem timeAvgBlockError_le_dynamic_bound {B a n M τ : ℕ} (hB : 0 < B)
    {γ h δ : ℝ} {blockErr tailProb expMismatch : ℕ → ℝ}
    (hblock : ∀ b ∈ Finset.range B, blockErr b ≤ tailProb b +
      expMismatch b / ((n : ℝ) * (γ - h - δ)) + falseAcceptCollisionBound a n M τ) :
    timeAvgBlockError B blockErr ≤ timeAvgTailProb B tailProb +
      timeAvgMismatch B n expMismatch / (γ - h - δ) + falseAcceptCollisionBound a n M τ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [timeAvgBlockError, timeAvgTailProb, timeAvgMismatch]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hblock) hB_pos.le).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [add_div, add_div, mul_div_cancel_left₀ _ hB_pos.ne']; congr 2; rw [div_div, div_div]; ring
/-- **Theorem 1 non-asymptotic bound**. -/
theorem measureTimeAvgEnsembleError_le_dynamic_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B n M : ℕ} (hB : 0 < B) (ha : 2 ≤ Fintype.card A) (hn : 0 < n) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) {γ h δ : ℝ} (hgap : 0 < γ - h - δ)
    (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H)
    (hp_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ p b (R_b b ω) e)
    (hp_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, p b (R_b b ω) e) ≤ 1)
    (hQ_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e)
    (hQ_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, Q b (R_b b ω) (H_prev b ω) e) ≤ 1)
    (hQ_supp : ∀ b ∈ Finset.range B, ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e)
    (hint_err : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ condEnsembleError M
      (queryBudget (Fintype.card A) n γ) (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω))) μ)
    (hint_tail : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) μ) :
    timeAvgBlockError B (blockEnsembleError μ M (queryBudget (Fintype.card A) n γ) p Q R_b H_prev) ≤
      timeAvgTailProb B (blockSelfInfoTailProb μ (Fintype.card A) n h δ p R_b) +
        timeAvgMismatch B n (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
          (γ - h - δ) +
        falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ) := by
  exact timeAvgBlockError_le_dynamic_bound hB fun b hb ↦ blockEnsembleError_le_dynamic_bound μ ha
    hn hM1 hMN hgap p Q R_b H_prev b (hp_nonneg b hb) (hp_sum b hb) (hQ_nonneg b hb) (hQ_sum b hb)
    (hQ_supp b hb) (hint_err b hb) (hint_tail b hb) (hint_mismatch b hb)
/-- Geometric upper bound on `falseAcceptCollisionBound` for `2 ≤ a` and `1 ≤ n`. -/
theorem falseAcceptCollisionBound_le_two_mul_rpow_pow {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n)
    (R γ : ℝ) : falseAcceptCollisionBound a n (codebookSize a n R) (queryBudget a n γ) ≤
      2 * ((a : ℝ) ^ (R + γ - 1)) ^ n := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hM : ((codebookSize a n R - 1 : ℕ) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * R) :=
    (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (codebookSize_le_rpow a n R)
  have hτ : ((queryBudget a n γ - 1 : ℕ) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * γ) :=
    (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (queryBudget_le_rpow a n γ)
  have hnum : ((codebookSize a n R - 1 : ℕ) : ℝ) * ((queryBudget a n γ - 1 : ℕ) : ℝ) ≤
      (a : ℝ) ^ ((n : ℝ) * (R + γ)) :=
    (mul_le_mul hM hτ (Nat.cast_nonneg _) (Real.rpow_nonneg ha_pos.le _)).trans_eq
      ((Real.rpow_add ha_pos _ _).symm.trans (by rw [← mul_add]))
  have han2 : 2 ≤ a ^ n := (Nat.pow_le_pow_right (by omega) hn).trans (Nat.pow_le_pow_left ha n)
  have hden : (a : ℝ) ^ (n : ℝ) / 2 ≤ ((a ^ n - 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast (by omega)
  rw [falseAcceptCollisionBound_def]
  calc ((codebookSize a n R - 1 : ℕ) : ℝ) * ((queryBudget a n γ - 1 : ℕ) : ℝ) /
        ((a ^ n - 1 : ℕ) : ℝ)
      ≤ (a : ℝ) ^ ((n : ℝ) * (R + γ)) / ((a : ℝ) ^ (n : ℝ) / 2) :=
        div_le_div₀ (Real.rpow_nonneg ha_pos.le _) hnum (by positivity) hden
    _ = 2 * ((a : ℝ) ^ ((n : ℝ) * (R + γ)) / (a : ℝ) ^ (n : ℝ)) := by ring
    _ = 2 * ((a : ℝ) ^ (R + γ - 1)) ^ n := by
        have hexp : (n : ℝ) * (R + γ) - (n : ℝ) = (R + γ - 1) * (n : ℝ) := by ring
        rw [← Real.rpow_sub ha_pos, hexp, Real.rpow_mul ha_pos.le, Real.rpow_natCast]
/-- When `2 ≤ a` and `R + γ < 1`, the false-acceptance collision term converges to `0`. -/
theorem tendsto_falseAcceptCollisionBound_zero {a : ℕ} (ha : 2 ≤ a) {R γ : ℝ} (hRγ : R + γ < 1) :
    Tendsto (fun n ↦ ((codebookSize a n R - 1 : ℕ) : ℝ) *
      ((queryBudget a n γ - 1 : ℕ) : ℝ) / ((a ^ n - 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hpow : Tendsto (fun n : ℕ ↦ 2 * ((a : ℝ) ^ (R + γ - 1)) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg a) _)
      (Real.rpow_lt_one_of_one_lt_of_neg ha1 (by linarith))).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun n ↦ falseAcceptCollisionBound_nonneg a n _ _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact falseAcceptCollisionBound_le_two_mul_rpow_pow ha hn R γ
private lemma tendsto_dynamic_rhs_zero {a : ℕ} (ha : 2 ≤ a) {R γ : ℝ} (h δ : ℝ) (hRγ : R + γ < 1)
    {A_seq D_seq : ℕ → ℝ} (hA : Tendsto A_seq atTop (nhds 0)) (hD : Tendsto D_seq atTop (nhds 0)) :
    Tendsto (fun n ↦ A_seq n + D_seq n / (γ - h - δ) +
      falseAcceptCollisionBound a n (codebookSize a n R) (queryBudget a n γ)) atTop (nhds 0) := by
  have hD_div : Tendsto (fun n ↦ D_seq n / (γ - h - δ)) atTop (nhds 0) := by
    simpa using hD.div_const (γ - h - δ)
  simpa [falseAcceptCollisionBound_def] using
    (hA.add hD_div).add (tendsto_falseAcceptCollisionBound_zero ha hRγ)
/-- **Theorem 1 asymptotic convergence**. -/
theorem tendsto_timeAvgEnsembleError_zero {R_obs : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : 2 ≤ Fintype.card A)
    {R γ h δ : ℝ} (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hRγ : R + γ < 1) (hgap : 0 < γ - h - δ)
    (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (p : ∀ n, ℕ → R_obs → (Fin n → A) → ℝ)
    (Q : ∀ n, ℕ → R_obs → H → (Fin n → A) → ℝ) (R_b : ℕ → ℕ → Ω → R_obs) (H_prev : ℕ → ℕ → Ω → H)
    (hp_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ p n b (R_b n b ω) e)
    (hp_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω, (∑ e : Fin n → A, p n b (R_b n b ω) e) ≤ 1)
    (hQ_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ Q n b (R_b n b ω) (H_prev n b ω) e)
    (hQ_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω,
      (∑ e : Fin n → A, Q n b (R_b n b ω) (H_prev n b ω) e) ≤ 1)
    (hQ_supp : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e,
      0 < p n b (R_b n b ω) e → 0 < Q n b (R_b n b ω) (H_prev n b ω) e)
    (hint_err : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ condEnsembleError
      (codebookSize (Fintype.card A) n R) (queryBudget (Fintype.card A) n γ)
      (Q n b (R_b n b ω) (H_prev n b ω)) (p n b (R_b n b ω))) μ)
    (hint_tail : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A,
      p n b (R_b n b ω) e * (if (n : ℝ) * (h + δ) <
        selfInfo (Fintype.card A) (p n b (R_b n b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A,
      p n b (R_b n b ω) e * posLogMismatch (Fintype.card A)
        (p n b (R_b n b ω)) (Q n b (R_b n b ω) (H_prev n b ω)) e) μ)
    (hA : Tendsto (fun n ↦ timeAvgTailProb (B n)
      (blockSelfInfoTailProb μ (Fintype.card A) n h δ (p n) (R_b n))) atTop (nhds 0))
    (hD : Tendsto (fun n ↦ timeAvgMismatch (B n) n
      (blockExpectedMismatch μ (Fintype.card A) (p n) (Q n) (R_b n) (H_prev n))) atTop (nhds 0)) :
    Tendsto (fun n ↦ timeAvgBlockError (B n) (blockEnsembleError μ
      (codebookSize (Fintype.card A) n R) (queryBudget (Fintype.card A) n γ)
      (p n) (Q n) (R_b n) (H_prev n))) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_dynamic_rhs_zero ha h δ hRγ hA hD) (Eventually.of_forall fun n ↦
      timeAvgBlockError_nonneg (B n) fun b hb ↦ blockEnsembleError_nonneg μ _ _ _ _ _ _ b
        (hp_nonneg n b hb)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact measureTimeAvgEnsembleError_le_dynamic_bound μ (hB n) ha hn
    (one_le_codebookSize (by omega) hR) (codebookSize_le_pow (by omega) (by linarith)) hgap
    (p n) (Q n) (R_b n) (H_prev n) (hp_nonneg n) (hp_sum n) (hQ_nonneg n) (hQ_sum n) (hQ_supp n)
    (hint_err n) (hint_tail n) (hint_mismatch n)
end Theorem1DynamicReliability

/-! ### 5. Corollary 1 (`\label{cor:samecode}`: Reliability with a Reused Codebook) -/
section ReusedCodebook
/-- The finite family $\binom{W}{M}$ of all $M$-subset codebooks in ambient space `W`. -/
@[expose] def allCodebooks (W : Type*) [Fintype W] (M : ℕ) : Finset (Finset W) :=
  (Finset.univ : Finset W).powersetCard M
/-- Cardinality of `allCodebooks W M` is $\binom{|W|}{M}$. -/
@[simp, grind =] theorem card_allCodebooks (W : Type*) [Fintype W] (M : ℕ) :
    (allCodebooks W M).card = (Fintype.card W).choose M := by
  rw [allCodebooks, Finset.card_powersetCard, Finset.card_univ]
/-- When `M ≤ Fintype.card W`, `allCodebooks W M` is nonempty. -/
theorem allCodebooks_nonempty {W : Type*} [Fintype W] {M : ℕ} (hM : M ≤ Fintype.card W) :
    (allCodebooks W M).Nonempty := by
  rw [← Finset.card_pos, card_allCodebooks]; exact Nat.choose_pos hM
/-- Uniform ensemble average over all $M$-subset codebooks $C \in \binom{W}{M}$. -/
@[expose] def codebookEnsembleAvg {W : Type*} [Fintype W] (M : ℕ) (f : Finset W → ℝ) : ℝ :=
  (∑ C ∈ allCodebooks W M, f C) / ((allCodebooks W M).card : ℝ)
lemma codebookEnsembleAvg_def {W : Type*} [Fintype W] (M : ℕ) (f : Finset W → ℝ) :
    codebookEnsembleAvg M f =
      (∑ C ∈ allCodebooks W M, f C) / ((allCodebooks W M).card : ℝ) := by rfl
/-- By linearity of finite sums, the ensemble average over a single reused codebook of the
time-averaged block error equals the time average of the per-block ensemble-averaged errors. -/
theorem codebookEnsembleAvg_timeAvgBlockError_eq {W : Type*} [Fintype W] (M B : ℕ)
    (P_err : ℕ → Finset W → ℝ) :
    codebookEnsembleAvg M (fun C ↦ timeAvgBlockError B (fun b ↦ P_err b C)) =
      timeAvgBlockError B (fun b ↦ codebookEnsembleAvg M (P_err b)) := by
  simp only [codebookEnsembleAvg, timeAvgBlockError, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]
variable {Ω A R H : Type*} [MeasurableSpace Ω] [AddCommGroup A] [Fintype A] [DecidableEq A]
/-- Conditional deterministic-codebook GRANDAB decoding-error probability for a fixed codebook
`C : Finset (Fin n → A)` given observation `r : R`, query law `Q`, and matched posterior `p`. -/
def condCodebookError {n : ℕ} (M τ : ℕ) (h_ref : R → (Fin n → A)) (r : R)
    (Q p : (Fin n → A) → ℝ) (C : Finset (Fin n → A)) : ℝ :=
  ∑ x : Fin n → A, (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
    p (x - h_ref r) * codewordGrandabErr C h_ref r Q τ x
lemma condCodebookError_def {n : ℕ} (M τ : ℕ) (h_ref : R → (Fin n → A)) (r : R)
    (Q p : (Fin n → A) → ℝ) (C : Finset (Fin n → A)) :
    condCodebookError M τ h_ref r Q p C =
      ∑ x : Fin n → A, (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
        p (x - h_ref r) * codewordGrandabErr C h_ref r Q τ x := by rfl
@[simp] theorem condCodebookError_empty {n : ℕ} (M τ : ℕ) (h_ref : R → (Fin n → A)) (r : R)
    (Q p : (Fin n → A) → ℝ) : condCodebookError M τ h_ref r Q p ∅ = 0 := by
  simp [condCodebookError]
theorem condCodebookError_nonneg {n : ℕ} (M τ : ℕ) (h_ref : R → (Fin n → A)) (r : R)
    (Q : (Fin n → A) → ℝ) {p : (Fin n → A) → ℝ} (hp : ∀ e, 0 ≤ p e) (C : Finset (Fin n → A)) :
    0 ≤ condCodebookError M τ h_ref r Q p C := by
  rw [condCodebookError_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (by split_ifs <;> positivity) (hp _))
    (codewordGrandabErr_nonneg _ _ _ _ _ _)
/-- Block-$b$ deterministic-codebook GRANDAB decoding-error probability $P_{e,b}^{(n)}(C)$ for a
fixed codebook `C : Finset (Fin n → A)` on $(\Omega, \mu)$. -/
def blockCodebookError {n : ℕ} (μ : Measure Ω) (M τ : ℕ) (h_ref : R → (Fin n → A))
    (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ) (C : Finset (Fin n → A)) : ℝ :=
  ∫ ω, (∑ x : Fin n → A,
    (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
      p b (R_b b ω) (x - h_ref (R_b b ω)) *
      codewordGrandabErr C h_ref (R_b b ω) (Q b (R_b b ω) (H_prev b ω)) τ x) ∂μ
/-- Nonnegativity of `blockCodebookError` when `p b (R_b b ω)` is nonnegative. -/
theorem blockCodebookError_nonneg {n : ℕ} (μ : Measure Ω) (M τ : ℕ) (h_ref : R → (Fin n → A))
    (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ) (C : Finset (Fin n → A))
    (hp : ∀ ω e, 0 ≤ p b (R_b b ω) e) : 0 ≤ blockCodebookError μ M τ h_ref p Q R_b H_prev b C := by
  exact integral_nonneg fun ω ↦ condCodebookError_nonneg M τ h_ref (R_b b ω) _ (hp ω) C
private lemma integrable_sum_of_all {ι : Type*} (μ : Measure Ω) (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with | empty => simp | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
private lemma integral_sum_of_all {ι : Type*} (μ : Measure Ω) (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with | empty => simp | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s)) (integrable_sum_of_all μ s
      fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]
private lemma card_mul_card_codebooksContaining {W : Type*} [Fintype W] [DecidableEq W]
    {M : ℕ} (hM1 : 1 ≤ M) (x₀ : W) :
    Fintype.card W * (codebooksContaining M x₀).card = (allCodebooks W M).card * M := by
  have hL : Fintype.card W * (codebooksContaining M x₀).card =
      ∑ x : W, ∑ C ∈ allCodebooks W M, if x ∈ C then 1 else 0 := by
    trans ∑ _x : W, (codebooksContaining M x₀).card
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [card_codebooksContaining hM1 x₀, ← card_codebooksContaining hM1 x,
        codebooksContaining_def, ← allCodebooks, Finset.sum_boole, Nat.cast_id]
  rw [hL, Finset.sum_comm]; trans ∑ _C ∈ allCodebooks W M, M
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hC).2
  · rw [Finset.sum_const, smul_eq_mul]
/-- Averaging `condCodebookError` over all $M$-subset codebooks gives `condEnsembleError`. -/
theorem codebookEnsembleAvg_condCodebookError_eq {n M : ℕ} (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) (h_ref : R → (Fin n → A)) (r : R)
    (Q p : (Fin n → A) → ℝ) (τ : ℕ) :
    codebookEnsembleAvg M (condCodebookError M τ h_ref r Q p) = condEnsembleError M τ Q p := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hMN' : M ≤ Fintype.card (Fin n → A) := by rwa [hcardW]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hall_ne : ((allCodebooks (Fin n → A) M).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [card_allCodebooks]; exact (Nat.choose_pos hMN').ne')
  rw [codebookEnsembleAvg, condEnsembleError_def, hcardW, ← Equiv.sum_comp (correctionEquiv h_ref r)
    (fun e ↦ p e * subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q e) τ)]
  simp only [condCodebookError, correctionEquiv_apply]; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcont_ne : ((codebooksContaining M x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    rw [card_codebooksContaining hM1 x]; exact (Nat.choose_pos (Nat.sub_le_sub_right hMN' 1)).ne')
  have hrel : ((Fintype.card A ^ n : ℕ) : ℝ) * ((codebooksContaining M x).card : ℝ) =
      ((allCodebooks (Fin n → A) M).card : ℝ) * (M : ℝ) := by
    have hnat := card_mul_card_codebooksContaining hM1 x; rw [hcardW] at hnat; exact_mod_cast hnat
  have hsum : (∑ C ∈ allCodebooks (Fin n → A) M,
      (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
        p (x - h_ref r) * codewordGrandabErr C h_ref r Q τ x) =
      (((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ)) * p (x - h_ref r) *
        ∑ C ∈ codebooksContaining M x, codewordGrandabErr C h_ref r Q τ x := by
    have hite : ∀ C ∈ allCodebooks (Fin n → A) M,
        (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) * p (x - h_ref r) *
          codewordGrandabErr C h_ref r Q τ x =
        if x ∈ C then (((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ)) * p (x - h_ref r) *
          codewordGrandabErr C h_ref r Q τ x else 0 := fun C _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, ← Finset.mul_sum,
      codebooksContaining_def, ← allCodebooks]
  rw [hsum, ← avg_codebooksContaining_codewordGrandabErr hM1 hMN h_ref r Q τ x]
  set S := ∑ C ∈ codebooksContaining M x, codewordGrandabErr C h_ref r Q τ x; field_simp
  calc ((Fintype.card A ^ n : ℕ) : ℝ) * p (x - h_ref r) * S * ((codebooksContaining M x).card : ℝ)
      = p (x - h_ref r) * S * (((Fintype.card A ^ n : ℕ) : ℝ) *
          ((codebooksContaining M x).card : ℝ)) := by ring
    _ = (M : ℝ) * p (x - h_ref r) * S * ((allCodebooks (Fin n → A) M).card : ℝ) := by
        rw [hrel]; ring
/-- Averaging `blockCodebookError` uniformly over $C \in \binom{\mathcal{A}^n}{M}$ gives
`blockEnsembleError`. -/
theorem codebookEnsembleAvg_blockCodebookError_eq {n M : ℕ} (μ : Measure Ω) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) (h_ref : R → (Fin n → A)) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b τ : ℕ)
    (hint : ∀ C ∈ allCodebooks (Fin n → A) M, Integrable (fun ω ↦
      condCodebookError M τ h_ref (R_b b ω) (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C) μ) :
    codebookEnsembleAvg M (blockCodebookError μ M τ h_ref p Q R_b H_prev b) =
      blockEnsembleError μ M τ p Q R_b H_prev b := by
  change (∑ C ∈ allCodebooks (Fin n → A) M, ∫ ω, condCodebookError M τ h_ref (R_b b ω)
      (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C ∂μ) /
      ((allCodebooks (Fin n → A) M).card : ℝ) = _
  rw [← integral_sum_of_all μ _ hint, ← integral_div, blockEnsembleError]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    codebookEnsembleAvg_condCodebookError_eq hM1 hMN h_ref (R_b b ω) _ _ τ)
omit [DecidableEq A] in
/-- Normalized uniform-codebook posterior weight equals scaled channel likelihood ratio. -/
theorem codewordWeight_eq_likelihood_ratio {n : ℕ} (M : ℕ) (w : (Fin n → A) → R → ℝ)
    (h_ref : R → (Fin n → A)) (r : R) (p : (Fin n → A) → ℝ) (x : Fin n → A)
    (hp : p = correctionPosterior w h_ref r) (hden : 0 < ∑ u : Fin n → A, w u r) :
    ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) * p (x - h_ref r) = (1 / (M : ℝ)) *
      (w x r / (((Fintype.card A ^ n : ℕ) : ℝ)⁻¹ * ∑ u : Fin n → A, w u r)) := by
  have hcard_pos : 0 < Fintype.card A ^ n := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    have hW : Fintype.card (Fin n → A) = 0 := by rwa [Fintype.card_fun, Fintype.card_fin]
    have : IsEmpty (Fin n → A) := Fintype.card_eq_zero_iff.mp hW; simp at hden
  have hN : ((Fintype.card A ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hsum : (∑ u : Fin n → A, w (h_ref r + u) r) = ∑ u : Fin n → A, w u r :=
    Equiv.sum_comp (Equiv.addLeft (h_ref r)) fun u ↦ w u r
  rw [hp, correctionPosterior_def, hsum, add_sub_cancel]
  by_cases hM : (M : ℝ) = 0
  · simp [hM]
  · have hS : (∑ u : Fin n → A, w u r) ≠ 0 := hden.ne'; field_simp
/-- Under `p = correctionPosterior w h_ref r`, `condCodebookError` is the uniform-message
channel likelihood-ratio decoding error. -/
theorem condCodebookError_eq_likelihood_ratio {n : ℕ} (M τ : ℕ) (w : (Fin n → A) → R → ℝ)
    (h_ref : R → (Fin n → A)) (r : R) (Q p : (Fin n → A) → ℝ) (C : Finset (Fin n → A))
    (hp : p = correctionPosterior w h_ref r) (hden : 0 < ∑ u : Fin n → A, w u r) :
    condCodebookError M τ h_ref r Q p C = ∑ x ∈ C, (1 / (M : ℝ)) *
      (w x r / (((Fintype.card A ^ n : ℕ) : ℝ)⁻¹ * ∑ u : Fin n → A, w u r)) *
      codewordGrandabErr C h_ref r Q τ x := by
  rw [condCodebookError_def]
  have hite : ∀ x : Fin n → A, (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
      p (x - h_ref r) * codewordGrandabErr C h_ref r Q τ x = if x ∈ C then (1 / (M : ℝ)) *
      (w x r / (((Fintype.card A ^ n : ℕ) : ℝ)⁻¹ * ∑ u : Fin n → A, w u r)) *
      codewordGrandabErr C h_ref r Q τ x else 0 := fun x ↦ by
    split_ifs with hx
    · rw [codewordWeight_eq_likelihood_ratio M w h_ref r p x hp hden]
    · simp
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
/-- Under `p b (R_b b ω) = correctionPosterior w h_ref (R_b b ω)`, `blockCodebookError`
equals the marginal uniform-message likelihood-ratio error $P_{e,b}^{(n)}(C)$. -/
theorem blockCodebookError_eq_likelihood_ratio {n : ℕ} (μ : Measure Ω) (M τ : ℕ)
    (w : (Fin n → A) → R → ℝ) (h_ref : R → (Fin n → A)) (p : ℕ → R → (Fin n → A) → ℝ)
    (Q : ℕ → R → H → (Fin n → A) → ℝ) (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H) (b : ℕ)
    (C : Finset (Fin n → A)) (hp : ∀ ω, p b (R_b b ω) = correctionPosterior w h_ref (R_b b ω))
    (hden : ∀ ω, 0 < ∑ u : Fin n → A, w u (R_b b ω)) :
    blockCodebookError μ M τ h_ref p Q R_b H_prev b C = ∫ ω, (∑ x ∈ C, (1 / (M : ℝ)) *
      (w x (R_b b ω) / (((Fintype.card A ^ n : ℕ) : ℝ)⁻¹ * ∑ u : Fin n → A, w u (R_b b ω))) *
        codewordGrandabErr C h_ref (R_b b ω) (Q b (R_b b ω) (H_prev b ω)) τ x) ∂μ := by
  change ∫ ω, condCodebookError M τ h_ref (R_b b ω)
      (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C ∂μ = _
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ condCodebookError_eq_likelihood_ratio M τ
    w h_ref (R_b b ω) (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C (hp ω) (hden ω))
private lemma integrable_condEnsembleError_of_codebook {n M : ℕ} (μ : Measure Ω) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) (h_ref : R → (Fin n → A)) (p : R → (Fin n → A) → ℝ)
    (Q : R → H → (Fin n → A) → ℝ) (R_b : Ω → R) (H_prev : Ω → H) (τ : ℕ)
    (hint : ∀ C ∈ allCodebooks (Fin n → A) M, Integrable (fun ω ↦
      condCodebookError M τ h_ref (R_b ω) (Q (R_b ω) (H_prev ω)) (p (R_b ω)) C) μ) :
    Integrable (fun ω ↦ condEnsembleError M τ (Q (R_b ω) (H_prev ω)) (p (R_b ω))) μ := by
  have hEq : (fun ω ↦ condEnsembleError M τ (Q (R_b ω) (H_prev ω)) (p (R_b ω))) =
      fun ω ↦ (∑ C ∈ allCodebooks (Fin n → A) M, condCodebookError M τ h_ref (R_b ω)
        (Q (R_b ω) (H_prev ω)) (p (R_b ω)) C) / ((allCodebooks (Fin n → A) M).card : ℝ) := by
    ext ω; exact (codebookEnsembleAvg_condCodebookError_eq hM1 hMN h_ref (R_b ω) _ _ τ).symm
  rw [hEq]; exact (integrable_sum_of_all μ _ hint).div_const _
/-- **Theorem 1 non-asymptotic bound** directly on
the time-averaged per-block codebook-ensemble error. -/
theorem timeAvgEnsembleCodebookError_le_dynamic_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B n M : ℕ} (hB : 0 < B) (ha : 2 ≤ Fintype.card A) (hn : 0 < n) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) {γ h δ : ℝ} (hgap : 0 < γ - h - δ)
    (h_ref : R → (Fin n → A)) (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H)
    (hp_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ p b (R_b b ω) e)
    (hp_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, p b (R_b b ω) e) ≤ 1)
    (hQ_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e)
    (hQ_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, Q b (R_b b ω) (H_prev b ω) e) ≤ 1)
    (hQ_supp : ∀ b ∈ Finset.range B, ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e)
    (hint_code : ∀ b ∈ Finset.range B, ∀ C ∈ allCodebooks (Fin n → A) M, Integrable (fun ω ↦
      condCodebookError M (queryBudget (Fintype.card A) n γ) h_ref (R_b b ω)
        (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C) μ)
    (hint_tail : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) μ) :
    timeAvgBlockError B (fun b ↦ codebookEnsembleAvg M (blockCodebookError μ M
      (queryBudget (Fintype.card A) n γ) h_ref p Q R_b H_prev b)) ≤
      timeAvgTailProb B (blockSelfInfoTailProb μ (Fintype.card A) n h δ p R_b) +
        timeAvgMismatch B n (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
          (γ - h - δ) +
        falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ) := by
  have havg : timeAvgBlockError B (fun b ↦ codebookEnsembleAvg M (blockCodebookError μ M
      (queryBudget (Fintype.card A) n γ) h_ref p Q R_b H_prev b)) =
      timeAvgBlockError B (blockEnsembleError μ M (queryBudget (Fintype.card A) n γ)
        p Q R_b H_prev) := by
    rw [timeAvgBlockError_def,
      timeAvgBlockError_def]; congr 1; exact Finset.sum_congr rfl fun b hb ↦
      codebookEnsembleAvg_blockCodebookError_eq μ hM1 hMN h_ref p Q R_b H_prev b _ (hint_code b hb)
  rw [havg]; exact measureTimeAvgEnsembleError_le_dynamic_bound μ hB ha hn hM1 hMN hgap p Q R_b
    H_prev hp_nonneg hp_sum hQ_nonneg hQ_sum hQ_supp (fun b hb ↦
      integrable_condEnsembleError_of_codebook μ hM1 hMN h_ref (p b) (Q b) (R_b b) (H_prev b) _
        (hint_code b hb)) hint_tail hint_mismatch
/-- **Theorem 1 asymptotic convergence** directly on
the time-averaged per-block codebook-ensemble error. -/
theorem tendsto_timeAvgEnsembleCodebookError_zero {R_obs : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : 2 ≤ Fintype.card A)
    {R γ h δ : ℝ} (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hRγ : R + γ < 1) (hgap : 0 < γ - h - δ)
    (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (h_ref : ∀ n, R_obs → (Fin n → A))
    (p : ∀ n, ℕ → R_obs → (Fin n → A) → ℝ) (Q : ∀ n, ℕ → R_obs → H → (Fin n → A) → ℝ)
    (R_b : ℕ → ℕ → Ω → R_obs) (H_prev : ℕ → ℕ → Ω → H)
    (hp_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ p n b (R_b n b ω) e)
    (hp_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω, (∑ e : Fin n → A, p n b (R_b n b ω) e) ≤ 1)
    (hQ_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ Q n b (R_b n b ω) (H_prev n b ω) e)
    (hQ_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω,
      (∑ e : Fin n → A, Q n b (R_b n b ω) (H_prev n b ω) e) ≤ 1)
    (hQ_supp : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e,
      0 < p n b (R_b n b ω) e → 0 < Q n b (R_b n b ω) (H_prev n b ω) e)
    (hint_code : ∀ n, ∀ b ∈ Finset.range (B n), ∀ C ∈ allCodebooks (Fin n → A)
      (codebookSize (Fintype.card A) n R), Integrable (fun ω ↦ condCodebookError
        (codebookSize (Fintype.card A) n R) (queryBudget (Fintype.card A) n γ) (h_ref n)
        (R_b n b ω) (Q n b (R_b n b ω) (H_prev n b ω)) (p n b (R_b n b ω)) C) μ)
    (hint_tail : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A, p n b
      (R_b n b ω) e * (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p n b (R_b n b ω)) e
        then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A,
      p n b (R_b n b ω) e * posLogMismatch (Fintype.card A) (p n b (R_b n b ω))
        (Q n b (R_b n b ω) (H_prev n b ω)) e) μ)
    (hA : Tendsto (fun n ↦ timeAvgTailProb (B n) (blockSelfInfoTailProb μ (Fintype.card A) n h δ
      (p n) (R_b n))) atTop (nhds 0))
    (hD : Tendsto (fun n ↦ timeAvgMismatch (B n) n (blockExpectedMismatch μ (Fintype.card A)
      (p n) (Q n) (R_b n) (H_prev n))) atTop (nhds 0)) :
    Tendsto (fun n ↦ timeAvgBlockError (B n) (fun b ↦ codebookEnsembleAvg
      (codebookSize (Fintype.card A) n R) (blockCodebookError μ (codebookSize (Fintype.card A) n R)
        (queryBudget (Fintype.card A) n γ) (h_ref n) (p n) (Q n) (R_b n) (H_prev n) b)))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_dynamic_rhs_zero ha h δ hRγ hA hD) (Eventually.of_forall fun n ↦
      timeAvgBlockError_nonneg (B n) fun b hb ↦ div_nonneg (Finset.sum_nonneg fun C _ ↦
        blockCodebookError_nonneg μ _ _ _ _ _ _ _ b C (hp_nonneg n b hb)) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact timeAvgEnsembleCodebookError_le_dynamic_bound μ (hB n) ha hn
    (one_le_codebookSize (by omega) hR) (codebookSize_le_pow (by omega) (by linarith)) hgap
    (h_ref n) (p n) (Q n) (R_b n) (H_prev n) (hp_nonneg n) (hp_sum n) (hQ_nonneg n) (hQ_sum n)
    (hQ_supp n) (hint_code n) (hint_tail n) (hint_mismatch n)
/-- **Corollary 1 ensemble bound**. -/
theorem reusedCodebook_ensemble_timeAvgBlockError_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B n M : ℕ} (hB : 0 < B) (ha : 2 ≤ Fintype.card A) (hn : 0 < n) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) {γ h δ : ℝ} (hgap : 0 < γ - h - δ) (h_ref : R → (Fin n → A))
    (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H)
    (hp_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ p b (R_b b ω) e)
    (hp_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, p b (R_b b ω) e) ≤ 1)
    (hQ_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e)
    (hQ_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, Q b (R_b b ω) (H_prev b ω) e) ≤ 1)
    (hQ_supp : ∀ b ∈ Finset.range B, ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e)
    (hint_code : ∀ b ∈ Finset.range B, ∀ C ∈ allCodebooks (Fin n → A) M, Integrable (fun ω ↦
      condCodebookError M (queryBudget (Fintype.card A) n γ) h_ref (R_b b ω)
        (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C) μ)
    (hint_tail : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) μ) :
    codebookEnsembleAvg M (fun C ↦ timeAvgBlockError B (fun b ↦ blockCodebookError μ M
      (queryBudget (Fintype.card A) n γ) h_ref p Q R_b H_prev b C)) ≤
      timeAvgTailProb B (blockSelfInfoTailProb μ (Fintype.card A) n h δ p R_b) +
        timeAvgMismatch B n (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
          (γ - h - δ) +
        falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ) := by
  rw [codebookEnsembleAvg_timeAvgBlockError_eq]
  exact timeAvgEnsembleCodebookError_le_dynamic_bound μ hB ha hn hM1 hMN hgap h_ref p Q R_b H_prev
    hp_nonneg hp_sum hQ_nonneg hQ_sum hQ_supp hint_code hint_tail hint_mismatch
/-- Every real-valued function on a nonempty finite set attains a value at most its average. -/
theorem exists_mem_le_avg {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x ∈ s, f x ≤ (∑ y ∈ s, f y) / (s.card : ℝ) := by
  obtain ⟨x, hxs, hmin⟩ := Finset.exists_min_image s f hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨x, hxs, (le_div_iff₀' hcard_pos).mpr ?_⟩
  calc (s.card : ℝ) * f x = ∑ _y ∈ s, f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ s, f y := Finset.sum_le_sum hmin
/-- **Corollary 1 deterministic reused-codebook existence**. -/
theorem exists_reusedCodebook_timeAvgBlockError_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B n M : ℕ} (hB : 0 < B) (ha : 2 ≤ Fintype.card A) (hn : 0 < n) (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card A ^ n) {γ h δ : ℝ} (hgap : 0 < γ - h - δ) (h_ref : R → (Fin n → A))
    (p : ℕ → R → (Fin n → A) → ℝ) (Q : ℕ → R → H → (Fin n → A) → ℝ)
    (R_b : ℕ → Ω → R) (H_prev : ℕ → Ω → H)
    (hp_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ p b (R_b b ω) e)
    (hp_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, p b (R_b b ω) e) ≤ 1)
    (hQ_nonneg : ∀ b ∈ Finset.range B, ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e)
    (hQ_sum : ∀ b ∈ Finset.range B, ∀ ω, (∑ e : Fin n → A, Q b (R_b b ω) (H_prev b ω) e) ≤ 1)
    (hQ_supp : ∀ b ∈ Finset.range B, ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e)
    (hint_code : ∀ b ∈ Finset.range B, ∀ C ∈ allCodebooks (Fin n → A) M, Integrable (fun ω ↦
      condCodebookError M (queryBudget (Fintype.card A) n γ) h_ref (R_b b ω)
        (Q b (R_b b ω) (H_prev b ω)) (p b (R_b b ω)) C) μ)
    (hint_tail : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p b (R_b b ω)) e then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ b ∈ Finset.range B, Integrable (fun ω ↦ ∑ e : Fin n → A, p b (R_b b ω) e *
      posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) μ) :
    ∃ C ∈ allCodebooks (Fin n → A) M, timeAvgBlockError B (fun b ↦ blockCodebookError μ M
      (queryBudget (Fintype.card A) n γ) h_ref p Q R_b H_prev b C) ≤
        timeAvgTailProb B (blockSelfInfoTailProb μ (Fintype.card A) n h δ p R_b) +
          timeAvgMismatch B n (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
            (γ - h - δ) +
          falseAcceptCollisionBound (Fintype.card A) n M (queryBudget (Fintype.card A) n γ) := by
  have hM_le : M ≤ Fintype.card (Fin n → A) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact hMN
  obtain ⟨C, hC, hle⟩ := exists_mem_le_avg (allCodebooks_nonempty hM_le) (fun C ↦ timeAvgBlockError
    B (fun b ↦ blockCodebookError μ M (queryBudget (Fintype.card A) n γ) h_ref p Q R_b H_prev b C))
  exact ⟨C, hC, hle.trans (reusedCodebook_ensemble_timeAvgBlockError_le μ hB ha hn hM1 hMN hgap
    h_ref p Q R_b H_prev hp_nonneg hp_sum hQ_nonneg hQ_sum hQ_supp
    hint_code hint_tail hint_mismatch)⟩
/-- **Corollary 1 asymptotic deterministic reused-codebook sequence**. -/
theorem exists_reusedCodebook_seq_tendsto_zero {R_obs : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ha : 2 ≤ Fintype.card A) {R γ h δ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 ≤ γ) (hRγ : R + γ < 1) (hgap : 0 < γ - h - δ) (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (h_ref : ∀ n, R_obs → (Fin n → A)) (p : ∀ n, ℕ → R_obs → (Fin n → A) → ℝ)
    (Q : ∀ n, ℕ → R_obs → H → (Fin n → A) → ℝ) (R_b : ℕ → ℕ → Ω → R_obs) (H_prev : ℕ → ℕ → Ω → H)
    (hp_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ p n b (R_b n b ω) e)
    (hp_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω, (∑ e : Fin n → A, p n b (R_b n b ω) e) ≤ 1)
    (hQ_nonneg : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e, 0 ≤ Q n b (R_b n b ω) (H_prev n b ω) e)
    (hQ_sum : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω,
      (∑ e : Fin n → A, Q n b (R_b n b ω) (H_prev n b ω) e) ≤ 1)
    (hQ_supp : ∀ n, ∀ b ∈ Finset.range (B n), ∀ ω e,
      0 < p n b (R_b n b ω) e → 0 < Q n b (R_b n b ω) (H_prev n b ω) e)
    (hint_code : ∀ n, ∀ b ∈ Finset.range (B n), ∀ C ∈ allCodebooks (Fin n → A)
      (codebookSize (Fintype.card A) n R), Integrable (fun ω ↦ condCodebookError
        (codebookSize (Fintype.card A) n R) (queryBudget (Fintype.card A) n γ) (h_ref n)
        (R_b n b ω) (Q n b (R_b n b ω) (H_prev n b ω)) (p n b (R_b n b ω)) C) μ)
    (hint_tail : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A, p n b
      (R_b n b ω) e * (if (n : ℝ) * (h + δ) < selfInfo (Fintype.card A) (p n b (R_b n b ω)) e
        then (1 : ℝ) else 0)) μ)
    (hint_mismatch : ∀ n, ∀ b ∈ Finset.range (B n), Integrable (fun ω ↦ ∑ e : Fin n → A,
      p n b (R_b n b ω) e * posLogMismatch (Fintype.card A) (p n b (R_b n b ω))
        (Q n b (R_b n b ω) (H_prev n b ω)) e) μ)
    (hA : Tendsto (fun n ↦ timeAvgTailProb (B n) (blockSelfInfoTailProb μ (Fintype.card A) n h δ
      (p n) (R_b n))) atTop (nhds 0))
    (hD : Tendsto (fun n ↦ timeAvgMismatch (B n) n (blockExpectedMismatch μ (Fintype.card A)
      (p n) (Q n) (R_b n) (H_prev n))) atTop (nhds 0)) :
    ∃ C : ∀ n, Finset (Fin n → A),
      (∀ n, C n ∈ allCodebooks (Fin n → A) (codebookSize (Fintype.card A) n R)) ∧
        Tendsto (fun n ↦ timeAvgBlockError (B n) (fun b ↦ blockCodebookError μ
          (codebookSize (Fintype.card A) n R) (queryBudget (Fintype.card A) n γ) (h_ref n) (p n)
          (Q n) (R_b n) (H_prev n) b (C n))) atTop (nhds 0) := by
  have hM_le : ∀ n, codebookSize (Fintype.card A) n R ≤ Fintype.card (Fin n → A) := fun n ↦ by
    rw [Fintype.card_fun, Fintype.card_fin]; exact codebookSize_le_pow (by omega) (by linarith)
  choose C hC_mem hC_avg using fun n ↦ exists_mem_le_avg (allCodebooks_nonempty (hM_le n))
    (fun C ↦ timeAvgBlockError (B n) (fun b ↦ blockCodebookError μ (codebookSize (Fintype.card A)
      n R) (queryBudget (Fintype.card A) n γ) (h_ref n) (p n) (Q n) (R_b n) (H_prev n) b C))
  refine ⟨C, hC_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_dynamic_rhs_zero ha h δ hRγ hA hD) (Eventually.of_forall fun n ↦
      timeAvgBlockError_nonneg (B n) fun b hb ↦ blockCodebookError_nonneg μ _ _ _ _ _ _ _ b (C n)
        (hp_nonneg n b hb)) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hC_avg n).trans (reusedCodebook_ensemble_timeAvgBlockError_le μ (hB n) ha hn
    (one_le_codebookSize (by omega) hR) (codebookSize_le_pow (by omega) (by linarith)) hgap
    (h_ref n) (p n) (Q n) (R_b n) (H_prev n) (hp_nonneg n) (hp_sum n) (hQ_nonneg n) (hQ_sum n)
    (hQ_supp n) (hint_code n) (hint_tail n) (hint_mismatch n))
/-- Unconditional non-vacuity witness on `A = ZMod 2`, `n = 4`, `B = 2`, `R = 1/4`, `γ = 5/8`,
`M = 2`, `τ = 5` with `p ≠ Q` and strictly positive mismatch. -/
theorem dynamicReliability_nonvacuity_witness :
    ∃ (Ω A R_obs H : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (_ : AddCommGroup A) (_ : Fintype A) (_ : DecidableEq A)
      (h_ref : R_obs → (Fin 4 → A)) (p : ℕ → R_obs → (Fin 4 → A) → ℝ)
      (Q : ℕ → R_obs → H → (Fin 4 → A) → ℝ) (R_b : ℕ → Ω → R_obs) (H_prev : ℕ → Ω → H),
      Fintype.card A = 2 ∧ codebookSize (Fintype.card A) 4 (1 / 4 : ℝ) = 2 ∧
      queryBudget (Fintype.card A) 4 (5 / 8 : ℝ) = 5 ∧
      (∀ b ∈ Finset.range 2, ∀ ω e, 0 ≤ p b (R_b b ω) e ∧ 0 ≤ Q b (R_b b ω) (H_prev b ω) e) ∧
      (∀ b ∈ Finset.range 2, ∀ ω, (∑ e : Fin 4 → A, p b (R_b b ω) e) = 1 ∧
        (∑ e : Fin 4 → A, Q b (R_b b ω) (H_prev b ω) e) = 1) ∧
      (∀ b ∈ Finset.range 2, ∀ ω e, 0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e) ∧
      (∃ b ∈ Finset.range 2, ∃ ω e, p b (R_b b ω) e ≠ Q b (R_b b ω) (H_prev b ω) e ∧
        0 < posLogMismatch (Fintype.card A) (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e) ∧
      (∀ b ∈ Finset.range 2, 0 < blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev b) ∧
      timeAvgBlockError 2 (fun b ↦ codebookEnsembleAvg 2
        (blockCodebookError μ 2 5 h_ref p Q R_b H_prev b)) ≤
        timeAvgTailProb 2 (blockSelfInfoTailProb μ (Fintype.card A) 4 (1 / 4) (1 / 8) p R_b) +
          timeAvgMismatch 2 4 (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
            ((5 / 8 : ℝ) - (1 / 4 : ℝ) - (1 / 8 : ℝ)) +
          falseAcceptCollisionBound (Fintype.card A) 4 2 5 ∧
      ∃ C ∈ allCodebooks (Fin 4 → A) 2, timeAvgBlockError 2 (fun b ↦
        blockCodebookError μ 2 5 h_ref p Q R_b H_prev b C) ≤
        timeAvgTailProb 2 (blockSelfInfoTailProb μ (Fintype.card A) 4 (1 / 4) (1 / 8) p R_b) +
          timeAvgMismatch 2 4 (blockExpectedMismatch μ (Fintype.card A) p Q R_b H_prev) /
            ((5 / 8 : ℝ) - (1 / 4 : ℝ) - (1 / 8 : ℝ)) +
          falseAcceptCollisionBound (Fintype.card A) 4 2 5 := by
  let _ : MeasurableSpace (Fin 2) := ⊤; let μ : Measure (Fin 2) := Measure.dirac 0
  let e₀ : Fin 4 → ZMod 2 := 0; let e₁ : Fin 4 → ZMod 2 := fun _ ↦ 1
  have he01 : e₀ ≠ e₁ := fun h ↦ by have h0 := congr_fun h 0; simp [e₀, e₁] at h0
  let h_ref : Fin 2 → (Fin 4 → ZMod 2) := fun r _ ↦ if r = 0 then 0 else 1
  let R_b : ℕ → Fin 2 → Fin 2 := fun _ ω ↦ ω; let H_prev : ℕ → Fin 2 → Fin 2 := fun _ ω ↦ ω
  let p : ℕ → Fin 2 → (Fin 4 → ZMod 2) → ℝ := fun _ _ e ↦
    if e = e₀ then 1 / 2 else if e = e₁ then 1 / 2 else 0
  let Q : ℕ → Fin 2 → Fin 2 → (Fin 4 → ZMod 2) → ℝ := fun _ _ _ e ↦
    if e = e₀ then 1 / 4 else if e = e₁ then 3 / 4 else 0
  have hcardA : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hM : codebookSize (Fintype.card (ZMod 2)) 4 (1 / 4 : ℝ) = 2 := by
    simp only [hcardA, codebookSize, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ ((4 : ℝ) * (1 / 4 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hτ : queryBudget (Fintype.card (ZMod 2)) 4 (5 / 8 : ℝ) = 5 := by
    rw [hcardA, queryBudget, Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)]
    simp only [Nat.cast_ofNat]; set x : ℝ := (2 : ℝ) ^ ((4 : ℝ) * (5 / 8 : ℝ))
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
    have hx2 : x ^ 2 = 32 := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    constructor <;> nlinarith
  have hgap : (0 : ℝ) < (5 / 8 : ℝ) - (1 / 4 : ℝ) - (1 / 8 : ℝ) := by norm_num
  have hsum_pair : ∀ a c : ℝ, (∑ e : Fin 4 → ZMod 2,
      if e = e₀ then a else if e = e₁ then c else 0) = a + c := fun a c ↦ by
    have hs : (∑ e : Fin 4 → ZMod 2, if e = e₀ then a else if e = e₁ then c else 0) =
        ∑ e : Fin 4 → ZMod 2, ((if e = e₀ then a else 0) + (if e = e₁ then c else 0)) :=
      Finset.sum_congr rfl fun e _ ↦ by
        by_cases h0 : e = e₀ <;> by_cases h1 : e = e₁ <;> simp_all
    rw [hs, Finset.sum_add_distrib]; simp
  have hp_nn : ∀ b ∈ Finset.range 2, ∀ ω e, 0 ≤ p b (R_b b ω) e := fun _ _ _ e ↦ by
    dsimp [p]; split_ifs <;> norm_num
  have hQ_nn : ∀ b ∈ Finset.range 2, ∀ ω e, 0 ≤ Q b (R_b b ω) (H_prev b ω) e := fun _ _ _ e ↦ by
    dsimp [Q]; split_ifs <;> norm_num
  have hp_sum : ∀ b ∈ Finset.range 2, ∀ ω, (∑ e : Fin 4 → ZMod 2, p b (R_b b ω) e) = 1 :=
    fun _ _ _ ↦ by dsimp [p]; rw [hsum_pair]; norm_num
  have hQ_sum : ∀ b ∈ Finset.range 2, ∀ ω,
      (∑ e : Fin 4 → ZMod 2, Q b (R_b b ω) (H_prev b ω) e) = 1 :=
    fun _ _ _ ↦ by dsimp [Q]; rw [hsum_pair]; norm_num
  have hQ_supp : ∀ b ∈ Finset.range 2, ∀ ω e,
      0 < p b (R_b b ω) e → 0 < Q b (R_b b ω) (H_prev b ω) e := fun _ _ _ e hpe ↦ by
    dsimp [p, Q] at hpe ⊢; split_ifs at hpe ⊢ <;> linarith
  have hmis_e0 : ∀ b ω, 0 < posLogMismatch (Fintype.card (ZMod 2))
      (p b (R_b b ω)) (Q b (R_b b ω) (H_prev b ω)) e₀ := fun b ω ↦ by
    rw [hcardA, posLogMismatch_def, posPart_def,
      show p b (R_b b ω) e₀ = 1 / 2 by simp [p],
      show Q b (R_b b ω) (H_prev b ω) e₀ = 1 / 4 by simp [Q]]
    norm_num [Real.logb]
  have hint_fin : ∀ f : Fin 2 → ℝ, Integrable f μ := fun _ ↦ Integrable.of_finite
  have hblk_pos : ∀ b ∈ Finset.range 2,
      0 < blockExpectedMismatch μ (Fintype.card (ZMod 2)) p Q R_b H_prev b := fun b hb ↦ by
    have hp0 : (0 : ℝ) < p b (R_b b 0) e₀ := by simp [p]
    rw [blockExpectedMismatch]
    dsimp only [μ]
    rw [integral_dirac _ 0]
    exact lt_of_lt_of_le (mul_pos hp0 (hmis_e0 b 0)) (Finset.single_le_sum (fun e _ ↦
      mul_nonneg (hp_nn b hb 0 e) (posLogMismatch_nonneg _ _ _ e)) (Finset.mem_univ e₀))
  have h1 := timeAvgEnsembleCodebookError_le_dynamic_bound μ (B := 2) (n := 4) (M := 2)
    (by norm_num) (by omega) (by norm_num) (by norm_num) (by rw [hcardA]; norm_num) hgap h_ref
    p Q R_b H_prev hp_nn (fun b hb ω ↦ (hp_sum b hb ω).le) hQ_nn
    (fun b hb ω ↦ (hQ_sum b hb ω).le) hQ_supp (fun _ _ _ _ ↦ hint_fin _)
    (fun _ _ ↦ hint_fin _) (fun _ _ ↦ hint_fin _)
  have h2 := exists_reusedCodebook_timeAvgBlockError_le μ (B := 2) (n := 4) (M := 2)
    (by norm_num) (by omega) (by norm_num) (by norm_num) (by rw [hcardA]; norm_num) hgap h_ref
    p Q R_b H_prev hp_nn (fun b hb ω ↦ (hp_sum b hb ω).le) hQ_nn
    (fun b hb ω ↦ (hQ_sum b hb ω).le) hQ_supp (fun _ _ _ _ ↦ hint_fin _)
    (fun _ _ ↦ hint_fin _) (fun _ _ ↦ hint_fin _)
  rw [hτ] at h1 h2
  refine ⟨Fin 2, ZMod 2, Fin 2, Fin 2, inferInstance, inferInstance, μ, inferInstance,
    inferInstance, inferInstance, inferInstance, h_ref, p, Q, R_b, H_prev, hcardA, hM, hτ,
    fun b hb ω e ↦ ⟨hp_nn b hb ω e, hQ_nn b hb ω e⟩,
    fun b hb ω ↦ ⟨hp_sum b hb ω, hQ_sum b hb ω⟩, hQ_supp,
    ⟨0, by simp, 0, e₀, by simp [p, Q], hmis_e0 0 0⟩,
    hblk_pos, h1, h2⟩
end ReusedCodebook
end Papers.arxiv_2608_22685
end
