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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2608_22685.DynamicReliability
public import Papers.arxiv_2608_22685.RankCollision
public import Papers.arxiv_2608_22685.WithinBlockSwitchingBase
/-! # Within-Block Channel Switching and State-Path Posterior Mixture
Formalizes Section IV (`\label{eq:pathclass}`, Theorem 2 `\label{thm:switch}`) and Section VI
fixed-initial-state switching of Behrooz Razeghi,
*Soft GRAND under Channel Switching and Drift* (`arXiv:2608.22685v2`,
`main_arXiv_v2.tex` lines `248–345, 563–576`).

## Main definitions

- `switchCount`, `constPath`, `admissiblePaths`, `admissiblePathsFrom`, `pathsEndingWithSwitches`
- `pathPosterior`, `switchingMixture`, `switchingMixtureFrom`, `pathObsProb`, `pathJointProb`
- `switchingPenalty`, `channelCapacity`, `maxCondEntropy`, `minChannelCapacity`,
  `singleSymbolEntropy`, `cgfQuadCoeff`, `swChernoffParam`, `swChernoffExp`,
  `switchingRankTailProb`, `pathEnsembleError`, `pathCodebookError`
- `switchingOutputMarginal`, `switchingCorrectionPost`, `discreteMutualInfo`,
  `avgStatePathMsgError`, `IsUniformSwitchingAchievableRate`, `swDP`

## Main results

- `card_pathsEndingWithSwitches`, `card_admissiblePaths`, `card_admissiblePathsFrom`
- `logb_div_switchingMixture_le`, `posLogMismatch_switchingMixture_le`,
  `logb_queryRank_switchingMixture_le`, `switchingPenalty_le`, `tendsto_switchingPenalty_div_atTop`
- `switchingRankTailProb_le_rpow_neg`, `tendsto_sup_switching_queryRank_tail_zero`
- `exists_codebook_seq_sup_pathCodebookError_tendsto_zero`,
  `unknownStatePath_capacity_eq_minChannelCapacity`
- `swDP_eq_sum_pathsEndingWithSwitches`, `switchingMixture_eq_sum_swDP`,
  `sectionVI_path_counts_K2_n10`, `sectionVI_params_n10`,
    `withinBlockSwitching_nonvacuity_witness` -/
public section
noncomputable section
open scoped BigOperators
namespace Papers.arxiv_2608_22685
variable {K n : ℕ} {R A : Type*}
/-! ### 4b. Genuine memoryless channel switching capacity theorem -/
section SwitchingCapacityTheorem
/-- Uniform-input output marginal $q_k(r) = |\mathcal{A}|^{-1} \sum_{x \in \mathcal{A}}
W_k(r \mid x)$ (`main_arXiv_v2.tex:248`). -/
@[expose] def switchingOutputMarginal [Fintype A] {K : ℕ} (W : Fin K → A → R → ℝ) (k : Fin K)
    (r : R) : ℝ := (∑ x : A, W k x r) / (Fintype.card A : ℝ)
/-- Single-symbol matched correction posterior $p_k(e \mid r)$ under uniform input
(`main_arXiv_v2.tex:110, 248`). -/
@[expose] def switchingCorrectionPost [AddCommGroup A] [Fintype A] {K : ℕ}
    (W : Fin K → A → R → ℝ) (h₁ : R → A) (k : Fin K) (r : R) (e : A) : ℝ :=
  have _ : Decidable (0 < ∑ x : A, W k x r) := Classical.propDecidable _
  if 0 < ∑ x : A, W k x r then W k (h₁ r + e) r / ∑ u : A, W k (h₁ r + u) r
  else (Fintype.card A : ℝ)⁻¹
theorem switchingOutputMarginal_nonneg [Fintype A] {K : ℕ} {W : Fin K → A → R → ℝ}
    (hW0 : ∀ k x r, 0 ≤ W k x r) (k : Fin K) (r : R) : 0 ≤ switchingOutputMarginal W k r :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ hW0 k x r) (Nat.cast_nonneg _)
theorem sum_switchingOutputMarginal_eq_one [Fintype A] [Fintype R] [Nonempty A] {K : ℕ}
    {W : Fin K → A → R → ℝ} (hW1 : ∀ k x, (∑ r : R, W k x r) = 1) (k : Fin K) :
    (∑ r : R, switchingOutputMarginal W k r) = 1 := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [switchingOutputMarginal, ← Finset.sum_div]; rw [Finset.sum_comm]
  simp_rw [hW1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact div_self hA
theorem switchingCorrectionPost_nonneg [AddCommGroup A] [Fintype A] {K : ℕ}
    {W : Fin K → A → R → ℝ} (hW0 : ∀ k x r, 0 ≤ W k x r) (h₁ : R → A) (k : Fin K) (r : R)
    (e : A) : 0 ≤ switchingCorrectionPost W h₁ k r e := by
  dsimp [switchingCorrectionPost]; split_ifs
  · exact div_nonneg (hW0 k _ r) (Finset.sum_nonneg fun u _ ↦ hW0 k _ r)
  · positivity
theorem sum_switchingCorrectionPost_eq_one [AddCommGroup A] [Fintype A] [Nonempty A] {K : ℕ}
    (W : Fin K → A → R → ℝ) (h₁ : R → A) (k : Fin K) (r : R) :
    (∑ e : A, switchingCorrectionPost W h₁ k r e) = 1 := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp [switchingCorrectionPost]; split_ifs with hpos
  · have hden : (∑ u : A, W k (h₁ r + u) r) = ∑ x : A, W k x r :=
      Equiv.sum_comp (Equiv.addLeft (h₁ r)) fun x ↦ W k x r
    rw [← Finset.sum_div, hden, div_self hpos.ne']
  · simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA]
theorem switchingOutputMarginal_mul_switchingCorrectionPost [AddCommGroup A] [Fintype A] {K : ℕ}
    {W : Fin K → A → R → ℝ} (hW0 : ∀ k x r, 0 ≤ W k x r) (h₁ : R → A) (k : Fin K) (r : R)
    (e : A) : switchingOutputMarginal W k r * switchingCorrectionPost W h₁ k r e =
      W k (h₁ r + e) r / (Fintype.card A : ℝ) := by
  have hden : (∑ u : A, W k (h₁ r + u) r) = ∑ x : A, W k x r :=
    Equiv.sum_comp (Equiv.addLeft (h₁ r)) fun x ↦ W k x r
  dsimp [switchingOutputMarginal, switchingCorrectionPost]; split_ifs with hpos
  · rw [hden]; field_simp [hpos.ne']
  · have hsum0 : (∑ x : A, W k x r) = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun x _ ↦ hW0 k x r)
    have hwe0 : W k (h₁ r + e) r = 0 := le_antisymm
      ((Finset.single_le_sum (fun x _ ↦ hW0 k x r) (Finset.mem_univ (h₁ r + e))).trans hsum0.le)
      (hW0 k (h₁ r + e) r)
    simp [hsum0, hwe0]
/-- Base-$a$ single-letter mutual information $I(P; W_k)$ for input law `P` and channel `Wk`. -/
@[expose] def discreteMutualInfo [Fintype A] [Fintype R] (a : ℝ) (P : A → ℝ)
    (Wk : A → R → ℝ) : ℝ :=
  ∑ x : A, ∑ r : R, P x * Wk x r * Real.logb a (Wk x r / ∑ x' : A, P x' * Wk x' r)
theorem discreteMutualInfo_uniform_eq_channelCapacity [AddCommGroup A] [Fintype A] [Fintype R]
    (ha : 2 ≤ Fintype.card A) {K : ℕ} {W : Fin K → A → R → ℝ} (hW0 : ∀ k x r, 0 ≤ W k x r)
    (hW1 : ∀ k x, (∑ r : R, W k x r) = 1) (h₁ : R → A) (k : Fin K) :
    discreteMutualInfo (Fintype.card A) (fun _ ↦ (Fintype.card A : ℝ)⁻¹) (W k) =
      channelCapacity (singleSymbolEntropy (Fintype.card A) (switchingOutputMarginal W)
        (switchingCorrectionPost W h₁)) k := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  set a : ℝ := (Fintype.card A : ℝ); have ha1 : 1 < a := Nat.one_lt_cast.mpr ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let q := switchingOutputMarginal W; let p := switchingCorrectionPost W h₁
  have hmarg : ∀ r : R, (∑ x' : A, a⁻¹ * W k x' r) = q k r := fun r ↦ by
    rw [← Finset.mul_sum, inv_mul_eq_div]; rfl
  rw [discreteMutualInfo, Finset.sum_comm]
  have hreidx : ∀ r : R, (∑ x : A, a⁻¹ * W k x r * Real.logb a (W k x r / ∑ x' : A, a⁻¹ * W k x'
      r)) = ∑ e : A, q k r * p k r e * (1 - selfInfo a (p k r) e) := fun r ↦ by
    rw [← Equiv.sum_comp (Equiv.addLeft (h₁ r))
      (fun x ↦ a⁻¹ * W k x r * Real.logb a (W k x r / ∑ x' : A, a⁻¹ * W k x' r))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; simp only [Equiv.coe_addLeft]
    have hprod : a⁻¹ * W k (h₁ r + e) r = q k r * p k r e := by
      rw [switchingOutputMarginal_mul_switchingCorrectionPost hW0 h₁, inv_mul_eq_div]
    rw [hmarg r, hprod]; rcases eq_or_lt_of_le (hW0 k (h₁ r + e) r) with h0 | hpos
    · have hqp0 : q k r * p k r e = 0 := by rw [← hprod, ← h0, mul_zero]
      simp [hqp0]
    · have hq_pos : 0 < q k r := div_pos (hpos.trans_le (Finset.single_le_sum
        (fun x _ ↦ hW0 k x r) (Finset.mem_univ (h₁ r + e)))) ha0
      have hp_pos : 0 < p k r e :=
        pos_of_mul_pos_right (by rw [← hprod]; exact mul_pos (inv_pos.mpr ha0) hpos) hq_pos.le
      have hrat : W k (h₁ r + e) r / q k r = a * p k r e := by
        rw [show W k (h₁ r + e) r =
          a * (q k r * p k r e) by rw [← hprod, mul_inv_cancel_left₀ ha0.ne'],
          mul_div_assoc, mul_div_cancel_left₀ _ hq_pos.ne']
      rw [hrat, Real.logb_mul ha0.ne' hp_pos.ne', Real.logb_self_eq_one ha1, selfInfo_def]; ring
  simp_rw [hreidx, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp only [p]
  simp_rw [sum_switchingCorrectionPost_eq_one W h₁ k, mul_one]
  rw [sum_switchingOutputMarginal_eq_one hW1 k]; rfl
private lemma gibbs_sum_logb_nonneg {ι : Type*} [Fintype ι] {a : ℝ} (ha : 1 < a) {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i) (hsupp : ∀ i, 0 < p i → 0 < q i)
    (hsum : (∑ i : ι, q i) ≤ ∑ i : ι, p i) : 0 ≤ ∑ i : ι, p i * Real.logb a (p i / q i) := by
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    rcases eq_or_lt_of_le (hp0 i) with h0 | hpos; · simp [← h0, hq0 i]
    have hqi := hsupp i hpos
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqi hpos)) hpos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne', Real.log_div hqi.ne' hpos.ne'] at hmul
    rw [Real.log_div hpos.ne' hqi.ne']; linarith
  have hnat : 0 ≤ ∑ i : ι, p i * Real.log (p i / q i) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_sub_distrib] at h1; linarith
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]; exact div_nonneg hnat (Real.log_pos ha).le
theorem discreteMutualInfo_nonneg [Fintype A] [Fintype R] {a : ℝ} (ha : 1 < a) {P : A → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : (∑ x : A, P x) = 1) {Wk : A → R → ℝ}
    (hW0 : ∀ x r, 0 ≤ Wk x r) (hW1 : ∀ x, (∑ r : R, Wk x r) = 1) :
    0 ≤ discreteMutualInfo a P Wk := by
  let Q : R → ℝ := fun r ↦ ∑ x' : A, P x' * Wk x' r
  let pJ : A × R → ℝ := fun ⟨x, r⟩ ↦ P x * Wk x r
  let qP : A × R → ℝ := fun ⟨x, r⟩ ↦ P x * Q r
  have hp0 : ∀ z, 0 ≤ pJ z := fun ⟨x, r⟩ ↦ mul_nonneg (hP0 x) (hW0 x r)
  have hq0 : ∀ z, 0 ≤ qP z := fun ⟨x, r⟩ ↦
    mul_nonneg (hP0 x) (Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hP0 x') (hW0 x' r))
  have hsupp : ∀ z, 0 < pJ z → 0 < qP z :=
    fun ⟨x, r⟩ hz ↦ mul_pos (pos_of_mul_pos_left hz (hW0 x r))
    (hz.trans_le (Finset.single_le_sum (fun x' _ ↦ mul_nonneg (hP0 x') (hW0 x' r))
      (Finset.mem_univ x)))
  have hsumQ : (∑ r : R, Q r) = 1 := by
    simp only [Q]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hW1, mul_one, hP1]
  have hsum : (∑ z : A × R, qP z) ≤ ∑ z : A × R, pJ z := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [qP, ← Finset.mul_sum, hsumQ, mul_one, hP1, pJ, ← Finset.mul_sum, hW1, mul_one, hP1,
      le_rfl]
  have hgibbs := gibbs_sum_logb_nonneg ha hp0 hq0 hsupp hsum; rw [Fintype.sum_prod_type] at hgibbs
  refine hgibbs.trans_eq (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  rcases eq_or_lt_of_le (hP0 x) with hPx0 | hPx_pos
  · simp [pJ, ← hPx0]
  · simp only [pJ, qP, Q, mul_div_mul_left _ _ hPx_pos.ne']
/-- Average message-error probability of encoder-decoder pair `(enc, dec)` along state path `s`
over memoryless channel family `W` (`main_arXiv_v2.tex:300`). -/
@[expose] def avgStatePathMsgError [Fintype R] {K n M : ℕ} (W : Fin K → A → R → ℝ)
    (s : Fin n → Fin K) (enc : Fin M → (Fin n → A)) (dec : (Fin n → R) → Fin M) : ℝ :=
  (∑ m : Fin M, ∑ r : Fin n → R,
    (∏ i : Fin n, W (s i) (enc m i) (r i)) * (if dec r ≠ m then 1 else 0)) / (M : ℝ)
/-- Uniform switching achievability predicate over `admissiblePaths K n (S n)`
(`main_arXiv_v2.tex:300`). -/
@[expose] def IsUniformSwitchingAchievableRate [Fintype A] [Fintype R] {K : ℕ} [NeZero K]
    (W : Fin K → A → R → ℝ) (S : ℕ → ℕ) (rate : ℝ) : Prop :=
  0 ≤ rate ∧ ∃ (M : ℕ → ℕ) (enc : ∀ n, Fin (M n) → (Fin n → A))
    (dec : ∀ n, (Fin n → R) → Fin (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ rate ≤ Real.logb (Fintype.card A) (M n) / (n : ℝ)) ∧
    Filter.Tendsto (fun n ↦ (admissiblePaths K n (S n)).sup'
      (admissiblePaths_nonempty (NeZero.pos K) n (S n))
      (fun s ↦ avgStatePathMsgError W s (enc n) (dec n))) Filter.atTop (nhds 0)
private def grandabErrInd [AddCommGroup A] [DecidableEq A] [Fintype A] {n : ℕ}
    (C : Finset (Fin n → A)) (h_ref : R → (Fin n → A)) (r : R) (Q : (Fin n → A) → ℝ)
    (τ : ℕ) (x : Fin n → A) : ℝ :=
  have _ : Decidable (τ < queryRank Q (x - h_ref r) ∨
      ∃ x' ∈ C.erase x, queryRank Q (x' - h_ref r) < queryRank Q (x - h_ref r)) :=
    Classical.propDecidable _
  if τ < queryRank Q (x - h_ref r) ∨
      ∃ x' ∈ C.erase x, queryRank Q (x' - h_ref r) < queryRank Q (x - h_ref r) then 1 else 0
private lemma grandabErrInd_nonneg [AddCommGroup A] [DecidableEq A] [Fintype A] {n : ℕ}
    (C : Finset (Fin n → A)) (h_ref : R → (Fin n → A)) (r : R) (Q : (Fin n → A) → ℝ)
    (τ : ℕ) (x : Fin n → A) : 0 ≤ grandabErrInd C h_ref r Q τ x := by
  dsimp [grandabErrInd]; split_ifs <;> norm_num
private lemma avg_codebooksContaining_grandabErrInd [AddCommGroup A] [DecidableEq A] [Fintype A]
    {n M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card A ^ n) (h_ref : R → (Fin n → A)) (r : R)
    (Q : (Fin n → A) → ℝ) (τ : ℕ) (x : Fin n → A) :
    (∑ C ∈ codebooksContaining M x, grandabErrInd C h_ref r Q τ x) /
        ((codebooksContaining M x).card : ℝ) =
      subEnsembleErrProb (Fintype.card A ^ n) M (queryRank Q (x - h_ref r)) τ := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hMN' : M ≤ Fintype.card (Fin n → A) := by rwa [hcardW]
  have hcard_ne : ((codebooksContaining M x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    rw [card_codebooksContaining hM1 x]; exact (Nat.choose_pos (Nat.sub_le_sub_right hMN' 1)).ne')
  by_cases hd : queryRank Q (x - h_ref r) ≤ τ
  · let B : Finset (Fin n → A) :=
      Finset.univ.filter fun x' : Fin n → A ↦ queryRank Q (x' - h_ref r) < queryRank Q (x - h_ref r)
    have hBsub : B ⊆ Finset.univ.erase x := fun x' hx' ↦ by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hx'.ne (by rw [hEq]), Finset.mem_univ x'⟩
    have hBcard : B.card = queryRank Q (x - h_ref r) - 1 := by
      classical
      have hbij : B.card = ((queryPrefixFinset Q (x - h_ref r)).erase (x - h_ref r)).card := by
        refine Finset.card_bij (fun x' _ ↦ x' -
          h_ref r) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
        · intro x' hx'; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
          queryRank_lt_iff] at hx'
          exact Finset.mem_erase.mpr ⟨hx'.2, mem_queryPrefixFinset.mpr hx'.1⟩
        · intro u hu; rcases Finset.mem_erase.mp hu with ⟨hne, hmem⟩
          refine ⟨h_ref r + u, ?_, by abel⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
          exact (queryRank_lt_iff Q u (x - h_ref r)).mpr ⟨mem_queryPrefixFinset.mp hmem, hne⟩
      rw [hbij, Finset.card_erase_of_mem (mem_queryPrefixFinset.mpr (queryPrecedes_refl Q _)),
        queryRank_def]
    rw [← hcardW,
      subEnsembleErrProb_eq_card_ratio hM1 hMN' (one_le_queryRank Q _) hd x hBsub hBcard]
    congr 1
    have hPt : ∀ C ∈ codebooksContaining M x, grandabErrInd C h_ref r Q τ x =
        1 - if C ∈ codebooksContainingNoFalseAccept M x B then (1 : ℝ) else 0 := fun C hC ↦ by
      have hdisj : (∃ x' ∈ C.erase x, queryRank Q (x' - h_ref r) < queryRank Q (x - h_ref r)) ↔
          ¬ Disjoint (C.erase x) B := by rw [Finset.not_disjoint_iff]; simp [B]
      simp only [grandabErrInd, not_lt.mpr hd, false_or, hdisj,
        mem_codebooksContainingNoFalseAccept,
        hC, true_and]; by_cases hD : Disjoint (C.erase x) B <;> simp [hD]
    rw [Finset.sum_congr rfl hPt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_boole]; congr 2
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (codebooksContainingNoFalseAccept_subset M x B)]
  · have hgt : τ < queryRank Q (x - h_ref r) := not_le.mp hd
    have hPt : ∀ C ∈ codebooksContaining M x, grandabErrInd C h_ref r Q τ x = 1 :=
      fun _ _ ↦ by simp [grandabErrInd, hgt]
    rw [Finset.sum_congr rfl hPt, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcard_ne,
      subEnsembleErrProb_of_gt hgt]
private lemma filter_mem_allCodebooks {W : Type*} [Fintype W] [DecidableEq W] (M : ℕ) (x : W) :
    (allCodebooks W M).filter (fun C ↦ x ∈ C) = codebooksContaining M x := by
  rw [codebooksContaining_def]; rfl
private lemma card_mul_card_codebooksContaining_sw {W : Type*} [Fintype W] [DecidableEq W]
    {M : ℕ} (hM1 : 1 ≤ M) (x₀ : W) :
    Fintype.card W * (codebooksContaining M x₀).card = (allCodebooks W M).card * M := by
  have hL : Fintype.card W * (codebooksContaining M x₀).card =
      ∑ x : W, ∑ C ∈ allCodebooks W M, if x ∈ C then 1 else 0 := by
    trans ∑ _x : W, (codebooksContaining M x₀).card
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · exact Finset.sum_congr rfl fun x _ ↦ by
        rw [card_codebooksContaining hM1 x₀, ← card_codebooksContaining hM1 x,
          ← filter_mem_allCodebooks, Finset.sum_boole, Nat.cast_id]
  rw [hL, Finset.sum_comm]; trans ∑ _C ∈ allCodebooks W M, M
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.mem_powersetCard.mp hC).2
  · rw [Finset.sum_const, smul_eq_mul]
private lemma codebookEnsembleAvg_localPathError_eq [AddCommGroup A] [DecidableEq A] [Fintype R]
    [Fintype A] {K n M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ Fintype.card A ^ n) (τ : ℕ)
    (h_ref : (Fin n → R) → (Fin n → A)) (q : Fin K → R → ℝ) (p : Fin K → R → A → ℝ)
    (S : ℕ) (s : Fin n → Fin K) :
    codebookEnsembleAvg M (fun C ↦ ∑ r : Fin n → R, pathObsProb q s r *
        ∑ x ∈ C, ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) * pathPosterior p s r (x - h_ref r) *
          grandabErrInd C h_ref r (switchingMixture p S r) τ x) =
            pathEnsembleError M τ q p S s := by
  have hcardW : Fintype.card (Fin n → A) = Fintype.card A ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hMN' : M ≤ Fintype.card (Fin n → A) := by rwa [hcardW]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hall_ne : ((allCodebooks (Fin n → A) M).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [card_allCodebooks]; exact (Nat.choose_pos hMN').ne')
  rw [codebookEnsembleAvg_def, pathEnsembleError_def, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.mul_sum, mul_div_assoc]; congr 1
  rw [condEnsembleError_def, hcardW, ← Equiv.sum_comp (correctionEquiv h_ref r) (fun e ↦
    pathPosterior p s r e *
      subEnsembleErrProb (Fintype.card A ^ n) M (queryRank (switchingMixture p S r) e) τ)]
  have hite : ∀ C : Finset (Fin n → A), (∑ x ∈ C, ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) *
      pathPosterior p s r (x - h_ref r) * grandabErrInd C h_ref r (switchingMixture p S r) τ x) =
      ∑ x : Fin n → A, (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
        pathPosterior p s r (x - h_ref r) * grandabErrInd C h_ref r (switchingMixture p S r) τ x :=
    fun C ↦ by
      have hcon : (∑ x : Fin n →
        A, (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
          pathPosterior p s r (x - h_ref r) *
          grandabErrInd C h_ref r (switchingMixture p S r) τ x) =
          ∑ x : Fin n → A, if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) *
            pathPosterior p s r (x - h_ref r) *
            grandabErrInd C h_ref r (switchingMixture p S r) τ x else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
      rw [hcon, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [hite]; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [correctionEquiv_apply]
  have hcont_ne : ((codebooksContaining M x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    rw [card_codebooksContaining hM1 x]; exact (Nat.choose_pos (Nat.sub_le_sub_right hMN' 1)).ne')
  have hrel : ((Fintype.card A ^ n : ℕ) : ℝ) * ((codebooksContaining M x).card : ℝ) =
      ((allCodebooks (Fin n → A) M).card : ℝ) * (M : ℝ) := by
    have hnat := card_mul_card_codebooksContaining_sw hM1 x; rw [hcardW] at hnat
    exact_mod_cast hnat
  have hsum : (∑ C ∈ allCodebooks (Fin n → A) M,
      (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
        pathPosterior p s r (x - h_ref r) * grandabErrInd C h_ref r (switchingMixture p S r) τ x) =
      (((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ)) * pathPosterior p s r (x - h_ref r) *
        ∑ C ∈ codebooksContaining M x, grandabErrInd C h_ref r (switchingMixture p S r) τ x := by
    have hf : ∀ C ∈ allCodebooks (Fin n → A) M,
        (if x ∈ C then ((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ) else 0) *
          pathPosterior p s r (x - h_ref r) *
          grandabErrInd C h_ref r (switchingMixture p S r) τ x =
        if x ∈ C then (((Fintype.card A ^ n : ℕ) : ℝ) / (M : ℝ)) *
          pathPosterior p s r (x - h_ref r) *
          grandabErrInd C h_ref r (switchingMixture p S r) τ x else 0 :=
      fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hf, ← Finset.sum_filter, ← Finset.mul_sum, filter_mem_allCodebooks]
  rw [hsum, ← avg_codebooksContaining_grandabErrInd hM1 hMN h_ref r _ τ x]
  set T := ∑ C ∈ codebooksContaining M x, grandabErrInd C h_ref r (switchingMixture p S r) τ x
  field_simp
  calc ((Fintype.card A ^ n : ℕ) : ℝ) * pathPosterior p s r (x - h_ref r) *
        T * ((codebooksContaining M x).card : ℝ)
      = pathPosterior p s r (x - h_ref r) * T *
          (((Fintype.card A ^ n : ℕ) : ℝ) * ((codebooksContaining M x).card : ℝ)) := by ring
    _ = (M : ℝ) * pathPosterior p s r (x - h_ref r) * T *
          ((allCodebooks (Fin n → A) M).card : ℝ) := by rw [hrel]; ring
private lemma switching_achievability [AddCommGroup A] [Fintype A] [Fintype R]
    (ha : 2 ≤ Fintype.card A) {K : ℕ} [NeZero K] (hK : 2 ≤ K) (W : Fin K → A → R → ℝ)
    (hW0 : ∀ k x r, 0 ≤ W k x r) (hW1 : ∀ k x, (∑ r : R, W k x r) = 1) (h₁ : R → A)
    {S : ℕ → ℕ} (hS : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0))
    {rate : ℝ} (hR0 : 0 ≤ rate) (hrate : rate < minChannelCapacity (singleSymbolEntropy
      (Fintype.card A : ℝ) (switchingOutputMarginal W) (switchingCorrectionPost W h₁))) :
    IsUniformSwitchingAchievableRate W S rate := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  set a : ℝ := (Fintype.card A : ℝ); have ha1 : 1 < a := Nat.one_lt_cast.mpr ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let q := switchingOutputMarginal W; let p := switchingCorrectionPost W h₁
  let h := singleSymbolEntropy a q p; let hbar := maxCondEntropy h
  have hq0 : ∀ k r, 0 ≤ q k r := switchingOutputMarginal_nonneg hW0
  have hq1 : ∀ k, (∑ r : R, q k r) = 1 := sum_switchingOutputMarginal_eq_one hW1
  have hp0 : ∀ k r e, 0 ≤ p k r e := switchingCorrectionPost_nonneg hW0 h₁
  have hp1 : ∀ k r, (∑ e : A, p k r e) = 1 := sum_switchingCorrectionPost_eq_one W h₁
  have hhbar0 : 0 ≤ hbar := (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg
    (mul_nonneg (hq0 ⟨0, NeZero.pos K⟩ r) (hp0 ⟨0, NeZero.pos K⟩ r e)) (selfInfo_nonneg ha1
    (hp0 ⟨0, NeZero.pos K⟩ r) (hp1 ⟨0, NeZero.pos K⟩ r).le e)).trans (le_maxCondEntropy h _)
  rw [← one_sub_maxCondEntropy_eq_minChannelCapacity h] at hrate
  let rate' : ℝ := (rate + (1 - hbar)) / 2
  have hR'0 : 0 ≤ rate' := by dsimp [rate']; linarith
  have hR'lt : rate' < 1 - hbar := by dsimp [rate']; linarith
  have hR_lt_R' : rate < rate' := by dsimp [rate']; linarith
  have hR_le1 : rate ≤ 1 := by linarith
  let ε : ℝ := (1 - hbar - rate') / 3; let γ : ℝ := hbar + ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  let h_ref : ∀ n : ℕ, (Fin n → R) → (Fin n → A) := fun _ r i ↦ h₁ (r i)
  let M' : ℕ → ℕ := fun n ↦ codebookSize (Fintype.card A) n rate'
  let τ : ℕ → ℕ := fun n ↦ queryBudget (Fintype.card A) n γ
  let eBar : ℕ → ℝ := fun n ↦ (admissiblePaths K n (S n)).sup'
    (admissiblePaths_nonempty (NeZero.pos K) n (S n)) (pathEnsembleError (M' n) (τ n) q p (S n))
  let locErr : ∀ n, (Fin n → Fin K) → Finset (Fin n → A) → ℝ := fun n s C ↦
    ∑ r : Fin n → R, pathObsProb q s r * ∑ x ∈ C, ((Fintype.card A ^ n : ℕ) : ℝ) / (M' n : ℝ) *
      pathPosterior p s r (x - h_ref n r) * grandabErrInd C (h_ref n) r (switchingMixture p (S n) r)
        (τ n) x
  have hM'1 (n : ℕ) := one_le_codebookSize (n := n) (by omega : 1 ≤ Fintype.card A) hR'0
  have hM'N (n : ℕ) := codebookSize_le_pow (n := n) (by omega : 1 ≤ Fintype.card A)
    (by linarith : rate' ≤ 1)
  have hM'N' (n : ℕ) : M' n ≤ Fintype.card (Fin n → A) := by simpa using hM'N n
  choose C' hC'_mem _ hC'_le using fun n ↦ exists_codebook_max_path_error_le
    (allCodebooks_nonempty (hM'N' n)) (fun s _ C _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg
      (pathObsProb_nonneg s fun k i ↦ hq0 k (r i)) (Finset.sum_nonneg fun x _ ↦ mul_nonneg
        (mul_nonneg (by positivity) (pathPosterior_nonneg s fun k i ↦ hp0 k (r i) _))
        (grandabErrInd_nonneg _ _ _ _ _ _))) (eBar := eBar n) fun s hs ↦
      (codebookEnsembleAvg_localPathError_eq (hM'1 n) (hM'N n) (τ n) (h_ref n) q p (S n)
        s).trans_le (Finset.le_sup' (f := pathEnsembleError (M' n) (τ n) q p (S n)) hs)
  have hpow_lim : Filter.Tendsto (fun n : ℕ ↦ a ^ ((n : ℝ) * (rate' - rate)))
      Filter.atTop Filter.atTop := (tendsto_rpow_atTop_of_base_gt_one a ha1).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hR_lt_R'))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow_lim.eventually_ge_atTop 2)
  let M : ℕ → ℕ := fun n ↦ if n < N₀ then Fintype.card A ^ n else M' n
  let C : ∀ n : ℕ, Finset (Fin n → A) := fun n ↦ if n < N₀ then Finset.univ else C' n
  have hCard : ∀ n, (C n).card = M n := fun n ↦ by
    dsimp [C, M]; split_ifs
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    · exact (Finset.mem_powersetCard.mp (hC'_mem n)).2
  have hM1 : ∀ n, 1 ≤ M n :=
    fun n ↦ by dsimp [M]; split_ifs; exacts [Nat.one_le_pow _ _ (by omega), hM'1 n]
  let enc : ∀ n, Fin (M n) → (Fin n → A) := fun n m ↦
    ((C n).equivFin.symm ⟨m.1, m.2.trans_eq (hCard n).symm⟩).1
  have henc_inj : ∀ n, Function.Injective (enc n) := fun n _ _ hEq ↦
    Fin.ext (congrArg (Fin.val : Fin (C n).card →
      ℕ) (((C n).equivFin.symm).injective (Subtype.ext hEq)))
  have henc_sum : ∀ n (g : (Fin n → A) → ℝ), (∑ m : Fin (M n), g (enc n m)) = ∑ x ∈ C n, g x :=
    fun n g ↦ Finset.sum_bij (fun m _ ↦ enc n m) (fun _ _ ↦ Subtype.coe_prop _)
      (fun _ _ _ _ h ↦ henc_inj n h) (fun x hx ↦ ⟨⟨((C n).equivFin ⟨x, hx⟩).1,
        ((C n).equivFin ⟨x, hx⟩).2.trans_eq (hCard n)⟩, Finset.mem_univ _, by
        change (((C n).equivFin.symm) ((C n).equivFin ⟨x, hx⟩)).1 = x; simp⟩) (fun _ _ ↦ rfl)
  have hmin_dec : ∀ n (r : Fin n → R), ∃ m₀ : Fin (M n), ∀ m : Fin (M n),
      queryRank (switchingMixture p (S n) r) (enc n m₀ - h_ref n r) ≤
        queryRank (switchingMixture p (S n) r) (enc n m - h_ref n r) := fun n r ↦ by
    obtain ⟨m₀, _, hm₀⟩ := Finset.exists_min_image Finset.univ
      (fun m ↦ queryRank (switchingMixture p (S n) r) (enc n m -
        h_ref n r)) ⟨⟨0, hM1 n⟩, Finset.mem_univ _⟩
    exact ⟨m₀, fun m ↦ hm₀ m (Finset.mem_univ m)⟩
  let dec : ∀ n, (Fin n → R) → Fin (M n) := fun n r ↦ Classical.choose (hmin_dec n r)
  refine ⟨hR0, M, enc, dec, fun n hn ↦ ⟨hM1 n, ?_⟩, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; rw [le_div_iff₀ hn_pos, mul_comm]
    by_cases hlt : n < N₀
    · simp only [M, hlt, ↓reduceIte, Nat.cast_pow, Real.logb_pow]
      rw [show (Fintype.card A : ℝ) = a from rfl, Real.logb_self_eq_one ha1, mul_one]
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) hR_le1
    · have hge : N₀ ≤ n := not_lt.mp hlt; simp only [M, hlt, ↓reduceIte, M']
      have h1 : (1 : ℝ) ≤ a ^ ((n : ℝ) * rate) :=
        Real.one_le_rpow ha1.le (mul_nonneg (Nat.cast_nonneg n) hR0)
      have hle_exp : a ^ ((n : ℝ) * rate) + 1 ≤ a ^ ((n : ℝ) * rate') := by
        calc a ^ ((n : ℝ) * rate) + 1 ≤ a ^ ((n : ℝ) * rate) * 2 := by linarith
          _ ≤ a ^ ((n : ℝ) * rate) * a ^ ((n : ℝ) * (rate' - rate)) :=
              mul_le_mul_of_nonneg_left (hN₀ n hge) (Real.rpow_nonneg ha0.le _)
          _ = a ^ ((n : ℝ) * rate') := by
              rw [← Real.rpow_add ha0, show (n : ℝ) * rate + (n : ℝ) * (rate' - rate) =
                (n : ℝ) * rate' by ring]
      have hlt_floor : a ^ ((n : ℝ) * rate) < (codebookSize (Fintype.card A) n rate' : ℝ) := by
        have := Nat.lt_floor_add_one (a ^ ((n : ℝ) * rate')); rw [codebookSize_def]; linarith
      exact ((Real.logb_rpow ha0 ha1.ne').symm.trans_lt (Real.logb_lt_logb ha1
        (Real.rpow_pos_of_pos ha0 _) hlt_floor)).le
  · have hpen := tendsto_switchingPenalty_div_atTop ha1 hK hS
    have hlim := (tendsto_card_admissiblePaths_mul_rpow_neg_zero ha1 (NeZero.pos K) hpen
      (swChernoffExp_pos ha1 (half_pos hε))).add ((tendsto_card_admissiblePaths_mul_rpow_neg_zero
      ha1 (NeZero.pos K) hpen (show 0 < 1 - rate' - γ by dsimp [γ, ε]; linarith)).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun n ↦ ?_) ?_
    · obtain ⟨s, hs⟩ := admissiblePaths_nonempty (NeZero.pos K) n (S n)
      exact (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hW0 _ _ _) (by split_ifs <;> positivity))
        (Nat.cast_nonneg _)).trans (Finset.le_sup' (f := fun s' ↦
          avgStatePathMsgError W s' (enc n) (dec n)) hs)
    · filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop N₀,
        hpen.eventually (ge_mem_nhds (half_pos hε))] with n hn hnN₀ hpen_n
      have hnlt : ¬ n < N₀ := not_lt.mpr hnN₀; rw [Finset.sup'_le_iff]; intro s hs
      have hM_eq : M n = M' n := ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
      have hC_eq : C n = C' n := ite_eq_right_iff.mpr fun h ↦ absurd h hnlt
      have herr_le : avgStatePathMsgError W s (enc n) (dec n) ≤ locErr n s (C' n) := by
        rw [avgStatePathMsgError, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hind_le : ∀ m : Fin (M n), (if dec n r ≠ m then (1 : ℝ) else 0) ≤
            grandabErrInd (C n) (h_ref n) r (switchingMixture p (S n) r) (τ n) (enc n m) :=
          fun m ↦ by
            by_cases hne : dec n r ≠ m
            · have hspec := Classical.choose_spec (hmin_dec n r) m
              have hxe : enc n (dec n r) ≠ enc n m := (henc_inj n).ne hne
              have hex : ∃ x' ∈ (C n).erase (enc n m),
                  queryRank (switchingMixture p (S n) r) (x' - h_ref n r) <
                    queryRank (switchingMixture p (S n) r) (enc n m - h_ref n r) :=
                ⟨enc n (dec n r), Finset.mem_erase.mpr ⟨hxe, Subtype.coe_prop _⟩,
                  lt_of_le_of_ne hspec ((queryRank_injective _).ne (sub_left_injective.ne hxe))⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; dsimp only [grandabErrInd]
              split_ifs with h; exacts [le_rfl, absurd (Or.inr hex) h]
            · simp only [hne, ↓reduceIte]; exact grandabErrInd_nonneg _ _ _ _ _ _
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hind_le m) (Finset.prod_nonneg fun i _ ↦ hW0 _ _ _))
          (Nat.cast_nonneg _)).trans_eq ?_
        rw [Finset.sum_div, henc_sum n (fun x ↦ (∏ i : Fin n, W (s i) (x i) (r i)) *
          grandabErrInd (C n) (h_ref n) r (switchingMixture p (S n) r) (τ n) x / (M n : ℝ)),
          hC_eq, hM_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hprodW : pathObsProb q s r * ((Fintype.card A ^ n : ℕ) : ℝ) *
            pathPosterior p s r (x - h_ref n r) = ∏ i : Fin n, W (s i) (x i) (r i) := by
          rw [pathObsProb_def, pathPosterior_def, Nat.cast_pow,
            show ((Fintype.card A : ℝ) ^ n) = ∏ _i : Fin n, (Fintype.card A : ℝ) by simp,
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hqp := switchingOutputMarginal_mul_switchingCorrectionPost hW0 h₁ (s i) (r i)
            (x i - h₁ (r i))
          dsimp [h_ref] at hqp ⊢; rw [add_sub_cancel] at hqp
          calc q (s i) (r i) * (Fintype.card A : ℝ) * p (s i) (r i) (x i - h₁ (r i))
              = (Fintype.card A : ℝ) * (q (s i) (r i) * p (s i) (r i) (x i - h₁ (r i))) := by ring
            _ = (Fintype.card A : ℝ) * (W (s i) (x i) (r i) / (Fintype.card A : ℝ)) := by rw [hqp]
            _ = W (s i) (x i) (r i) := mul_div_cancel₀ _ ha0.ne'
        rw [← hprodW]; ring
      have heBar_le := sup_pathEnsembleError_le ha hn hq0 hq1 hp0 hp1 hR'0 (by linarith) hε hpen_n
      exact herr_le.trans ((hC'_le n s hs).trans ((mul_le_mul_of_nonneg_left heBar_le
        (Nat.cast_nonneg _)).trans_eq (by ring)))
private lemma sum_prod_channel_marginalize [Fintype R] {n : ℕ} (i₀ : Fin n) (W : Fin n → R → ℝ)
    (hW1 : ∀ j, (∑ r₀ : R, W j r₀) = 1) (g : R → ℝ) :
    (∑ r : Fin n → R, (∏ j : Fin n, W j (r j)) * g (r i₀)) = ∑ r₀ : R, W i₀ r₀ * g r₀ := by
  let e : (Fin n → R) ≃ R × ({j : Fin n // j ≠ i₀} → R) :=
    ⟨fun r ↦ (r i₀, fun j ↦ r j.1), fun p j ↦ if h : j = i₀ then p.1 else p.2 ⟨j, h⟩,
      fun r ↦ funext fun j ↦ by by_cases h : j = i₀ <;> simp [h],
      fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨_, hj⟩ ↦ by simp [hj])⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  have hprod : ∀ r' : {j : Fin n // j ≠ i₀} → R, (∏ j : Fin n, W j (e.symm (r₀, r') j)) *
      g (e.symm (r₀, r') i₀) = (W i₀ r₀ * g r₀) * ∏ j : {j : Fin n // j ≠ i₀}, W j.1 (r' j) :=
    fun r' ↦ by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun j ↦ W j (e.symm (r₀, r') j)) (Finset.mem_univ i₀)
      have herase : (∏ j ∈ Finset.univ.erase i₀, W j (e.symm (r₀, r') j)) =
          ∏ j : {j : Fin n // j ≠ i₀}, W j.1 (r' j) :=
        Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by simp [e, (Finset.mem_erase.mp hj).1])
      rw [← hsplit, herase]; simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ring
  simp_rw [hprod, ← Finset.mul_sum, ← Fintype.prod_sum]
  rw [Finset.prod_eq_one (fun j _ ↦ hW1 j.1), mul_one]
private lemma fano_stepA_block_mi [Fintype A] [Fintype R] {a : ℝ} (ha : 1 < a) {n M : ℕ}
    (hM1 : 1 ≤ M) (Wk : A → R → ℝ) (hW0 : ∀ x r, 0 ≤ Wk x r) (hW1 : ∀ x, (∑ r : R, Wk x r) = 1)
    (enc : Fin M → (Fin n → A)) {C_cap : ℝ} (hcap : ∀ (P : A → ℝ), (∀ x, 0 ≤ P x) →
      (∑ x : A, P x) = 1 → discreteMutualInfo a P Wk ≤ C_cap) :
    (∑ m : Fin M, ∑ r : Fin n → R, ((M : ℝ)⁻¹ * ∏ i : Fin n, Wk (enc m i) (r i)) *
        Real.logb a ((∏ i : Fin n, Wk (enc m i) (r i)) /
          ∑ m' : Fin M, (M : ℝ)⁻¹ * ∏ i : Fin n, Wk (enc m' i) (r i))) ≤ (n : ℝ) * C_cap := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let mu : Fin M → (Fin n → R) → ℝ := fun m r ↦ (M : ℝ)⁻¹ * ∏ i : Fin n, Wk (enc m i) (r i)
  let qR : (Fin n → R) → ℝ := fun r ↦ ∑ m : Fin M, mu m r
  let pC : Fin n → A → ℝ :=
    fun i x ↦ ((Finset.univ.filter (fun m : Fin M ↦ enc m i = x)).card : ℝ) / (M : ℝ)
  let qC : Fin n → R → ℝ := fun i r₀ ↦ ∑ x : A, pC i x * Wk x r₀
  have hmu0 : ∀ m r, 0 ≤ mu m r :=
    fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.prod_nonneg fun _ _ ↦ hW0 _ _)
  have hqR0 : ∀ r, 0 ≤ qR r := fun r ↦ Finset.sum_nonneg fun m _ ↦ hmu0 m r
  have hmu_r : ∀ m, (∑ r : Fin n → R, mu m r) = (M : ℝ)⁻¹ := fun m ↦ by
    simp only [mu, ← Finset.mul_sum]; rw [← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ ↦ hW1 _),
      mul_one]
  have hqR_sum : (∑ r : Fin n → R, qR r) = 1 := by
    simp only [qR]; rw [Finset.sum_comm]; simp_rw [hmu_r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hM_pos.ne'
  have hpC1 : ∀ i, (∑ x : A, pC i x) = 1 := fun i ↦ by
    have h1 := Finset.sum_fiberwise (Finset.univ : Finset (Fin M)) (fun m ↦ enc m i)
      (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    simp only [pC, ← Finset.sum_div]; rw [h1, div_self hM_pos.ne']
  have hqC_eq : ∀ i r₀, qC i r₀ = (M : ℝ)⁻¹ * ∑ m : Fin M, Wk (enc m i) r₀ := fun i r₀ ↦ by
    simp only [qC, pC, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, Finset.card_eq_sum_ones,
      Nat.cast_sum, Nat.cast_one]
    congr 1; simp_rw [Finset.sum_mul, one_mul]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin M)) (fun m ↦ enc m i)
      (fun m ↦ Wk (enc m i) r₀)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun m hm ↦ by
      rw [(Finset.mem_filter.mp hm).2]
  have hqC1 : ∀ i, (∑ r₀ : R, qC i r₀) = 1 := fun i ↦ by
    simp_rw [hqC_eq i, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [hW1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hsum_mi : (∑ i : Fin n, discreteMutualInfo a (pC i) Wk) ≤ (n : ℝ) * C_cap :=
    (Finset.sum_le_sum fun i _ ↦ hcap (pC i) (fun _ ↦ by positivity) (hpC1 i)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hrew : ∀ i : Fin n, discreteMutualInfo a (pC i) Wk = ∑ m : Fin M, ∑ r : Fin n → R,
      mu m r * Real.logb a (Wk (enc m i) (r i) / qC i (r i)) := fun i ↦ by
    have h1 : discreteMutualInfo a (pC i) Wk = ∑ m : Fin M, ∑ r₀ : R,
        (M : ℝ)⁻¹ * Wk (enc m i) r₀ * Real.logb a (Wk (enc m i) r₀ / qC i r₀) := by
      rw [discreteMutualInfo,
        ← Finset.sum_fiberwise (Finset.univ : Finset (Fin M)) (fun m ↦ enc m i)
        (fun m ↦ ∑ r₀ : R, (M : ℝ)⁻¹ * Wk (enc m i) r₀ * Real.logb a (Wk (enc m i) r₀ / qC i r₀))]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Eq.symm (by
        rw [Finset.sum_congr rfl (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]),
          Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; ring)
    rw [h1]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := sum_prod_channel_marginalize i (fun j r₀ ↦ Wk (enc m j) r₀) (fun j ↦ hW1 _)
      (fun r₀ ↦ Real.logb a (Wk (enc m i) r₀ / qC i r₀))
    simp_rw [mu, mul_assoc, ← Finset.mul_sum, hm]
  have hdiff : (∑ i : Fin n, discreteMutualInfo a (pC i) Wk) -
      (∑ m : Fin M, ∑ r : Fin n → R, mu m r * Real.logb a ((∏ i, Wk (enc m i) (r i)) / qR r)) =
      ∑ r : Fin n → R, qR r * Real.logb a (qR r / ∏ i : Fin n, qC i (r i)) := by
    simp_rw [hrew]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_sub_distrib]
    have hpt : ∀ m r, (∑ i : Fin n, mu m r * Real.logb a (Wk (enc m i) (r i) / qC i (r i))) -
        mu m r * Real.logb a ((∏ i, Wk (enc m i) (r i)) / qR r) =
        mu m r * Real.logb a (qR r / ∏ i, qC i (r i)) := fun m r ↦ by
      rcases eq_or_lt_of_le (hmu0 m r) with h0 | hpos; · simp [← h0]
      have hP : 0 < ∏ i, Wk (enc m i) (r i) := pos_of_mul_pos_right hpos (inv_nonneg.mpr hM_pos.le)
      have hW : ∀ i, 0 < Wk (enc m i) (r i) := fun i ↦ by
        by_contra hle; exact hP.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
          (le_antisymm (not_lt.mp hle) (hW0 _ _)))
      have hC : ∀ i, 0 < qC i (r i) := fun i ↦ by
        rw [hqC_eq]; exact mul_pos (inv_pos.mpr hM_pos)
          ((hW i).trans_le (Finset.single_le_sum (fun m' _ ↦ hW0 (enc m' i) (r i))
            (Finset.mem_univ m)))
      have hQ : 0 < qR r :=
        hpos.trans_le (Finset.single_le_sum (fun m' _ ↦ hmu0 m' r) (Finset.mem_univ m))
      have hls : (∑ i : Fin n, Real.logb a (Wk (enc m i) (r i) / qC i (r i))) =
          Real.logb a ((∏ i, Wk (enc m i) (r i)) / ∏ i, qC i (r i)) := by
        simp_rw [Real.logb, ← Finset.sum_div,
          ← Real.log_prod (fun i _ ↦ (div_pos (hW i) (hC i)).ne'), Finset.prod_div_distrib]
      rw [← Finset.mul_sum, hls, ← mul_sub,
        Real.logb_div hP.ne' (Finset.prod_pos fun i _ ↦ hC i).ne',
        Real.logb_div hP.ne' hQ.ne',
          Real.logb_div hQ.ne' (Finset.prod_pos fun i _ ↦ hC i).ne']; ring
    have hsum1 : (∑ m, ∑ r, ((∑ i, mu m r * Real.logb a (Wk (enc m i) (r i) / qC i (r i))) -
          mu m r * Real.logb a ((∏ i, Wk (enc m i) (r i)) / qR r))) =
        ∑ m, ∑ r, mu m r * Real.logb a (qR r / ∏ i, qC i (r i)) :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ hpt m r
    rw [hsum1, Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by simp_rw [qR,
      Finset.sum_mul]
  have hgibbs : 0 ≤ ∑ r : Fin n → R, qR r * Real.logb a (qR r / ∏ i : Fin n, qC i (r i)) :=
    gibbs_sum_logb_nonneg ha hqR0 (fun r ↦ Finset.prod_nonneg fun i _ ↦ by
        rw [hqC_eq]; exact mul_nonneg (inv_nonneg.mpr hM_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ hW0 _ _))
      (fun r hqr ↦ by
        have hm : ∃ m, 0 < mu m r := by
          by_contra hn; push Not at hn
          exact hqr.ne' (Finset.sum_eq_zero fun m _ ↦ le_antisymm (hn m) (hmu0 m r))
        rcases hm with ⟨m, hm⟩
        have hP : 0 < ∏ i, Wk (enc m i) (r i) := pos_of_mul_pos_right hm (inv_nonneg.mpr hM_pos.le)
        refine Finset.prod_pos fun i _ ↦ ?_
        have hwi : 0 < Wk (enc m i) (r i) := by
          by_contra h0'; exact hP.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
            (le_antisymm (not_lt.mp h0') (hW0 _ _)))
        rw [hqC_eq]; exact mul_pos (inv_pos.mpr hM_pos) (hwi.trans_le
          (Finset.single_le_sum (fun m' _ ↦ hW0 (enc m' i) (r i)) (Finset.mem_univ m))))
      (by rw [hqR_sum, ← Fintype.prod_sum]; exact (Finset.prod_eq_one fun i _ ↦ hqC1 i).le)
  change _ ≤ (n : ℝ) * C_cap; linarith
private lemma fano_stepB_data_proc [Fintype R] {a : ℝ} (ha : 1 < a) {n M : ℕ} (hM1 : 1 ≤ M)
    (mu : Fin M → (Fin n → R) → ℝ) (hmu0 : ∀ m r, 0 ≤ mu m r)
    (_hmu_sum : (∑ m : Fin M, ∑ r : Fin n → R, mu m r) = 1) (dec : (Fin n → R) → Fin M) :
    (∑ m : Fin M, ∑ m' : Fin M, (∑ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), mu m r) *
        Real.logb a ((∑ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), mu m r) /
          ((M : ℝ)⁻¹ * ∑ m₀ : Fin M, ∑ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), mu m₀ r))) ≤
      ∑ m : Fin M, ∑ r : Fin n → R,
        mu m r * Real.logb a (mu m r / ((M : ℝ)⁻¹ * ∑ m' : Fin M, mu m' r)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let qR : (Fin n → R) → ℝ := fun r ↦ ∑ m : Fin M, mu m r
  let nu : Fin M → Fin M → ℝ := fun m m' ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), mu m r
  let nuHat : Fin M → ℝ := fun m' ↦ ∑ m : Fin M, nu m m'
  have hqR0 : ∀ r, 0 ≤ qR r := fun r ↦ Finset.sum_nonneg fun m _ ↦ hmu0 m r
  have hnu0 : ∀ m m', 0 ≤ nu m m' := fun m m' ↦ Finset.sum_nonneg fun r _ ↦ hmu0 m r
  let qT : Fin M × (Fin n → R) → ℝ := fun z ↦
    if 0 < nuHat (dec z.2) then qR z.2 * nu z.1 (dec z.2) / nuHat (dec z.2) else 0
  have hqT0 : ∀ z, 0 ≤ qT z := fun z ↦ by
    dsimp [qT]; split_ifs with h; exacts [div_nonneg (mul_nonneg (hqR0 z.2) (hnu0 z.1 _)) h.le,
      le_rfl]
  have hsupp : ∀ z : Fin M × (Fin n → R), 0 < mu z.1 z.2 → 0 < qT z := fun ⟨m, r⟩ hm ↦ by
    have hqRp : 0 < qR r :=
      hm.trans_le (Finset.single_le_sum (fun m' _ ↦ hmu0 m' r) (Finset.mem_univ m))
    have hnup : 0 < nu m (dec r) := hm.trans_le (Finset.single_le_sum (fun r' _ ↦ hmu0 m r')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩))
    have hnuHp : 0 < nuHat (dec r) :=
      hnup.trans_le (Finset.single_le_sum (fun m' _ ↦ hnu0 m' _) (Finset.mem_univ m))
    dsimp [qT]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hnuHp h]; exact div_pos (mul_pos hqRp hnup)
      hnuHp
  have hqT_sum : (∑ z : Fin M × (Fin n → R), qT z) ≤ ∑ z : Fin M × (Fin n → R), mu z.1 z.2 := by
    rw [Fintype.sum_prod_type,
      Fintype.sum_prod_type]; nth_rw 1 [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ ↦ ?_; dsimp only [qT]; split_ifs with hpos
    · simp_rw [← Finset.sum_div, ← Finset.mul_sum]; exact (mul_div_cancel_right₀ (qR r) hpos.ne').le
    · simp only [Finset.sum_const_zero]; exact hqR0 r
  have hg := gibbs_sum_logb_nonneg ha (fun z ↦ hmu0 z.1 z.2) hqT0 hsupp hqT_sum
  rw [Fintype.sum_prod_type] at hg
  have hI : (∑ m : Fin M, ∑ m' : Fin M, nu m m' * Real.logb a (nu m m' / ((M : ℝ)⁻¹ * nuHat m'))) =
      ∑ m : Fin M, ∑ r : Fin n → R,
        mu m r * Real.logb a (nu m (dec r) / ((M : ℝ)⁻¹ * nuHat (dec r))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_fiberwise (Finset.univ : Finset
      (Fin n → R)) dec]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]), ← Finset.sum_mul]
  change (∑ m, ∑ m', nu m m' * Real.logb a (nu m m' / ((M : ℝ)⁻¹ * nuHat m'))) ≤
    ∑ m, ∑ r, mu m r * Real.logb a (mu m r / ((M : ℝ)⁻¹ * qR r))
  rw [hI]
  have hsub : (∑ m : Fin M, ∑ r : Fin n → R, mu m r * Real.logb a (mu m r / qT (m, r))) =
      (∑ m, ∑ r, mu m r * Real.logb a (mu m r / ((M : ℝ)⁻¹ * qR r))) -
        (∑ m, ∑ r, mu m r * Real.logb a (nu m (dec r) / ((M : ℝ)⁻¹ * nuHat (dec r)))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases eq_or_lt_of_le (hmu0 m r) with h0 | hpos; · simp [← h0]
    have hqRp : 0 < qR r :=
      hpos.trans_le (Finset.single_le_sum (fun m' _ ↦ hmu0 m' r) (Finset.mem_univ m))
    have hnup : 0 < nu m (dec r) := hpos.trans_le (Finset.single_le_sum (fun r' _ ↦ hmu0 m r')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩))
    have hnuHp : 0 < nuHat (dec r) :=
      hnup.trans_le (Finset.single_le_sum (fun m' _ ↦ hnu0 m' _) (Finset.mem_univ m))
    dsimp [qT]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hnuHp h]
    rw [show mu m r / (qR r * nu m (dec r) / nuHat (dec r)) =
        (mu m r / ((M : ℝ)⁻¹ * qR r)) / (nu m (dec r) / ((M : ℝ)⁻¹ * nuHat (dec r))) by
      field_simp [hM_pos.ne', hqRp.ne', hnup.ne', hnuHp.ne'],
      Real.logb_div (div_pos hpos (mul_pos (inv_pos.mpr hM_pos) hqRp)).ne'
        (div_pos hnup (mul_pos (inv_pos.mpr hM_pos) hnuHp)).ne', mul_sub]
  linarith
private lemma fano_stepC_fano {a : ℝ} (ha : 1 < a) {M : ℕ} (hM2 : 2 ≤ M)
    (nu : Fin M → Fin M → ℝ) (hnu0 : ∀ m m', 0 ≤ nu m m')
    (hnu_tot : (∑ m : Fin M, ∑ m' : Fin M, nu m m') = 1) :
    (1 - ∑ m : Fin M, ∑ m' : Fin M, if m' ≠ m then nu m m' else 0) * Real.logb a (M : ℝ) ≤
      Real.logb a 2 + ∑ m : Fin M, ∑ m' : Fin M,
        nu m m' * Real.logb a (nu m m' / ((M : ℝ)⁻¹ * ∑ m₀ : Fin M, nu m₀ m')) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM2; linarith
  let nuHat : Fin M → ℝ := fun m' ↦ ∑ m : Fin M, nu m m'
  have hnuHat0 : ∀ m', 0 ≤ nuHat m' := fun m' ↦ Finset.sum_nonneg fun m _ ↦ hnu0 m m'
  have hnuHat_sum : (∑ m' : Fin M, nuHat m') = 1 := by
    simp only [nuHat]; rw [Finset.sum_comm, hnu_tot]
  let qF : Fin M × Fin M → ℝ :=
    fun ⟨m, m'⟩ ↦ nuHat m' * (if m = m' then (1 / 2 : ℝ) else 1 / (2 * ((M : ℝ) - 1)))
  have hqF0 : ∀ z, 0 ≤ qF z := fun ⟨_, m'⟩ ↦ mul_nonneg (hnuHat0 m') (by split_ifs <;> positivity)
  have hqF_supp : ∀ z : Fin M × Fin M, 0 < nu z.1 z.2 → 0 < qF z := fun ⟨m, m'⟩ hn ↦
    mul_pos (hn.trans_le (Finset.single_le_sum (fun m₀ _ ↦ hnu0 m₀ m') (Finset.mem_univ m)))
      (by split_ifs <;> positivity)
  have hqF_sum : (∑ z : Fin M × Fin M, qF z) ≤ ∑ z : Fin M × Fin M, nu z.1 z.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, hnu_tot, ← hnuHat_sum]
    refine le_of_eq (Finset.sum_congr rfl fun m' _ ↦ ?_); simp_rw [qF, ← Finset.mul_sum]
    have hw : (∑ m : Fin M, if m = m' then (1 / 2 : ℝ) else 1 / (2 * ((M : ℝ) - 1))) = 1 := by
      have hsp : (∑ m : Fin M, if m = m' then (1 / 2 : ℝ) else 1 / (2 * ((M : ℝ) - 1))) =
          (1 / 2 : ℝ) + ∑ _m ∈ Finset.univ.erase m', (1 / (2 * ((M : ℝ) - 1))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m'),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact congrArg ((1 / 2 : ℝ) + ·) (Finset.sum_congr rfl fun _ hm ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hm).1)
      rw [hsp, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m'), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      field_simp [hM1_pos.ne']; ring
    rw [hw, mul_one]
  have hg := gibbs_sum_logb_nonneg ha (fun z ↦ hnu0 z.1 z.2) hqF0 hqF_supp hqF_sum
  rw [Fintype.sum_prod_type] at hg
  have hterm : ∀ m m' : Fin M, nu m m' * Real.logb a (nu m m' / qF (m, m')) ≤
      nu m m' * Real.logb a (nu m m' / ((M : ℝ)⁻¹ * nuHat m')) - nu m m' * Real.logb a (M : ℝ) +
        nu m m' * Real.logb a 2 + (if m' ≠ m then nu m m' else 0) * Real.logb a (M : ℝ) :=
    fun m m' ↦ by
      rcases eq_or_lt_of_le (hnu0 m m') with h0 | hpos; · simp [← h0]
      have hnuHp : 0 < nuHat m' :=
        hpos.trans_le (Finset.single_le_sum (fun m₀ _ ↦ hnu0 m₀ m') (Finset.mem_univ m))
      have hlm : Real.logb a (nu m m' / ((M : ℝ)⁻¹ * nuHat m')) - Real.logb a (M : ℝ) =
          Real.logb a (nu m m' / nuHat m') := by
        rw [Real.logb_div hpos.ne' (mul_pos (inv_pos.mpr hM_pos) hnuHp).ne',
          Real.logb_mul (inv_pos.mpr hM_pos).ne' hnuHp.ne', Real.logb_inv,
          Real.logb_div hpos.ne' hnuHp.ne']; ring
      by_cases heq : m = m'
      · subst heq; simp only [qF, ↓reduceIte, ne_eq, not_true_eq_false, zero_mul, add_zero]
        rw [show nu m m / (nuHat m * (1 / 2 : ℝ)) = (nu m m / nuHat m) * 2 by
          field_simp [hnuHp.ne'], Real.logb_mul (div_pos hpos hnuHp).ne' (by norm_num),
          mul_add, ← hlm]; ring_nf; exact le_rfl
      · have hne : m' ≠ m := Ne.symm heq; simp only [qF, heq, ↓reduceIte]
        have hlogM : Real.logb a ((M : ℝ) - 1) ≤ Real.logb a (M : ℝ) :=
          (Real.logb_le_logb ha hM1_pos hM_pos).mpr (by linarith)
        rw [show nu m m' / (nuHat m' * (1 / (2 * ((M : ℝ) - 1)))) = (nu m m' / nuHat m') *
            (2 * ((M : ℝ) - 1)) by field_simp [hnuHp.ne', hM1_pos.ne'],
          Real.logb_mul (div_pos hpos hnuHp).ne' (by positivity),
          Real.logb_mul (by norm_num) hM1_pos.ne', ← hlm, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
        nlinarith [hpos.le]
  have hs := hg.trans (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun m' _ ↦ hterm m m')
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hnu_tot, one_mul] at hs
  linarith
private lemma fano_memoryless_channel_bound [Fintype A] [Nonempty A] [Fintype R] {a : ℝ}
    (ha : 1 < a)
    {n M : ℕ} (hM1 : 1 ≤ M) (Wk : A → R → ℝ) (hW0 : ∀ x r, 0 ≤ Wk x r)
    (hW1 : ∀ x, (∑ r : R, Wk x r) = 1) (enc : Fin M → (Fin n → A)) (dec : (Fin n → R) → Fin M)
    {C_cap : ℝ} (hcap : ∀ (P : A → ℝ), (∀ x, 0 ≤ P x) → (∑ x : A, P x) = 1 →
      discreteMutualInfo a P Wk ≤ C_cap) :
    (1 - (∑ m : Fin M, ∑ r : Fin n → R,
        (∏ i : Fin n, Wk (enc m i) (r i)) * (if dec r ≠ m then 1 else 0)) / (M : ℝ)) *
        Real.logb a (M : ℝ) ≤ Real.logb a 2 + (n : ℝ) * C_cap := by
  have hC0 : 0 ≤ C_cap := by
    let P₀ : A → ℝ := fun _ ↦ (Fintype.card A : ℝ)⁻¹
    have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (discreteMutualInfo_nonneg ha (fun _ ↦ by positivity) (by simp [P₀, hA]) hW0 hW1).trans
      (hcap P₀ (fun _ ↦ by positivity) (by simp [P₀, hA]))
  rcases eq_or_lt_of_le hM1 with rfl | hM2
  · simp only [Nat.cast_one, Real.logb_one, mul_zero]
    exact add_nonneg (Real.logb_nonneg ha (by norm_num)) (mul_nonneg (Nat.cast_nonneg n) hC0)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let mu : Fin M → (Fin n → R) → ℝ := fun m r ↦ (M : ℝ)⁻¹ * ∏ i : Fin n, Wk (enc m i) (r i)
  let nu : Fin M → Fin M → ℝ := fun m m' ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), mu m r
  have hmu0 : ∀ m r, 0 ≤ mu m r :=
    fun m r ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.prod_nonneg fun _ _ ↦ hW0 _ _)
  have hmu_r : ∀ m, (∑ r : Fin n → R, mu m r) = (M : ℝ)⁻¹ := fun m ↦ by
    simp only [mu, ← Finset.mul_sum]; rw [← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ ↦ hW1 _),
      mul_one]
  have hmu_tot : (∑ m : Fin M, ∑ r : Fin n → R, mu m r) = 1 := by
    simp_rw [hmu_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hM_pos.ne'
  have hnu0 : ∀ m m', 0 ≤ nu m m' := fun m m' ↦ Finset.sum_nonneg fun _ _ ↦ hmu0 _ _
  have hnu_tot : (∑ m : Fin M, ∑ m' : Fin M, nu m m') = 1 := by
    simp_rw [nu, Finset.sum_fiberwise]; exact hmu_tot
  have hA := fano_stepA_block_mi ha hM1 Wk hW0 hW1 enc hcap
  have hB := fano_stepB_data_proc ha hM1 mu hmu0 hmu_tot dec
  have hC := fano_stepC_fano ha hM2 nu hnu0 hnu_tot
  have hA' : (∑ m : Fin M, ∑ r : Fin n → R, mu m r * Real.logb a (mu m r /
      ((M : ℝ)⁻¹ * ∑ m' : Fin M, mu m' r))) ≤ (n : ℝ) * C_cap := by
    refine le_trans (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ le_of_eq ?_) hA
    rcases eq_or_lt_of_le (hmu0 m r) with h0 | hpos
    · have h0' : mu m r = 0 := h0.symm; change mu m r * _ = mu m r * _; rw [h0', zero_mul, zero_mul]
    · rw [show mu m r / ((M : ℝ)⁻¹ * ∑ m' : Fin M, mu m' r) =
        (∏ i : Fin n, Wk (enc m i) (r i)) / ∑ m' : Fin M,
          mu m' r by dsimp [mu]; field_simp [hM_pos.ne']]
  have herr : (∑ m : Fin M, ∑ r : Fin n → R,
      (∏ i : Fin n, Wk (enc m i) (r i)) * (if dec r ≠ m then 1 else 0)) / (M : ℝ) =
      ∑ m : Fin M, ∑ m' : Fin M, if m' ≠ m then nu m m' else 0 := by
    simp only [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → R)) dec]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hcon : ∀ r ∈ Finset.univ.filter (fun r ↦ dec r = m'), (∏ i : Fin n, Wk (enc m i) (r i)) *
        (if dec r ≠ m then (1 : ℝ) else 0) / (M : ℝ) = if m' ≠ m then mu m r else 0 := fun r hr ↦ by
      rw [(Finset.mem_filter.mp hr).2]; split_ifs <;> simp [mu, div_eq_inv_mul]
    rw [Finset.sum_congr rfl hcon]; split_ifs <;> simp [nu]
  rw [herr]; exact hC.trans (add_le_add le_rfl (hB.trans hA'))
theorem unknownStatePath_capacity_eq_minChannelCapacity [AddCommGroup A] [Fintype A] [Fintype R]
    (ha : 2 ≤ Fintype.card A) {K : ℕ} [NeZero K] (hK : 2 ≤ K) (W : Fin K → A → R → ℝ)
    (hW0 : ∀ k x r, 0 ≤ W k x r) (hW1 : ∀ k x, (∑ r : R, W k x r) = 1) (h₁ : R → A)
    (hcap : ∀ k (P : A → ℝ), (∀ x, 0 ≤ P x) → (∑ x : A, P x) = 1 →
      discreteMutualInfo (Fintype.card A) P (W k) ≤ channelCapacity (singleSymbolEntropy
        (Fintype.card A : ℝ) (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) k)
    {S : ℕ → ℕ} (hS : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    (∀ rate, 0 ≤ rate → rate < minChannelCapacity (singleSymbolEntropy (Fintype.card A : ℝ)
        (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) →
      IsUniformSwitchingAchievableRate W S rate) ∧
    (∀ rate, IsUniformSwitchingAchievableRate W S rate → rate ≤ minChannelCapacity
      (singleSymbolEntropy (Fintype.card A : ℝ) (switchingOutputMarginal W)
        (switchingCorrectionPost W h₁))) ∧
    sSup {rate : ℝ | IsUniformSwitchingAchievableRate W S rate} = minChannelCapacity
      (singleSymbolEntropy (Fintype.card A : ℝ) (switchingOutputMarginal W)
        (switchingCorrectionPost W h₁)) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  set a : ℝ := (Fintype.card A : ℝ); have ha1 : 1 < a := Nat.one_lt_cast.mpr ha
  let h := singleSymbolEntropy a (switchingOutputMarginal W) (switchingCorrectionPost W h₁)
  have hdir : ∀ rate, 0 ≤ rate → rate < minChannelCapacity h →
    IsUniformSwitchingAchievableRate W S rate :=
    fun rate hR0 hrate ↦ switching_achievability ha hK W hW0 hW1 h₁ hS hR0 hrate
  have hconv : ∀ rate, IsUniformSwitchingAchievableRate W S rate → rate ≤ minChannelCapacity h :=
    fun rate ⟨_, M, enc, dec, hM_spec, hlim⟩ ↦ by
      rw [minChannelCapacity_def, Finset.le_inf'_iff]; intro k _
      let err_k : ℕ → ℝ := fun n ↦ avgStatePathMsgError W (constPath n k) (enc n) (dec n)
      have herr_lim : Filter.Tendsto err_k Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
          (Filter.Eventually.of_forall fun n ↦ div_nonneg (Finset.sum_nonneg fun m _ ↦
            Finset.sum_nonneg fun r _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ hW0 _ _ _)
              (by split_ifs <;> positivity)) (Nat.cast_nonneg _))
          (Filter.Eventually.of_forall fun n ↦ Finset.le_sup' (fun s ↦ avgStatePathMsgError W s
            (enc n) (dec n)) (constPath_mem_admissiblePaths n (S n) k))
      have hLHS_lim : Filter.Tendsto (fun n ↦ (1 - err_k n) * rate) Filter.atTop (nhds rate) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr_lim).mul_const rate
      have hRHS_lim : Filter.Tendsto (fun n : ℕ ↦ Real.logb a 2 / (n : ℝ) + channelCapacity h k)
          Filter.atTop (nhds (channelCapacity h k)) := by
        simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := Real.logb a 2)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add
          (tendsto_const_nhds (x := channelCapacity h k))
      refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
      filter_upwards [Filter.eventually_ge_atTop 1, herr_lim.eventually (Iic_mem_nhds (by norm_num :
        (0 : ℝ) < 1))] with n hn herr_le1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      obtain ⟨hM1_n, hrate_n⟩ := hM_spec n hn
      have hfano := fano_memoryless_channel_bound ha1 hM1_n (W k) (hW0 k) (hW1 k) (enc n) (dec n)
        (hcap k)
      change (1 - err_k n) * Real.logb a (M n) ≤ _ at hfano
      calc (1 - err_k n) * rate ≤ (1 - err_k n) * (Real.logb a (M n) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hrate_n (sub_nonneg.mpr herr_le1)
        _ = ((1 - err_k n) * Real.logb a (M n)) / (n : ℝ) := by ring
        _ ≤ (Real.logb a 2 + (n : ℝ) * channelCapacity h k) / (n : ℝ) :=
            div_le_div_of_nonneg_right hfano hn_pos.le
        _ = Real.logb a 2 / (n : ℝ) + channelCapacity h k := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hzero_ach : IsUniformSwitchingAchievableRate W S 0 := by
    have h0 : ∀ n (s : Fin n → Fin K), avgStatePathMsgError W s (fun _ _ ↦ 0) (fun _ ↦ 0) = 0 :=
      fun n s ↦ by dsimp [avgStatePathMsgError]; rw [Fin.sum_univ_one]; simp
    refine ⟨le_rfl, fun _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun n _ ↦ ⟨le_rfl, by simp⟩,
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    obtain ⟨s, hs⟩ := admissiblePaths_nonempty (NeZero.pos K) n (S n)
    exact (le_antisymm (Finset.sup'_le _ _ fun s' _ ↦ (h0 n s').le)
      ((h0 n s).symm.le.trans (Finset.le_sup' (fun s' ↦ avgStatePathMsgError W s' _ _) hs))).symm
  refine ⟨hdir, hconv, le_antisymm (csSup_le ⟨0, hzero_ach⟩ hconv) (le_of_forall_lt fun r hr ↦ ?_)⟩
  rcases lt_or_ge r 0 with hr_neg | hr_nn
  · exact hr_neg.trans_le (le_csSup ⟨minChannelCapacity h, hconv⟩ hzero_ach)
  · exact (show r < (r + minChannelCapacity h) / 2 by linarith).trans_le
      (le_csSup ⟨minChannelCapacity h, hconv⟩ (hdir _ (by linarith) (by linarith)))
end SwitchingCapacityTheorem
/-! ### 6. Section VI numerical parameters and unconditional non-vacuity witness -/
theorem sectionVI_params_n10 :
    codebookSize 2 10 (1 / 4 : ℝ) = 5 ∧ queryBudget 2 10 (13 / 20 : ℝ) = 90 := by
  constructor <;> [rw [codebookSize_def]; rw [queryBudget_def]] <;>
    rw [Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) _)] <;> simp only [Nat.cast_ofNat]
  · set x : ℝ := (2 : ℝ) ^ ((10 : ℝ) * (1 / 4 : ℝ))
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
    have hx2 : x ^ 2 = 32 := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    constructor <;> nlinarith
  · set x : ℝ := (2 : ℝ) ^ ((10 : ℝ) * (13 / 20 : ℝ))
    have hx0 : 0 ≤ x := Real.rpow_nonneg (by norm_num) _
    have hx2 : x ^ 2 = 8192 := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    constructor <;> nlinarith
theorem withinBlockSwitching_nonvacuity_witness :
    ∃ (A R : Type) (_ : AddCommGroup A) (_ : DecidableEq A) (_ : Fintype A) (_ : Fintype R)
      (W : Fin 2 → A → R → ℝ) (h₁ : R → A) (S : ℕ → ℕ),
      Fintype.card A = 2 ∧ W 0 ≠ W 1 ∧
      switchingCorrectionPost W h₁ 0 ≠ switchingCorrectionPost W h₁ 1 ∧
      (∀ k x r, 0 ≤ W k x r) ∧ (∀ k x, (∑ r : R, W k x r) = 1) ∧
      0 < minChannelCapacity (singleSymbolEntropy (Fintype.card A : ℝ)
        (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) ∧
      (∀ s ∈ admissiblePaths 2 4 (S 4), ∀ r e,
        (∀ i, 0 < switchingCorrectionPost W h₁ (s i) (r i) (e i)) →
        Real.logb (Fintype.card A : ℝ) (queryRank (switchingMixture
          (switchingCorrectionPost W h₁) (S 4) r) e) ≤
        (∑ i : Fin 4, selfInfo (Fintype.card A : ℝ)
          (switchingCorrectionPost W h₁ (s i) (r i)) (e i)) +
          switchingPenalty (Fintype.card A : ℝ) 2 4 (S 4)) ∧
      (∀ r e k ℓ, swDP (switchingCorrectionPost W h₁) r e k ℓ =
        ∑ s ∈ pathsEndingWithSwitches 2 (3 + 1) ℓ k,
          pathPosterior (switchingCorrectionPost W h₁) s r e) ∧
      (∀ rate, 0 ≤ rate → rate < minChannelCapacity (singleSymbolEntropy (Fintype.card A : ℝ)
          (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) →
        IsUniformSwitchingAchievableRate W S rate) ∧
      sSup {rate : ℝ | IsUniformSwitchingAchievableRate W S rate} =
        minChannelCapacity (singleSymbolEntropy (Fintype.card A : ℝ)
          (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) := by
  let W : Fin 2 → ZMod 2 → ZMod 2 → ℝ := fun k x r ↦
    if k = 0 then (if r = x then 7 / 8 else 1 / 8) else (if r = x then 3 / 4 else 1 / 4)
  let h₁ : ZMod 2 → ZMod 2 := id; let S : ℕ → ℕ := fun _ ↦ 1
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsum2 : ∀ f : ZMod 2 → ℝ, (∑ x : ZMod 2, f x) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hf10 : (1 : Fin 2) ≠ 0 := by decide
  have ⟨h00, h01', h10', h11⟩ : (0 : ZMod 2) + 0 = 0 ∧ (0 : ZMod 2) + 1 = 1 ∧
      (1 : ZMod 2) + 0 = 1 ∧ (1 : ZMod 2) + 1 = 0 := by decide
  have ⟨hf2, hz2⟩ : (∀ k : Fin 2, k = 0 ∨ k = 1) ∧ (∀ x : ZMod 2, x = 0 ∨ x = 1) := by decide
  have hW0 : ∀ k x r, 0 ≤ W k x r := fun k x r ↦ by dsimp [W]; split_ifs <;> norm_num
  have hW1 : ∀ k x, (∑ r : ZMod 2, W k x r) = 1 := fun k x ↦ by
    rw [hsum2]; rcases hf2 k with rfl | rfl <;> rcases hz2 x with rfl | rfl <;>
      simp [W, h01, h10] <;> norm_num
  have hW_sumx : ∀ k r, (∑ x : ZMod 2, W k x r) = 1 := fun k r ↦ by
    rw [hsum2]; rcases hf2 k with rfl | rfl <;> rcases hz2 r with rfl | rfl <;>
      simp [W, h01, h10] <;> norm_num
  have hW_ne : W 0 ≠ W 1 := fun hEq ↦ by
    have h0 := congrFun (congrFun hEq 0) 0; simp [W] at h0; norm_num at h0
  have h_eq : ∀ k r e, switchingCorrectionPost W h₁ k r e =
      if k = 0 then (if e = 0 then 7 / 8 else 1 / 8) else (if e = 0 then 3 / 4 else 1 / 4) :=
    fun k r e ↦ by
      have hd : (∑ u : ZMod 2, W k (h₁ r + u) r) = 1 := by
        simpa [Equiv.coe_addLeft] using
          (Equiv.sum_comp (Equiv.addLeft (h₁ r)) (fun x ↦ W k x r)).trans (hW_sumx k r)
      dsimp [switchingCorrectionPost]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [hW_sumx k r]) h), hd, div_one]
      rcases hf2 k with rfl | rfl <;> rcases hz2 r with rfl | rfl <;>
        rcases hz2 e with rfl | rfl <;> simp [W, h₁, h00, h01', h10', h11, h01, h10]
  have hp_pos : ∀ k r e, 0 < switchingCorrectionPost W h₁ k r e :=
    fun k r e ↦ by rw [h_eq]; split_ifs <;> norm_num
  have hp_ne : switchingCorrectionPost W h₁ 0 ≠ switchingCorrectionPost W h₁ 1 := fun hEq ↦ by
    have h0 := congrFun (congrFun hEq 0) 0; simp only [h_eq, ↓reduceIte] at h0; norm_num at h0
  have hq_eq : ∀ k r, switchingOutputMarginal W k r = 1 / 2 :=
    fun k r ↦ by simp [switchingOutputMarginal, hW_sumx k r, hcard]
  have hlog2_lt : Real.log 2 < 1 := by
    have hsq := pow_le_pow_left₀ (by norm_num) (show (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 2
    rw [show (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 by rw [sq, ← Real.exp_add]; norm_num] at hsq
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith)
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
  have hcap : ∀ k (P : ZMod 2 → ℝ), (∀ x, 0 ≤ P x) → (∑ x : ZMod 2, P x) = 1 →
      discreteMutualInfo (Fintype.card (ZMod 2)) P (W k) ≤ channelCapacity (singleSymbolEntropy
        (Fintype.card (ZMod 2) : ℝ) (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) k :=
    fun k P hP0 hP1 ↦ by
      rw [hcard, Nat.cast_ofNat]; let Q : ZMod 2 → ℝ := fun r ↦ ∑ x' : ZMod 2, P x' * W k x' r
      have hQ0 : ∀ r, 0 ≤ Q r :=
        fun r ↦ Finset.sum_nonneg fun x' _ ↦ mul_nonneg (hP0 x') (hW0 k x' r)
      have hQ1 : (∑ r : ZMod 2, Q r) = 1 := by
        simp only [Q]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hW1, mul_one, hP1]
      have hgibbsQ : 0 ≤ ∑ r : ZMod 2, Q r * Real.logb 2 (Q r / (1 / 2 : ℝ)) :=
        gibbs_sum_logb_nonneg (by norm_num : (1 : ℝ) < 2) hQ0 (fun _ ↦ by norm_num)
          (fun _ _ ↦ by norm_num) (by rw [hQ1, hsum2]; norm_num)
      have hHQ : -1 ≤ ∑ r : ZMod 2, Q r * Real.logb 2 (Q r) := by
        have hterm : ∀ r, Q r * Real.logb 2 (Q r / (1 / 2 : ℝ)) = Q r * Real.logb 2 (Q r) + Q r :=
          fun r ↦ by
            rcases eq_or_lt_of_le (hQ0 r) with h0 | hpos; · simp [← h0]
            rw [Real.logb_div hpos.ne' (by norm_num), show Real.logb 2 (1 / 2 : ℝ) = -1 by
              rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]]; ring
        simp_rw [hterm, Finset.sum_add_distrib, hQ1] at hgibbsQ; linarith
      have hmi_eq : discreteMutualInfo 2 P (W k) = (∑ x : ZMod 2, P x * ∑ r : ZMod 2, W k x r *
          Real.logb 2 (W k x r)) - ∑ r : ZMod 2, Q r * Real.logb 2 (Q r) := by
        rw [discreteMutualInfo]
        have hsplit : ∀ x r : ZMod 2, P x * W k x r * Real.logb 2 (W k x r / ∑ x',
          P x' * W k x' r) =
            P x * (W k x r * Real.logb 2 (W k x r)) - (P x * W k x r) * Real.logb 2 (Q r) :=
          fun x r ↦ by
            rcases eq_or_lt_of_le (hP0 x) with h0 | hPx; · simp [← h0]
            rcases eq_or_lt_of_le (hW0 k x r) with hw0 | hwx; · simp [← hw0]
            have hQr : 0 < Q r := (mul_pos hPx hwx).trans_le (Finset.single_le_sum
              (fun x' _ ↦ mul_nonneg (hP0 x') (hW0 k x' r)) (Finset.mem_univ x))
            change _ = _; rw [Real.logb_div hwx.ne' hQr.ne']; ring
        simp_rw [hsplit, Finset.sum_sub_distrib]; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      have hcond_eq : ∀ x : ZMod 2, (∑ r : ZMod 2, W k x r * Real.logb 2 (W k x r)) =
          - singleSymbolEntropy 2 (switchingOutputMarginal W) (switchingCorrectionPost W h₁) k :=
        fun x ↦ by
          rw [singleSymbolEntropy_def]; simp_rw [selfInfo_def, hq_eq, h_eq, hsum2]
          rcases hf2 k with rfl | rfl <;> rcases hz2 x with rfl | rfl <;> simp [W, h01, h10,
            hf10] <;> ring
      rw [hmi_eq]; simp_rw [hcond_eq, ← Finset.sum_mul, hP1, one_mul, channelCapacity_def]; linarith
  have hcap_pos : 0 < minChannelCapacity (singleSymbolEntropy (Fintype.card (ZMod 2) : ℝ)
      (switchingOutputMarginal W) (switchingCorrectionPost W h₁)) := by
    rw [minChannelCapacity_def, Finset.lt_inf'_iff]; intro k _; rw [channelCapacity_def,
      singleSymbolEntropy_def]
    simp_rw [selfInfo_def, hq_eq, h_eq, hsum2, hcard, Nat.cast_ofNat]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases hf2 k with rfl | rfl
    · have h1 : 3 / 7 ≤ Real.log (7 / 4 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 7 by norm_num)
        rw [show (4 / 7 : ℝ) = (7 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv] at this; linarith
      have hid : (7 / 8 : ℝ) * Real.log (7 / 8) + (1 / 8 : ℝ) * Real.log (1 / 8) + Real.log 2 =
          (7 / 8 : ℝ) * Real.log (7 / 4) + (1 / 8 : ℝ) * (-Real.log 4) := by
        rw [show (7 / 8 : ℝ) = (7 / 4 : ℝ) / 2 by norm_num, show (1 / 8 : ℝ) =
          (4 : ℝ)⁻¹ / 2 by norm_num,
          Real.log_div (show (7 / 4 : ℝ) ≠ 0 by norm_num) (by norm_num),
          Real.log_div (show (4 : ℝ)⁻¹ ≠ 0 by norm_num) (by norm_num), Real.log_inv]; ring
      simp only [↓reduceIte, h10, Real.logb]
      have hnum : 0 < (7 / 8 : ℝ) * Real.log (7 / 8) + (1 / 8 : ℝ) * Real.log (1 / 8) +
          Real.log 2 := by linarith
      have hsimp : (1 : ℝ) - ((1 / 2 : ℝ) * (7 / 8 : ℝ) * -(Real.log (7 / 8) / Real.log 2) +
          (1 / 2 : ℝ) * (1 / 8 : ℝ) * -(Real.log (1 / 8) / Real.log 2) +
          ((1 / 2 : ℝ) * (7 / 8 : ℝ) * -(Real.log (7 / 8) / Real.log 2) +
          (1 / 2 : ℝ) * (1 / 8 : ℝ) * -(Real.log (1 / 8) / Real.log 2))) =
          ((7 / 8 : ℝ) * Real.log (7 / 8) + (1 / 8 : ℝ) * Real.log (1 / 8) + Real.log 2) /
            Real.log 2 := by field_simp [hlog2_pos.ne']; ring
      exact (div_pos hnum hlog2_pos).trans_eq hsimp.symm
    · have h1 : 1 / 3 ≤ Real.log (3 / 2 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at this; linarith
      have hid : (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) + Real.log 2 =
          (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * (-Real.log 2) := by
        rw [show (3 / 4 : ℝ) = (3 / 2 : ℝ) / 2 by norm_num, show (1 / 4 : ℝ) =
          (2 : ℝ)⁻¹ / 2 by norm_num,
          Real.log_div (show (3 / 2 : ℝ) ≠ 0 by norm_num) (by norm_num),
          Real.log_div (show (2 : ℝ)⁻¹ ≠ 0 by norm_num) (by norm_num), Real.log_inv]; ring
      simp only [↓reduceIte, h10, hf10, Real.logb]
      have hnum : 0 < (3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) +
          Real.log 2 := by linarith
      have hsimp : (1 : ℝ) - ((1 / 2 : ℝ) * (3 / 4 : ℝ) * -(Real.log (3 / 4) / Real.log 2) +
          (1 / 2 : ℝ) * (1 / 4 : ℝ) * -(Real.log (1 / 4) / Real.log 2) +
          ((1 / 2 : ℝ) * (3 / 4 : ℝ) * -(Real.log (3 / 4) / Real.log 2) +
          (1 / 2 : ℝ) * (1 / 4 : ℝ) * -(Real.log (1 / 4) / Real.log 2))) =
          ((3 / 4 : ℝ) * Real.log (3 / 4) + (1 / 4 : ℝ) * Real.log (1 / 4) + Real.log 2) /
            Real.log 2 := by field_simp [hlog2_pos.ne']; ring
      exact (div_pos hnum hlog2_pos).trans_eq hsimp.symm
  have hS_lim : Filter.Tendsto (fun n : ℕ ↦ (S n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨Nat.ceil ((2 / ε) ^ 2) + 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_gt : 2 / ε < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity)
        ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega)))
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hspos
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        nth_rw 1 [← Real.sq_sqrt hn_pos.le]; rw [Real.log_pow]; norm_num
      linarith
    have hdiv_lt : Real.log (n : ℝ) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hεs : 2 < ε * Real.sqrt (n : ℝ) := (div_lt_iff₀ hε).mp hsqrt_gt |>.trans_eq (by ring)
      calc Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := hlog_le
        _ < (ε * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right hεs hspos
        _ = ε * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    simpa [S, Real.dist_eq, abs_div, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)),
      abs_of_nonneg hn_pos.le] using hdiv_lt
  have hthm := unknownStatePath_capacity_eq_minChannelCapacity (by rw [hcard] : 2 ≤ Fintype.card
    (ZMod 2)) (by norm_num : 2 ≤ 2) W hW0 hW1 h₁ hcap hS_lim
  refine ⟨ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, W, h₁, S,
    hcard, hW_ne, hp_ne, hW0, hW1, hcap_pos, fun s hs r e _ ↦ logb_queryRank_switchingMixture_le
      (by rw [hcard]; norm_num) hs (fun k i u ↦ switchingCorrectionPost_nonneg hW0 h₁ k (r i) u)
      (fun k i ↦ sum_switchingCorrectionPost_eq_one W h₁ k (r i))
        (fun i ↦ hp_pos (s i) (r i) (e i)),
    fun r e k ℓ ↦ swDP_eq_sum_pathsEndingWithSwitches (switchingCorrectionPost W h₁) r e k ℓ,
    hthm.1, hthm.2.2⟩
end Papers.arxiv_2608_22685
end
