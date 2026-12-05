module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_02031.ChannelModel
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Blind Code Rate Recovery Algorithm (Steps 1–6)

This module formalizes all six steps of the blind code-rate recovery algorithm in Section III of
Vedantam and Ganti, *Characterization of Blind Code Rate Recovery in Linear Block Codes*
(`arXiv:2603.02031v1`):

1. Empirical variance estimator across `M` received frames `R = {r₁, ..., r_M}` and noise variance
   estimate `σ̂² = (1 / M) ∑ Var(r_i) - 1`.
2. Linear SNR estimate `SNR̂ = (σ̂²)⁻¹` and estimated bit error probability `p̂_e = Q(√SNR̂)`.
3. Soft-reliability bit count `j_i = #{l | |r_{i,l}| < t₁}` and frame suitability filtering
   (`j_i < t₂` as written in Step 3, alongside the unified `j_i ≤ t₂` criterion analyzed in
   Theorem 2 and Appendix B).
4. Hard-decision word matrix `W ∈ (ZMod 2)^{M_s × n}` assembled from the `M_s` suitable frames.
5. Gauss–Jordan Reduced Row Echelon Form `R` of `W` computed via `TauCeti.rowReduceMatrix` and
   `TauCeti.rowReducePivot`, proved to be in RREF with the exact row space and rank of `W`.
6. RREF column-mean rank estimator `k' = #{i | μ(R_i) ≤ 1 / M_s}` and bias-corrected code-rate
   estimator `ρ̂ = (k' - E[C]) / (n - E[C])` (`\eqref{coderateestimate}`), together with the exact
   structural theorem `W.rank ≤ k'` and `k' = W.rank` whenever `W` has nonzero pairwise-distinct
   columns.

## Main declarations

- `Papers.arxiv_2603_02031.empiricalFrameMean`, `Papers.arxiv_2603_02031.empiricalFrameVar`,
  `Papers.arxiv_2603_02031.meanEmpiricalVar`, `Papers.arxiv_2603_02031.estNoiseVar`: Step 1
  empirical variance and noise variance estimators.
- `Papers.arxiv_2603_02031.estSnr`, `Papers.arxiv_2603_02031.estBitErrorProb`,
  `Papers.arxiv_2603_02031.estBitErrorProb_eq`: Step 2 SNR and `p_e` estimators.
- `Papers.arxiv_2603_02031.isSuitableFrameStrict`, `Papers.arxiv_2603_02031.isSuitableFrameLe`,
  `Papers.arxiv_2603_02031.suitableWordMatrix`: Steps 3–4 suitability filtering and word matrix.
- `Papers.arxiv_2603_02031.wordMatrixRREF`, `Papers.arxiv_2603_02031.wordMatrixPivotCols`,
  `Papers.arxiv_2603_02031.isReducedRowEchelon_wordMatrixRREF`,
  `Papers.arxiv_2603_02031.span_row_wordMatrixRREF`,
  `Papers.arxiv_2603_02031.rank_wordMatrixRREF`:
  Step 5 computable Gauss–Jordan RREF over `ZMod 2`.
- `Papers.arxiv_2603_02031.rrefColMean`, `Papers.arxiv_2603_02031.estimatedRank`,
  `Papers.arxiv_2603_02031.rank_le_estimatedRank`,
  `Papers.arxiv_2603_02031.estimatedRank_eq_rank_of_cols_ne_zero_pairwise_distinct`,
  `Papers.arxiv_2603_02031.exists_wordMatrix_estimatedRank_eq_rank`,
  `Papers.arxiv_2603_02031.estimatedCodeRate`: Step 6 rank and code-rate estimators.

## Source correspondence

- `withappendices.tex`: Section III (`Algorithm`, Steps 1–6,
  eq. `\eqref{coderateestimate}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_02031

open scoped BigOperators

noncomputable section

/-! ### Step 1: Empirical frame variance and noise variance estimator -/

/-- Sample mean `(1 / n) ∑_{l=0}^{n-1} r_l` of a received symbol frame `r : Fin n → ℝ`. -/
def empiricalFrameMean {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (∑ l : Fin n, r l) / (n : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.empiricalFrameMean`. -/
theorem empiricalFrameMean_def {n : ℕ} (r : Fin n → ℝ) :
    empiricalFrameMean r = (∑ l : Fin n, r l) / (n : ℝ) :=
  rfl

/-- Sample variance `(1 / n) ∑_{l=0}^{n-1} (r_l - r̄)²` of a received frame `r : Fin n → ℝ`. -/
def empiricalFrameVar {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (∑ l : Fin n, (r l - empiricalFrameMean r) ^ 2) / (n : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.empiricalFrameVar`. -/
theorem empiricalFrameVar_def {n : ℕ} (r : Fin n → ℝ) :
    empiricalFrameVar r = (∑ l : Fin n, (r l - empiricalFrameMean r) ^ 2) / (n : ℝ) :=
  rfl

/-- Sample variance of any received frame is nonnegative. -/
theorem empiricalFrameVar_nonneg {n : ℕ} (r : Fin n → ℝ) : 0 ≤ empiricalFrameVar r := by
  rw [empiricalFrameVar_def]
  exact div_nonneg (Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Average sample variance `(1 / M) ∑_{i=0}^{M-1} Var(r_i)` across `M` received frames. -/
def meanEmpiricalVar {M n : ℕ} (R : Fin M → Fin n → ℝ) : ℝ :=
  (∑ i : Fin M, empiricalFrameVar (R i)) / (M : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.meanEmpiricalVar`. -/
theorem meanEmpiricalVar_def {M n : ℕ} (R : Fin M → Fin n → ℝ) :
    meanEmpiricalVar R = (∑ i : Fin M, empiricalFrameVar (R i)) / (M : ℝ) :=
  rfl

/-- Average sample variance across `M` frames is nonnegative. -/
theorem meanEmpiricalVar_nonneg {M n : ℕ} (R : Fin M → Fin n → ℝ) : 0 ≤ meanEmpiricalVar R := by
  rw [meanEmpiricalVar_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ empiricalFrameVar_nonneg (R i)) (Nat.cast_nonneg M)

/-- Step 1 noise variance estimator `σ̂² = (1 / M) ∑_{i=0}^{M-1} Var(r_i) - 1`. -/
def estNoiseVar {M n : ℕ} (R : Fin M → Fin n → ℝ) : ℝ :=
  meanEmpiricalVar R - 1

/-- Definitional expansion of `Papers.arxiv_2603_02031.estNoiseVar`. -/
theorem estNoiseVar_def {M n : ℕ} (R : Fin M → Fin n → ℝ) :
    estNoiseVar R = meanEmpiricalVar R - 1 :=
  rfl

/-- Equivalent sum form `1 + σ̂² = (1 / M) ∑_{i=0}^{M-1} Var(r_i)` from Step 1. -/
theorem one_add_estNoiseVar {M n : ℕ} (R : Fin M → Fin n → ℝ) :
    1 + estNoiseVar R = meanEmpiricalVar R := by
  rw [estNoiseVar_def]
  ring

/-! ### Step 2: SNR and bit error probability estimators -/

/-- Step 2 linear SNR estimator `SNR̂ = (σ̂²)⁻¹`. -/
def estSnr (noiseVarHat : ℝ) : ℝ :=
  noiseVarHat⁻¹

/-- Definitional expansion of `Papers.arxiv_2603_02031.estSnr`. -/
theorem estSnr_def (noiseVarHat : ℝ) : estSnr noiseVarHat = noiseVarHat⁻¹ :=
  rfl

/-- Step 2 estimated bit error probability `p̂_e = Q(√(SNR̂))`. -/
def estBitErrorProb (noiseVarHat : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ (Real.sqrt (estSnr noiseVarHat))

/-- Definitional expansion of `Papers.arxiv_2603_02031.estBitErrorProb`. -/
theorem estBitErrorProb_def (noiseVarHat : ℝ) :
    estBitErrorProb noiseVarHat = ProbabilityTheory.gaussianQ (Real.sqrt (estSnr noiseVarHat)) :=
  rfl

/-- When the estimated noise standard deviation `σ̂ > 0` satisfies `noiseVarHat = σ̂²`, Step 2's
estimator `p̂_e = Q(√(SNR̂))` agrees identically with `bitErrorProb σ̂ = Q(1 / σ̂)`. -/
theorem estBitErrorProb_eq {σHat : ℝ} (hσ : 0 < σHat) :
    estBitErrorProb (σHat ^ 2) = bitErrorProb σHat := by
  rw [estBitErrorProb_def, estSnr_def, bitErrorProb_def, Real.sqrt_inv, Real.sqrt_sq hσ.le,
    one_div]

/-! ### Steps 3–4: Soft-reliability filtering and word matrix construction -/

/-- Number of unreliable symbols `|r_l| < t₁` in frame `r : Fin n → ℝ`. -/
def unreliableFrameBits {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) : ℕ :=
  @Finset.card (Fin n) (@Finset.univ.filter (Fin n) (fun l : Fin n ↦ |r l| < t₁)
    (Classical.decPred _))

/-- Definitional expansion of `Papers.arxiv_2603_02031.unreliableFrameBits`. -/
theorem unreliableFrameBits_def {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) :
    unreliableFrameBits t₁ r =
      @Finset.card (Fin n) (@Finset.univ.filter (Fin n) (fun l : Fin n ↦ |r l| < t₁)
        (Classical.decPred _)) :=
  rfl

/-- Step 3 strict suitability predicate `j_i < t₂`. -/
def isSuitableFrameStrict {n : ℕ} (t₁ : ℝ) (t₂ : ℕ) (r : Fin n → ℝ) : Prop :=
  unreliableFrameBits t₁ r < t₂

/-- Definitional expansion of `Papers.arxiv_2603_02031.isSuitableFrameStrict`. -/
theorem isSuitableFrameStrict_def {n : ℕ} (t₁ : ℝ) (t₂ : ℕ) (r : Fin n → ℝ) :
    isSuitableFrameStrict t₁ t₂ r ↔ unreliableFrameBits t₁ r < t₂ :=
  Iff.rfl

/-- Unified suitability predicate `j_i ≤ t₂` used in Theorem 2 and Appendix B. -/
def isSuitableFrameLe {n : ℕ} (t₁ : ℝ) (t₂ : ℕ) (r : Fin n → ℝ) : Prop :=
  unreliableFrameBits t₁ r ≤ t₂

/-- Definitional expansion of `Papers.arxiv_2603_02031.isSuitableFrameLe`. -/
theorem isSuitableFrameLe_def {n : ℕ} (t₁ : ℝ) (t₂ : ℕ) (r : Fin n → ℝ) :
    isSuitableFrameLe t₁ t₂ r ↔ unreliableFrameBits t₁ r ≤ t₂ :=
  Iff.rfl

/-- Exact threshold shift `j_i < t₂ + 1 ↔ j_i ≤ t₂` relating Step 3's strict comparison and
Theorem 2's closed interval `[0, t₂]`. -/
theorem isSuitableFrameStrict_succ_iff {n : ℕ} (t₁ : ℝ) (t₂ : ℕ) (r : Fin n → ℝ) :
    isSuitableFrameStrict t₁ (t₂ + 1) r ↔ isSuitableFrameLe t₁ t₂ r :=
  Nat.lt_succ_iff

/-- Step 4 `M_s × n` binary word matrix `W` obtained by componentwise hard-decision BPSK decoding of
`M_s` suitable received frames. -/
def suitableWordMatrix {M_s n : ℕ} (frames : Fin M_s → Fin n → ℝ) :
    Matrix (Fin M_s) (Fin n) (ZMod 2) :=
  Matrix.of fun i ↦ hardDecisionVec (frames i)

/-- Definitional expansion of `Papers.arxiv_2603_02031.suitableWordMatrix`. -/
theorem suitableWordMatrix_def {M_s n : ℕ} (frames : Fin M_s → Fin n → ℝ) :
    suitableWordMatrix frames = Matrix.of fun i ↦ hardDecisionVec (frames i) :=
  rfl

/-- Entry evaluation of `Papers.arxiv_2603_02031.suitableWordMatrix`. -/
@[simp]
theorem suitableWordMatrix_apply {M_s n : ℕ} (frames : Fin M_s → Fin n → ℝ)
    (i : Fin M_s) (l : Fin n) :
    suitableWordMatrix frames i l = hardDecision (frames i l) :=
  rfl

/-- If every suitable frame decodes without bit errors (i.e., `hardDecisionVec (frames i) ∈
linearCode G` for every `i`), then every row of `W` lies in `linearCode G` and `W.rank ≤ G.rank`. -/
theorem rank_suitableWordMatrix_le_of_noiseless {M_s k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (frames : Fin M_s → Fin n → ℝ)
    (hnoiseless : ∀ i : Fin M_s, hardDecisionVec (frames i) ∈ linearCode G) :
    (suitableWordMatrix frames).rank ≤ G.rank := by
  rw [Matrix.rank_eq_finrank_span_row, ← Matrix.finrank_generatedBy G, ← linearCode_def]
  refine Submodule.finrank_mono ?_
  refine Submodule.span_le.mpr ?_
  rintro v ⟨i, rfl⟩
  exact hnoiseless i

/-! ### Step 5: Gauss–Jordan RREF over `ZMod 2` -/

/-- Step 5 Reduced Row Echelon Form matrix `R` of an `M_s × n` binary word matrix `W`, computed via
Gauss–Jordan elimination (`TauCeti.rowReduceMatrix`). -/
def wordMatrixRREF {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    Matrix (Fin (TauCeti.rowReduce (List.ofFn W)).length) (Fin n) (ZMod 2) :=
  TauCeti.rowReduceMatrix (List.ofFn W)

/-- Definitional expansion of `Papers.arxiv_2603_02031.wordMatrixRREF`. -/
theorem wordMatrixRREF_def {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    wordMatrixRREF W = TauCeti.rowReduceMatrix (List.ofFn W) :=
  rfl

/-- Pivot column map of `wordMatrixRREF W`. -/
def wordMatrixPivotCols {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    Fin (TauCeti.rowReduce (List.ofFn W)).length → WithTop (Fin n) :=
  TauCeti.rowReducePivot (List.ofFn W)

/-- Definitional expansion of `Papers.arxiv_2603_02031.wordMatrixPivotCols`. -/
theorem wordMatrixPivotCols_def {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    wordMatrixPivotCols W = TauCeti.rowReducePivot (List.ofFn W) :=
  rfl

/-- `wordMatrixRREF W` is strictly in reduced row echelon form. -/
theorem isReducedRowEchelon_wordMatrixRREF {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    (wordMatrixRREF W).IsReducedRowEchelon :=
  TauCeti.isReducedRowEchelon_rowReduceMatrix (List.ofFn W)

/-- `wordMatrixRREF W` is pivoted by `wordMatrixPivotCols W`. -/
theorem isPivotedBy_wordMatrixRREF {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    (wordMatrixRREF W).IsPivotedBy (wordMatrixPivotCols W) :=
  TauCeti.isPivotedBy_rowReduceMatrix (List.ofFn W)

/-- Gauss–Jordan elimination preserves the row space of `W`. -/
theorem span_row_wordMatrixRREF {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (wordMatrixRREF W).row) =
      Submodule.span (ZMod 2) (Set.range W.row) := by
  have h1 : Set.range (wordMatrixRREF W).row =
      {v | v ∈ (TauCeti.rowReduce (List.ofFn W)).map Prod.snd} :=
    TauCeti.range_row_rowReduceMatrix (List.ofFn W)
  have h2 : Set.range W.row = {v | v ∈ List.ofFn W} :=
    Set.ext fun v ↦ (List.mem_ofFn' W v).symm
  rw [h1, h2]
  exact TauCeti.span_rowReduce (List.ofFn W)

/-- Number of nonzero rows in `wordMatrixRREF W` equals `W.rank`. -/
theorem rrefRowCount_eq_rank {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    (TauCeti.rowReduce (List.ofFn W)).length = W.rank :=
  TauCeti.length_rowReduce_ofFn W

/-- The reduced matrix `wordMatrixRREF W` has rank equal to `W.rank`. -/
theorem rank_wordMatrixRREF {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    (wordMatrixRREF W).rank = W.rank := by
  rw [wordMatrixRREF_def, TauCeti.rank_rowReduceMatrix, TauCeti.length_rowReduce_ofFn]

/-! ### Step 6: Column-mean rank estimator `k'` and bias-corrected rate estimator `ρ̂` -/

/-- Support count `∑_{i} val(R_{i, l})` of column `l` across the nonzero rows of `wordMatrixRREF W`
(zero rows padded to height `M_s` contribute `0` to the sum). -/
def rrefColSupportCount {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (l : Fin n) : ℕ :=
  ∑ i : Fin (TauCeti.rowReduce (List.ofFn W)).length, (wordMatrixRREF W i l).val

/-- Definitional expansion of `Papers.arxiv_2603_02031.rrefColSupportCount`. -/
theorem rrefColSupportCount_def {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (l : Fin n) :
    rrefColSupportCount W l =
      ∑ i : Fin (TauCeti.rowReduce (List.ofFn W)).length, (wordMatrixRREF W i l).val :=
  rfl

/-- Step 6 empirical mean `μ(R_l) = (1 / M_s) ∑_{i=0}^{M_s - 1} R_{i, l}` of column `l` in the
zero-padded `M_s × n` RREF matrix `R`. -/
def rrefColMean {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (l : Fin n) : ℝ :=
  (rrefColSupportCount W l : ℝ) / (M_s : ℝ)

/-- Definitional expansion of `Papers.arxiv_2603_02031.rrefColMean`. -/
theorem rrefColMean_def {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (l : Fin n) :
    rrefColMean W l = (rrefColSupportCount W l : ℝ) / (M_s : ℝ) :=
  rfl

/-- Step 6 rank estimator `k'`, counting columns of `R` whose column mean satisfies
`μ(R_l) ≤ 1 / M_s`. -/
def estimatedRank {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) : ℕ :=
  @Finset.card (Fin n) (@Finset.univ.filter (Fin n)
    (fun l : Fin n ↦ rrefColMean W l ≤ 1 / (M_s : ℝ)) (Classical.decPred _))

/-- Definitional expansion of `Papers.arxiv_2603_02031.estimatedRank`. -/
theorem estimatedRank_def {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    estimatedRank W =
      @Finset.card (Fin n) (@Finset.univ.filter (Fin n)
        (fun l : Fin n ↦ rrefColMean W l ≤ 1 / (M_s : ℝ)) (Classical.decPred _)) :=
  rfl

/-- For `M_s > 0`, `μ(R_l) ≤ 1 / M_s` holds if and only if column `l` has at most one `1` entry in
`wordMatrixRREF W`. -/
theorem rrefColMean_le_inv_iff {M_s n : ℕ} (hMs : 0 < M_s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) (l : Fin n) :
    rrefColMean W l ≤ 1 / (M_s : ℝ) ↔ rrefColSupportCount W l ≤ 1 := by
  have hMs_pos : (0 : ℝ) < (M_s : ℝ) := Nat.cast_pos.mpr hMs
  rw [rrefColMean_def, div_le_div_iff_of_pos_right hMs_pos]
  exact_mod_cast Iff.rfl

private lemma zmod2_eq_zero_of_val_eq_zero {x : ZMod 2} (hx : x.val = 0) : x = 0 :=
  (ZMod.val_eq_zero x).mp hx

private lemma zmod2_eq_one_of_val_ne_zero {x : ZMod 2} (hx : x.val ≠ 0) : x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hval1 : x.val = 1 := by omega
  calc
    x = ((x.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val x).symm
    _ = 1 := by rw [hval1]; norm_num

/-- Every pivot column `l` of `wordMatrixRREF W` has support count `1`
(hence `μ(R_l) = 1 / M_s`). -/
theorem rrefColSupportCount_pivot {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2))
    (i₀ : Fin (TauCeti.rowReduce (List.ofFn W)).length) :
    rrefColSupportCount W ((TauCeti.rowReduce (List.ofFn W)).get i₀).1 = 1 := by
  rw [rrefColSupportCount_def]
  set p := ((TauCeti.rowReduce (List.ofFn W)).get i₀).1
  have hself : wordMatrixRREF W i₀ p = 1 := by
    rw [wordMatrixRREF_def, TauCeti.rowReduceMatrix_apply]
    exact TauCeti.rowReduce_self (List.ofFn W) (List.get_mem _ _)
  have hother : ∀ i : Fin (TauCeti.rowReduce (List.ofFn W)).length,
      i ≠ i₀ → wordMatrixRREF W i p = 0 := by
    intro i hi
    rw [wordMatrixRREF_def, TauCeti.rowReduceMatrix_apply]
    exact TauCeti.rowReduce_eq_zero_of_ne (List.ofFn W) (List.get_mem _ _) (List.get_mem _ _)
      ((TauCeti.strictMono_fst_get_rowReduce (List.ofFn W)).injective.ne hi.symm)
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hother i hi]; rfl)
    (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem), hself]
  rfl

/-- For `M_s > 0`, Step 6's estimator `k'` is always at least `W.rank`. -/
theorem rank_le_estimatedRank {M_s n : ℕ} (hMs : 0 < M_s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) :
    W.rank ≤ estimatedRank W := by
  classical
  let pivCol : Fin (TauCeti.rowReduce (List.ofFn W)).length → Fin n :=
    fun i ↦ ((TauCeti.rowReduce (List.ofFn W)).get i).1
  have hpiv_inj : Function.Injective pivCol :=
    (TauCeti.strictMono_fst_get_rowReduce (List.ofFn W)).injective
  have hsub : Finset.univ.image pivCol ⊆
      Finset.univ.filter (fun l : Fin n ↦ rrefColMean W l ≤ 1 / (M_s : ℝ)) := by
    intro l hl
    rw [Finset.mem_image] at hl
    obtain ⟨i₀, _, rfl⟩ := hl
    rw [Finset.mem_filter, rrefColMean_le_inv_iff hMs W (pivCol i₀)]
    exact ⟨Finset.mem_univ _, (rrefColSupportCount_pivot W i₀).le⟩
  have hcard : (Finset.univ.image pivCol).card ≤ estimatedRank W :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin,
    rrefRowCount_eq_rank W] at hcard
  exact hcard

private lemma rref_col_eq_of_supportCount_eq_one {M_s n : ℕ}
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2)) {l : Fin n} (hcnt : rrefColSupportCount W l = 1) :
    ∃ i₀ : Fin (TauCeti.rowReduce (List.ofFn W)).length,
      (∀ i : Fin (TauCeti.rowReduce (List.ofFn W)).length,
        wordMatrixRREF W i l =
          wordMatrixRREF W i ((TauCeti.rowReduce (List.ofFn W)).get i₀).1) := by
  rw [rrefColSupportCount_def] at hcnt
  have hex : ∃ i₀ : Fin (TauCeti.rowReduce (List.ofFn W)).length,
      (wordMatrixRREF W i₀ l).val ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin (TauCeti.rowReduce (List.ofFn W)).length,
        (wordMatrixRREF W i l).val = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hnone i
    omega
  obtain ⟨i₀, hi₀_ne⟩ := hex
  have hi₀_one : wordMatrixRREF W i₀ l = 1 := zmod2_eq_one_of_val_ne_zero hi₀_ne
  have hi₀_val : (wordMatrixRREF W i₀ l).val = 1 := by rw [hi₀_one]; rfl
  have hrest_val : ∑ i ∈ Finset.univ.erase i₀, (wordMatrixRREF W i l).val = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin (TauCeti.rowReduce (List.ofFn W)).length ↦ (wordMatrixRREF W i l).val)
      (Finset.mem_univ i₀)
    omega
  have hrest_zero : ∀ i : Fin (TauCeti.rowReduce (List.ofFn W)).length,
      i ≠ i₀ → wordMatrixRREF W i l = 0 := by
    intro i hi
    have hval0 : (wordMatrixRREF W i l).val = 0 :=
      Finset.sum_eq_zero_iff.mp hrest_val i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    exact zmod2_eq_zero_of_val_eq_zero hval0
  refine ⟨i₀, fun i ↦ ?_⟩
  set p := ((TauCeti.rowReduce (List.ofFn W)).get i₀).1
  rcases eq_or_ne i i₀ with rfl | hi
  · have hself : wordMatrixRREF W i p = 1 := by
      rw [wordMatrixRREF_def, TauCeti.rowReduceMatrix_apply]
      exact TauCeti.rowReduce_self (List.ofFn W) (List.get_mem _ _)
    rw [hi₀_one, hself]
  · have hother : wordMatrixRREF W i p = 0 := by
      rw [wordMatrixRREF_def, TauCeti.rowReduceMatrix_apply]
      exact TauCeti.rowReduce_eq_zero_of_ne (List.ofFn W) (List.get_mem _ _) (List.get_mem _ _)
        ((TauCeti.strictMono_fst_get_rowReduce (List.ofFn W)).injective.ne hi.symm)
    rw [hrest_zero i hi, hother]

/-- If two columns `l₁, l₂` agree in `wordMatrixRREF W`, then they are identical in `W`. -/
theorem col_eq_of_rref_col_eq {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2))
    {l₁ l₂ : Fin n}
    (hcol : ∀ i : Fin (TauCeti.rowReduce (List.ofFn W)).length,
      wordMatrixRREF W i l₁ = wordMatrixRREF W i l₂) :
    W.col l₁ = W.col l₂ := by
  ext m
  have hm_mem : W.row m ∈ Submodule.span (ZMod 2) (Set.range (wordMatrixRREF W).row) := by
    rw [span_row_wordMatrixRREF]
    exact Submodule.subset_span (Set.mem_range_self m)
  change W.row m l₁ = W.row m l₂
  refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ by simp [hx]) hm_mem
  rintro v ⟨i, rfl⟩
  exact hcol i

/-- If a column `l` vanishes in `wordMatrixRREF W`, then it vanishes identically in `W`. -/
theorem col_eq_zero_of_rref_col_eq_zero {M_s n : ℕ} (W : Matrix (Fin M_s) (Fin n) (ZMod 2))
    {l : Fin n}
    (hcol : ∀ i : Fin (TauCeti.rowReduce (List.ofFn W)).length, wordMatrixRREF W i l = 0) :
    W.col l = 0 := by
  ext m
  have hm_mem : W.row m ∈ Submodule.span (ZMod 2) (Set.range (wordMatrixRREF W).row) := by
    rw [span_row_wordMatrixRREF]
    exact Submodule.subset_span (Set.mem_range_self m)
  change W.row m l = 0
  refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun a x _ hx ↦ by simp [hx]) hm_mem
  rintro v ⟨i, rfl⟩
  exact hcol i

/-- Exact rank-recovery theorem for Step 6: if `M_s > 0` and the columns of the word matrix `W` are
nonzero and pairwise distinct, then every non-pivot column of `R` has weight `≥ 2`
(`μ(R_l) > 1 / M_s`), so Step 6's estimator `k'` recovers `W.rank` with zero error
(`k' = W.rank`). -/
theorem estimatedRank_eq_rank_of_cols_ne_zero_pairwise_distinct {M_s n : ℕ} (hMs : 0 < M_s)
    (W : Matrix (Fin M_s) (Fin n) (ZMod 2))
    (hnz : ∀ l : Fin n, W.col l ≠ 0)
    (hdist : Pairwise fun l₁ l₂ : Fin n ↦ W.col l₁ ≠ W.col l₂) :
    estimatedRank W = W.rank := by
  classical
  refine le_antisymm ?_ (rank_le_estimatedRank hMs W)
  let pivCol : Fin (TauCeti.rowReduce (List.ofFn W)).length → Fin n :=
    fun i ↦ ((TauCeti.rowReduce (List.ofFn W)).get i).1
  have hpiv_inj : Function.Injective pivCol :=
    (TauCeti.strictMono_fst_get_rowReduce (List.ofFn W)).injective
  have hsub : (Finset.univ.filter fun l : Fin n ↦ rrefColMean W l ≤ 1 / (M_s : ℝ)) ⊆
      Finset.univ.image pivCol := by
    intro l hl
    rw [Finset.mem_filter, rrefColMean_le_inv_iff hMs W l] at hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl.2 with h0 | h1
    · have hzero : W.col l = 0 := by
        refine col_eq_zero_of_rref_col_eq_zero W fun i ↦ ?_
        have hle : (wordMatrixRREF W i l).val ≤ rrefColSupportCount W l := by
          rw [rrefColSupportCount_def]
          exact Finset.single_le_sum (f := fun j ↦ (wordMatrixRREF W j l).val)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact zmod2_eq_zero_of_val_eq_zero (by omega)
      exact absurd hzero (hnz l)
    · obtain ⟨i₀, hi₀⟩ := rref_col_eq_of_supportCount_eq_one W h1
      have hweq : W.col l = W.col (pivCol i₀) := col_eq_of_rref_col_eq W hi₀
      have hleq : l = pivCol i₀ := by
        by_contra hne
        exact hdist hne hweq
      exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, hleq.symm⟩
  have hcard : estimatedRank W ≤ (Finset.univ.image pivCol).card :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin,
    rrefRowCount_eq_rank W] at hcard
  exact hcard

/-- Step 6 bias-corrected code-rate estimator (eq. `\eqref{coderateestimate}`):
`ρ̂ = (k' - E[C]) / (n - E[C])`. -/
def estimatedCodeRate (k' n : ℕ) (ec : ℝ) : ℝ :=
  ((k' : ℝ) - ec) / ((n : ℝ) - ec)

/-- Definitional expansion of `Papers.arxiv_2603_02031.estimatedCodeRate`. -/
theorem estimatedCodeRate_def (k' n : ℕ) (ec : ℝ) :
    estimatedCodeRate k' n ec = ((k' : ℝ) - ec) / ((n : ℝ) - ec) :=
  rfl

/-- Whenever `k' ≤ n` and `E[C] < n`, the bias-corrected code-rate estimate `ρ̂` is at most `1`. -/
theorem estimatedCodeRate_le_one {k' n : ℕ} {ec : ℝ} (hk' : k' ≤ n) (hec : ec < (n : ℝ)) :
    estimatedCodeRate k' n ec ≤ 1 := by
  rw [estimatedCodeRate_def, div_le_one (sub_pos.mpr hec)]
  have hk'_real : (k' : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk'
  linarith

/-- When `k' = n` (saturated rank in high noise), `estimatedCodeRate n n ec = 1` identically for
any `ec ≠ n` (Section V, line 287). -/
@[simp]
theorem estimatedCodeRate_self {n : ℕ} {ec : ℝ} (hec : ec ≠ (n : ℝ)) :
    estimatedCodeRate n n ec = 1 := by
  rw [estimatedCodeRate_def]
  exact div_self (sub_ne_zero.mpr hec.symm)

/-- For `k' < n` and `0 < E[C] < n`, the bias-corrected estimate `ρ̂` is strictly smaller than the
naive estimate `k' / n`, reducing upward rank-inflation bias. -/
theorem estimatedCodeRate_lt_naive {k' n : ℕ} {ec : ℝ} (hn : 0 < n) (hk' : k' < n)
    (hec0 : 0 < ec) (hecn : ec < (n : ℝ)) :
    estimatedCodeRate k' n ec < codeRate k' n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) - ec := sub_pos.mpr hecn
  rw [estimatedCodeRate_def, codeRate_def, div_lt_div_iff₀ hden hn_pos]
  have hk'_real : (k' : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk'
  nlinarith

/-- Non-degenerate intended-domain witness for Step 6 exact rank recovery: on the `[3, 2]`
single-parity-check code over `ZMod 2` with `M_s = 4` noiseless codewords, the word matrix `W`
has `M_s > 0`, nonzero pairwise-distinct columns, `W.rank = 2`, and `estimatedRank W = 2`. -/
theorem exists_wordMatrix_estimatedRank_eq_rank :
    ∃ (M_s k n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
      (frames : Fin M_s → Fin n → ℝ),
      0 < M_s ∧ 0 < k ∧ k < n ∧ G.rank = k ∧
      (∀ i : Fin M_s, hardDecisionVec (frames i) ∈ linearCode G) ∧
      (∀ l : Fin n, (suitableWordMatrix frames).col l ≠ 0) ∧
      Pairwise (fun l₁ l₂ : Fin n ↦
        (suitableWordMatrix frames).col l₁ ≠ (suitableWordMatrix frames).col l₂) ∧
      (suitableWordMatrix frames).rank = k ∧
      estimatedRank (suitableWordMatrix frames) = k := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 1]
  let codewords : Fin 4 → Fin 3 → ZMod 2 :=
    ![![0, 0, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 0]]
  let frames : Fin 4 → Fin 3 → ℝ := fun i ↦ bpskVec (codewords i)
  have hhd_bpsk : ∀ c : ZMod 2, hardDecision (bpskSymbol c) = c := by
    intro c
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [left; right] <;> rfl
    rcases hc with rfl | rfl
    · rw [bpskSymbol_zero, hardDecision_eq_zero_iff]
      norm_num
    · rw [bpskSymbol_one, hardDecision_eq_one_iff]
      norm_num
  have hhd_vec : ∀ i : Fin 4, hardDecisionVec (frames i) = codewords i := by
    intro i
    ext l
    exact hhd_bpsk (codewords i l)
  have hW_eq : suitableWordMatrix frames = Matrix.of codewords := by
    ext i l
    simp only [suitableWordMatrix_apply, Matrix.of_apply, frames, bpskVec_apply]
    exact hhd_bpsk (codewords i l)
  have hGrank : G.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hli : LinearIndependent (ZMod 2) G.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · have h0 := congrFun hg 0
        simpa [G, Fin.sum_univ_two] using h0
      · have h1 := congrFun hg 1
        simpa [G, Fin.sum_univ_two] using h1
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmem : ∀ i : Fin 4, hardDecisionVec (frames i) ∈ linearCode G := by
    intro i
    rw [hhd_vec i, mem_linearCode_iff]
    fin_cases i
    · exact ⟨![0, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 1], by ext j; fin_cases j <;> decide⟩
  have hnz : ∀ l : Fin 3, (suitableWordMatrix frames).col l ≠ 0 := by
    rw [hW_eq]
    intro l
    fin_cases l <;> decide
  have hdist : Pairwise fun l₁ l₂ : Fin 3 ↦
      (suitableWordMatrix frames).col l₁ ≠ (suitableWordMatrix frames).col l₂ := by
    rw [hW_eq]
    intro l₁ l₂ hne
    fin_cases l₁ <;> fin_cases l₂ <;> first | exact absurd rfl hne | decide
  have hWrank : (suitableWordMatrix frames).rank = 2 := by
    refine le_antisymm ?_ ?_
    · exact (rank_suitableWordMatrix_le_of_noiseless G frames hmem).trans hGrank.le
    · calc
        2 = G.rank := hGrank.symm
        _ ≤ (suitableWordMatrix frames).rank := by
          rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
          refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
          rintro v ⟨r, rfl⟩
          fin_cases r
          · refine Submodule.subset_span ⟨1, ?_⟩
            rw [hW_eq]
            ext j
            fin_cases j <;> decide
          · refine Submodule.subset_span ⟨2, ?_⟩
            rw [hW_eq]
            ext j
            fin_cases j <;> decide
  refine ⟨4, 2, 3, G, frames, by decide, by decide, by decide, hGrank, hmem, hnz, hdist, hWrank,
    ?_⟩
  rw [estimatedRank_eq_rank_of_cols_ne_zero_pairwise_distinct (by decide) _ hnz hdist, hWrank]

end

end Papers.arxiv_2603_02031

end
