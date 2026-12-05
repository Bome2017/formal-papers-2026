module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.Mcr2ShannonIntegral
import PaperLib.Analysis.Matrix.SubmatrixNorms

/-!
# MCR² Deterministic Equivalent, Remark 3, and Case-1 Source Erratum

Formalization of Section 4.2 (`rmt_mcr_chapters/04-deterministic-equivalent.tex`, lines 85–165),
Appendix B (`rmt_mcr_appendices/appendix-de-proof.tex`, lines 98–141), Remark 3 (`K = 1`
specialization), and the Case-1 source erratum counterexample (`04-deterministic-equivalent.tex:140`
missing the `N_{t,k}` factor compared to Appendix B `\label{eq: deri de I bcC}` at
`appendix-de-proof.tex:133-135`) for Hongru Li et al.,
*Task-Oriented Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`,
using standard Lean axioms only.

## Main results

1. **Asymptotic Assumptions 1–3 and Theorem 2** (`ass: dim`, `ass: sp norm`, `ass: trace`,
   `thm: EMI approx`, `eq: de MI`):
   `IsMcrAsymptoticRegime`, `mcrRightFactorFin`,
   `isResolventAsymptoticRegime_of_isMcrAsymptoticRegime`,
   `theorem_emi_approx`, `expectedMcrUtility_eq`, `theorem_mcr2_deterministic_equivalent`,
   `exists_nondegenerate_mcrAsymptoticRegime`.
2. **Remark 3 (`K = 1` specialization) and Case-1 source erratum**:
   `blockDeltaMat_k1_eq`, `isMcrFixedPoint_k1_iff`, `mcrDetEquivRateAt_k1_eq`,
   `counterexample_literal_thm_emi_approx`, `counterexample_literal_thm_emi_approx_asymptotic`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  Polynomial Topology

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instMcrEq2MatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 4. Asymptotic Assumptions 1–3 (`04-deterministic-equivalent.tex:102-126`) -/

/-- Asymptotic regime Assumptions 1–3 (`ass: dim`, `ass: sp norm`, `ass: trace` in
`04-deterministic-equivalent.tex:102-126`). -/
def IsMcrAsymptoticRegime {K J : ℕ} [NeZero K] (N_r : ℕ → ℕ) (N_t d : ℕ → Fin K → ℕ)
    (B : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)
    (T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ)
    (SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ) : Prop :=
  Tendsto N_r atTop atTop ∧
  (∀ k : Fin K,
    0 < liminf (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop ∧
    limsup (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop < ⊤) ∧
  limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
    max (ENNReal.ofReal ‖B n k‖) (ENNReal.ofReal ‖T n k‖)) atTop < ⊤ ∧
  limsup (fun n ↦ max (ENNReal.ofReal ‖precodedCov (SigmaTot n) (V n)‖)
    (Finset.univ.sup fun j : Fin J ↦
      ENNReal.ofReal ‖precodedCov (SigmaCls n j) (V n)‖)) atTop < ⊤ ∧
  0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
    ENNReal.ofReal ((B n k).trace.re / (N_r n : ℝ))) atTop ∧
  0 < liminf (fun n ↦ min
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦
      ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaTot n) (V n)).trace.re /
        (N_r n : ℝ)))
    (Finset.univ.inf fun j : Fin J ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
      ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaCls n j) (V n)).trace.re /
        (N_r n : ℝ)))) atTop ∧
  (∀ n k, (B n k).PosSemidef) ∧ (∀ n k, (T n k).PosSemidef) ∧
  (∀ n, (SigmaTot n).PosSemidef) ∧ (∀ n j, (SigmaCls n j).PosSemidef)

/-- Definitional equality for `IsMcrAsymptoticRegime`. -/
theorem isMcrAsymptoticRegime_def {K J : ℕ} [NeZero K] (N_r : ℕ → ℕ) (N_t d : ℕ → Fin K → ℕ)
    (B : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)
    (T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ)
    (SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ) :
    IsMcrAsymptoticRegime N_r N_t d B T SigmaTot SigmaCls V =
      (Tendsto N_r atTop atTop ∧
        (∀ k : Fin K,
          0 < liminf (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop ∧
          limsup (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop < ⊤) ∧
        limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
          max (ENNReal.ofReal ‖B n k‖) (ENNReal.ofReal ‖T n k‖)) atTop < ⊤ ∧
        limsup (fun n ↦ max (ENNReal.ofReal ‖precodedCov (SigmaTot n) (V n)‖)
          (Finset.univ.sup fun j : Fin J ↦
            ENNReal.ofReal ‖precodedCov (SigmaCls n j) (V n)‖)) atTop < ⊤ ∧
        0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
          ENNReal.ofReal ((B n k).trace.re / (N_r n : ℝ))) atTop ∧
        0 < liminf (fun n ↦ min
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦
            ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaTot n) (V n)).trace.re /
              (N_r n : ℝ)))
          (Finset.univ.inf fun j : Fin J ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
            ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaCls n j) (V n)).trace.re /
              (N_r n : ℝ)))) atTop ∧
        (∀ n k, (B n k).PosSemidef) ∧ (∀ n k, (T n k).PosSemidef) ∧
        (∀ n, (SigmaTot n).PosSemidef) ∧ (∀ n j, (SigmaCls n j).PosSemidef)) := by rfl

/-- Characterization of `IsMcrAsymptoticRegime`. -/
@[simp]
theorem isMcrAsymptoticRegime_iff {K J : ℕ} [NeZero K] (N_r : ℕ → ℕ) (N_t d : ℕ → Fin K → ℕ)
    (B : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ)
    (T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ)
    (SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ)
    (V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ) :
    IsMcrAsymptoticRegime N_r N_t d B T SigmaTot SigmaCls V ↔
      Tendsto N_r atTop atTop ∧
      (∀ k : Fin K,
        0 < liminf (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop ∧
        limsup (fun n ↦ ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) atTop < ⊤) ∧
      limsup (fun n ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
        max (ENNReal.ofReal ‖B n k‖) (ENNReal.ofReal ‖T n k‖)) atTop < ⊤ ∧
      limsup (fun n ↦ max (ENNReal.ofReal ‖precodedCov (SigmaTot n) (V n)‖)
        (Finset.univ.sup fun j : Fin J ↦
          ENNReal.ofReal ‖precodedCov (SigmaCls n j) (V n)‖)) atTop < ⊤ ∧
      0 < liminf (fun n ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
        ENNReal.ofReal ((B n k).trace.re / (N_r n : ℝ))) atTop ∧
      0 < liminf (fun n ↦ min
        (Finset.univ.inf' Finset.univ_nonempty fun k ↦
          ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaTot n) (V n)).trace.re /
            (N_r n : ℝ)))
        (Finset.univ.inf fun j : Fin J ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
          ENNReal.ofReal ((blockTxCorr (T n) k * precodedCov (SigmaCls n j) (V n)).trace.re /
            (N_r n : ℝ)))) atTop ∧
      (∀ n k, (B n k).PosSemidef) ∧ (∀ n k, (T n k).PosSemidef) ∧
      (∀ n, (SigmaTot n).PosSemidef) ∧ (∀ n j, (SigmaCls n j).PosSemidef) := Iff.rfl

/-- Column-reindexed Kronecker right factor mapping `TxIdx K N_t` to `Fin (aggTxDim N_t)`. -/
def mcrRightFactorFin {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (e : TxIdx K N_t ≃ Fin (aggTxDim N_t)) (k : Fin K) :
    Matrix (Fin (N_t k)) (Fin (aggTxDim N_t)) ℂ :=
  (mcrRightFactor T P k).submatrix id e.symm

/-- Definitional equality for `mcrRightFactorFin`. -/
theorem mcrRightFactorFin_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ)
    (e : TxIdx K N_t ≃ Fin (aggTxDim N_t)) (k : Fin K) :
    mcrRightFactorFin T P e k = (mcrRightFactor T P k).submatrix id e.symm := by rfl

private lemma mcrRightFactorFin_conjTranspose_mul {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (e : TxIdx K N_t ≃ Fin (aggTxDim N_t)) (k : Fin K) :
    (mcrRightFactorFin T P e k)ᴴ * mcrRightFactorFin T P e k =
      (mcrOmegaTilde T P k).submatrix e.symm e.symm := by
  rw [← mcrRightFactor_conjTranspose_mul hT hP k]; ext i j
  simp [mcrRightFactorFin_def, Matrix.mul_apply]

private lemma norm_mcrOmegaTilde_le' {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef) (k : Fin K) :
    ‖mcrOmegaTilde T P k‖ ≤ ‖T k‖ * ‖P‖ := by
  have h1 : ‖selectionMatrix N_t k‖ ≤ 1 := by
    have hsq : ‖selectionMatrix N_t k‖ * ‖selectionMatrix N_t k‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose (selectionMatrix N_t k),
        ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_conjTranspose,
        selectionMatrix_mul_conjTranspose_self]
      exact Matrix.l2_opNorm_one_le
    by_contra! hgt; nlinarith [norm_nonneg (selectionMatrix N_t k)]
  have h2 : ‖(selectionMatrix N_t k)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hbk : ‖blockTxCorr T k‖ ≤ ‖T k‖ := by
    rw [blockTxCorr_def]
    calc ‖(selectionMatrix N_t k)ᴴ * T k * selectionMatrix N_t k‖
        ≤ ‖(selectionMatrix N_t k)ᴴ‖ * ‖T k‖ * ‖selectionMatrix N_t k‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T k‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h1
          (norm_nonneg _) (by positivity)
      _ = ‖T k‖ := by ring
  have hPh : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hS : ‖CFC.sqrt P‖ * ‖CFC.sqrt P‖ = ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hPh.eq, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  rw [mcrOmegaTilde_def]
  calc ‖CFC.sqrt P * blockTxCorr T k * CFC.sqrt P‖
      ≤ ‖CFC.sqrt P‖ * ‖blockTxCorr T k‖ * ‖CFC.sqrt P‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖blockTxCorr T k‖ * (‖CFC.sqrt P‖ * ‖CFC.sqrt P‖) := by ring
    _ ≤ ‖T k‖ * ‖P‖ := by rw [hS]; exact mul_le_mul_of_nonneg_right hbk (norm_nonneg _)

private lemma eventually_ofReal_lt_of_pos_liminf' {u : ℕ → ℝ≥0∞}
    (hu : 0 < liminf u atTop) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ENNReal.ofReal c < u n := by
  let a : ℝ≥0∞ := min (liminf u atTop) 1
  have ha_pos : 0 < a := lt_min hu zero_lt_one
  have ha_top : a ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨a.toReal / 2, half_pos (ENNReal.toReal_pos ha_pos.ne' ha_top), ?_⟩
  have hlt : ENNReal.ofReal (a.toReal / 2) < liminf u atTop := by
    refine lt_of_lt_of_le (b := a) ?_ (min_le_left (liminf u atTop) 1)
    conv_rhs => rw [← ENNReal.ofReal_toReal ha_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ha_pos.ne' ha_top)).mpr
      (half_lt_self (ENNReal.toReal_pos ha_pos.ne' ha_top))
  exact Filter.eventually_lt_of_lt_liminf hlt

private lemma eventually_lt_ofReal_of_limsup_lt_top' {u : ℕ → ℝ≥0∞}
    (hu : limsup u atTop < ⊤) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, u n < ENNReal.ofReal C := by
  refine ⟨(limsup u atTop).toReal + 1, by positivity, ?_⟩
  have hlt : limsup u atTop < ENNReal.ofReal ((limsup u atTop).toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hu.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  exact Filter.eventually_lt_of_limsup_lt hlt

private lemma liminf_pos_of_eventually_gt {u : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ n in atTop, ENNReal.ofReal c ≤ u n) : 0 < liminf u atTop :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private lemma limsup_lt_top_of_eventually_le {u : ℕ → ℝ≥0∞} {C : ℝ}
    (hev : ∀ᶠ n in atTop, u n ≤ ENNReal.ofReal C) : limsup u atTop < ⊤ :=
  lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) hev) ENNReal.ofReal_lt_top

/-- Bridge from MCR² asymptotic Assumptions 1–3 (`IsMcrAsymptoticRegime`) to the general
resolvent asymptotic regime (`IsResolventAsymptoticRegime`) for each covariance sequence
`C ∈ {SigmaTot} ∪ range SigmaCls`. -/
theorem isResolventAsymptoticRegime_of_isMcrAsymptoticRegime {K J : ℕ} [NeZero K]
    {N_r : ℕ → ℕ} {N_t d : ℕ → Fin K → ℕ}
    {B : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ}
    {T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ}
    {SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    {SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    {V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ}
    (hreg : IsMcrAsymptoticRegime N_r N_t d B T SigmaTot SigmaCls V)
    (e : ∀ n, TxIdx K (N_t n) ≃ Fin (aggTxDim (N_t n)))
    {C : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    (hC_mem : C = SigmaTot ∨ ∃ j : Fin J, C = fun n ↦ SigmaCls n j) :
    IsResolventAsymptoticRegime N_r (fun n ↦ aggTxDim (N_t n)) (fun n _ ↦ N_r n) N_t
      (fun n ↦ mcrLeftFactor (B n))
      (fun n ↦ mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n)) := by
  rcases hreg with ⟨hNr, hdim, hBT_op, hP_op, hB_tr, hTP_tr, hB_psd, hT_psd, hTot_psd, hCls_psd⟩
  have hC_psd : ∀ n, (C n).PosSemidef := by
    rcases hC_mem with rfl | ⟨j, rfl⟩
    · exact hTot_psd
    · exact fun n ↦ hCls_psd n j
  choose c_k hc_k_pos hEv_lo_k using fun k ↦ eventually_ofReal_lt_of_pos_liminf' (hdim k).1
  choose C_k hC_k_pos hEv_hi_k using fun k ↦ eventually_lt_ofReal_of_limsup_lt_top' (hdim k).2
  obtain ⟨C_BT, hC_BT, hEv_BT⟩ := eventually_lt_ofReal_of_limsup_lt_top' hBT_op
  obtain ⟨C_P, hC_P, hEv_P⟩ := eventually_lt_ofReal_of_limsup_lt_top' hP_op
  obtain ⟨c_B, hc_B, hEv_Btr⟩ := eventually_ofReal_lt_of_pos_liminf' hB_tr
  obtain ⟨c_TP, hc_TP, hEv_TPtr⟩ := eventually_ofReal_lt_of_pos_liminf' hTP_tr
  have hEv_Nr : ∀ᶠ n in atTop, 0 < N_r n := hNr.eventually (eventually_gt_atTop 0)
  let c_dim : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty c_k)
  let C_dim : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty C_k)
  have hc_dim : 0 < c_dim :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hc_k_pos k)
  let c_sum : ℝ := ∑ k : Fin K, c_k k
  let C_sum : ℝ := ∑ k : Fin K, C_k k
  have hc_sum : 0 < c_sum :=
    lt_of_lt_of_le (hc_k_pos 0) (Finset.single_le_sum (fun k _ ↦ (hc_k_pos k).le)
      (Finset.mem_univ 0))
  have hC_sum : 0 < C_sum :=
    lt_of_lt_of_le (hC_k_pos 0) (Finset.single_le_sum (fun k _ ↦ (hC_k_pos k).le)
      (Finset.mem_univ 0))
  let C_op : ℝ := max C_BT (C_BT * C_P)
  let c_tr : ℝ := min c_B (c_TP * C_sum⁻¹)
  have hc_tr : 0 < c_tr := lt_min hc_B (mul_pos hc_TP (inv_pos.mpr hC_sum))
  have hEv : ∀ᶠ n in atTop,
      (∀ k : Fin K, ENNReal.ofReal c_dim ≤
        min (ENNReal.ofReal ((N_r n : ℝ) / (N_r n : ℝ)))
          (ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ)))) ∧
      (∀ k : Fin K, max (ENNReal.ofReal ((N_r n : ℝ) / (N_r n : ℝ)))
          (ENNReal.ofReal ((N_t n k : ℝ) / (N_r n : ℝ))) ≤ ENNReal.ofReal C_dim) ∧
      ENNReal.ofReal C_sum⁻¹ ≤ ENNReal.ofReal ((N_r n : ℝ) / (aggTxDim (N_t n) : ℝ)) ∧
      ENNReal.ofReal ((N_r n : ℝ) / (aggTxDim (N_t n) : ℝ)) ≤ ENNReal.ofReal c_sum⁻¹ ∧
      (∀ k : Fin K, max (ENNReal.ofReal ‖mcrLeftFactor (B n) k * (mcrLeftFactor (B n) k)ᴴ‖)
          (ENNReal.ofReal ‖(mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n) k)ᴴ *
            mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n) k‖) ≤ ENNReal.ofReal C_op) ∧
      (∀ k : Fin K, ENNReal.ofReal c_tr ≤
        min (ENNReal.ofReal ((mcrLeftFactor (B n) k * (mcrLeftFactor (B n) k)ᴴ).trace.re /
              (N_r n : ℝ)))
          (ENNReal.ofReal (((mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n) k)ᴴ *
              mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n) k).trace.re /
            (aggTxDim (N_t n) : ℝ)))) := by
    filter_upwards [hEv_Nr, Filter.eventually_all.mpr hEv_lo_k, Filter.eventually_all.mpr hEv_hi_k,
      hEv_BT, hEv_P, hEv_Btr, hEv_TPtr] with n hNr_pos hlo hhi hBT hP hBtr hTPtr
    have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
    have hratio_lo : ∀ k : Fin K, c_k k < (N_t n k : ℝ) / (N_r n : ℝ) := fun k ↦
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt (hlo k)
    have hratio_hi : ∀ k : Fin K, (N_t n k : ℝ) / (N_r n : ℝ) < C_k k := fun k ↦
      ((ENNReal.ofReal_lt_ofReal_iff (hC_k_pos k)).mp (hhi k))
    have hagg_lo : c_sum * (N_r n : ℝ) ≤ (aggTxDim (N_t n) : ℝ) := by
      rw [aggTxDim_apply, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ ((le_div_iff₀ hNr_r).mp (hratio_lo k).le)
    have hagg_hi : (aggTxDim (N_t n) : ℝ) ≤ C_sum * (N_r n : ℝ) := by
      rw [aggTxDim_apply, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ ((div_le_iff₀ hNr_r).mp (hratio_hi k).le)
    have hagg_pos : (0 : ℝ) < aggTxDim (N_t n) :=
      lt_of_lt_of_le (mul_pos hc_sum hNr_r) hagg_lo
    have hP_norm : ‖precodedCov (C n) (V n)‖ ≤ C_P := by
      rcases hC_mem with rfl | ⟨j, rfl⟩
      · exact ((ENNReal.ofReal_lt_ofReal_iff hC_P).mp ((le_max_left _ _).trans_lt hP)).le
      · have hj := Finset.le_sup
          (f := fun i : Fin J ↦ ENNReal.ofReal ‖precodedCov (SigmaCls n i) (V n)‖)
          (Finset.mem_univ j)
        exact ((ENNReal.ofReal_lt_ofReal_iff hC_P).mp
          ((hj.trans (le_max_right _ _)).trans_lt hP)).le
    have hTP_tr_k : ∀ k : Fin K,
        c_TP * (N_r n : ℝ) ≤ (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re := fun k ↦ by
      have hmin : ENNReal.ofReal c_TP < ENNReal.ofReal
          ((blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (N_r n : ℝ)) := by
        rcases hC_mem with rfl | ⟨j, rfl⟩
        · exact hTPtr.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))
        · exact hTPtr.trans_le ((min_le_right _ _).trans
            ((Finset.inf_le (Finset.mem_univ j)).trans (Finset.inf'_le _ (Finset.mem_univ k))))
      have hdiv : c_TP < (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (N_r n : ℝ) :=
        lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hmin
      exact (le_div_iff₀ hNr_r).mp hdiv.le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; rw [div_self hNr_r.ne']
      exact le_min (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        (ENNReal.ofReal_le_ofReal (((min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_univ k))).trans (hratio_lo k).le))
    · intro k; rw [div_self hNr_r.ne']
      exact max_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (ENNReal.ofReal_le_ofReal ((hratio_hi k).le.trans
          ((Finset.le_sup' _ (Finset.mem_univ k)).trans (le_max_right _ _))))
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hC_sum hagg_pos]; linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hagg_pos hc_sum]; linarith
    · intro k
      rw [mcrLeftFactor_mul_conjTranspose (hB_psd n) k,
        mcrRightFactorFin_conjTranspose_mul (hT_psd n) (precodedCov_posSemidef (hC_psd n) (V n))
          (e n) k, Matrix.l2_opNorm_submatrix_equiv]
      have hBk_en : ENNReal.ofReal ‖B n k‖ < ENNReal.ofReal C_BT :=
        ((le_max_left _ _).trans (Finset.le_sup' (f := fun l : Fin K ↦
          max (ENNReal.ofReal ‖B n l‖) (ENNReal.ofReal ‖T n l‖)) (Finset.mem_univ k))).trans_lt hBT
      have hTk_en : ENNReal.ofReal ‖T n k‖ < ENNReal.ofReal C_BT :=
        ((le_max_right _ _).trans (Finset.le_sup' (f := fun l : Fin K ↦
          max (ENNReal.ofReal ‖B n l‖) (ENNReal.ofReal ‖T n l‖)) (Finset.mem_univ k))).trans_lt hBT
      have hBk : ‖B n k‖ ≤ C_BT := ((ENNReal.ofReal_lt_ofReal_iff hC_BT).mp hBk_en).le
      have hTk : ‖T n k‖ ≤ C_BT := ((ENNReal.ofReal_lt_ofReal_iff hC_BT).mp hTk_en).le
      have hOm : ‖mcrOmegaTilde (T n) (precodedCov (C n) (V n)) k‖ ≤ C_BT * C_P :=
        (norm_mcrOmegaTilde_le' (T n) (precodedCov_posSemidef (hC_psd n) (V n)) k).trans
          (mul_le_mul hTk hP_norm (norm_nonneg _) hC_BT.le)
      exact max_le (ENNReal.ofReal_le_ofReal (hBk.trans (le_max_left _ _)))
        (ENNReal.ofReal_le_ofReal (hOm.trans (le_max_right _ _)))
    · intro k
      rw [mcrLeftFactor_mul_conjTranspose (hB_psd n) k,
        mcrRightFactorFin_conjTranspose_mul (hT_psd n) (precodedCov_posSemidef (hC_psd n) (V n))
          (e n) k]
      have htr_sub : ((mcrOmegaTilde (T n) (precodedCov (C n) (V n)) k).submatrix
          (e n).symm (e n).symm).trace =
          (mcrOmegaTilde (T n) (precodedCov (C n) (V n)) k).trace := by
        rw [Matrix.trace, Matrix.trace]
        exact Equiv.sum_comp (e n).symm fun r ↦ mcrOmegaTilde (T n) (precodedCov (C n) (V n)) k r r
      rw [congrArg Complex.re htr_sub,
        trace_mcrOmegaTilde_re (T n) (precodedCov_posSemidef (hC_psd n) (V n)) k]
      have hB_k : c_B < (B n k).trace.re / (N_r n : ℝ) :=
        lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt
          (hBtr.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))
      have hTP_k : c_TP * C_sum⁻¹ ≤
          (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (aggTxDim (N_t n) : ℝ) := by
        calc c_TP * C_sum⁻¹
            = (c_TP * (N_r n : ℝ)) / (C_sum * (N_r n : ℝ)) := by
              field_simp [hNr_r.ne', hC_sum.ne']
          _ ≤ (c_TP * (N_r n : ℝ)) / (aggTxDim (N_t n) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hagg_pos hagg_hi
          _ ≤ (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (aggTxDim (N_t n) : ℝ) :=
              div_le_div_of_nonneg_right (hTP_tr_k k) hagg_pos.le
      exact le_min (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans hB_k.le))
        (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans hTP_k))
  rw [isResolventAsymptoticRegime_iff]
  refine ⟨hNr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact liminf_pos_of_eventually_gt hc_dim (hEv.mono fun n hn ↦
      Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hn.1 k)
  · exact limsup_lt_top_of_eventually_le (hEv.mono fun n hn ↦
      Finset.sup'_le _ _ fun k _ ↦ hn.2.1 k)
  · exact liminf_pos_of_eventually_gt (inv_pos.mpr hC_sum) (hEv.mono fun n hn ↦ hn.2.2.1)
  · exact limsup_lt_top_of_eventually_le (hEv.mono fun n hn ↦ hn.2.2.2.1)
  · exact limsup_lt_top_of_eventually_le (hEv.mono fun n hn ↦
      Finset.sup'_le _ _ fun k _ ↦ hn.2.2.2.2.1 k)
  · exact liminf_pos_of_eventually_gt hc_tr (hEv.mono fun n hn ↦
      Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hn.2.2.2.2.2 k)

/-! ### 5. Theorem 2 (`thm: EMI approx`) and Utility Approximation (`eq: de MI`) -/

private lemma submatrix_inv_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (hA : IsUnit A.det) (e : n ≃ m) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hsum : ∑ k : n, A (e i) (e k) * A⁻¹ (e k) (e j) =
      ∑ r : m, A (e i) r * A⁻¹ r (e j) := Equiv.sum_comp e fun r ↦ A (e i) r * A⁻¹ r (e j)
  rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hA, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.injective h1) h2
  · exact absurd (congrArg e h2) h1
  · rfl

private lemma thetaReceive_resolventDeltaTilde_reindexed_eq {K N_r : ℕ} [NeZero K]
    {N_t : Fin K → ℕ} {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) (e : TxIdx K N_t ≃ Fin (aggTxDim N_t)) {x : ℝ} (hx : 0 < x) :
    let A := mcrLeftFactor B
    let Atilde := mcrRightFactorFin T P e
    thetaReceive (fun k ↦ A k * (A k)ᴴ) (-x)
      (resolventDeltaTilde (fun k ↦ A k * (A k)ᴴ)
        (fun k ↦ (Atilde k)ᴴ * Atilde k) N_t (-x)) =
      thetaReceive B (-x) (mcrDeltaTilde B T P x) := by
  intro A Atilde
  have hAA : (fun k ↦ A k * (A k)ᴴ) = B := funext fun k ↦ mcrLeftFactor_mul_conjTranspose hB k
  have hAtAt : ∀ k, (Atilde k)ᴴ * Atilde k = (mcrOmegaTilde T P k).submatrix e.symm e.symm :=
    fun k ↦ mcrRightFactorFin_conjTranspose_mul hT hP e k
  have hOm_sub_psd : ∀ k, ((mcrOmegaTilde T P k).submatrix e.symm e.symm).PosSemidef := fun k ↦
    (mcrOmegaTilde_posSemidef hT hP k).submatrix e.symm
  have hOm_sub_tr : ∀ k, 0 < ((mcrOmegaTilde T P k).submatrix e.symm e.symm).trace.re := fun k ↦ by
    have htr : ((mcrOmegaTilde T P k).submatrix e.symm e.symm).trace =
        (mcrOmegaTilde T P k).trace := by
      rw [Matrix.trace, Matrix.trace]
      exact Equiv.sum_comp e.symm fun r ↦ mcrOmegaTilde T P k r r
    rw [congrArg Complex.re htr, trace_mcrOmegaTilde_re T hP k]; exact hTP_tr k
  have hfp_sub : IsResolventFixedPoint B
      (fun k ↦ (mcrOmegaTilde T P k).submatrix e.symm e.symm) N_t (-x)
      (mcrDelta B T P x) (mcrDeltaTilde B T P x) := by
    have hfp := (isMcrFixedPoint_iff_isResolventFixedPoint B hT hP hx _ _).mp
      (isMcrFixedPoint_mcrDelta hB hB_tr hT hP hTP_tr hNt hx)
    have hpos := ((isResolventFixedPoint_iff B (mcrOmegaTilde T P) N_t (-x) _ _).mp hfp).1
    rw [isResolventFixedPoint_iff] at hfp ⊢
    refine ⟨hfp.1, hfp.2.1, ?_⟩
    funext k
    have hk := congrFun hfp.2.2 k
    rw [fpStepTransmit_apply] at hk ⊢
    have hmat_sub : (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) •
        (mcrOmegaTilde T P l).submatrix e.symm e.symm)⁻¹ =
        ((1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l)⁻¹).submatrix
          e.symm e.symm := by
      have h1 : (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) •
          (mcrOmegaTilde T P l).submatrix e.symm e.symm) =
          (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l).submatrix
            e.symm e.symm := by
        ext i j; simp [Matrix.one_apply, Matrix.sum_apply]
      have hpsd_sum : (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l).PosDef :=
        Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun l _ ↦ by
          have h1' : (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l =
              mcrDelta B T P x l • mcrOmegaTilde T P l := by ext i j; simp [Complex.real_smul]
          rw [h1']; exact (mcrOmegaTilde_posSemidef hT hP l).smul (hpos l).1.le)
      rw [h1, submatrix_inv_equiv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpsd_sum.isUnit) e.symm]
    rw [hk, thetaTransmit_def, thetaTransmit_def, hmat_sub]
    congr 2
    have hmul : ((mcrOmegaTilde T P k).submatrix e.symm e.symm *
        (((1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l)⁻¹).submatrix
          e.symm e.symm)) =
        (mcrOmegaTilde T P k *
          (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l)⁻¹).submatrix
            e.symm e.symm := by
      ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm fun r ↦
        mcrOmegaTilde T P k (e.symm i) r *
          (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l)⁻¹ r (e.symm j)
    rw [Matrix.mul_smul, Matrix.mul_smul, hmul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1; rw [Matrix.trace, Matrix.trace]
    exact (Equiv.sum_comp e.symm fun r ↦
      (mcrOmegaTilde T P k *
        (1 + ∑ l : Fin K, (mcrDelta B T P x l : ℂ) • mcrOmegaTilde T P l)⁻¹) r r).symm
  have heq := (eq_resolventDelta_of_isResolventFixedPoint hB hB_tr hOm_sub_psd hOm_sub_tr hNt
    (neg_lt_zero.mpr hx) hfp_sub).2
  simp only [hAA, funext hAtAt, ← heq]

/-- **Theorem 2 (`thm: EMI approx`, `04-deterministic-equivalent.tex:130-151`)**:
Under Assumptions 1–3, for every `C ∈ {SigmaTot} ∪ range SigmaCls` and `0 < σsq`,
`𝔼[I_C(V; σ², H)] = \overline{I}_C(V; σ²) + O(N_r⁻¹)`. -/
theorem theorem_emi_approx {K J : ℕ} [NeZero K] {N_r : ℕ → ℕ} {N_t d : ℕ → Fin K → ℕ}
    {β : ℕ → Fin K → ℝ} (hβ : ∀ n k, 0 ≤ β n k)
    {R : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ} (hR : ∀ n k, (R n k).PosSemidef)
    {T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ}
    {SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    {SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    {V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ}
    (hreg : IsMcrAsymptoticRegime N_r N_t d
      (fun n k ↦ effectiveRxCorr (β n k) (R n k)) T SigmaTot SigmaCls V)
    {σsq : ℝ} (hσ : 0 < σsq)
    {C : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    (hC_mem : C = SigmaTot ∨ ∃ j : Fin J, C = fun n ↦ SigmaCls n j) :
    (fun n ↦ expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) σsq -
      mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n) (C n) σsq (V n))
      =O[atTop] (fun n ↦ (N_r n : ℝ)⁻¹) := by
  let B : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ :=
    fun n k ↦ effectiveRxCorr (β n k) (R n k)
  let e : ∀ n, TxIdx K (N_t n) ≃ Fin (aggTxDim (N_t n)) :=
    fun n ↦ Fintype.equivFinOfCardEq (card_txIdx (N_t n))
  have hres := isResolventAsymptoticRegime_of_isMcrAsymptoticRegime hreg e hC_mem
  let Rtest : ∀ n, Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ := fun _ ↦ 1
  have hRtest : limsup (fun n ↦ ENNReal.ofReal ‖Rtest n‖) atTop < ⊤ :=
    limsup_lt_top_of_eventually_le (Eventually.of_forall fun _ ↦
      ENNReal.ofReal_le_ofReal Matrix.l2_opNorm_one_le)
  obtain ⟨P, _, _, hunif⟩ := theorem_convergence_resolvent_uniform N_r
    (fun n ↦ aggTxDim (N_t n)) (fun n _ ↦ N_r n) N_t
    (fun n ↦ mcrLeftFactor (B n))
    (fun n ↦ mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n))
    Rtest hres hRtest
  have hEv_bound := hunif (-σsq) (neg_lt_zero.mpr hσ)
  rcases hreg with ⟨hNr, hdim, _, _, hB_tr_lim, hTP_tr_lim, _, hT_psd, hTot_psd, hCls_psd⟩
  have hC_psd : ∀ n, (C n).PosSemidef := by
    rcases hC_mem with rfl | ⟨j, rfl⟩
    · exact hTot_psd
    · exact fun n ↦ hCls_psd n j
  obtain ⟨c_B, hc_B, hEv_Btr⟩ := eventually_ofReal_lt_of_pos_liminf' hB_tr_lim
  obtain ⟨c_TP, hc_TP, hEv_TPtr⟩ := eventually_ofReal_lt_of_pos_liminf' hTP_tr_lim
  choose c_k hc_k_pos hEv_lo_k using fun k ↦ eventually_ofReal_lt_of_pos_liminf' (hdim k).1
  let Cerr : ℝ := ∫ x in Set.Ioi σsq, P.eval x⁻¹ / x ^ 4
  have hint_P := integrableOn_Ioi_poly_div_pow_four P hσ
  rw [Asymptotics.isBigO_iff]
  refine ⟨max |Cerr| 1, ?_⟩
  filter_upwards [hEv_bound, hNr.eventually (eventually_gt_atTop 0),
    Filter.eventually_all.mpr hEv_lo_k, hEv_Btr, hEv_TPtr] with
    n hn_unif hNr_pos hlo hBtr hTPtr
  have hNr_r : (0 : ℝ) < N_r n := Nat.cast_pos.mpr hNr_pos
  have hNt_pos : ∀ k : Fin K, 0 < N_t n k := fun k ↦ by
    have hk : c_k k < (N_t n k : ℝ) / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt (hlo k)
    exact Nat.cast_pos.mp ((mul_pos (hc_k_pos k) hNr_r).trans_le ((le_div_iff₀ hNr_r).mp hk.le))
  have hB_tr_n : ∀ k : Fin K, 0 < (B n k).trace.re := fun k ↦ by
    have hk : c_B < (B n k).trace.re / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt
        (hBtr.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))
    exact (mul_pos hc_B hNr_r).trans_le ((le_div_iff₀ hNr_r).mp hk.le)
  have hTP_tr_n : ∀ k : Fin K,
      0 < (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re := fun k ↦ by
    have hmin : ENNReal.ofReal c_TP < ENNReal.ofReal
        ((blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (N_r n : ℝ)) := by
      rcases hC_mem with rfl | ⟨j, rfl⟩
      · exact hTPtr.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k)))
      · exact hTPtr.trans_le ((min_le_right _ _).trans
          ((Finset.inf_le (Finset.mem_univ j)).trans (Finset.inf'_le _ (Finset.mem_univ k))))
    have hk : c_TP < (blockTxCorr (T n) k * precodedCov (C n) (V n)).trace.re / (N_r n : ℝ) :=
      lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hmin
    exact (mul_pos hc_TP hNr_r).trans_le ((le_div_iff₀ hNr_r).mp hk.le)
  have hle_int := abs_expectedMcrRateTerm_sub_mcrDetEquivRateAt_le_integral
    (hβ n) (hR n) hB_tr_n (hT_psd n) (hC_psd n) (V n) hTP_tr_n hNt_pos hσ
  have hpt : ∀ x ∈ Set.Ioi σsq,
      |((∫ X, resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
          (mcrRightFactor (T n) (precodedCov (C n) (V n)))) (-x)
        ∂stochGaussianMeasure (fun _ : Fin K ↦ N_r n) (N_t n)) -
        thetaReceive (B n) (-x)
          (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) x)).trace.re| ≤
      (P.eval x⁻¹ / x ^ 4) * (N_r n : ℝ)⁻¹ := fun x hx ↦ by
    have hx_pos : 0 < x := hσ.trans hx
    have h1 := hn_unif (-x) (neg_le_neg hx.le)
    simp only [Rtest, Matrix.one_mul, neg_neg, abs_of_neg (neg_lt_zero.mpr hx_pos)] at h1
    have hQ_eq : ∀ X,
        resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
          (mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n))) (-x) =
        resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
          (mcrRightFactor (T n) (precodedCov (C n) (V n)))) (-x) := fun X ↦ by
      rw [resolventMat_def, resolventMat_def]; congr 2; ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Eq.trans ?_ (Equiv.sum_comp (e n).symm fun p ↦
        sumFactorMatrix (mcrLeftFactor (B n)) X
          (mcrRightFactor (T n) (precodedCov (C n) (V n))) i p *
        star (sumFactorMatrix (mcrLeftFactor (B n)) X
          (mcrRightFactor (T n) (precodedCov (C n) (V n))) j p))
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have hentry : ∀ r,
          sumFactorMatrix (mcrLeftFactor (B n)) X
            (mcrRightFactorFin (T n) (precodedCov (C n) (V n)) (e n)) r col =
          sumFactorMatrix (mcrLeftFactor (B n)) X
            (mcrRightFactor (T n) (precodedCov (C n) (V n))) r ((e n).symm col) := fun r ↦ by
        simp only [sumFactorMatrix_apply, mcrRightFactorFin_def, Matrix.mul_apply,
          Matrix.submatrix_apply, id_eq]
      rw [hentry i, hentry j]
    have hθ_eq := thetaReceive_resolventDeltaTilde_reindexed_eq
      (fun k ↦ effectiveRxCorr_posSemidef (hβ n k) (hR n k)) hB_tr_n (hT_psd n)
      (precodedCov_posSemidef (hC_psd n) (V n)) hTP_tr_n hNt_pos (e n) hx_pos
    simp_rw [hQ_eq] at h1; rw [hθ_eq] at h1
    calc |((∫ X, resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
            (mcrRightFactor (T n) (precodedCov (C n) (V n)))) (-x)
          ∂stochGaussianMeasure (fun _ : Fin K ↦ N_r n) (N_t n)) -
          thetaReceive (B n) (-x)
            (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) x)).trace.re|
        ≤ ‖((∫ X, resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
              (mcrRightFactor (T n) (precodedCov (C n) (V n)))) (-x)
            ∂stochGaussianMeasure (fun _ : Fin K ↦ N_r n) (N_t n)) -
            thetaReceive (B n) (-x)
              (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) x)).trace‖ :=
          Complex.abs_re_le_norm _
      _ ≤ P.eval x⁻¹ / ((N_r n : ℝ) * x ^ 4) := h1
      _ = (P.eval x⁻¹ / x ^ 4) * (N_r n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc |expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) σsq -
        mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n) (C n) σsq (V n)|
      ≤ ∫ x in Set.Ioi σsq,
          |((∫ X, resolventMat (sumFactorMatrix (mcrLeftFactor (B n)) X
              (mcrRightFactor (T n) (precodedCov (C n) (V n)))) (-x)
            ∂stochGaussianMeasure (fun _ : Fin K ↦ N_r n) (N_t n)) -
            thetaReceive (B n) (-x)
              (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) x)).trace.re| := hle_int
    _ ≤ ∫ x in Set.Ioi σsq, (P.eval x⁻¹ / x ^ 4) * (N_r n : ℝ)⁻¹ :=
        MeasureTheory.integral_mono_of_nonneg
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ abs_nonneg _)
          (hint_P.mul_const _) ((ae_restrict_mem measurableSet_Ioi).mono hpt)
    _ = Cerr * (N_r n : ℝ)⁻¹ := MeasureTheory.integral_mul_const _ _
    _ ≤ max |Cerr| 1 * (N_r n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right ((le_abs_self Cerr).trans (le_max_left _ _))
          (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Decomposition of `expectedMcrUtility` into a weighted difference of `expectedMcrRateTerm`s. -/
theorem expectedMcrUtility_eq {K N_r J : ℕ} {N_t d : Fin K → ℕ}
    {β : Fin K → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {R : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ} (hR : ∀ k, (R k).PosSemidef)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {SigmaTot : Matrix (FeatIdx K d) (FeatIdx K d) ℂ} (hTot : SigmaTot.PosSemidef)
    {SigmaCls : Fin J → Matrix (FeatIdx K d) (FeatIdx K d) ℂ}
    (hCls : ∀ j, (SigmaCls j).PosSemidef)
    (p : Fin J → ℝ) (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ)
    {σsq : ℝ} (hσ : 0 < σsq) :
    expectedMcrUtility β R T SigmaTot SigmaCls p V σsq =
      expectedMcrRateTerm β R T SigmaTot V σsq -
        ∑ j : Fin J, p j * expectedMcrRateTerm β R T (SigmaCls j) V σsq := by
  let μ := stochGaussianMeasure (fun _ : Fin K ↦ N_r) N_t
  have hint_C : ∀ {C : Matrix (FeatIdx K d) (FeatIdx K d) ℂ}, C.PosSemidef →
      Integrable (fun X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
        mcrRateTerm C V σsq (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))) μ :=
    fun {C} hC ↦ by
      rw [show (fun X : ∀ k : Fin K, Matrix (Fin N_r) (Fin (N_t k)) ℂ ↦
          mcrRateTerm C V σsq (aggChannel fun k ↦ kronChannelBlock (β k) (R k) (T k) (X k))) =
          fun X ↦ Real.log (1 + (σsq : ℂ)⁻¹ •
            (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
                (mcrRightFactor T (precodedCov C V)) *
              (sumFactorMatrix (mcrLeftFactor fun k ↦ effectiveRxCorr (β k) (R k)) X
                (mcrRightFactor T (precodedCov C V)))ᴴ)).det.re from
        funext fun X ↦ mcrRateTerm_eq_log_det_sumFactorMatrix hβ hR hT hC V σsq X]
      exact integrable_mcrRateTerm_sumFactorMatrix _ _ hσ
  rw [expectedMcrUtility_def, expectedMcrRateTerm_def,
    channelEnsembleMeasure_eq_stochGaussianMeasure]
  simp_rw [mcrUtility_def, expectedMcrRateTerm_def, channelEnsembleMeasure_eq_stochGaussianMeasure]
  rw [integral_sub (hint_C hTot)
    (integrable_finset_sum_fun Finset.univ fun j _ ↦ (hint_C (hCls j)).const_mul (p j)),
    integral_finset_sum_fun Finset.univ fun j _ ↦ (hint_C (hCls j)).const_mul (p j)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **MCR² Utility Deterministic Equivalent (`eq: de MI`,
`04-deterministic-equivalent.tex:155-162`)**:
Under Assumptions 1–3 and `0 < σsq`,
`𝔼[Δ(V; σ², H)] = \overline{Δ}(V; σ²) + O(N_r⁻¹)`. -/
theorem theorem_mcr2_deterministic_equivalent {K J : ℕ} [NeZero K] {N_r : ℕ → ℕ}
    {N_t d : ℕ → Fin K → ℕ}
    {β : ℕ → Fin K → ℝ} (hβ : ∀ n k, 0 ≤ β n k)
    {R : ∀ n, Fin K → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ} (hR : ∀ n k, (R n k).PosSemidef)
    {T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ}
    {SigmaTot : ∀ n, Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    {SigmaCls : ∀ n, Fin J → Matrix (FeatIdx K (d n)) (FeatIdx K (d n)) ℂ}
    (p : Fin J → ℝ)
    {V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ}
    (hreg : IsMcrAsymptoticRegime N_r N_t d
      (fun n k ↦ effectiveRxCorr (β n k) (R n k)) T SigmaTot SigmaCls V)
    {σsq : ℝ} (hσ : 0 < σsq) :
    (fun n ↦ expectedMcrUtility (β n) (R n) (T n) (SigmaTot n) (SigmaCls n) p (V n) σsq -
      mcrDetEquivUtilityAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n)
        (SigmaTot n) (SigmaCls n) p σsq (V n))
      =O[atTop] (fun n ↦ (N_r n : ℝ)⁻¹) := by
  have hTot_O := theorem_emi_approx hβ hR hreg hσ (Or.inl rfl)
  have hCls_O : (fun n ↦ ∑ j : Fin J, p j *
      (expectedMcrRateTerm (β n) (R n) (T n) (SigmaCls n j) (V n) σsq -
        mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n)
          (SigmaCls n j) σsq (V n))) =O[atTop] (fun n ↦ (N_r n : ℝ)⁻¹) := by
    convert Asymptotics.IsBigO.sum fun j (_ : j ∈ Finset.univ) ↦
      (theorem_emi_approx hβ hR hreg hσ (Or.inr ⟨j, rfl⟩)).const_mul_left (p j)
    simp only [Finset.sum_apply]
  have hdiff_eq :
      (fun n ↦ expectedMcrUtility (β n) (R n) (T n) (SigmaTot n) (SigmaCls n) p (V n) σsq -
        mcrDetEquivUtilityAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n)
          (SigmaTot n) (SigmaCls n) p σsq (V n)) =
      (fun n ↦ (expectedMcrRateTerm (β n) (R n) (T n) (SigmaTot n) (V n) σsq -
        mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n)
          (SigmaTot n) σsq (V n)) -
        ∑ j : Fin J, p j *
          (expectedMcrRateTerm (β n) (R n) (T n) (SigmaCls n j) (V n) σsq -
            mcrDetEquivRateAt (fun k ↦ effectiveRxCorr (β n k) (R n k)) (T n)
              (SigmaCls n j) σsq (V n))) := by
    funext n
    rw [expectedMcrUtility_eq (hβ n) (hR n) (hreg.2.2.2.2.2.2.2.1 n)
      (hreg.2.2.2.2.2.2.2.2.1 n) (hreg.2.2.2.2.2.2.2.2.2 n) p (V n) hσ,
      mcrDetEquivUtilityAt_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hdiff_eq]; exact hTot_O.sub hCls_O

/-! ### 6. Remark 3: `K = 1` Specialization (`04-deterministic-equivalent.tex:163-165`) -/

/-- For `K = 1` (`Fin 1`), `blockDeltaMat T δ` reduces to `(δ 0 : ℂ) • blockTxCorr T 0`. -/
theorem blockDeltaMat_k1_eq {N_t : Fin 1 → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ) (δ : Fin 1 → ℝ) :
    blockDeltaMat T δ = (δ 0 : ℂ) • blockTxCorr T 0 := by
  rw [blockDeltaMat_eq_sum_blockTxCorr, Fin.sum_univ_one]

/-- **Remark 3 (`K = 1` fixed-point system)**: for `K = 1`, `IsMcrFixedPoint` reduces to the
two-scalar point-to-point MIMO deterministic-equivalent equations. -/
theorem isMcrFixedPoint_k1_iff {N_r : ℕ} {N_t : Fin 1 → ℕ}
    (B : Fin 1 → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx 1 N_t) (TxIdx 1 N_t) ℂ) (σsq : ℝ) (δ δtilde : Fin 1 → ℝ) :
    IsMcrFixedPoint B T P σsq δ δtilde ↔
      (0 < δ 0 ∧ 0 < δtilde 0) ∧
        δ 0 = (σsq * (N_t 0 : ℝ))⁻¹ *
          (B 0 * (1 + (δtilde 0 : ℂ) • B 0)⁻¹).trace.re ∧
        δtilde 0 = (σsq * (N_t 0 : ℝ))⁻¹ *
          (blockTxCorr T 0 * P * (1 + (δ 0 : ℂ) • (blockTxCorr T 0 * P))⁻¹).trace.re := by
  rw [isMcrFixedPoint_iff, Fin.forall_fin_one, Fin.forall_fin_one, Fin.forall_fin_one]
  simp only [mcrThetaReceive_def, mcrThetaTransmit_def, Fin.sum_univ_one, blockDeltaMat_k1_eq,
    Matrix.smul_mul]

/-- **Remark 3 (`K = 1` deterministic-equivalent rate)**: for `K = 1`, `mcrDetEquivRateAt`
reduces to the point-to-point MIMO mutual information deterministic equivalent. -/
theorem mcrDetEquivRateAt_k1_eq {N_r : ℕ} {N_t d : Fin 1 → ℕ}
    (B : Fin 1 → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (C : Matrix (FeatIdx 1 d) (FeatIdx 1 d) ℂ) (σsq : ℝ)
    (V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ) :
    mcrDetEquivRateAt B T C σsq V =
      Real.log (1 + (mcrDeltaTilde B T (precodedCov C V) σsq 0 : ℂ) • B 0).det.re +
        Real.log (1 + (mcrDelta B T (precodedCov C V) σsq 0 : ℂ) •
          (blockTxCorr T 0 * precodedCov C V)).det.re -
        σsq * (N_t 0 : ℝ) * mcrDelta B T (precodedCov C V) σsq 0 *
          mcrDeltaTilde B T (precodedCov C V) σsq 0 := by
  rw [mcrDetEquivRateAt_apply, detEquivRateRepaired_apply]
  simp only [Fin.sum_univ_one, blockDeltaMat_k1_eq, Matrix.smul_mul]

/-! ### 7. Case-1 Source Erratum Counterexamples (`04-deterministic-equivalent.tex:140`) -/

private lemma counterexample_blockDiagPrecoder_one {K : ℕ} (N_t : Fin K → ℕ) :
    blockDiagPrecoder (fun k ↦ (1 : Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · rcases h with rfl
    by_cases hij : i = j <;> simp [blockDiagPrecoder_apply_eq, Matrix.one_apply, hij]
  · simp [blockDiagPrecoder_apply_ne, h]

private lemma counterexample_precodedCov_one {K : ℕ} (N_t : Fin K → ℕ) :
    precodedCov (1 : Matrix (FeatIdx K N_t) (FeatIdx K N_t) ℂ)
      (fun k ↦ (1 : Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)) = 1 := by
  rw [precodedCov_def, counterexample_blockDiagPrecoder_one, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]

/-- **Case-1 Source Erratum Counterexample (finite-dimensional)**:
On `K = 1`, `N_r = 1`, `N_t = ![2]`, `d = ![2]`, `σsq = 1`, `B = ![1]`, `T = fun _ ↦ 1`,
`V = fun _ ↦ 1`, `C = 1`, the unique positive solution `(δ, δtilde)` to `IsMcrFixedPoint` satisfies
`0 < δ 0`, `0 < δtilde 0`, and `detEquivRateLiteral B T (precodedCov C V) 1 δ δtilde ≠
detEquivRateRepaired B T (precodedCov C V) 1 δ δtilde` (differing by `δ 0 * δtilde 0 > 0` because
`N_{t,0} = 2 ≠ 1`), so `detEquivRateLiteral` violates the integral identity
`∫ x in Set.Ioi 1, ((1 : ℝ) / x -
  (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re)`. -/
theorem counterexample_literal_thm_emi_approx :
    let N_t : Fin 1 → ℕ := ![2]
    let d : Fin 1 → ℕ := ![2]
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := ![1]
    let T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ := fun _ ↦ 1
    let V : ∀ k, Matrix (Fin (N_t k)) (Fin (d k)) ℂ := fun _ ↦ 1
    let C : Matrix (FeatIdx 1 d) (FeatIdx 1 d) ℂ := 1
    let δ₀ : ℝ := mcrDelta B T (precodedCov C V) 1 0
    let δt₀ : ℝ := mcrDeltaTilde B T (precodedCov C V) 1 0
    0 < δ₀ ∧ 0 < δt₀ ∧
      IsMcrFixedPoint B T (precodedCov C V) 1 ![δ₀] ![δt₀] ∧
      detEquivRateLiteral B T (precodedCov C V) 1 ![δ₀] ![δt₀] -
        detEquivRateRepaired B T (precodedCov C V) 1 ![δ₀] ![δt₀] = 1 * δ₀ * δt₀ ∧
      detEquivRateLiteral B T (precodedCov C V) 1 ![δ₀] ![δt₀] ≠
        detEquivRateRepaired B T (precodedCov C V) 1 ![δ₀] ![δt₀] ∧
      detEquivRateLiteral B T (precodedCov C V) 1 ![δ₀] ![δt₀] ≠
        ∫ x in Set.Ioi (1 : ℝ), ((1 : ℝ) / x -
          (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) := by
  intro N_t d B T V C δ₀ δt₀
  have hB_psd : ∀ k : Fin 1, (B k).PosSemidef := fun k ↦ by
    rcases Fin.eq_zero k with rfl; exact Matrix.PosDef.one.posSemidef
  have hB_tr : ∀ k : Fin 1, 0 < (B k).trace.re := fun k ↦ by
    rcases Fin.eq_zero k with rfl; simp [B]
  have hT_psd : ∀ k : Fin 1, (T k).PosSemidef := fun k ↦ by
    rcases Fin.eq_zero k with rfl; exact Matrix.PosDef.one.posSemidef
  have hNt : ∀ k : Fin 1, 0 < N_t k := fun k ↦ by rcases Fin.eq_zero k with rfl; decide
  have hP_eq : precodedCov C V = 1 := counterexample_precodedCov_one ![2]
  have hTP_tr : ∀ k : Fin 1, 0 < (blockTxCorr T k * precodedCov C V).trace.re := fun k ↦ by
    rcases Fin.eq_zero k with rfl
    rw [hP_eq, Matrix.mul_one]
    have htr : (blockTxCorr T 0).trace = (T 0).trace := by
      rw [blockTxCorr_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        selectionMatrix_mul_conjTranspose_self, Matrix.one_mul]
    rw [htr]; dsimp only [T]
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    dsimp only [N_t, Matrix.cons_val_zero]; norm_num
  have hfp := isMcrFixedPoint_mcrDelta hB_psd hB_tr hT_psd
    (precodedCov_posSemidef Matrix.PosDef.one.posSemidef V) hTP_tr hNt zero_lt_one
  have hpos := ((isMcrFixedPoint_iff B T (precodedCov C V) 1 _ _).mp hfp).1 0
  have hvec1 : ![δ₀] = mcrDelta B T (precodedCov C V) 1 := by
    ext k; rcases Fin.eq_zero k with rfl; rfl
  have hvec2 : ![δt₀] = mcrDeltaTilde B T (precodedCov C V) 1 := by
    ext k; rcases Fin.eq_zero k with rfl; rfl
  have hdiff : detEquivRateLiteral B T (precodedCov C V) 1 ![δ₀] ![δt₀] -
      detEquivRateRepaired B T (precodedCov C V) 1 ![δ₀] ![δt₀] = 1 * δ₀ * δt₀ := by
    simp only [detEquivRateRepaired_apply, detEquivRateLiteral_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, N_t, Nat.cast_ofNat]
    ring
  have hne_rep : detEquivRateLiteral B T (precodedCov C V) 1 ![δ₀] ![δt₀] ≠
      detEquivRateRepaired B T (precodedCov C V) 1 ![δ₀] ![δt₀] := by
    have : 0 < 1 * δ₀ * δt₀ := mul_pos (mul_pos zero_lt_one hpos.1) hpos.2; linarith
  have hint_rep : detEquivRateRepaired B T (precodedCov C V) 1 ![δ₀] ![δt₀] =
      ∫ x in Set.Ioi (1 : ℝ), ((1 : ℝ) / x -
        (thetaReceive B (-x) (mcrDeltaTilde B T (precodedCov C V) x)).trace.re) := by
    rw [hvec1, hvec2, ← mcrDetEquivRateAt_apply]
    simpa only [Nat.cast_one] using mcrDetEquivRateAt_eq_integral_Ioi
      hB_psd hB_tr hT_psd Matrix.PosDef.one.posSemidef V hTP_tr hNt zero_lt_one
  refine ⟨hpos.1, hpos.2, ?_, hdiff, hne_rep, ?_⟩
  · rwa [hvec1, hvec2]
  · rwa [hint_rep] at hne_rep

/-- **Case-1 Source Erratum Counterexample (asymptotic)**:
Along the asymptotic sequence `K = 1`, `N_r n = n + 1`, `N_t n = ![n + 1]`, `d n = ![n + 1]`,
`σsq = 1`, `β n = ![1]`, `R n = ![1]`, `T n = fun _ ↦ 1`, `V n = fun _ ↦ 1`, `C n = 1`,
`IsMcrAsymptoticRegime` holds and the repaired approximation satisfies
`expectedMcrRateTerm - mcrDetEquivRateAt =O[atTop] (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹)`, whereas the
compiled literal formula `detEquivRateLiteral` omits the `(n : ℝ) * φ²` term (with
`φ = (√5 - 1) / 2 > 0`) and therefore fails `=O[atTop] (fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹)`. -/
theorem counterexample_literal_thm_emi_approx_asymptotic :
    let N_r : ℕ → ℕ := fun n ↦ n + 1
    let N_t : ℕ → Fin 1 → ℕ := fun n ↦ ![n + 1]
    let d : ℕ → Fin 1 → ℕ := fun n ↦ ![n + 1]
    let β : ∀ _ : ℕ, Fin 1 → ℝ := fun _ ↦ ![1]
    let R : ∀ n, Fin 1 → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ := fun _ ↦ ![1]
    let T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ := fun _ _ ↦ 1
    let V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ := fun _ _ ↦ 1
    let C : ∀ n, Matrix (FeatIdx 1 (d n)) (FeatIdx 1 (d n)) ℂ := fun _ ↦ 1
    let SigmaCls : ∀ n, Fin 1 → Matrix (FeatIdx 1 (d n)) (FeatIdx 1 (d n)) ℂ :=
      fun _ _ ↦ 1
    let B : ∀ n, Fin 1 → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ :=
      fun n k ↦ effectiveRxCorr (β n k) (R n k)
    IsMcrAsymptoticRegime N_r N_t d B T C SigmaCls V ∧
      ((fun n ↦ expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) 1 -
        mcrDetEquivRateAt (B n) (T n) (C n) 1 (V n)) =O[atTop]
        fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      ¬ ((fun n ↦ expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) 1 -
          detEquivRateLiteral (B n) (T n) (precodedCov (C n) (V n)) 1
            (mcrDelta (B n) (T n) (precodedCov (C n) (V n)) 1)
            (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) 1)) =O[atTop]
          fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
  intro N_r N_t d β R T V C SigmaCls B
  have hB_eq : ∀ n, B n 0 = 1 := fun n ↦ by simp [B, β, R, effectiveRxCorr_def]
  have hP_eq : ∀ n, precodedCov (C n) (V n) = 1 := fun n ↦ counterexample_precodedCov_one ![n + 1]
  have hTP_eq : ∀ n, blockTxCorr (T n) 0 * precodedCov (C n) (V n) = 1 := fun n ↦ by
    rw [hP_eq n, Matrix.mul_one]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a; fin_cases b; dsimp
    simp [blockTxCorr_apply, T, Matrix.one_apply]
  have hB_psd : ∀ n (k : Fin 1), (B n k).PosSemidef := fun n k ↦ by
    rcases Fin.eq_zero k with rfl; rw [hB_eq n]; exact Matrix.PosDef.one.posSemidef
  have hT_psd : ∀ n (k : Fin 1), (T n k).PosSemidef := fun n k ↦ by
    rcases Fin.eq_zero k with rfl; exact Matrix.PosDef.one.posSemidef
  have hC_psd : ∀ n, (C n).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
  have hreg : IsMcrAsymptoticRegime N_r N_t d B T C SigmaCls V := by
    rw [isMcrAsymptoticRegime_iff]
    have hB_tr1 : ∀ n, (B n 0).trace.re / (N_r n : ℝ) = 1 := fun n ↦ by
      rw [hB_eq n, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re,
        div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    have hTP_tr1 : ∀ n,
        (blockTxCorr (T n) 0 * precodedCov (C n) (V n)).trace.re / (N_r n : ℝ) = 1 :=
      fun n ↦ by
        rw [hTP_eq n, Matrix.trace_one, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin,
          Complex.natCast_re]
        simp only [N_t, N_r, Matrix.cons_val_zero]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    refine ⟨Filter.tendsto_add_atTop_nat 1, ?_, ?_, ?_, ?_, ?_,
      hB_psd, hT_psd, hC_psd, fun _ _ ↦ Matrix.PosDef.one.posSemidef⟩
    · intro k
      rcases Fin.eq_zero k with rfl
      have hconst : (fun n ↦ ENNReal.ofReal ((N_t n 0 : ℝ) / (N_r n : ℝ))) = fun _ ↦ 1 := by
        ext n; simp only [N_t, N_r, Matrix.cons_val_zero]
        rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.ofReal_one]
      rw [hconst]
      exact ⟨by simp, by simp⟩
    · refine limsup_lt_top_of_eventually_le (C := 1) (Eventually.of_forall fun n ↦ ?_)
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rcases Fin.eq_zero k with rfl
      exact max_le (ENNReal.ofReal_le_ofReal (by rw [hB_eq n]; exact Matrix.l2_opNorm_one_le))
        (ENNReal.ofReal_le_ofReal Matrix.l2_opNorm_one_le)
    · refine limsup_lt_top_of_eventually_le (C := 1) (Eventually.of_forall fun n ↦ ?_)
      refine max_le (ENNReal.ofReal_le_ofReal (by rw [hP_eq n]; exact Matrix.l2_opNorm_one_le)) ?_
      refine Finset.sup_le fun j _ ↦ ?_
      rcases Fin.eq_zero j with rfl
      exact ENNReal.ofReal_le_ofReal (by rw [hP_eq n]; exact Matrix.l2_opNorm_one_le)
    · refine liminf_pos_of_eventually_gt zero_lt_one (Eventually.of_forall fun n ↦ ?_)
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      rcases Fin.eq_zero k with rfl; rw [hB_tr1 n, ENNReal.ofReal_one]
    · refine liminf_pos_of_eventually_gt zero_lt_one (Eventually.of_forall fun n ↦ ?_)
      refine le_min ?_ ?_
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        rcases Fin.eq_zero k with rfl; rw [hTP_tr1 n, ENNReal.ofReal_one]
      · refine Finset.le_inf fun j _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        rcases Fin.eq_zero j with rfl; rcases Fin.eq_zero k with rfl
        rw [hTP_tr1 n, ENNReal.ofReal_one]
  have hrep_O : (fun n ↦ expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) 1 -
      mcrDetEquivRateAt (B n) (T n) (C n) 1 (V n)) =O[atTop]
      fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    theorem_emi_approx (fun _ k ↦ by rcases Fin.eq_zero k with rfl; norm_num [β])
      (fun _ k ↦ by rcases Fin.eq_zero k with rfl; exact Matrix.PosDef.one.posSemidef)
      hreg zero_lt_one (Or.inl rfl)
  let φ : ℝ := (Real.sqrt 5 - 1) / 2
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hφ_quad : (1 + φ) * φ = 1 := by
    dsimp only [φ]; have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
  have hdelta_eq : ∀ n,
      mcrDelta (B n) (T n) (precodedCov (C n) (V n)) 1 = ![φ] ∧
      mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) 1 = ![φ] := fun n ↦ by
    have hfp_φ : IsMcrFixedPoint (B n) (T n) (precodedCov (C n) (V n)) 1 ![φ] ![φ] := by
      rw [isMcrFixedPoint_k1_iff]
      have hinv_B : ((1 : Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ) + (φ : ℂ) • B n 0)⁻¹ =
          ((φ : ℝ) : ℂ) • 1 := by
        rw [hB_eq n]
        apply Matrix.inv_eq_right_inv
        rw [add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]
        have h1 : φ + φ * φ = 1 := by linarith [hφ_quad]
        rw [h1, Complex.ofReal_one, one_smul]
      have hinv_TP : ((1 : Matrix (TxIdx 1 (N_t n)) (TxIdx 1 (N_t n)) ℂ) +
          (φ : ℂ) • (blockTxCorr (T n) 0 * precodedCov (C n) (V n)))⁻¹ = ((φ : ℝ) : ℂ) • 1 := by
        rw [hTP_eq n]
        apply Matrix.inv_eq_right_inv
        rw [add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          ← Complex.ofReal_mul, ← add_smul, ← Complex.ofReal_add]
        have h1 : φ + φ * φ = 1 := by linarith [hφ_quad]
        rw [h1, Complex.ofReal_one, one_smul]
      refine ⟨⟨hφ_pos, hφ_pos⟩, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, one_mul]
        rw [hinv_B, hB_eq n]
        simp only [Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re, N_t, N_r,
          Matrix.cons_val_zero]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      · simp only [Matrix.cons_val_zero, one_mul]
        rw [hinv_TP, hTP_eq n]
        simp only [Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_sigma,
          Fin.sum_univ_one, Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul,
          Complex.natCast_re, N_t, Matrix.cons_val_zero]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    obtain ⟨h1, h2⟩ := eq_mcrDelta_of_isMcrFixedPoint (hB_psd n)
      (fun k ↦ by
        rcases Fin.eq_zero k with rfl; rw [hB_eq n]
        simp only [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, N_r]; positivity)
      (hT_psd n) (precodedCov_posSemidef (hC_psd n) (V n))
      (fun k ↦ by
        rcases Fin.eq_zero k with rfl; rw [hTP_eq n]
        simp only [Matrix.trace_one, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin,
          Complex.natCast_re, N_t, Matrix.cons_val_zero]; positivity)
      (fun k ↦ by rcases Fin.eq_zero k with rfl; simp [N_t])
      zero_lt_one hfp_φ
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨hreg, hrep_O, fun hlit_O ↦ ?_⟩
  have hdiff_O := hrep_O.sub hlit_O
  have hgap : ∀ n : ℕ,
      (expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) 1 -
        mcrDetEquivRateAt (B n) (T n) (C n) 1 (V n)) -
      (expectedMcrRateTerm (β n) (R n) (T n) (C n) (V n) 1 -
        detEquivRateLiteral (B n) (T n) (precodedCov (C n) (V n)) 1
          (mcrDelta (B n) (T n) (precodedCov (C n) (V n)) 1)
          (mcrDeltaTilde (B n) (T n) (precodedCov (C n) (V n)) 1)) = (n : ℝ) * φ ^ 2 := fun n ↦ by
    rw [mcrDetEquivRateAt_apply, detEquivRateRepaired_apply, detEquivRateLiteral_apply,
      (hdelta_eq n).1, (hdelta_eq n).2]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, N_t, Nat.cast_add, Nat.cast_one]; ring
  rw [Asymptotics.isBigO_iff] at hdiff_O
  obtain ⟨M, hM⟩ := hdiff_O
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hM
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (|M| / φ ^ 2) (N₀ : ℝ))
  let n : ℕ := max n₀ N₀
  have hbound : (n : ℝ) * φ ^ 2 ≤ |M| * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hb := hN₀ n (le_max_right _ _)
    rw [hgap n, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))
  have h1 : (n : ℝ) * φ ^ 2 ≤ |M| * 1 :=
    hbound.trans (mul_le_mul_of_nonneg_left
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))) (abs_nonneg M))
  have h2 : |M| < (n : ℝ) * φ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hφ_pos)).mp
    (((le_max_left _ _).trans_lt hn₀).trans_le (Nat.cast_le.mpr (le_max_left _ _)))
  linarith

/-- **Non-degenerate joint-hypothesis witness for `IsMcrAsymptoticRegime` (`K = 2`, `J = 2`)**:
Inhabits all standing hypotheses of `theorem_emi_approx` and
`theorem_mcr2_deterministic_equivalent` on a genuine multi-device (`K = 2`), multi-class (`J = 2`)
sequence with distinct transmit dimensions `N_t = ![n + 1, 2 * (n + 1)]`, distinct path losses
`β = ![1, 2]`, and distinct class covariances `Σ₁ = I`, `Σ₂ = 2 I` with class priors
`p = ![1/2, 1/2]`. -/
theorem exists_nondegenerate_mcrAsymptoticRegime :
    let N_r : ℕ → ℕ := fun n ↦ n + 1
    let N_t : ℕ → Fin 2 → ℕ := fun n ↦ ![n + 1, 2 * (n + 1)]
    let d : ℕ → Fin 2 → ℕ := fun n ↦ ![n + 1, 2 * (n + 1)]
    let β : ∀ _ : ℕ, Fin 2 → ℝ := fun _ ↦ ![1, 2]
    let R : ∀ n, Fin 2 → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ := fun _ _ ↦ 1
    let T : ∀ n k, Matrix (Fin (N_t n k)) (Fin (N_t n k)) ℂ := fun _ _ ↦ 1
    let V : ∀ n k, Matrix (Fin (N_t n k)) (Fin (d n k)) ℂ := fun _ _ ↦ 1
    let SigmaTot : ∀ n, Matrix (FeatIdx 2 (d n)) (FeatIdx 2 (d n)) ℂ := fun _ ↦ 1
    let SigmaCls : ∀ n, Fin 2 → Matrix (FeatIdx 2 (d n)) (FeatIdx 2 (d n)) ℂ :=
      fun _ ↦ ![1, (2 : ℂ) • 1]
    let B : ∀ n, Fin 2 → Matrix (Fin (N_r n)) (Fin (N_r n)) ℂ :=
      fun n k ↦ effectiveRxCorr (β n k) (R n k)
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let σsq : ℝ := 1
    IsMcrAsymptoticRegime N_r N_t d B T SigmaTot SigmaCls V ∧
      (∀ n k, 0 ≤ β n k) ∧ (∀ n k, (R n k).PosSemidef) ∧
      0 < σsq ∧ (∀ j, 0 ≤ p j) ∧ ∑ j : Fin 2, p j = 1 := by
  intro N_r N_t d β R T V SigmaTot SigmaCls B p σsq
  have hB0 : ∀ n, B n 0 = 1 := fun n ↦ by
    simp [B, β, R, effectiveRxCorr_def]
  have hB1 : ∀ n, B n 1 = (2 : ℂ) • 1 := fun n ↦ by
    ext i j; simp [B, β, R, effectiveRxCorr_def, Complex.real_smul]
  have hPTot : ∀ n, precodedCov (SigmaTot n) (V n) = 1 := fun n ↦
    counterexample_precodedCov_one (N_t n)
  have hPCls0 : ∀ n, precodedCov (SigmaCls n 0) (V n) = 1 := fun n ↦
    counterexample_precodedCov_one (N_t n)
  have hPCls1 : ∀ n, precodedCov (SigmaCls n 1) (V n) = (2 : ℂ) • 1 := fun n ↦ by
    dsimp only [SigmaCls, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [precodedCov_def, counterexample_blockDiagPrecoder_one, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
  have htr_block : ∀ n (k : Fin 2), (blockTxCorr (T n) k).trace.re = (N_t n k : ℝ) := fun n k ↦ by
    have htr : (blockTxCorr (T n) k).trace = (T n k).trace := by
      rw [blockTxCorr_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        selectionMatrix_mul_conjTranspose_self, Matrix.one_mul]
    rw [htr]; dsimp only [T]
    rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have h2_norm : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
      ‖((2 : ℂ) • (1 : Matrix ι ι ℂ))‖ ≤ (2 : ℝ) := fun {ι} _ _ ↦ by
    rw [norm_smul, Complex.norm_ofNat]
    calc (2 : ℝ) * ‖(1 : Matrix ι ι ℂ)‖ ≤ 2 * 1 :=
          mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by norm_num)
      _ = 2 := mul_one 2
  have h2_nonneg : (0 : ℂ) ≤ (2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2)
  have hB_psd : ∀ n k, (B n k).PosSemidef := fun n k ↦ by
    match k with
    | 0 => rw [hB0 n]; exact Matrix.PosDef.one.posSemidef
    | 1 => rw [hB1 n]; exact Matrix.PosDef.one.posSemidef.smul h2_nonneg
  have hT_psd : ∀ n k, (T n k).PosSemidef := fun _ _ ↦ Matrix.PosDef.one.posSemidef
  have hST_psd : ∀ n, (SigmaTot n).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
  have hSC_psd : ∀ n j, (SigmaCls n j).PosSemidef := fun n j ↦ by
    match j with
    | 0 => exact Matrix.PosDef.one.posSemidef
    | 1 =>
      dsimp only [SigmaCls, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact Matrix.PosDef.one.posSemidef.smul h2_nonneg
  have hreg : IsMcrAsymptoticRegime N_r N_t d B T SigmaTot SigmaCls V := by
    rw [isMcrAsymptoticRegime_iff]
    refine ⟨Filter.tendsto_add_atTop_nat 1, ?_, ?_, ?_, ?_, ?_,
      hB_psd, hT_psd, hST_psd, hSC_psd⟩
    · intro k
      match k with
      | 0 =>
        have hconst : (fun n ↦ ENNReal.ofReal ((N_t n 0 : ℝ) / (N_r n : ℝ))) = fun _ ↦ 1 := by
          ext n; simp only [N_t, N_r, Matrix.cons_val_zero]
          rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.ofReal_one]
        rw [hconst]; exact ⟨by simp, by simp⟩
      | 1 =>
        have hconst : (fun n ↦ ENNReal.ofReal ((N_t n 1 : ℝ) / (N_r n : ℝ))) = fun _ ↦ 2 := by
          ext n
          have hnt1 : (N_t n 1 : ℝ) = 2 * (N_r n : ℝ) := by
            simp only [N_t, N_r, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul,
              Nat.cast_ofNat]
          rw [hnt1, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
            ENNReal.ofReal_ofNat]
        rw [hconst]; exact ⟨by simp, by simp⟩
    · refine limsup_lt_top_of_eventually_le (C := 2) (Eventually.of_forall fun n ↦ ?_)
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      match k with
      | 0 =>
        exact max_le
          (ENNReal.ofReal_le_ofReal
            (by rw [hB0 n]; exact Matrix.l2_opNorm_one_le.trans (by norm_num)))
          (ENNReal.ofReal_le_ofReal (Matrix.l2_opNorm_one_le.trans (by norm_num)))
      | 1 =>
        exact max_le
          (ENNReal.ofReal_le_ofReal (by rw [hB1 n]; exact h2_norm))
          (ENNReal.ofReal_le_ofReal (Matrix.l2_opNorm_one_le.trans (by norm_num)))
    · refine limsup_lt_top_of_eventually_le (C := 2) (Eventually.of_forall fun n ↦ ?_)
      refine max_le
        (ENNReal.ofReal_le_ofReal
          (by rw [hPTot n]; exact Matrix.l2_opNorm_one_le.trans (by norm_num)))
        (Finset.sup_le fun j _ ↦ ?_)
      match j with
      | 0 =>
        exact ENNReal.ofReal_le_ofReal
          (by rw [hPCls0 n]; exact Matrix.l2_opNorm_one_le.trans (by norm_num))
      | 1 => exact ENNReal.ofReal_le_ofReal (by rw [hPCls1 n]; exact h2_norm)
    · refine liminf_pos_of_eventually_gt zero_lt_one (Eventually.of_forall fun n ↦ ?_)
      refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
      match k with
      | 0 =>
        rw [hB0 n, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re,
          div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.ofReal_one]
      | 1 =>
        rw [hB1 n, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.natCast_re,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    · refine liminf_pos_of_eventually_gt zero_lt_one (Eventually.of_forall fun n ↦ ?_)
      have hratio_ge : ∀ k : Fin 2, (1 : ℝ) ≤ (N_t n k : ℝ) / (N_r n : ℝ) := fun k ↦ by
        match k with
        | 0 =>
          simp only [N_t, N_r, Matrix.cons_val_zero]
          rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
        | 1 =>
          have hnt1 : (N_t n 1 : ℝ) = 2 * (N_r n : ℝ) := by
            simp only [N_t, N_r, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul,
              Nat.cast_ofNat]
          rw [hnt1, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
          norm_num
      refine le_min ?_ ?_
      · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        rw [hPTot n, Matrix.mul_one, htr_block n k]
        exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hratio_ge k))
      · refine Finset.le_inf fun j _ ↦ Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
        match j with
        | 0 =>
          rw [hPCls0 n, Matrix.mul_one, htr_block n k]
          exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hratio_ge k))
        | 1 =>
          rw [hPCls1 n, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, htr_block n k]
          have h2ge : (1 : ℝ) ≤ 2 * (N_t n k : ℝ) / (N_r n : ℝ) := by
            rw [mul_div_assoc]; linarith [hratio_ge k]
          exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h2ge)
  refine ⟨hreg, fun _ k ↦ by match k with | 0 => norm_num [β] | 1 => norm_num [β],
    fun _ _ ↦ Matrix.PosDef.one.posSemidef, zero_lt_one,
    fun j ↦ by match j with | 0 => norm_num [p] | 1 => norm_num [p],
    by simp [p, Fin.sum_univ_two]; norm_num⟩

end

end Papers.arxiv_2607_17877

end
