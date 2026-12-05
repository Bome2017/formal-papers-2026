module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.LogConvexMinorant
public import Papers.arxiv_2607_28112.UltradiffDefs

import Mathlib.Analysis.Convex.Slope

/-!
# Associated Weight Functions of Log-Convex Sequences and BMT Weight Matrices

Formalizes `Lemma \ref{assoweightomega0}` (showing `ω_m ∈ 𝒲₀` for `m ∈ ℒ𝒞` and characterizing
`(ω₆)` for `ω_m` via moderate growth `(mg)` of `m`) and all structural properties `(i)`–`(vi)` of
the associated BMT weight matrix `W^{(ℓ)}_p = exp((1/ℓ) φ*_ω(ℓ p))` (`bmtMatrixWeight ω`),
together with the recovery identity `W^{(1)} = m` for `m ∈ ℒ𝒞`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_28112.hasOmega0_assocFun1D`, `hasOmega3_assocFun1D`,
  `hasOmega4_assocFun1D`, `isBMTWeight_assocFun1D`,
  `hasOmega6_assocFun1D_iff_hasModGrowth1D`: `Lemma \ref{assoweightomega0}`.
- `Papers.arxiv_2607_28112.bmtMatrixWeight_zero`, `bmtMatrixWeight_one_le`,
  `bmtMatrixWeight_mono_param`, `isWeightMatrix1D_bmtMatrixWeight`,
  `stepQuot_bmtMatrixWeight_mono_param`, `isLogConvex1D_bmtMatrixWeight`,
  `isNormalized1D_bmtMatrixWeight`, `isWeightSeq1D_bmtMatrixWeight`,
  `isLCSeq_bmtMatrixWeight`, `isStdLCMatrix_bmtMatrixWeight`: Section 2.5 `(i)`.
- `Papers.arxiv_2607_28112.bmtMatrixWeight_add_le`, `hasMixedModGrowth1D_bmtMatrixWeight`,
  `hasMatrixRoumieuMG1D_bmtMatrixWeight`, `hasMatrixBeurlingMG1D_bmtMatrixWeight`: Section 2.5
  `(ii)` (`\eqref{newmoderategrowth}`).
- `Papers.arxiv_2607_28112.bmtConjugate_add_mul_log_two_le`, `bmtMatrixWeight_newExpAbsorb`,
  `hasMatrixRoumieuL1D_bmtMatrixWeight`, `hasMatrixBeurlingL1D_bmtMatrixWeight`: Section 2.5
  `(iv)` (`\eqref{newexpabsorb}`).
- `Papers.arxiv_2607_28112.bmtMatrixWeight_assocFun1D_le`,
  `le_bmtMatrixWeight_assocFun1D_add`, `weightFunEquiv_bmtMatrixWeight_assocFun1D`: Section 2.5
  `(v)` (`\eqref{goodequivalenceclassic}`).
- `Papers.arxiv_2607_28112.isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff`: Section 2.5 `(vi)`.
- `Papers.arxiv_2607_28112.hasOmega6_bmtMatrixWeight_iff_forall_hasModGrowth1D`,
  `hasOmega6_bmtMatrixWeight_iff_exists_hasModGrowth1D`,
  `hasOmega6_bmtMatrixWeight_iff_isConstantMatrix1D`: Section 2.5 `(iii)`.
- `Papers.arxiv_2607_28112.bmtMatrixWeight_assocFun1D_one`: recovery identity `W^{(1)} = m`.

## Source correspondence & errata

- `Convolvedweights.tex`:
  - Section 2.5 (`Lemma \ref{assoweightomega0}`, `(i)`–`(vi)` including
    `\eqref{newmoderategrowth}`, `\eqref{newexpabsorb}`, `\eqref{goodequivalenceclassic}`, and
    recovery `M = M^{(1)}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Set
open scoped Topology

/-! ### Associated Weight Function of a Sequence in `ℒ𝒞` (`Lemma \ref{assoweightomega0}`) -/

private lemma isLCSeq_one_le {m : ℕ → ℝ} (hlc : IsLCSeq m) (p : ℕ) : 1 ≤ m p := by
  have hm_lc := (isLCSeq_iff.mp hlc).1
  have hm_norm := (isNormalized1D_iff.mp (isLCSeq_iff.mp hlc).2.1)
  have hm_pos := (isWeightSeq1D_iff.mp (isLCSeq_iff.mp hlc).2.2).1
  have hm0_pos : 0 < m 0 := isPosSeq1D_iff.mp hm_pos 0
  have h1 : (1 : ℝ) ≤ stepQuot m 1 := by
    rw [stepQuot_succ, one_le_div hm0_pos]; exact hm_norm.2
  have hprod : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 p, stepQuot m i := by
    refine (Finset.prod_eq_one (s := Finset.Icc 1 p) (f := fun _ : ℕ ↦ (1 : ℝ))
      fun _ _ ↦ rfl).symm.trans_le ?_
    exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i hi ↦
      h1.trans ((isLogConvex1D_iff_monotoneOn_stepQuot.mp hm_lc).2
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).1)
  rw [← div_zero_eq_prod_stepQuot hm_pos p, hm_norm.1, div_one] at hprod
  exact hprod

/-- For `m ∈ ℒ𝒞`, the associated weight function `assocFun1D m` satisfies `(ω₀)`. -/
theorem hasOmega0_assocFun1D {m : ℕ → ℝ} (hlc : IsLCSeq m) : HasOmega0 (assocFun1D m) := by
  have hm_norm := (isNormalized1D_iff.mp (isLCSeq_iff.mp hlc).2.1)
  have hm_w := (isLCSeq_iff.mp hlc).2.2
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm_w).1
  refine hasOmega0_iff.mpr ⟨fun t _ ↦ assocFun1D_nonneg m t,
    assocFun1D_continuousOn_Ici hm_w, assocFun1D_monoOn_Ici hm_w, fun t ht ↦ ?_,
    assocFun1D_tendsto_atTop hm_w⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htp
  · exact assocFun1D_zero m
  · refine le_antisymm ?_ (assocFun1D_nonneg m t)
    rw [assocFun1D_eq_sSup hm_w htp.ne']
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hle1 : m 0 * |t| ^ p / m p ≤ 1 := by
      rw [hm_norm.1, one_mul, abs_of_pos htp, div_le_one (hm_pos p)]
      exact (pow_le_one₀ htp.le ht.2).trans (isLCSeq_one_le hlc p)
    exact Real.log_nonpos (div_nonneg (mul_nonneg (hm_pos 0).le (pow_nonneg (abs_nonneg t) p))
      (hm_pos p).le) hle1

/-- For every 1D weight sequence `m`, `assocFun1D m` satisfies `(ω₃)`. -/
theorem hasOmega3_assocFun1D {m : ℕ → ℝ} (hw : IsWeightSeq1D m) : HasOmega3 (assocFun1D m) := by
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  rw [hasOmega3_iff_forall_pos_eventually_le (assocFun1D_tendsto_atTop hw)]
  intro c hc
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / c)
  have hcp : 0 < c * (p : ℝ) - 1 := by
    have h1 : 1 < c * (p : ℝ) := (div_lt_iff₀' hc).mp hp
    linarith
  have hev := (Real.tendsto_log_atTop.const_mul_atTop hcp).eventually_ge_atTop
    (-(c * Real.log (m 0 / m p)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with t ht hlog
  have hterm : (p : ℝ) * Real.log t + Real.log (m 0 / m p) ≤ assocFun1D m t := by
    have hle := le_assocFun1D hw ht.ne' p
    rwa [abs_of_pos ht, mul_div_right_comm, mul_comm (m 0 / m p),
      Real.log_mul (pow_pos ht p).ne' (div_pos (hm_pos 0) (hm_pos p)).ne', Real.log_pow] at hle
  have hmul := mul_le_mul_of_nonneg_left hterm hc.le
  linarith

/-- For every 1D weight sequence `m`, `assocFun1D m` satisfies `(ω₄)`. -/
theorem hasOmega4_assocFun1D {m : ℕ → ℝ} (hw : IsWeightSeq1D m) : HasOmega4 (assocFun1D m) := by
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  have hterm : ∀ (p : ℕ) (u : ℝ),
      Real.log (m 0 * |Real.exp u| ^ p / m p) = (p : ℝ) * u + Real.log (m 0 / m p) := fun p u ↦ by
    rw [abs_of_pos (Real.exp_pos u), mul_div_right_comm, mul_comm (m 0 / m p),
      Real.log_mul (pow_pos (Real.exp_pos u) p).ne' (div_pos (hm_pos 0) (hm_pos p)).ne',
      Real.log_pow, Real.log_exp]
  refine hasOmega4_iff.mpr ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [assocFun1D_eq_sSup hw (Real.exp_pos _).ne']
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  dsimp only
  have h1 := le_assocFun1D hw (Real.exp_pos u).ne' p
  have h2 := le_assocFun1D hw (Real.exp_pos v).ne' p
  rw [hterm p (a * u + b * v)]
  rw [hterm p u] at h1
  rw [hterm p v] at h2
  have hid : (p : ℝ) * (a * u + b * v) + Real.log (m 0 / m p) =
      a * ((p : ℝ) * u + Real.log (m 0 / m p)) + b * ((p : ℝ) * v + Real.log (m 0 / m p)) := by
    calc (p : ℝ) * (a * u + b * v) + Real.log (m 0 / m p)
        = (p : ℝ) * (a * u + b * v) + (a + b) * Real.log (m 0 / m p) := by rw [hab, one_mul]
      _ = a * ((p : ℝ) * u + Real.log (m 0 / m p)) +
            b * ((p : ℝ) * v + Real.log (m 0 / m p)) := by ring
  rw [hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- `Lemma \ref{assoweightomega0}` (first part): if `m ∈ ℒ𝒞`, then `ω_m ∈ 𝒲₀`. -/
theorem isBMTWeight_assocFun1D {m : ℕ → ℝ} (hlc : IsLCSeq m) : IsBMTWeight (assocFun1D m) :=
  isBMTWeight_iff.mpr ⟨hasOmega0_assocFun1D hlc,
    hasOmega3_assocFun1D (isLCSeq_iff.mp hlc).2.2,
    hasOmega4_assocFun1D (isLCSeq_iff.mp hlc).2.2⟩

/-- `Lemma \ref{assoweightomega0}` (second part): for `m ∈ ℒ𝒞`, `ω_m` satisfies `(ω₆)` if and only
if `m` satisfies moderate growth `(mg)`. -/
theorem hasOmega6_assocFun1D_iff_hasModGrowth1D {m : ℕ → ℝ} (hlc : IsLCSeq m) :
    HasOmega6 (assocFun1D m) ↔ HasModGrowth1D m := by
  have hm_lc := (isLCSeq_iff.mp hlc).1
  have hm0 : m 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hlc).2.1).1
  have hm_w := (isLCSeq_iff.mp hlc).2.2
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm_w).1
  constructor
  · rintro h6
    rcases hasOmega6_iff.mp h6 with ⟨H, hH, hb⟩
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    refine hasModGrowth1D_iff.mpr ⟨max H (Real.exp H),
      le_trans hH (le_max_left _ _), fun p q ↦ ?_⟩
    rw [logConvex1D_eq_sSup hm_lc hm_w (p + q), hm0, one_mul]
    refine csSup_le ⟨1 ^ (p + q) / Real.exp (assocFun1D m 1), 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs_pos : 0 < s := mem_Ioi.mp hs
    let u : ℝ := s / H
    have hu_pos : 0 < u := div_pos hs_pos hH_pos
    have h6u : 2 * assocFun1D m u ≤ assocFun1D m s + H := by
      simpa [u, mul_div_cancel₀ s hH_pos.ne'] using hb u hu_pos.le
    have hexp_u : Real.exp (assocFun1D m u) * Real.exp (assocFun1D m u) ≤
        Real.exp H * Real.exp (assocFun1D m s) := by
      rw [← Real.exp_add, ← Real.exp_add, add_comm H, ← two_mul]
      exact Real.exp_le_exp.mpr h6u
    have hup : u ^ p / Real.exp (assocFun1D m u) ≤ m p := by
      have hlog := le_assocFun1D hm_w hu_pos.ne' p
      rw [hm0, one_mul, abs_of_pos hu_pos] at hlog
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos (pow_pos hu_pos p) (hm_pos p)), div_le_iff₀ (hm_pos p)] at hexp
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    have huq : u ^ q / Real.exp (assocFun1D m u) ≤ m q := by
      have hlog := le_assocFun1D hm_w hu_pos.ne' q
      rw [hm0, one_mul, abs_of_pos hu_pos] at hlog
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos (pow_pos hu_pos q) (hm_pos q)), div_le_iff₀ (hm_pos q)] at hexp
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hs_eq : s ^ (p + q) = H ^ (p + q) * (u ^ p * u ^ q) := by
      dsimp only [u]; rw [pow_add, div_pow, div_pow]; field_simp [hH_pos.ne']; rw [pow_add]
    have hstep1 : s ^ (p + q) / Real.exp (assocFun1D m s) ≤
        Real.exp H * H ^ (p + q) * (u ^ p / Real.exp (assocFun1D m u)) *
          (u ^ q / Real.exp (assocFun1D m u)) := by
      calc s ^ (p + q) / Real.exp (assocFun1D m s)
          = (H ^ (p + q) * (u ^ p * u ^ q)) / Real.exp (assocFun1D m s) := by rw [hs_eq]
        _ ≤ (Real.exp H * H ^ (p + q) * (u ^ p * u ^ q)) /
              (Real.exp (assocFun1D m u) * Real.exp (assocFun1D m u)) := by
            rw [div_le_div_iff₀ (Real.exp_pos _)
              (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
            have hmul := mul_le_mul_of_nonneg_left hexp_u
              (mul_nonneg (pow_nonneg hH_pos.le (p + q)) (mul_nonneg (pow_nonneg hu_pos.le p)
                (pow_nonneg hu_pos.le q)))
            exact hmul.trans_eq (by ring)
        _ = Real.exp H * H ^ (p + q) * (u ^ p / Real.exp (assocFun1D m u)) *
              (u ^ q / Real.exp (assocFun1D m u)) := by ring
    have hstep2 : Real.exp H * H ^ (p + q) * (u ^ p / Real.exp (assocFun1D m u)) *
        (u ^ q / Real.exp (assocFun1D m u)) ≤
        Real.exp H * H ^ (p + q) * m p * m q := by
      have h1 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ Real.exp H * H ^ (p + q))
      have h2 := mul_le_mul h1 huq (div_nonneg (pow_nonneg hu_pos.le q) (Real.exp_pos _).le)
        (mul_nonneg (by positivity : 0 ≤ Real.exp H * H ^ (p + q)) (hm_pos p).le)
      linarith
    have hC : Real.exp H * H ^ (p + q) ≤ (max H (Real.exp H)) ^ (p + q + 1) := by
      rw [pow_succ']
      exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hH_pos.le (le_max_left _ _) _)
        (pow_nonneg hH_pos.le _) (by positivity)
    exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (hm_pos p).le) (hm_pos q).le)
  · rintro hmg
    rcases hasModGrowth1D_iff.mp hmg with ⟨C, hC, hb⟩
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hlogC : Real.log C ≤ C := (Real.log_le_sub_one_of_pos hC_pos).trans (by linarith)
    refine hasOmega6_iff.mpr ⟨C, hC, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htp
    · rw [assocFun1D_zero, mul_zero, mul_zero, assocFun1D_zero]
      linarith [hC_pos]
    · have hpair : ∀ p q : ℕ, Real.log (m 0 * |t| ^ p / m p) +
          Real.log (m 0 * |t| ^ q / m q) ≤ assocFun1D m (C * t) + C := fun p q ↦ by
        have htp_pos : 0 < t ^ p / m p := div_pos (pow_pos htp p) (hm_pos p)
        have htq_pos : 0 < t ^ q / m q := div_pos (pow_pos htp q) (hm_pos q)
        have hct_pos : 0 < C * t := mul_pos hC_pos htp
        have hprod_le : (t ^ p / m p) * (t ^ q / m q) ≤
            C * (m 0 * |C * t| ^ (p + q) / m (p + q)) := by
          rw [hm0, one_mul, abs_of_pos hct_pos, div_mul_div_comm, mul_div_assoc',
            div_le_div_iff₀ (mul_pos (hm_pos p) (hm_pos q)) (hm_pos (p + q))]
          calc t ^ p * t ^ q * m (p + q)
              ≤ t ^ p * t ^ q * (C ^ (p + q + 1) * m p * m q) :=
                mul_le_mul_of_nonneg_left (hb p q) (by positivity)
            _ = C * (C * t) ^ (p + q) * (m p * m q) := by
                rw [mul_pow, pow_add, pow_succ']; ring
        have hlog := Real.log_le_log (mul_pos htp_pos htq_pos) hprod_le
        rw [Real.log_mul htp_pos.ne' htq_pos.ne',
          Real.log_mul hC_pos.ne' (div_pos (mul_pos (hm_pos 0)
            (pow_pos (abs_pos.mpr hct_pos.ne') (p + q))) (hm_pos (p + q))).ne'] at hlog
        have hle_ct := le_assocFun1D hm_w hct_pos.ne' (p + q)
        rw [hm0, one_mul, abs_of_pos hct_pos] at hlog hle_ct
        simp only [hm0, one_mul, abs_of_pos htp]
        linarith
      have hq : ∀ q : ℕ, Real.log (m 0 * |t| ^ q / m q) ≤
          assocFun1D m (C * t) + C - assocFun1D m t := fun q ↦ by
        have hp_sup : assocFun1D m t ≤
            assocFun1D m (C * t) + C - Real.log (m 0 * |t| ^ q / m q) := by
          rw [assocFun1D_eq_sSup hm_w htp.ne']
          refine csSup_le (range_nonempty _) ?_
          rintro _ ⟨p, rfl⟩
          dsimp only; linarith [hpair p q]
        linarith
      have hsup : assocFun1D m t ≤ assocFun1D m (C * t) + C - assocFun1D m t := by
        conv_lhs => rw [assocFun1D_eq_sSup hm_w htp.ne']
        refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨q, rfl⟩
        dsimp only; exact hq q
      linarith

/-! ### Associated Weight Matrix `bmtMatrixWeight ω`: Section 2.5 `(i)`–`(vi)` -/

private lemma convexOn_Ici_slope_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (f b₁ - f a₁) / (b₁ - a₁) ≤ (f b₂ - f a₂) / (b₂ - a₂) := by
  have hb₁ : 0 ≤ b₁ := ha₁.trans hab₁.le
  have hb₂ : 0 ≤ b₂ := ha₂.trans hab₂.le
  have h1 : (f b₁ - f a₁) / (b₁ - a₁) ≤ (f b₂ - f a₁) / (b₂ - a₁) :=
    hf.secant_mono ha₁ hb₁ hb₂ hab₁.ne' (hab₁.trans_le hb).ne' hb
  have h2 : (f a₁ - f b₂) / (a₁ - b₂) ≤ (f a₂ - f b₂) / (a₂ - b₂) :=
    hf.secant_mono hb₂ ha₁ ha₂ (hab₁.trans_le hb).ne hab₂.ne ha
  have heq1 : (f a₁ - f b₂) / (a₁ - b₂) = (f b₂ - f a₁) / (b₂ - a₁) := by
    rw [← neg_div_neg_eq]; ring_nf
  have heq2 : (f a₂ - f b₂) / (a₂ - b₂) = (f b₂ - f a₂) / (b₂ - a₂) := by
    rw [← neg_div_neg_eq]; ring_nf
  linarith

/-- `(i)` Normalization at index `0`: `bmtMatrixWeight ω ℓ 0 = 1`. -/
theorem bmtMatrixWeight_zero {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (ℓ : ℝ) :
    bmtMatrixWeight ω ℓ 0 = 1 := by
  simp [bmtMatrixWeight_apply, bmtConjugate_zero hω]

/-- `(i)` Lower bound `1 ≤ bmtMatrixWeight ω ℓ p` for `ℓ > 0`. -/
theorem bmtMatrixWeight_one_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : ℕ) : 1 ≤ bmtMatrixWeight ω ℓ p := by
  rw [bmtMatrixWeight_apply, Real.one_le_exp_iff]
  exact mul_nonneg (one_div_pos.mpr hℓ).le (bmtConjugate_nonneg hω _)

/-- `(i)` Parameter monotonicity: `bmtMatrixWeight ω ℓ₁ p ≤ bmtMatrixWeight ω ℓ₂ p` for
`0 < ℓ₁ ≤ ℓ₂`. -/
theorem bmtMatrixWeight_mono_param {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : 0 < ℓ₁) (hle : ℓ₁ ≤ ℓ₂) (p : ℕ) :
    bmtMatrixWeight ω ℓ₁ p ≤ bmtMatrixWeight ω ℓ₂ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [bmtMatrixWeight_zero hω, bmtMatrixWeight_zero hω]
  · have hℓ₂ : 0 < ℓ₂ := lt_of_lt_of_le hℓ₁ hle
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hdiv := monotoneOn_bmtConjugate_div hω (mul_pos hℓ₁ hp_pos) (mul_pos hℓ₂ hp_pos)
      (mul_le_mul_of_nonneg_right hle hp_pos.le)
    have hexp : (1 / ℓ₁) * bmtConjugate ω (ℓ₁ * p) ≤ (1 / ℓ₂) * bmtConjugate ω (ℓ₂ * p) := by
      have hmul := mul_le_mul_of_nonneg_left hdiv hp_pos.le
      rwa [show (p : ℝ) * (bmtConjugate ω (ℓ₁ * p) / (ℓ₁ * p)) =
          (1 / ℓ₁) * bmtConjugate ω (ℓ₁ * p) by field_simp [hℓ₁.ne', hp_pos.ne'],
        show (p : ℝ) * (bmtConjugate ω (ℓ₂ * p) / (ℓ₂ * p)) =
          (1 / ℓ₂) * bmtConjugate ω (ℓ₂ * p) by field_simp [hℓ₂.ne', hp_pos.ne']] at hmul
    simpa only [bmtMatrixWeight_apply] using Real.exp_le_exp.mpr hexp

/-- `(i)` `bmtMatrixWeight ω` is a 1D weight matrix (`IsWeightMatrix1D`). -/
theorem isWeightMatrix1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    IsWeightMatrix1D (bmtMatrixWeight ω) :=
  isWeightMatrix1D_iff.mpr ⟨fun ℓ _ ↦ isPosSeq1D_bmtMatrixWeight ω ℓ,
    fun _ _ hℓ₁ hle p ↦ bmtMatrixWeight_mono_param hω hℓ₁ hle p⟩

/-- `(i)` Quotient order relation `\eqref{quotientorderequ}`: `ϑ^{(ℓ₁)}_p ≤ ϑ^{(ℓ₂)}_p` for
`0 < ℓ₁ ≤ ℓ₂` and `p ≥ 1`. -/
theorem stepQuot_bmtMatrixWeight_mono_param {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ₁ ℓ₂ : ℝ}
    (hℓ₁ : 0 < ℓ₁) (hle : ℓ₁ ≤ ℓ₂) {p : ℕ} (hp : 1 ≤ p) :
    stepQuot (bmtMatrixWeight ω ℓ₁) p ≤ stepQuot (bmtMatrixWeight ω ℓ₂) p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hℓ₂ : 0 < ℓ₂ := lt_of_lt_of_le hℓ₁ hle
  have hslope := convexOn_Ici_slope_le (convexOn_bmtConjugate hω)
    (mul_nonneg hℓ₁.le (Nat.cast_nonneg k)) (mul_nonneg hℓ₂.le (Nat.cast_nonneg k))
    (by push_cast; linarith) (by push_cast; linarith)
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg k))
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (k + 1)))
  have hexp : (bmtConjugate ω (ℓ₁ * ↑(k + 1)) - bmtConjugate ω (ℓ₁ * ↑k)) / ℓ₁ ≤
      (bmtConjugate ω (ℓ₂ * ↑(k + 1)) - bmtConjugate ω (ℓ₂ * ↑k)) / ℓ₂ := by
    rwa [show ℓ₁ * ↑(k + 1) - ℓ₁ * ↑k = ℓ₁ by push_cast; ring,
      show ℓ₂ * ↑(k + 1) - ℓ₂ * ↑k = ℓ₂ by push_cast; ring] at hslope
  rw [stepQuot_succ, stepQuot_succ, bmtMatrixWeight_apply, bmtMatrixWeight_apply,
    bmtMatrixWeight_apply, bmtMatrixWeight_apply, ← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  convert hexp using 1 <;> ring

/-- `(i)` Every row `bmtMatrixWeight ω ℓ` (`ℓ > 0`) is 1D log-convex. -/
theorem isLogConvex1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsLogConvex1D (bmtMatrixWeight ω ℓ) := by
  refine isLogConvex1D_iff_monotoneOn_stepQuot.mpr
    ⟨isPosSeq1D_bmtMatrixWeight ω ℓ, fun a ha b _ hab ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by simp only [mem_Ici] at ha; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by simp only [mem_Ici] at ha; omega⟩
  have hjk : j ≤ k := by omega
  have hslope := convexOn_Ici_slope_le (convexOn_bmtConjugate hω)
    (mul_nonneg hℓ.le (Nat.cast_nonneg j)) (mul_nonneg hℓ.le (Nat.cast_nonneg k))
    (by push_cast; linarith) (by push_cast; linarith)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) hℓ.le)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add_right hjk 1)) hℓ.le)
  have hexp : (bmtConjugate ω (ℓ * ↑(j + 1)) - bmtConjugate ω (ℓ * ↑j)) / ℓ ≤
      (bmtConjugate ω (ℓ * ↑(k + 1)) - bmtConjugate ω (ℓ * ↑k)) / ℓ := by
    rwa [show ℓ * ↑(j + 1) - ℓ * ↑j = ℓ by push_cast; ring,
      show ℓ * ↑(k + 1) - ℓ * ↑k = ℓ by push_cast; ring] at hslope
  rw [stepQuot_succ, stepQuot_succ, bmtMatrixWeight_apply, bmtMatrixWeight_apply,
    bmtMatrixWeight_apply, bmtMatrixWeight_apply, ← Real.exp_sub, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  convert hexp using 1 <;> ring

/-- `(i)` Every row `bmtMatrixWeight ω ℓ` (`ℓ > 0`) is normalized (`1 = m₀ ≤ m₁`). -/
theorem isNormalized1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsNormalized1D (bmtMatrixWeight ω ℓ) :=
  isNormalized1D_iff.mpr ⟨bmtMatrixWeight_zero hω ℓ,
    (bmtMatrixWeight_zero hω ℓ).symm ▸ bmtMatrixWeight_one_le hω hℓ 1⟩

/-- `(i)` Every row `bmtMatrixWeight ω ℓ` (`ℓ > 0`) is a 1D weight sequence. -/
theorem isWeightSeq1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsWeightSeq1D (bmtMatrixWeight ω ℓ) := by
  refine isWeightSeq1D_iff.mpr ⟨isPosSeq1D_bmtMatrixWeight ω ℓ, ?_⟩
  have hgt : Tendsto (fun x : ℝ ↦ x / bmtConjugate ω x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_bmtConjugate hω, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_bmtConjugate_atTop hω).eventually_gt_atTop 0] with x hx hcx
    exact div_pos hx hcx
  have hdiv_top : Tendsto (fun x : ℝ ↦ bmtConjugate ω x / x) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hgt).congr fun x ↦ ?_
    simp [Function.comp_apply, inv_div]
  have hmul_top : Tendsto (fun p : ℕ ↦ ℓ * (p : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hℓ
  have hexp_top : Tendsto (fun p : ℕ ↦ Real.exp (bmtConjugate ω (ℓ * p) / (ℓ * p))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hdiv_top.comp hmul_top)
  refine hexp_top.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bmtMatrixWeight_apply, ← Real.exp_mul]
  congr 1; field_simp [hℓ.ne', hp0]

/-- `(i)` Every row `bmtMatrixWeight ω ℓ` (`ℓ > 0`) belongs to `ℒ𝒞`. -/
theorem isLCSeq_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsLCSeq (bmtMatrixWeight ω ℓ) :=
  isLCSeq_iff.mpr ⟨isLogConvex1D_bmtMatrixWeight hω hℓ,
    isNormalized1D_bmtMatrixWeight hω hℓ, isWeightSeq1D_bmtMatrixWeight hω hℓ⟩

/-- `(i)` `bmtMatrixWeight ω` is a standard log-convex weight matrix (`IsStdLCMatrix`). -/
theorem isStdLCMatrix_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    IsStdLCMatrix (bmtMatrixWeight ω) :=
  isStdLCMatrix_iff.mpr ⟨isWeightMatrix1D_bmtMatrixWeight hω,
    fun _ hℓ ↦ isLCSeq_bmtMatrixWeight hω hℓ⟩

/-- `(ii)` `\eqref{newmoderategrowth}`: `W^{(ℓ)}_{p+q} ≤ W^{(2ℓ)}_p W^{(2ℓ)}_q` for `ℓ > 0`. -/
theorem bmtMatrixWeight_add_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p q : ℕ) :
    bmtMatrixWeight ω ℓ (p + q) ≤ bmtMatrixWeight ω (2 * ℓ) p * bmtMatrixWeight ω (2 * ℓ) q := by
  have hconv := (convexOn_bmtConjugate hω).2 (x := 2 * ℓ * p) (y := 2 * ℓ * q)
    (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 / 2 : ℝ) * (2 * ℓ * p) + (1 / 2 : ℝ) * (2 * ℓ * q) = ℓ * ↑(p + q) := by
    push_cast; ring
  rw [hmid] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (one_div_pos.mpr hℓ).le
  rw [bmtMatrixWeight_apply, bmtMatrixWeight_apply, bmtMatrixWeight_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (hmul.trans_eq ?_)
  ring

/-- `(ii)` Mixed moderate growth `(W^{(ℓ)}, W^{(2ℓ)})_{mg}` for `ℓ > 0`. -/
theorem hasMixedModGrowth1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    HasMixedModGrowth1D (bmtMatrixWeight ω ℓ) (bmtMatrixWeight ω (2 * ℓ)) :=
  hasMixedModGrowth1D_iff.mpr ⟨1, le_rfl, fun p q ↦ by
    simpa only [one_pow, one_mul] using bmtMatrixWeight_add_le hω hℓ p q⟩

/-- `(ii)` `bmtMatrixWeight ω` satisfies Roumieu moderate growth `(W_{\{mg\}})`. -/
theorem hasMatrixRoumieuMG1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    HasMatrixRoumieuMG1D (bmtMatrixWeight ω) :=
  hasMatrixRoumieuMG1D_iff.mpr fun ι hι ↦
    ⟨2 * ι, mul_pos zero_lt_two hι, hasMixedModGrowth1D_bmtMatrixWeight hω hι⟩

/-- `(ii)` `bmtMatrixWeight ω` satisfies Beurling moderate growth `(W_{(mg)})`. -/
theorem hasMatrixBeurlingMG1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    HasMatrixBeurlingMG1D (bmtMatrixWeight ω) :=
  hasMatrixBeurlingMG1D_iff.mpr fun ι hι ↦ ⟨ι / 2, half_pos hι, by
    simpa [mul_div_cancel₀ ι two_ne_zero] using
      hasMixedModGrowth1D_bmtMatrixWeight hω (half_pos hι)⟩

/-- `(iv)` Conjugate absorption inequality under `(ω₁)`. -/
theorem bmtConjugate_add_mul_log_two_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {L : ℝ} (hL : 1 ≤ L)
    (hb : ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L) {x : ℝ} (hx : 0 ≤ x) :
    bmtConjugate ω x + x * Real.log 2 ≤ (1 / L) * bmtConjugate ω (L * x) + 1 := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsup : bmtConjugate ω x ≤ (1 / L) * bmtConjugate ω (L * x) + 1 - x * Real.log 2 := by
    rw [bmtConjugate_eq_sSup_univ hω hx]
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    dsimp only
    let z : ℝ := y + Real.log 2
    by_cases hz : 0 ≤ z
    · have h2 : expPullback ω z ≤ L * expPullback ω y + L := by
        rw [expPullback_apply, expPullback_apply, show Real.exp z = 2 * Real.exp y by
          dsimp only [z]; rw [Real.exp_add, Real.exp_log zero_lt_two, mul_comm]]
        exact hb (Real.exp y) (Real.exp_pos y).le
      have hconj := le_bmtConjugate hω (L * x) hz
      have h1 : (1 / L) * ((L * x) * z - expPullback ω z) ≤ (1 / L) * bmtConjugate ω (L * x) :=
        mul_le_mul_of_nonneg_left hconj (one_div_pos.mpr hL_pos).le
      have h_exp : -expPullback ω y ≤ -(1 / L) * expPullback ω z + 1 := by
        have hm := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hL_pos).le
        rw [mul_add, ← mul_assoc, one_div_mul_cancel hL_pos.ne', one_mul] at hm
        linarith
      have hmul_L : (1 / L) * ((L * x) * z - expPullback ω z) =
          x * z - (1 / L) * expPullback ω z := by
        field_simp [hL_pos.ne']
      rw [hmul_L] at h1
      dsimp only [z] at h1 h_exp
      linarith
    · push Not at hz
      have hxz : x * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hz.le
      have hexp : 0 ≤ expPullback ω y := expPullback_nonneg hω.hasOmega0 y
      have hconj_nn : 0 ≤ (1 / L) * bmtConjugate ω (L * x) :=
        mul_nonneg (one_div_pos.mpr hL_pos).le (bmtConjugate_nonneg hω (L * x))
      dsimp only [z] at hxz
      linarith
  linarith

private lemma bmtMatrixWeight_two_pow_absorb {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {L : ℝ}
    (hL : 1 ≤ L) (hb : ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L) (k : ℕ) :
    ∀ ℓ > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ p : ℕ,
      ((2 : ℝ) ^ k) ^ p * bmtMatrixWeight ω ℓ p ≤ D * bmtMatrixWeight ω (L ^ k * ℓ) p := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hstep : ∀ ℓ > (0 : ℝ), ∀ p : ℕ,
      (2 : ℝ) ^ p * bmtMatrixWeight ω ℓ p ≤ Real.exp (1 / ℓ) * bmtMatrixWeight ω (L * ℓ) p := by
    intro ℓ hℓ p
    have hx := bmtConjugate_add_mul_log_two_le hω hL hb
      (mul_nonneg hℓ.le (Nat.cast_nonneg p))
    have hmul := mul_le_mul_of_nonneg_left hx (one_div_pos.mpr hℓ).le
    have hexp_lhs : (2 : ℝ) ^ p * bmtMatrixWeight ω ℓ p =
        Real.exp ((1 / ℓ) * (bmtConjugate ω (ℓ * p) + ℓ * p * Real.log 2)) := by
      rw [bmtMatrixWeight_apply, show (2 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two], ← Real.exp_add]
      congr 1; field_simp [hℓ.ne']; ring
    have hexp_rhs : Real.exp (1 / ℓ) * bmtMatrixWeight ω (L * ℓ) p =
        Real.exp ((1 / ℓ) * ((1 / L) * bmtConjugate ω (L * (ℓ * p)) + 1)) := by
      rw [bmtMatrixWeight_apply, ← Real.exp_add]
      congr 1; field_simp [hℓ.ne', hL_pos.ne']; ring
    rw [hexp_lhs, hexp_rhs]
    exact Real.exp_le_exp.mpr hmul
  induction k with
  | zero => intro ℓ _; refine ⟨1, le_rfl, fun p ↦ by simp⟩
  | succ k ih =>
    intro ℓ hℓ
    obtain ⟨D₀, hD₀, hbound⟩ := ih ℓ hℓ
    refine ⟨D₀ * Real.exp (1 / (L ^ k * ℓ)),
      one_le_mul_of_one_le_of_one_le hD₀ (Real.one_le_exp (by positivity)), fun p ↦ ?_⟩
    have hLkℓ : 0 < L ^ k * ℓ := mul_pos (pow_pos hL_pos k) hℓ
    have h2 : ((2 : ℝ) ^ (k + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p := by
      rw [pow_succ', mul_pow]
    calc ((2 : ℝ) ^ (k + 1)) ^ p * bmtMatrixWeight ω ℓ p
        = (2 : ℝ) ^ p * (((2 : ℝ) ^ k) ^ p * bmtMatrixWeight ω ℓ p) := by rw [h2, mul_assoc]
      _ ≤ (2 : ℝ) ^ p * (D₀ * bmtMatrixWeight ω (L ^ k * ℓ) p) :=
          mul_le_mul_of_nonneg_left (hbound p) (by positivity)
      _ = D₀ * ((2 : ℝ) ^ p * bmtMatrixWeight ω (L ^ k * ℓ) p) := by ring
      _ ≤ D₀ * (Real.exp (1 / (L ^ k * ℓ)) * bmtMatrixWeight ω (L * (L ^ k * ℓ)) p) :=
          mul_le_mul_of_nonneg_left (hstep (L ^ k * ℓ) hLkℓ p) (by positivity)
      _ = D₀ * Real.exp (1 / (L ^ k * ℓ)) * bmtMatrixWeight ω (L ^ (k + 1) * ℓ) p := by
          rw [pow_succ', mul_assoc L (L ^ k) ℓ]; ring

/-- `(iv)` `\eqref{newexpabsorb}`: uniform parameter-shift exponential absorption under `(ω₁)`. -/
theorem bmtMatrixWeight_newExpAbsorb {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (hω1 : HasOmega1 ω) :
    ∀ h ≥ (1 : ℝ), ∃ d ≥ (1 : ℝ), ∀ ℓ > (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ p : ℕ,
      h ^ p * bmtMatrixWeight ω ℓ p ≤ D * bmtMatrixWeight ω (d * ℓ) p := by
  rcases hasOmega1_iff.mp hω1 with ⟨L, hL, hb⟩
  intro h hh
  obtain ⟨k, hk0⟩ := exists_nat_gt h
  have hk : h ≤ (2 : ℝ) ^ k :=
    hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  refine ⟨L ^ k, one_le_pow₀ hL, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨D, hD, hbound⟩ := bmtMatrixWeight_two_pow_absorb hω hL hb k ℓ hℓ
  refine ⟨D, hD, fun p ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hk p)
    (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω ℓ) p).le).trans (hbound p)

/-- `(iv)` Under `(ω₁)`, `bmtMatrixWeight ω` satisfies `(W_{\{L\}})`. -/
theorem hasMatrixRoumieuL1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hω1 : HasOmega1 ω) : HasMatrixRoumieuL1D (bmtMatrixWeight ω) := by
  rw [hasMatrixRoumieuL1D_iff]
  intro ι hι h hh
  obtain ⟨d, hd, hstep⟩ := bmtMatrixWeight_newExpAbsorb hω hω1 (max h 1) (le_max_right _ _)
  obtain ⟨D, hD, hb⟩ := hstep ι hι
  refine ⟨d * ι, mul_pos (by linarith) hι, D, by linarith, fun p ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (le_max_left _ _) p)
    (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω ι) p).le).trans (hb p)

/-- `(iv)` Under `(ω₁)`, `bmtMatrixWeight ω` satisfies `(W_{(L)})`. -/
theorem hasMatrixBeurlingL1D_bmtMatrixWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    (hω1 : HasOmega1 ω) : HasMatrixBeurlingL1D (bmtMatrixWeight ω) := by
  rw [hasMatrixBeurlingL1D_iff]
  intro ι hι h hh
  obtain ⟨d, hd, hstep⟩ := bmtMatrixWeight_newExpAbsorb hω hω1 (max h 1) (le_max_right _ _)
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  obtain ⟨D, hD, hb⟩ := hstep (ι / d) (div_pos hι hd_pos)
  refine ⟨ι / d, div_pos hι hd_pos, D, by linarith, fun p ↦ ?_⟩
  rw [mul_div_cancel₀ ι hd_pos.ne'] at hb
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (le_max_left _ _) p)
    (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω (ι / d)) p).le).trans (hb p)

/-- `(v)` First bound in `\eqref{goodequivalenceclassic}`: `ℓ * ω_{W^{(ℓ)}}(t) ≤ ω(t)` for
`t ≥ 0`. -/
theorem bmtMatrixWeight_assocFun1D_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {t : ℝ} (ht : 0 ≤ t) : ℓ * assocFun1D (bmtMatrixWeight ω ℓ) t ≤ ω t := by
  by_cases ht1 : t ≤ 1
  · have h0 := (hasOmega0_assocFun1D (isLCSeq_bmtMatrixWeight hω hℓ)).eq_zero_of_mem_Icc ⟨ht, ht1⟩
    rw [h0, mul_zero]; exact hω.hasOmega0.nonneg ht
  · push Not at ht1
    have htp : 0 < t := lt_trans zero_lt_one ht1
    have hw := isWeightSeq1D_bmtMatrixWeight hω hℓ
    have hsup : assocFun1D (bmtMatrixWeight ω ℓ) t ≤ (1 / ℓ) * ω t := by
      rw [assocFun1D_eq_sSup hw htp.ne']
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hconj := le_bmtConjugate hω (ℓ * p) (Real.log_nonneg ht1.le)
      rw [expPullback_apply, Real.exp_log htp] at hconj
      have hmul := mul_le_mul_of_nonneg_left hconj (one_div_pos.mpr hℓ).le
      have hterm : Real.log (bmtMatrixWeight ω ℓ 0 * |t| ^ p / bmtMatrixWeight ω ℓ p) =
          (p : ℝ) * Real.log t - (1 / ℓ) * bmtConjugate ω (ℓ * p) := by
        rw [bmtMatrixWeight_zero hω, one_mul, abs_of_pos htp, bmtMatrixWeight_apply,
          Real.log_div (pow_pos htp p).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      rw [hterm]
      have h1 : (1 / ℓ) * (ℓ * (p : ℝ) * Real.log t - ω t) =
          (p : ℝ) * Real.log t - (1 / ℓ) * ω t := by
        field_simp [hℓ.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsup hℓ.le
    rwa [← mul_assoc, mul_one_div_cancel hℓ.ne', one_mul] at hmul

/-- `(v)` Second bound in `\eqref{goodequivalenceclassic}`: `∃ D > 0, ∀ t ≥ 0,
ω(t) ≤ 2 ℓ ω_{W^{(ℓ)}}(t) + D`. -/
theorem le_bmtMatrixWeight_assocFun1D_add {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ D > (0 : ℝ), ∀ t ≥ (0 : ℝ), ω t ≤ 2 * ℓ * assocFun1D (bmtMatrixWeight ω ℓ) t + D := by
  have hlc := isLCSeq_bmtMatrixWeight hω hℓ
  have hw := (isLCSeq_iff.mp hlc).2.2
  have hbound1 :
      ∀ t ≥ (1 : ℝ), ω t ≤ ℓ * assocFun1D (bmtMatrixWeight ω ℓ) t + ℓ * Real.log t := by
    intro t ht1
    have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hy : 0 ≤ Real.log t := Real.log_nonneg ht1
    conv_lhs =>
      rw [← Real.exp_log htp, ← expPullback_apply ω (Real.log t),
        ← bmtConjugate_biconjugate hω hy]
    refine csSup_le ⟨0 * Real.log t - bmtConjugate ω 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    let p : ℕ := ⌊x / ℓ⌋₊
    have hpl : ℓ * p ≤ x := (le_div_iff₀' hℓ).mp (Nat.floor_le (div_nonneg hx hℓ.le))
    have hpu : x < ℓ * (p + 1) := (div_lt_iff₀' hℓ).mp (Nat.lt_floor_add_one (x / ℓ))
    have hconj : bmtConjugate ω (ℓ * p) ≤ bmtConjugate ω x :=
      monotoneOn_bmtConjugate hω (mem_Ici.mpr (mul_nonneg hℓ.le (Nat.cast_nonneg p)))
        (mem_Ici.mpr hx) hpl
    have hlog := le_assocFun1D hw htp.ne' p
    have hterm : Real.log (bmtMatrixWeight ω ℓ 0 * |t| ^ p / bmtMatrixWeight ω ℓ p) =
        (p : ℝ) * Real.log t - (1 / ℓ) * bmtConjugate ω (ℓ * p) := by
      rw [bmtMatrixWeight_zero hω, one_mul, abs_of_pos htp, bmtMatrixWeight_apply,
        Real.log_div (pow_pos htp p).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    rw [hterm] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hℓ.le
    rw [mul_sub, ← mul_assoc ℓ (1 / ℓ), mul_one_div_cancel hℓ.ne', one_mul] at hmul
    nlinarith [mul_le_mul_of_nonneg_right hpu.le hy]
  have h3 := (hasOmega3_iff_forall_pos_eventually_le (assocFun1D_tendsto_atTop hw)).mp
    (hasOmega3_assocFun1D hw) 1 zero_lt_one
  rcases eventually_atTop.mp h3 with ⟨T, hT⟩
  let T₀ : ℝ := max T 1
  refine ⟨max 1 (ω T₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  by_cases htT : T₀ ≤ t
  · have h1 : 1 ≤ t := le_trans (le_max_right T 1) htT
    have hlog : Real.log t ≤ assocFun1D (bmtMatrixWeight ω ℓ) t := by
      simpa using hT t (le_trans (le_max_left T 1) htT)
    have hb1 := hbound1 t h1
    nlinarith [mul_le_mul_of_nonneg_left hlog hℓ.le, le_max_left (1 : ℝ) (ω T₀)]
  · push Not at htT
    have hmono := hω.hasOmega0.monotoneOn (mem_Ici.mpr ht)
      (mem_Ici.mpr (le_trans zero_le_one (le_max_right T 1))) htT.le
    have hnn := assocFun1D_nonneg (bmtMatrixWeight ω ℓ) t
    nlinarith [le_max_right (1 : ℝ) (ω T₀)]

/-- `(v)` Weight function equivalence `ω ∼ ω_{W^{(ℓ)}}` for every `ℓ > 0`. -/
theorem weightFunEquiv_bmtMatrixWeight_assocFun1D {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : WeightFunEquiv ω (assocFun1D (bmtMatrixWeight ω ℓ)) := by
  have hw := isWeightSeq1D_bmtMatrixWeight hω hℓ
  refine weightFunEquiv_iff.mpr ⟨weightFunLe_iff.mpr ⟨max 1 (1 / ℓ), le_max_left _ _,
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_⟩, ?_⟩
  · have hle := (le_div_iff₀' hℓ).mpr (bmtMatrixWeight_assocFun1D_le hω hℓ ht)
    rw [div_eq_inv_mul, ← one_div] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hω.hasOmega0.nonneg ht))
  · rw [weightFunLe_iff_forall_nonneg (fun t _ ↦ assocFun1D_nonneg _ t)
      (assocFun1D_tendsto_atTop hw) hω.hasOmega0.monotoneOn]
    obtain ⟨D, _, hD⟩ := le_bmtMatrixWeight_assocFun1D_add hω hℓ
    refine ⟨max 1 (max (2 * ℓ) D), le_max_left _ _, fun t ht ↦ ?_⟩
    exact (hD t ht).trans (add_le_add (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (assocFun1D_nonneg _ t))
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- `(vi)` `bmtMatrixWeight ω` is non-quasianalytic if and only if `ω` satisfies `(ω_{nq})`. -/
theorem isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    IsNonQuasianalyticMatrix1D (bmtMatrixWeight ω) ↔ HasOmegaNQ ω := by
  rw [isNonQuasianalyticMatrix1D_iff]
  refine ⟨fun ⟨_, hnq⟩ ↦ ?_, fun hnq ↦ ⟨isWeightMatrix1D_bmtMatrixWeight hω, fun ℓ hℓ ↦ ?_⟩⟩
  · have hnq1 := (isNonQuasianalytic1D_iff_hasOmegaNQ
      (isLogConvex1D_bmtMatrixWeight hω zero_lt_one)
      (isWeightSeq1D_bmtMatrixWeight hω zero_lt_one)).mp (hnq 1 zero_lt_one)
    exact (weightFunEquiv_bmtMatrixWeight_assocFun1D hω zero_lt_one).symm.hasOmegaNQ
      (fun t ht ↦ hω.hasOmega0.nonneg ht) hω.hasOmega0.monotoneOn hnq1
  · have hw := isWeightSeq1D_bmtMatrixWeight hω hℓ
    exact (isNonQuasianalytic1D_iff_hasOmegaNQ (isLogConvex1D_bmtMatrixWeight hω hℓ) hw).mpr
      ((weightFunEquiv_bmtMatrixWeight_assocFun1D hω hℓ).hasOmegaNQ
        (fun t _ ↦ assocFun1D_nonneg _ t) (assocFun1D_monoOn_Ici hw) hnq)

/-- `(iii)` `(ω₆)` holds for `ω` if and only if every row `bmtMatrixWeight ω ℓ` (`ℓ > 0`)
satisfies `(mg)`. -/
theorem hasOmega6_bmtMatrixWeight_iff_forall_hasModGrowth1D {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    HasOmega6 ω ↔ ∀ ℓ > (0 : ℝ), HasModGrowth1D (bmtMatrixWeight ω ℓ) := by
  refine ⟨fun h6 ℓ hℓ ↦ ?_, fun hforall ↦ ?_⟩
  · have hw := isWeightSeq1D_bmtMatrixWeight hω hℓ
    have h6_assoc : HasOmega6 (assocFun1D (bmtMatrixWeight ω ℓ)) :=
      (weightFunEquiv_bmtMatrixWeight_assocFun1D hω hℓ).hasOmega6
        (fun t ht ↦ hω.hasOmega0.nonneg ht) (fun t _ ↦ assocFun1D_nonneg _ t)
        (assocFun1D_monoOn_Ici hw) h6
    exact (hasOmega6_assocFun1D_iff_hasModGrowth1D (isLCSeq_bmtMatrixWeight hω hℓ)).mp h6_assoc
  · have h6_assoc := (hasOmega6_assocFun1D_iff_hasModGrowth1D
      (isLCSeq_bmtMatrixWeight hω zero_lt_one)).mpr (hforall 1 zero_lt_one)
    exact (weightFunEquiv_bmtMatrixWeight_assocFun1D hω zero_lt_one).symm.hasOmega6
      (fun t _ ↦ assocFun1D_nonneg _ t) (fun t ht ↦ hω.hasOmega0.nonneg ht)
      hω.hasOmega0.monotoneOn h6_assoc

/-- `(iii)` `(ω₆)` holds for `ω` if and only if some row `bmtMatrixWeight ω ℓ` (`ℓ > 0`)
satisfies `(mg)`. -/
theorem hasOmega6_bmtMatrixWeight_iff_exists_hasModGrowth1D {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    HasOmega6 ω ↔ ∃ ℓ > (0 : ℝ), HasModGrowth1D (bmtMatrixWeight ω ℓ) := by
  refine ⟨fun h6 ↦ ⟨1, zero_lt_one,
    (hasOmega6_bmtMatrixWeight_iff_forall_hasModGrowth1D hω).mp h6 1 zero_lt_one⟩,
    fun ⟨ℓ, hℓ, hmg⟩ ↦ ?_⟩
  have h6_assoc := (hasOmega6_assocFun1D_iff_hasModGrowth1D
    (isLCSeq_bmtMatrixWeight hω hℓ)).mpr hmg
  exact (weightFunEquiv_bmtMatrixWeight_assocFun1D hω hℓ).symm.hasOmega6
    (fun t _ ↦ assocFun1D_nonneg _ t) (fun t ht ↦ hω.hasOmega0.nonneg ht)
    hω.hasOmega0.monotoneOn h6_assoc

private lemma hasOmega6_iter {σ : ℝ → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ t ≥ 0, 2 * σ t ≤ σ (H * t) + H) :
    ∀ k : ℕ, ∀ t ≥ 0, (2 : ℝ) ^ k * σ t ≤ σ (H ^ k * t) + ((2 : ℝ) ^ k - 1) * H := by
  intro k; induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro t ht
    have h2 := ih (H * t) (mul_nonneg (by linarith) ht)
    have hmul := mul_le_mul_of_nonneg_left (hb t ht) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rw [show H ^ k * (H * t) = H ^ (k + 1) * t by rw [pow_succ, mul_assoc]] at h2
    rw [pow_succ']; linarith

/-- `(iii)` `(ω₆)` holds for `ω` if and only if `bmtMatrixWeight ω` is a constant weight
matrix. -/
theorem hasOmega6_bmtMatrixWeight_iff_isConstantMatrix1D {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    HasOmega6 ω ↔ IsConstantMatrix1D (bmtMatrixWeight ω) := by
  rw [isConstantMatrix1D_iff]
  constructor
  · intro h6
    refine ⟨isWeightMatrix1D_bmtMatrixWeight hω, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ ?_⟩
    rcases hasOmega6_iff.mp h6 with ⟨H, hH, hb⟩
    have hle_pair : ∀ a > (0 : ℝ), ∀ b > (0 : ℝ),
        SeqLeGrowth1D (bmtMatrixWeight ω a) (bmtMatrixWeight ω b) := fun a ha b hb' ↦ by
      obtain ⟨D, hD, hbound⟩ := le_bmtMatrixWeight_assocFun1D_add hω ha
      obtain ⟨k, hk0⟩ := exists_nat_gt (2 * a / b)
      have hk : 2 * a / b ≤ (2 : ℝ) ^ k :=
        hk0.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
      have h2ka : 2 * a ≤ (2 : ℝ) ^ k * b := (div_le_iff₀ hb').mp hk
      have hpos_den : 0 < (2 : ℝ) ^ k * b := mul_pos (by positivity) hb'
      refine seqLeGrowth1D_of_assocFun1D (isLogConvex1D_bmtMatrixWeight hω ha)
        (isWeightSeq1D_bmtMatrixWeight hω ha) (isWeightSeq1D_bmtMatrixWeight hω hb')
        ⟨max 1 ((D + (2 : ℝ) ^ k * H) / ((2 : ℝ) ^ k * b)), le_max_left _ _,
          H ^ k, one_le_pow₀ hH, fun t ht ↦ ?_⟩
      have h1 := bmtMatrixWeight_assocFun1D_le hω hb' ht
      have h2 := hasOmega6_iter hH hb k t ht
      have h3 := hbound (H ^ k * t) (mul_nonneg (pow_nonneg (by linarith) k) ht)
      have h4 : (2 : ℝ) ^ k * b * assocFun1D (bmtMatrixWeight ω b) t ≤
          (2 : ℝ) ^ k * b * assocFun1D (bmtMatrixWeight ω a) (H ^ k * t) +
            (D + (2 : ℝ) ^ k * H) := by
        have hm1 : (2 : ℝ) ^ k * (b * assocFun1D (bmtMatrixWeight ω b) t) ≤ (2 : ℝ) ^ k * ω t :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hm2 : 2 * a * assocFun1D (bmtMatrixWeight ω a) (H ^ k * t) ≤
            (2 : ℝ) ^ k * b * assocFun1D (bmtMatrixWeight ω a) (H ^ k * t) :=
          mul_le_mul_of_nonneg_right h2ka (assocFun1D_nonneg _ _)
        nlinarith
      have hdiv := (div_le_div_iff_of_pos_right hpos_den).mpr h4
      rw [mul_div_cancel_left₀ _ hpos_den.ne', add_div,
        mul_div_cancel_left₀ _ hpos_den.ne'] at hdiv
      exact hdiv.trans (add_le_add le_rfl (le_max_right _ _))
    exact seqEquiv1D_iff.mpr ⟨hle_pair ℓ₁ hℓ₁ ℓ₂ hℓ₂, hle_pair ℓ₂ hℓ₂ ℓ₁ hℓ₁⟩
  · rintro ⟨_, hconst⟩
    have hle : SeqLeGrowth1D (bmtMatrixWeight ω 2) (bmtMatrixWeight ω 1) :=
      (seqEquiv1D_iff.mp (hconst 2 zero_lt_two 1 zero_lt_one)).1
    rcases seqLeGrowth1D_iff.mp hle with ⟨C, hC, hb⟩
    refine (hasOmega6_bmtMatrixWeight_iff_exists_hasModGrowth1D hω).mpr ⟨1, zero_lt_one, ?_⟩
    refine hasModGrowth1D_iff.mpr ⟨C ^ 2, by nlinarith, fun p q ↦ ?_⟩
    have hadd := bmtMatrixWeight_add_le hω zero_lt_one p q
    rw [mul_one] at hadd
    have hp := hb p
    have hq := hb q
    have hW1p := (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω 1) p).le
    have hW1q := (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω 1) q).le
    have hW2q := (isPosSeq1D_iff.mp (isPosSeq1D_bmtMatrixWeight ω 2) q).le
    have hpow : C ^ (p + q + 2) ≤ (C ^ 2) ^ (p + q + 1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
    calc bmtMatrixWeight ω 1 (p + q)
        ≤ bmtMatrixWeight ω 2 p * bmtMatrixWeight ω 2 q := hadd
      _ ≤ (C ^ (p + 1) * bmtMatrixWeight ω 1 p) * (C ^ (q + 1) * bmtMatrixWeight ω 1 q) :=
          mul_le_mul hp hq hW2q (by positivity)
      _ = C ^ (p + q + 2) * bmtMatrixWeight ω 1 p * bmtMatrixWeight ω 1 q := by
          rw [show p + q + 2 = (p + 1) + (q + 1) by omega, pow_add]; ring
      _ ≤ (C ^ 2) ^ (p + q + 1) * bmtMatrixWeight ω 1 p * bmtMatrixWeight ω 1 q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hW1p) hW1q

/-! ### Recovery Identity `W^{(1)} = m` for `m ∈ ℒ𝒞` -/

/-- Recovery identity: for `m ∈ ℒ𝒞`, the associated weight matrix of `ω_m` at parameter `1`
recovers `m` (`bmtMatrixWeight (assocFun1D m) 1 p = m p`). -/
theorem bmtMatrixWeight_assocFun1D_one {m : ℕ → ℝ} (hlc : IsLCSeq m) (p : ℕ) :
    bmtMatrixWeight (assocFun1D m) 1 p = m p := by
  have hm_lc := (isLCSeq_iff.mp hlc).1
  have hm0 : m 0 = 1 := (isNormalized1D_iff.mp (isLCSeq_iff.mp hlc).2.1).1
  have hm_w := (isLCSeq_iff.mp hlc).2.2
  have hm_pos := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hm_w).1
  have hBMT := isBMTWeight_assocFun1D hlc
  have hterm_le : ∀ y : ℝ, (p : ℝ) * y - expPullback (assocFun1D m) y ≤ Real.log (m p) := by
    intro y
    have hlog := le_assocFun1D hm_w (Real.exp_pos y).ne' p
    rw [hm0, one_mul, abs_of_pos (Real.exp_pos y),
      Real.log_div (pow_pos (Real.exp_pos y) p).ne' (hm_pos p).ne', Real.log_pow,
      Real.log_exp] at hlog
    rw [expPullback_apply]; linarith
  have hconj_le : bmtConjugate (assocFun1D m) p ≤ Real.log (m p) := by
    rw [bmtConjugate_def]
    refine csSup_le ⟨(p : ℝ) * 0 - expPullback (assocFun1D m) 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨y, _, rfl⟩
    exact hterm_le y
  have hW_eq : bmtMatrixWeight (assocFun1D m) 1 p =
      Real.exp (bmtConjugate (assocFun1D m) p) := by
    simp [bmtMatrixWeight_apply]
  rw [hW_eq]
  refine le_antisymm ((Real.exp_le_exp.mpr hconj_le).trans_eq (Real.exp_log (hm_pos p))) ?_
  rw [logConvex1D_eq_sSup hm_lc hm_w p, hm0, one_mul]
  refine csSup_le ⟨1 ^ p / Real.exp (assocFun1D m 1), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hb_univ : BddAbove (range fun y : ℝ ↦ (p : ℝ) * y - expPullback (assocFun1D m) y) :=
    ⟨Real.log (m p), by rintro _ ⟨y, rfl⟩; exact hterm_le y⟩
  have hle_conj : (p : ℝ) * Real.log s - expPullback (assocFun1D m) (Real.log s) ≤
      bmtConjugate (assocFun1D m) p := by
    rw [bmtConjugate_eq_sSup_univ hBMT (Nat.cast_nonneg p)]
    exact le_csSup hb_univ ⟨Real.log s, rfl⟩
  have hexp := Real.exp_le_exp.mpr hle_conj
  rw [Real.exp_sub, expPullback_apply, Real.exp_log hs_pos, Real.exp_nat_mul,
    Real.exp_log hs_pos] at hexp
  exact hexp

end Papers.arxiv_2607_28112
