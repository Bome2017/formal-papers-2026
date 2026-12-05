module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.BinaryErasure
public import Papers.arxiv_2610_05791.DualDomain
public import Papers.arxiv_2610_05791.EndpointInterval
public import Papers.arxiv_2610_05791.ModuloAdditive
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Main Theorem, Critical and Cutoff Rates, Absence of a Gap, and Example Consequences

This module formalizes Section III, Section III-A, Section III-B, and the
Section IV-A and IV-B consequences of Theorem 1 and Corollary 1 from Hamdi Joudeh and Vincent Y. F.
Tan, *"On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity"*
(`arXiv:2610.05791v1`):

- Section III (Main Result):
  - `Papers.arxiv_2610_05791.dueckKornerObjReal_eq_endpointLine_iff`:
    pointwise equality $D(V \Vert W \mid P) + |R - I(P, V)|^+ = K_\infty(R) \iff
    (P, V) \in \mathcal{M} \wedge I(P, V) \le R$.
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_endpointLine_iff`
    (**Theorem 1(a)**, line 395):
    $K_{\mathrm{DK}}(R) = K_\infty(R) \iff R \ge R_\star$.
  - `Papers.arxiv_2610_05791.condKLDivReal_eq_endpointLine_iff_of_le`:
    for feasible $(P, V)$ with $I(P, V) \ge R$,
    $D(V \Vert W \mid P) = K_\infty(R) \iff (P, V) \in \mathcal{M} \wedge I(P, V) = R$.
  - `Papers.arxiv_2610_05791.omuraExponent_eq_endpointLine_iff`,
    `Papers.arxiv_2610_05791.omuraExponentReal_eq_endpointLine_of_mem_Icc`
    (**Theorem 1(b)**, line 396):
    $K_{\mathrm{O}}(R) = K_\infty(R) \iff R_\star \le R \le R^\star$.
  - `Papers.arxiv_2610_05791.omuraExponent_eq_dueckKornerExponent_iff`,
    `Papers.arxiv_2610_05791.omuraExponentReal_eq_dueckKornerExponent_of_le_upperThresholdRate`
    (**Theorem 1(c)**, line 397):
    $K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R) \iff R \le R^\star$.
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_endpointLine_and_lt_omuraExponent_of_gt`
    (**Theorem 1 consequence**, line 399):
    for $R > R^\star$, $K_{\mathrm{O}}(R) > K_{\mathrm{DK}}(R) = K_\infty(R)$.
  - `Papers.arxiv_2610_05791.exists_mem_Icc_omuraExponent_add_sub_eq_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.omuraExponent_add_sub_eq_endpointLine_of_mem_Icc`,
    `Papers.arxiv_2610_05791.omuraExponent_upperThresholdRate_add_sub_lt_omuraExponent_of_gt`:
    attainment and characterization of minimizing $a$ in `\label{eq:inf_conv}` and failure of
    `\label{eq:KDK_KO_criterion}` at $a = R^\star$ for $R > R^\star$ (Section III, lines 408–409).
- Section III-A (Critical and Cutoff Rates Above Capacity, `main.tex:466-482`):
  - `Papers.arxiv_2610_05791.arimotoExponent_eq_neg_one_iff`:
    $\rho = -1$ attains the maximum in Arimoto's dual representation if and only if $R \ge
    R_\star$ (`main.tex:468`).
  - `Papers.arxiv_2610_05791.dueckKornerExponent_sub_eq_of_lowerCriticalRate_le`,
    `Papers.arxiv_2610_05791.slope_dueckKornerExponent_lt_one_of_lt_lowerCriticalRate`,
    `Papers.arxiv_2610_05791.differentiableWithinAt_Ioi_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.derivWithin_Ioi_dueckKornerExponent_lt_one_iff`,
    `Papers.arxiv_2610_05791.derivWithin_Ioi_dueckKornerExponent_eq_one_iff`,
    `Papers.arxiv_2610_05791.endpointLine_eq_zero_iff`:
    unit-slope linearity of $K_{\mathrm{DK}}$ on $[R_\star, \infty)$, strict right-derivative
    bound $< 1$ on $(-\infty, R_\star)$ by convexity of $K_{\mathrm{DK}}$, and rate-axis intercept
    of $K_\infty$ at the cutoff rate $C_\infty(W)$.
- Section III-B (Absence of a Gap, `main.tex:483-515`):
  - `Papers.arxiv_2610_05791.upperThresholdRate_eq_log_card_iff_hasEqualMassMLMap`,
    `forall_Icc_omuraExponent_eq_dueckKornerExponent_iff_hasEqualMassMLMap`
    (**Corollary 1**):
    $K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R)$ for all $R \in [0, \log |\mathcal{X}|]$ if and only if
    $R^\star = \log |\mathcal{X}|$, which holds if and only if `HasEqualMassMLMap W`.
  - `Papers.arxiv_2610_05791.upperThresholdRate_lt_log_card_of_entropy_optimalOutputPMF_lt`,
    `Papers.arxiv_2610_05791.upperThresholdRate_lt_log_card_of_card_lt`,
    `Papers.arxiv_2610_05791.upperThresholdRate_lt_log_two_of_colMax_ne`
    (**Remark 1**, lines 511–514):
    sufficient conditions for $R^\star < \log |\mathcal{X}|$ and presence of a strict gap.
- Section IV-A & IV-B (Consequences for Modulo-Additive Channels and the Binary Erasure Channel):
  - `Papers.arxiv_2610_05791.omuraExponent_moduloAdditiveChannel_eq_dueckKornerExponent`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_moduloAdditiveChannel_of_lowerCriticalRate_le`,
    `Papers.arxiv_2610_05791.omuraExponent_moduloAdditiveChannel_of_mem_Icc`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_moduloAdditiveChannel_log_card`,
    `Papers.arxiv_2610_05791.omuraExponent_moduloAdditiveChannel_log_card`.
  - `Papers.arxiv_2610_05791.omuraExponent_binaryErasureChannel_eq_dueckKornerExponent_iff`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_binaryErasureChannel_of_lowerCriticalRate_le`,
    `Papers.arxiv_2610_05791.omuraExponent_binaryErasureChannel_of_mem_Icc`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_binaryErasureChannel_log_two`,
    `omuraExponentReal_sub_dueckKornerExponent_binaryErasureChannel_log_two`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

variable {X Y : Type*}

/-! ### Section III: Proof of Theorem 1 -/

/-- Pointwise equality in the endpoint-line lower bound for the real Dueck–Körner objective
(Section III, proof of Theorem 1(a), lines 421–430):
when `IsCondAbsCont P V W` holds,
$$D(V \Vert W \mid P) + |R - I(P, V)|^+ = K_\infty(R) \iff
(P, V) \in \mathcal{M} \wedge I(P, V) \le R.$$ -/
theorem dueckKornerObjReal_eq_endpointLine_iff [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (h : IsCondAbsCont P V W) :
    dueckKornerObjReal W R P V = endpointLine W R ↔
      (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V ≤ R := by
  have hbound := neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat h
  have heq_iff := condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff h
  rw [dueckKornerObjReal_def, endpointLine_def]
  constructor
  · intro hEq
    have hle : channelMutualInfoNat P V ≤ R := by
      by_contra hgt
      push Not at hgt
      have hmax0 : max 0 (R - channelMutualInfoNat P V) = 0 :=
        max_eq_left (by linarith)
      rw [hmax0] at hEq
      linarith
    have hmax : max 0 (R - channelMutualInfoNat P V) = R - channelMutualInfoNat P V :=
      max_eq_right (by linarith)
    rw [hmax] at hEq
    have hsub : condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W := by
      linarith
    exact ⟨heq_iff.mp hsub, hle⟩
  · rintro ⟨hmem, hle⟩
    have hsub : condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W :=
      heq_iff.mpr hmem
    have hmax : max 0 (R - channelMutualInfoNat P V) = R - channelMutualInfoNat P V :=
      max_eq_right (by linarith)
    rw [hmax]
    linarith

/-- **Theorem 1(a)** (`\label{thm:main}`, line 395):
$K_{\mathrm{DK}}(R) = K_\infty(R)$ if and only if $R \ge R_\star$. -/
theorem dueckKornerExponent_eq_endpointLine_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    dueckKornerExponent W R = endpointLine W R ↔ lowerCriticalRate W ≤ R := by
  rw [← exists_mem_mlMinimizerSet_channelMutualInfoNat_le_iff]
  constructor
  · intro hEq
    obtain ⟨P₀, V₀, hA₀, hmin⟩ := exists_dueckKornerObjReal_eq_dueckKornerExponent W R
    rw [hEq] at hmin
    exact ⟨P₀, V₀, (dueckKornerObjReal_eq_endpointLine_iff hA₀).mp hmin⟩
  · rintro ⟨P, V, hPV, hle⟩
    have hA : IsCondAbsCont P V W := isCondAbsCont_of_mem_mlMinimizerSet hPV
    have hobj : dueckKornerObjReal W R P V = endpointLine W R :=
      (dueckKornerObjReal_eq_endpointLine_iff hA).mpr ⟨hPV, hle⟩
    refine le_antisymm ?_ (endpointLine_le_dueckKornerExponent W R)
    rw [← hobj]
    exact dueckKornerExponent_le_dueckKornerObjReal R hA

/-- Pointwise equality in the endpoint-line lower bound for Omura's objective on the feasible set
$I(P, V) \ge R$ (Section III, proof of Theorem 1(b), lines 433–437):
when `IsCondAbsCont P V W` and $R \le I(P, V)$ hold,
$$D(V \Vert W \mid P) = K_\infty(R) \iff (P, V) \in \mathcal{M} \wedge I(P, V) = R.$$ -/
theorem condKLDivReal_eq_endpointLine_iff_of_le [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} {P : PMF X} {V : DiscreteChannel X Y}
    (hA : IsCondAbsCont P V W) (hR : R ≤ channelMutualInfoNat P V) :
    condKLDivReal P V W = endpointLine W R ↔
      (P, V) ∈ mlMinimizerSet W ∧ channelMutualInfoNat P V = R := by
  have hbound := neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat hA
  have heq_iff := condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff hA
  rw [endpointLine_def]
  constructor
  · intro hEq
    have hI : channelMutualInfoNat P V = R := by linarith
    have hsub : condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W := by
      linarith
    exact ⟨heq_iff.mp hsub, hI⟩
  · rintro ⟨hmem, hI⟩
    have hsub : condKLDivReal P V W - channelMutualInfoNat P V = -renyiCapacityInf W :=
      heq_iff.mpr hmem
    linarith

/-- **Theorem 1(b)** (`\label{thm:main}`, line 396):
$K_{\mathrm{O}}(R) = K_\infty(R)$ if and only if $R_\star \le R \le R^\star$. -/
theorem omuraExponent_eq_endpointLine_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponent W R = (endpointLine W R : EReal) ↔
      R ∈ Set.Icc (lowerCriticalRate W) (upperThresholdRate W) := by
  rw [mem_Icc_lowerCriticalRate_upperThresholdRate_iff]
  constructor
  · intro hEq
    have hne : omuraExponent W R ≠ ⊤ := by
      rw [hEq]
      exact EReal.coe_ne_top _
    obtain ⟨P₀, V₀, hfeas, hA₀, hKL, _⟩ :=
      exists_mem_omuraFeasibleSet_condKLDivReal_eq_omuraExponent hne
    rw [hEq, EReal.coe_eq_coe_iff] at hKL
    have hR : R ≤ channelMutualInfoNat P₀ V₀ := by
      simpa only [mem_omuraFeasibleSet_iff] using hfeas
    exact ⟨P₀, V₀, (condKLDivReal_eq_endpointLine_iff_of_le hA₀ hR).mp hKL⟩
  · rintro ⟨P, V, hPV, hI⟩
    have hA : IsCondAbsCont P V W := isCondAbsCont_of_mem_mlMinimizerSet hPV
    have hKL : condKLDivReal P V W = endpointLine W R :=
      (condKLDivReal_eq_endpointLine_iff_of_le hA hI.ge).mpr ⟨hPV, hI⟩
    refine le_antisymm ?_ (coe_endpointLine_le_omuraExponent W R)
    rw [← hKL]
    exact omuraExponent_le_condKLDivReal W hI.ge hA

/-- For every rate $R \in [R_\star, R^\star]$, the real projection `omuraExponentReal W R` equals
`endpointLine W R`. -/
theorem omuraExponentReal_eq_endpointLine_of_mem_Icc [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ}
    (hR : R ∈ Set.Icc (lowerCriticalRate W) (upperThresholdRate W)) :
    omuraExponentReal W R = endpointLine W R := by
  rw [omuraExponentReal_def, (omuraExponent_eq_endpointLine_iff W R).mpr hR, EReal.toReal_coe]

/-- **Theorem 1(c)** (`\label{thm:main}`, line 397):
$K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R)$ if and only if $R \le R^\star$. -/
theorem omuraExponent_eq_dueckKornerExponent_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponent W R = (dueckKornerExponent W R : EReal) ↔ R ≤ upperThresholdRate W := by
  constructor
  · intro hEq
    by_contra hgt
    push Not at hgt
    have hR_ge : lowerCriticalRate W ≤ R :=
      (lowerCriticalRate_le_upperThresholdRate W).trans hgt.le
    have hDK : dueckKornerExponent W R = endpointLine W R :=
      (dueckKornerExponent_eq_endpointLine_iff W R).mpr hR_ge
    have hO : omuraExponent W R = (endpointLine W R : EReal) := by
      rw [hEq, hDK]
    have hIcc : R ∈ Set.Icc (lowerCriticalRate W) (upperThresholdRate W) :=
      (omuraExponent_eq_endpointLine_iff W R).mp hO
    linarith [hIcc.2]
  · intro hR
    refine le_antisymm ?_ (dueckKornerExponent_le_omuraExponent W R)
    obtain ⟨P₀, V₀, hA₀, hDK₀⟩ := exists_dueckKornerObjReal_eq_dueckKornerExponent W R
    by_cases hI₀ : R ≤ channelMutualInfoNat P₀ V₀
    · have hmax : max 0 (R - channelMutualInfoNat P₀ V₀) = 0 :=
        max_eq_left (by linarith)
      have hKL₀ : condKLDivReal P₀ V₀ W = dueckKornerExponent W R := by
        rw [← hDK₀, dueckKornerObjReal_def, hmax, add_zero]
      rw [← hKL₀]
      exact omuraExponent_le_condKLDivReal W hI₀ hA₀
    · push Not at hI₀
      have hmax : max 0 (R - channelMutualInfoNat P₀ V₀) = R - channelMutualInfoNat P₀ V₀ :=
        max_eq_right (by linarith)
      -- `\label{eq:K_DK_at_P0}`: K_DK(R) = D(V_0 || W | P_0) - I(P_0, V_0) + R
      have hK_DK_at_P₀ :
          dueckKornerExponent W R =
            condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀ + R := by
        rw [← hDK₀, dueckKornerObjReal_def, hmax]
        ring
      obtain ⟨P₁, V₁, hPV₁, hI₁⟩ :=
        exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate W
      have hA₁ : IsCondAbsCont P₁ V₁ W := isCondAbsCont_of_mem_mlMinimizerSet hPV₁
      have hR₁ : R ≤ channelMutualInfoNat P₁ V₁ := by
        rwa [hI₁]
      obtain ⟨t, ht_mem, Pₜ, Vₜ, -, hAₜ, hIₜ, hconv⟩ :=
        exists_convex_comb_pair_of_isCondAbsCont hA₀ hA₁ hI₀.le hR₁
      have h₁_eq : condKLDivReal P₁ V₁ W - channelMutualInfoNat P₁ V₁ = -renyiCapacityInf W :=
        (condKLDivReal_sub_channelMutualInfoNat_eq_neg_renyiCapacityInf_iff hA₁).mpr hPV₁
      have h₀_ge : -renyiCapacityInf W ≤ condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀ :=
        neg_renyiCapacityInf_le_condKLDivReal_sub_channelMutualInfoNat hA₀
      -- `\label{eq:segment_convexity}`
      have hseg :
          condKLDivReal Pₜ Vₜ W - channelMutualInfoNat Pₜ Vₜ ≤
            condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀ := by
        have hstep :
            (1 - t) * (condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀) +
              t * (condKLDivReal P₁ V₁ W - channelMutualInfoNat P₁ V₁) ≤
              condKLDivReal P₀ V₀ W - channelMutualInfoNat P₀ V₀ := by
          rw [h₁_eq]
          nlinarith [ht_mem.1, ht_mem.2, h₀_ge]
        exact hconv.trans hstep
      have hKLₜ : condKLDivReal Pₜ Vₜ W ≤ dueckKornerExponent W R := by
        linarith [hseg, hIₜ, hK_DK_at_P₀]
      exact (omuraExponent_le_condKLDivReal W hIₜ.ge hAₜ).trans
        (EReal.coe_le_coe_iff.mpr hKLₜ)

/-- Whenever $R \le R^\star$, `omuraExponent W R ≠ ⊤` and the real projection
`omuraExponentReal W R` equals `dueckKornerExponent W R`. -/
theorem omuraExponentReal_eq_dueckKornerExponent_of_le_upperThresholdRate
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR : R ≤ upperThresholdRate W) :
    omuraExponentReal W R = dueckKornerExponent W R := by
  rw [omuraExponentReal_def, (omuraExponent_eq_dueckKornerExponent_iff W R).mpr hR,
    EReal.toReal_coe]

/-- **Consequence of Theorem 1** (`\label{thm:main}`, line 399):
for every $R > R^\star$,
$$K_{\mathrm{DK}}(R) = K_\infty(R) \quad\text{and}\quad K_{\mathrm{DK}}(R) < K_{\mathrm{O}}(R).$$ -/
theorem dueckKornerExponent_eq_endpointLine_and_lt_omuraExponent_of_gt
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR : upperThresholdRate W < R) :
    dueckKornerExponent W R = endpointLine W R ∧
      (dueckKornerExponent W R : EReal) < omuraExponent W R := by
  have hR_ge : lowerCriticalRate W ≤ R :=
    (lowerCriticalRate_le_upperThresholdRate W).trans hR.le
  have hDK : dueckKornerExponent W R = endpointLine W R :=
    (dueckKornerExponent_eq_endpointLine_iff W R).mpr hR_ge
  have hne : omuraExponent W R ≠ (dueckKornerExponent W R : EReal) := by
    rw [ne_eq, omuraExponent_eq_dueckKornerExponent_iff]
    linarith
  exact ⟨hDK, lt_of_le_of_ne (dueckKornerExponent_le_omuraExponent W R) hne.symm⟩

/-! ### Section III: Inf-convolution minimizers (`main.tex:408-409`) -/

/-- For $R \ge R_\star$, the inf-convolution objective $K_{\mathrm{O}}(a) + (R - a)$ in
`\label{eq:inf_conv}` equals $K_\infty(R) = K_{\mathrm{DK}}(R)$ at every
$a \in [R_\star, \min\{R, R^\star\}]$ (Section III, line 408). -/
theorem omuraExponent_add_sub_eq_endpointLine_of_mem_Icc [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R a : ℝ}
    (ha : a ∈ Set.Icc (lowerCriticalRate W) (min R (upperThresholdRate W))) :
    omuraExponent W a + ((R - a : ℝ) : EReal) = (endpointLine W R : EReal) ∧
      omuraExponent W a + ((R - a : ℝ) : EReal) = (dueckKornerExponent W R : EReal) := by
  have ha_Icc : a ∈ Set.Icc (lowerCriticalRate W) (upperThresholdRate W) :=
    ⟨ha.1, ha.2.trans (min_le_right R (upperThresholdRate W))⟩
  have hR_ge : lowerCriticalRate W ≤ R :=
    ha.1.trans (ha.2.trans (min_le_left R (upperThresholdRate W)))
  have hOa : omuraExponent W a = (endpointLine W a : EReal) :=
    (omuraExponent_eq_endpointLine_iff W a).mpr ha_Icc
  have hDK : dueckKornerExponent W R = endpointLine W R :=
    (dueckKornerExponent_eq_endpointLine_iff W R).mpr hR_ge
  have hsum : (endpointLine W a : EReal) + ((R - a : ℝ) : EReal) = (endpointLine W R : EReal) := by
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, endpointLine_def, endpointLine_def]
    ring
  rw [hOa, hsum, hDK]
  exact ⟨rfl, rfl⟩

/-- **Lemma 1 (Attainment of the inf-convolution minimum)** (`\label{lem:inf_conv}`,
`main.tex:181-188, 408`): for every $R \ge 0$, there exists
$a \in [0, R]$ attaining $K_{\mathrm{DK}}(R) = K_{\mathrm{O}}(a) + (R - a)$. -/
theorem exists_mem_Icc_omuraExponent_add_sub_eq_dueckKornerExponent
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {R : ℝ} (hR : 0 ≤ R) :
    ∃ a ∈ Set.Icc 0 R,
      omuraExponent W a + ((R - a : ℝ) : EReal) = (dueckKornerExponent W R : EReal) := by
  rcases le_or_gt R (upperThresholdRate W) with hle | hgt
  · refine ⟨R, ⟨hR, le_rfl⟩, ?_⟩
    rw [sub_self, EReal.coe_zero, add_zero,
      (omuraExponent_eq_dueckKornerExponent_iff W R).mpr hle]
  · have hRstar_nn : 0 ≤ upperThresholdRate W :=
      (renyiCapacityInf_nonneg W).trans
        ((interval_rate_bounds W).1.trans (interval_rate_bounds W).2.1)
    have ha : upperThresholdRate W ∈
        Set.Icc (lowerCriticalRate W) (min R (upperThresholdRate W)) :=
      ⟨lowerCriticalRate_le_upperThresholdRate W, le_min hgt.le le_rfl⟩
    exact ⟨upperThresholdRate W, ⟨hRstar_nn, hgt.le⟩,
      (omuraExponent_add_sub_eq_endpointLine_of_mem_Icc ha).2⟩

/-- For $R > R^\star$, the Lipschitz criterion `\label{eq:KDK_KO_criterion}` fails at
$a = R^\star$: $K_{\mathrm{O}}(R^\star) + (R - R^\star) = K_\infty(R) < K_{\mathrm{O}}(R)$
(Section III, line 409). -/
theorem omuraExponent_upperThresholdRate_add_sub_lt_omuraExponent_of_gt
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR : upperThresholdRate W < R) :
    omuraExponent W (upperThresholdRate W) + ((R - upperThresholdRate W : ℝ) : EReal) =
      (endpointLine W R : EReal) ∧
      omuraExponent W (upperThresholdRate W) + ((R - upperThresholdRate W : ℝ) : EReal) <
        omuraExponent W R := by
  have ha : upperThresholdRate W ∈
      Set.Icc (lowerCriticalRate W) (min R (upperThresholdRate W)) :=
    ⟨lowerCriticalRate_le_upperThresholdRate W, le_min hR.le le_rfl⟩
  have hEq := (omuraExponent_add_sub_eq_endpointLine_of_mem_Icc ha).1
  have hlt := (dueckKornerExponent_eq_endpointLine_and_lt_omuraExponent_of_gt hR)
  refine ⟨hEq, ?_⟩
  rw [hEq, ← hlt.1]
  exact hlt.2

/-! ### Section III-A: Critical and Cutoff Rates Above Capacity (`main.tex:466-482`) -/

/-- **Section III-A dual-domain characterization of $R_\star$** (`main.tex:468`): the endpoint
$\rho = -1$ attains the maximum in Arimoto's dual
representation $K_{\mathrm{A}}(R) = \max_{\rho \in [-1, 0]} \{ -\rho R + \min_P E_0(\rho, P) \}$
if and only if $R \ge R_\star$. -/
theorem arimotoExponent_eq_neg_one_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    arimotoExponent W R = -(-1 : ℝ) * R + sInf (Set.range (gallagerE0 W (-1))) ↔
      lowerCriticalRate W ≤ R := by
  rw [← dueckKornerExponent_eq_arimotoExponent, sInf_gallagerE0_neg_one, neg_neg, one_mul,
    ← sub_eq_add_neg, ← endpointLine_def, dueckKornerExponent_eq_endpointLine_iff]

/-- On $[R_\star, \infty)$, $K_{\mathrm{DK}}$ is linear with slope $1$
(Section III-A, lines 469–470). -/
theorem dueckKornerExponent_sub_eq_of_lowerCriticalRate_le [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R₁ R₂ : ℝ}
    (h₁ : lowerCriticalRate W ≤ R₁) (h₂ : lowerCriticalRate W ≤ R₂) :
    dueckKornerExponent W R₂ - dueckKornerExponent W R₁ = R₂ - R₁ := by
  rw [(dueckKornerExponent_eq_endpointLine_iff W R₁).mpr h₁,
    (dueckKornerExponent_eq_endpointLine_iff W R₂).mpr h₂,
    endpointLine_def, endpointLine_def]
  ring

/-- For every rate $R < R_\star$ and every $R' > R$, the forward secant slope
$\frac{K_{\mathrm{DK}}(R') - K_{\mathrm{DK}}(R)}{R' - R}$ is strictly less than $1$
(Section III-A, `main.tex:470-472`). -/
theorem slope_dueckKornerExponent_lt_one_of_lt_lowerCriticalRate
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R R' : ℝ}
    (hR : R < lowerCriticalRate W) (hR' : R < R') :
    slope (dueckKornerExponent W) R R' < 1 := by
  have hgt_end : endpointLine W R < dueckKornerExponent W R := by
    refine lt_of_le_of_ne (endpointLine_le_dueckKornerExponent W R) ?_
    intro hEq
    have hle := (dueckKornerExponent_eq_endpointLine_iff W R).mp hEq.symm
    linarith
  have hslope_at : ∀ r : ℝ, lowerCriticalRate W ≤ r →
      slope (dueckKornerExponent W) R r < 1 := fun r hr ↦ by
    have hRr : R < r := lt_of_lt_of_le hR hr
    rw [slope_def_field, (dueckKornerExponent_eq_endpointLine_iff W r).mpr hr,
      div_lt_one (sub_pos.mpr hRr)]
    rw [endpointLine_def] at hgt_end ⊢
    linarith
  rcases le_or_gt (lowerCriticalRate W) R' with hge | hlt
  · exact hslope_at R' hge
  · have hmono := (convexOn_dueckKornerExponent W).secant_mono
      (Set.mem_univ R) (Set.mem_univ R') (Set.mem_univ (lowerCriticalRate W))
      hR'.ne' hR.ne' hlt.le
    rw [← slope_def_field, ← slope_def_field] at hmono
    exact lt_of_le_of_lt hmono (hslope_at (lowerCriticalRate W) le_rfl)

/-- By convexity of $K_{\mathrm{DK}}$ on $\mathbb{R}$, `dueckKornerExponent W` is
right-differentiable at every rate $R \in \mathbb{R}$ (Section III-A, `main.tex:470-472`). -/
theorem differentiableWithinAt_Ioi_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    DifferentiableWithinAt ℝ (dueckKornerExponent W) (Set.Ioi R) R :=
  (convexOn_dueckKornerExponent W).differentiableWithinAt_Ioi_of_mem_interior (by simp)

/-- On $[R_\star, \infty)$, the right derivative of $K_{\mathrm{DK}}$ equals $1$
(Section III-A, `main.tex:469-472`). -/
theorem derivWithin_Ioi_dueckKornerExponent_eq_one_of_le [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR : lowerCriticalRate W ≤ R) :
    derivWithin (dueckKornerExponent W) (Set.Ioi R) R = 1 := by
  have hEqOn : Set.EqOn (dueckKornerExponent W) (fun r : ℝ ↦ r - renyiCapacityInf W)
      (Set.Ici R) := fun r hr ↦ by
    rw [(dueckKornerExponent_eq_endpointLine_iff W r).mpr (hR.trans hr), endpointLine_def]
  have hhas : HasDerivWithinAt (dueckKornerExponent W) 1 (Set.Ioi R) R := by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ r - renyiCapacityInf W) 1 (Set.Ioi R) R := by
      simpa using (hasDerivAt_id R |>.sub_const (renyiCapacityInf W)).hasDerivWithinAt
    exact hlin.congr (fun r hr ↦ hEqOn hr.le) (hEqOn le_rfl)
  exact hhas.derivWithin (uniqueDiffWithinAt_Ioi R)

/-- **Section III-A right-derivative characterization** (`main.tex:470-472`):
by convexity of $K_{\mathrm{DK}}$, the right derivative of $K_{\mathrm{DK}}$ at $R$ is strictly
less than $1$ for every $R < R_\star$ (and equals $1$ for every $R \ge R_\star$). -/
theorem derivWithin_Ioi_dueckKornerExponent_lt_one_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    derivWithin (dueckKornerExponent W) (Set.Ioi R) R < 1 ↔ R < lowerCriticalRate W := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rw [derivWithin_Ioi_dueckKornerExponent_eq_one_of_le hge] at hlt
    exact lt_irrefl 1 hlt
  · intro hR
    have hhas : HasDerivWithinAt (dueckKornerExponent W)
        (derivWithin (dueckKornerExponent W) (Set.Ioi R) R) (Set.Ioi R) R :=
      (differentiableWithinAt_Ioi_dueckKornerExponent W R).hasDerivWithinAt
    have hle : derivWithin (dueckKornerExponent W) (Set.Ioi R) R ≤
        slope (dueckKornerExponent W) R (lowerCriticalRate W) :=
      (convexOn_dueckKornerExponent W).le_slope_of_hasDerivWithinAt_Ioi
        (Set.mem_univ R) (Set.mem_univ (lowerCriticalRate W)) hR hhas
    exact lt_of_le_of_lt hle
      (slope_dueckKornerExponent_lt_one_of_lt_lowerCriticalRate hR hR)

/-- **Section III-A right-derivative threshold** (`main.tex:469-472`):
the right derivative of $K_{\mathrm{DK}}$ at $R$ equals $1$ if and only if $R \ge R_\star$. -/
theorem derivWithin_Ioi_dueckKornerExponent_eq_one_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    derivWithin (dueckKornerExponent W) (Set.Ioi R) R = 1 ↔ lowerCriticalRate W ≤ R := by
  constructor
  · intro hEq
    by_contra hlt
    push Not at hlt
    have hlt1 := (derivWithin_Ioi_dueckKornerExponent_lt_one_iff W R).mpr hlt
    linarith
  · exact derivWithin_Ioi_dueckKornerExponent_eq_one_of_le

/-- The endpoint line $K_\infty(R) = R - C_\infty(W)$ meets the rate axis at the cutoff rate
$C_\infty(W)$ (Section III-A, line 472). -/
@[simp]
theorem endpointLine_eq_zero_iff [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    endpointLine W R = 0 ↔ R = renyiCapacityInf W := by
  rw [endpointLine_def, sub_eq_zero]

/-! ### Section III-B: Absence of a Gap — Corollary 1 & Remark 1 -/

/-- Decomposition of $H(P) - I(P, V) = H(X \mid Y)$ as a sum of nonnegative terms
$\mathrm{negMulLog}(P(x) V(y \mid x)) + P(x) V(y \mid x) \log (PV)(y)$. -/
theorem pmfShannonEntropyReal_sub_channelMutualInfoNat_eq_sum [Fintype X] [Fintype Y]
    (P : PMF X) (V : DiscreteChannel X Y) :
    pmfShannonEntropyReal P - channelMutualInfoNat P V =
      ∑ y : Y, ∑ x : X,
        (Real.negMulLog ((P x).toReal * (V x y).toReal) +
          (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal) := by
  have hHY : pmfShannonEntropyReal (channelOutputPMF P V) =
      -∑ y : Y, ∑ x : X,
        (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.negMulLog, ← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
    ring
  have hHJ : pmfShannonEntropyReal (channelJointPMF P V) =
      ∑ y : Y, ∑ x : X, Real.negMulLog ((P x).toReal * (V x y).toReal) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]
  rw [channelMutualInfoNat_eq_pmfMutualInfo_channelJointPMF,
    PaperLib.InformationTheory.pmfMutualInfo_def,
    map_fst_channelJointPMF, map_snd_channelJointPMF, hHY, hHJ]
  have hsub :
      pmfShannonEntropyReal P -
        (pmfShannonEntropyReal P +
          -∑ y : Y, ∑ x : X,
            (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal -
          ∑ y : Y, ∑ x : X, Real.negMulLog ((P x).toReal * (V x y).toReal)) =
      (∑ y : Y, ∑ x : X, Real.negMulLog ((P x).toReal * (V x y).toReal)) +
        ∑ y : Y, ∑ x : X,
          (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal := by
    ring
  rw [hsub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_add_distrib.symm

/-- Each summand in `pmfShannonEntropyReal_sub_channelMutualInfoNat_eq_sum` is nonnegative, and
vanishes when $P(x) V(y \mid x) > 0$ if and only if
$P(x) V(y \mid x) = (PV)(y)$. -/
theorem negMulLog_add_mul_log_channelOutputPMF_nonneg_and_eq_zero [Finite X]
    (P : PMF X) (V : DiscreteChannel X Y) (x : X) (y : Y) :
    0 ≤ Real.negMulLog ((P x).toReal * (V x y).toReal) +
        (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal ∧
      (Real.negMulLog ((P x).toReal * (V x y).toReal) +
          (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal = 0 →
        0 < (P x).toReal * (V x y).toReal →
        (P x).toReal * (V x y).toReal = (channelOutputPMF P V y).toReal) := by
  cases nonempty_fintype X
  have ha_nn : 0 ≤ (P x).toReal * (V x y).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have ha_le : (P x).toReal * (V x y).toReal ≤ (channelOutputPMF P V y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.single_le_sum (f := fun x' : X ↦ (P x').toReal * (V x' y).toReal)
      (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_univ x)
  constructor
  · by_cases ha0 : (P x).toReal * (V x y).toReal = 0
    · simp [ha0]
    · have ha_pos : 0 < (P x).toReal * (V x y).toReal :=
        lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hlog : Real.log ((P x).toReal * (V x y).toReal) ≤
          Real.log (channelOutputPMF P V y).toReal :=
        Real.log_le_log ha_pos ha_le
      rw [Real.negMulLog]
      nlinarith
  · intro h0 ha_pos
    have hs_pos : 0 < (channelOutputPMF P V y).toReal := lt_of_lt_of_le ha_pos ha_le
    rw [Real.negMulLog] at h0
    have hlog_eq :
        Real.log ((P x).toReal * (V x y).toReal) =
          Real.log (channelOutputPMF P V y).toReal := by
      have hmul :
          (P x).toReal * (V x y).toReal *
            (Real.log (channelOutputPMF P V y).toReal -
              Real.log ((P x).toReal * (V x y).toReal)) = 0 := by
        linarith
      have hsub := (mul_eq_zero.mp hmul).resolve_left ha_pos.ne'
      linarith
    exact Real.log_injOn_pos ha_pos hs_pos hlog_eq

/-- If $(P, V) \in \mathcal{M}$ satisfies $I(P, V) = H(P)$, then there exists a maximum-likelihood
map $\phi : \mathcal{Y} \to \mathcal{X}$ (`IsMLMap W φ`) such that
$P(x) V(y \mid x) = Q^\star(y) \mathbbm{1}\{\phi(y) = x\}$ for all $x, y$
(Section III-B, proof of Corollary 1, lines 498–504). -/
theorem exists_isMLMap_joint_eq_indicator_of_mem_mlMinimizerSet_of_channelMutualInfoNat_eq
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {P : PMF X} {V : DiscreteChannel X Y}
    (hPV : (P, V) ∈ mlMinimizerSet W)
    (hMI : channelMutualInfoNat P V = pmfShannonEntropyReal P) :
    ∃ φ : Y → X, IsMLMap W φ ∧
      ∀ x y, (P x).toReal * (V x y).toReal =
        ({y' : Y | φ y' = x}.indicator (fun y' ↦ (optimalOutputPMF W y').toReal) y) := by
  classical
  have hQ : channelOutputPMF P V = optimalOutputPMF W := (mem_mlMinimizerSet_iff.mp hPV).1
  have hml : ∀ x y, 0 < (P x).toReal * (V x y).toReal → y ∈ mlOutputs W x :=
    (mem_mlMinimizerSet_iff.mp hPV).2
  have hsum0 :
      (∑ y : Y, ∑ x : X,
        (Real.negMulLog ((P x).toReal * (V x y).toReal) +
          (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal)) = 0 := by
    rw [← pmfShannonEntropyReal_sub_channelMutualInfoNat_eq_sum, hMI, sub_self]
  have hterm_nn : ∀ y x,
      0 ≤ Real.negMulLog ((P x).toReal * (V x y).toReal) +
        (P x).toReal * (V x y).toReal * Real.log (channelOutputPMF P V y).toReal :=
    fun y x ↦ (negMulLog_add_mul_log_channelOutputPMF_nonneg_and_eq_zero P V x y).1
  have hall_y :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn y x)).mp hsum0
  have hpoint : ∀ x y,
      0 < (P x).toReal * (V x y).toReal →
        (P x).toReal * (V x y).toReal = (optimalOutputPMF W y).toReal := by
    intro x y hpos
    have hy0 := hall_y y (Finset.mem_univ y)
    have hx0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦ hterm_nn y x')).mp hy0 x (Finset.mem_univ x)
    rw [← hQ]
    exact (negMulLog_add_mul_log_channelOutputPMF_nonneg_and_eq_zero P V x y).2 hx0 hpos
  obtain ⟨φ₀, hφ₀⟩ := exists_isMLMap W
  let φ : Y → X := fun y ↦
    if h : ∃ x : X, 0 < (P x).toReal * (V x y).toReal then Classical.choose h else φ₀ y
  refine ⟨φ, isMLMap_iff.mpr fun y ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [φ]
    split_ifs with h
    · exact mem_mlOutputs_iff.mp (hml (Classical.choose h) y (Classical.choose_spec h))
    · exact isMLMap_iff.mp hφ₀ y
  · by_cases h : ∃ x' : X, 0 < (P x').toReal * (V x' y).toReal
    · set x₀ := Classical.choose h
      have hφy : φ y = x₀ := by
        simp only [φ, h, ↓reduceDIte, x₀]
      have hx₀_pos : 0 < (P x₀).toReal * (V x₀ y).toReal := Classical.choose_spec h
      have hx₀_eq : (P x₀).toReal * (V x₀ y).toReal = (optimalOutputPMF W y).toReal :=
        hpoint x₀ y hx₀_pos
      by_cases hx : x₀ = x
      · subst hx
        have hmem : y ∈ {y' : Y | φ y' = x₀} := hφy
        rw [Set.indicator_of_mem hmem, hx₀_eq]
      · have hnotMem : y ∉ {y' : Y | φ y' = x} := by
          change φ y ≠ x
          rw [hφy]
          exact hx
        rw [Set.indicator_of_notMem hnotMem]
        by_contra hne
        have hpos : 0 < (P x).toReal * (V x y).toReal :=
          lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Ne.symm hne)
        have hx_eq : (P x).toReal * (V x y).toReal = (optimalOutputPMF W y).toReal :=
          hpoint x y hpos
        have hpair_le :
            (P x₀).toReal * (V x₀ y).toReal + (P x).toReal * (V x y).toReal ≤
              ∑ x' : X, (P x').toReal * (V x' y).toReal := by
          rw [← Finset.sum_pair (f := fun x' : X ↦ (P x').toReal * (V x' y).toReal) hx]
          exact Finset.sum_le_univ_sum_of_nonneg
            (fun x' ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hsum_y :
            (∑ x' : X, (P x').toReal * (V x' y).toReal) = (optimalOutputPMF W y).toReal := by
          rw [← toReal_channelOutputPMF_apply, hQ]
        linarith
    · push Not at h
      have h0 : ∀ x' : X, (P x').toReal * (V x' y).toReal = 0 := fun x' ↦
        le_antisymm (h x') (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hQ0 : (optimalOutputPMF W y).toReal = 0 := by
        rw [← hQ, toReal_channelOutputPMF_apply]
        exact Finset.sum_eq_zero fun x' _ ↦ h0 x'
      rw [h0 x]
      by_cases hmem : y ∈ {y' : Y | φ y' = x}
      · rw [Set.indicator_of_mem hmem, hQ0]
      · rw [Set.indicator_of_notMem hmem]

/-- **Corollary 1 (Threshold characterization)** (`\label{cor:no_gap}`, lines 485–506):
$R^\star = \log |\mathcal{X}|$ if and only if `HasEqualMassMLMap W`. -/
theorem upperThresholdRate_eq_log_card_iff_hasEqualMassMLMap
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    upperThresholdRate W = Real.log (Fintype.card X : ℝ) ↔ HasEqualMassMLMap W := by
  rw [hasEqualMassMLMap_def]
  constructor
  · intro hRstar
    obtain ⟨P, V, hPV, hI⟩ :=
      exists_mem_mlMinimizerSet_channelMutualInfoNat_eq_upperThresholdRate W
    rw [hRstar] at hI
    have hMI_le_HP : channelMutualInfoNat P V ≤ pmfShannonEntropyReal P :=
      InformationTheory.channelMutualInfoNat_le_pmfShannonEntropyReal P V
    have hHP_le_log : pmfShannonEntropyReal P ≤ Real.log (Fintype.card X : ℝ) :=
      pmfShannonEntropyReal_le_log_card P
    have hHP_eq : pmfShannonEntropyReal P = Real.log (Fintype.card X : ℝ) := by linarith
    have hMI_eq_HP : channelMutualInfoNat P V = pmfShannonEntropyReal P := by linarith
    have hPunif : P = PMF.uniformFintype X :=
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff P).mp hHP_eq
    obtain ⟨φ, hφ_ml, hjoint⟩ :=
      exists_isMLMap_joint_eq_indicator_of_mem_mlMinimizerSet_of_channelMutualInfoNat_eq
        hPV hMI_eq_HP
    refine ⟨φ, isEqualMassMLMap_iff.mpr ⟨hφ_ml, fun x ↦ ?_⟩⟩
    have hPx : (P x).toReal = (Fintype.card X : ℝ)⁻¹ := by
      rw [hPunif, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum_y : (P x).toReal =
        Real.exp (-renyiCapacityInf W) *
          ∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y) := by
      have h1 : (P x).toReal = ∑ y : Y, (P x).toReal * (V x y).toReal := by
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hjoint x y]
      by_cases hy : φ y = x
      · have hmem : y ∈ {y' : Y | φ y' = x} := hy
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, toReal_optimalOutputPMF_apply]
      · have hnotMem : y ∉ {y' : Y | φ y' = x} := hy
        rw [Set.indicator_of_notMem hnotMem, Set.indicator_of_notMem hnotMem, mul_zero]
    rw [hPx] at hsum_y
    have hexp : Real.exp (renyiCapacityInf W) * Real.exp (-renyiCapacityInf W) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      (∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y)) =
          Real.exp (renyiCapacityInf W) *
            (Real.exp (-renyiCapacityInf W) *
              ∑ y : Y, ({y' : Y | φ y' = x}.indicator (colMax W) y)) := by
        rw [← mul_assoc, hexp, one_mul]
      _ = Real.exp (renyiCapacityInf W) * (Fintype.card X : ℝ)⁻¹ := by
        rw [← hsum_y]
      _ = Real.exp (renyiCapacityInf W) / (Fintype.card X : ℝ) := by
        rw [div_eq_mul_inv]
  · rintro ⟨φ, hφ⟩
    obtain ⟨hφ_ml, hφ_eq⟩ := isEqualMassMLMap_iff.mp hφ
    have hPV : (mlMapInputPMF W φ, mlMapChannel W φ) ∈ mlMinimizerSet W :=
      mlMapPair_mem_mlMinimizerSet hφ_ml
    have hP_unif : mlMapInputPMF W φ = PMF.uniformFintype X := by
      ext x
      have htoReal :
          (mlMapInputPMF W φ x).toReal = (PMF.uniformFintype X x).toReal := by
        rw [toReal_mlMapInputPMF_eq_exp_mul_sum, hφ_eq x, PMF.uniformFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, ← mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [← ENNReal.ofReal_toReal ((mlMapInputPMF W φ).apply_ne_top x),
        ← ENNReal.ofReal_toReal ((PMF.uniformFintype X).apply_ne_top x), htoReal]
    have hMI :
        channelMutualInfoNat (mlMapInputPMF W φ) (mlMapChannel W φ) =
          Real.log (Fintype.card X : ℝ) := by
      rw [channelMutualInfoNat_mlMapInputPMF_mlMapChannel]
      exact (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr hP_unif
    have hle1 : Real.log (Fintype.card X : ℝ) ≤ upperThresholdRate W := by
      rw [← hMI]
      exact (lowerCriticalRate_le_channelMutualInfoNat_and_le_upperThresholdRate hPV).2
    have hle2 : upperThresholdRate W ≤ Real.log (Fintype.card X : ℝ) :=
      (upperThresholdRate_le_min_log_card_entropy W).trans (min_le_left _ _)
    exact le_antisymm hle2 hle1

/-- $K_{\mathrm{O}}$ and $K_{\mathrm{DK}}$ agree on $[0, \log |\mathcal{X}|]$ if and only if
$R^\star = \log |\mathcal{X}|$ (Section III-B, line 485). -/
theorem forall_Icc_omuraExponent_eq_dueckKornerExponent_iff_upperThresholdRate_eq_log_card
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (∀ R ∈ Set.Icc 0 (Real.log (Fintype.card X : ℝ)),
      omuraExponent W R = (dueckKornerExponent W R : EReal)) ↔
      upperThresholdRate W = Real.log (Fintype.card X : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card X : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hRstar_le : upperThresholdRate W ≤ Real.log (Fintype.card X : ℝ) :=
    (upperThresholdRate_le_min_log_card_entropy W).trans (min_le_left _ _)
  constructor
  · intro hall
    have hle : Real.log (Fintype.card X : ℝ) ≤ upperThresholdRate W :=
      (omuraExponent_eq_dueckKornerExponent_iff W (Real.log (Fintype.card X : ℝ))).mp
        (hall (Real.log (Fintype.card X : ℝ)) ⟨hlog_nn, le_rfl⟩)
    exact le_antisymm hRstar_le hle
  · intro hEq R hR
    rw [omuraExponent_eq_dueckKornerExponent_iff, hEq]
    exact hR.2

/-- **Corollary 1** (`\label{cor:no_gap}`, lines 487–495):
$K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R)$ for all $R \in [0, \log |\mathcal{X}|]$ if and only if
there exists a maximum-likelihood map $\phi : \mathcal{Y} \to \mathcal{X}$ satisfying the
equal-mass condition (`\label{eq:equal_mass}`, `HasEqualMassMLMap W`). -/
theorem forall_Icc_omuraExponent_eq_dueckKornerExponent_iff_hasEqualMassMLMap
    [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    (∀ R ∈ Set.Icc 0 (Real.log (Fintype.card X : ℝ)),
      omuraExponent W R = (dueckKornerExponent W R : EReal)) ↔
      HasEqualMassMLMap W :=
  (forall_Icc_omuraExponent_eq_dueckKornerExponent_iff_upperThresholdRate_eq_log_card W).trans
    (upperThresholdRate_eq_log_card_iff_hasEqualMassMLMap W)

/-- **Remark 1 (Entropy sufficient condition for a gap)** (`\label{rem:gap_sufficient}`, line 513):
whenever $H(Q^\star) < \log |\mathcal{X}|$, we have $R^\star < \log |\mathcal{X}|$ and a strict
gap $K_{\mathrm{DK}}(\log |\mathcal{X}|) < K_{\mathrm{O}}(\log |\mathcal{X}|)$. -/
theorem upperThresholdRate_lt_log_card_of_entropy_optimalOutputPMF_lt
    [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y}
    (h : pmfShannonEntropyReal (optimalOutputPMF W) < Real.log (Fintype.card X : ℝ)) :
    upperThresholdRate W < Real.log (Fintype.card X : ℝ) ∧
      (dueckKornerExponent W (Real.log (Fintype.card X : ℝ)) : EReal) <
        omuraExponent W (Real.log (Fintype.card X : ℝ)) := by
  have hlt : upperThresholdRate W < Real.log (Fintype.card X : ℝ) :=
    lt_of_le_of_lt
      ((upperThresholdRate_le_min_log_card_entropy W).trans (min_le_right _ _)) h
  exact ⟨hlt, (dueckKornerExponent_eq_endpointLine_and_lt_omuraExponent_of_gt hlt).2⟩

/-- **Remark 1 (Output-alphabet size condition $|\mathcal{Y}| < |\mathcal{X}|$)**
(`\label{rem:gap_sufficient}`, line 513):
whenever $|\mathcal{Y}| < |\mathcal{X}|$, we have $H(Q^\star) < \log |\mathcal{X}|$ and
$R^\star < \log |\mathcal{X}|$. -/
theorem upperThresholdRate_lt_log_card_of_card_lt
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (W : DiscreteChannel X Y) (hcard : Fintype.card Y < Fintype.card X) :
    pmfShannonEntropyReal (optimalOutputPMF W) < Real.log (Fintype.card X : ℝ) ∧
      upperThresholdRate W < Real.log (Fintype.card X : ℝ) := by
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt_log : Real.log (Fintype.card Y : ℝ) < Real.log (Fintype.card X : ℝ) :=
    Real.log_lt_log hY_pos (Nat.cast_lt.mpr hcard)
  have hHQ : pmfShannonEntropyReal (optimalOutputPMF W) < Real.log (Fintype.card X : ℝ) :=
    lt_of_le_of_lt (pmfShannonEntropyReal_le_log_card (optimalOutputPMF W)) hlt_log
  exact ⟨hHQ, (upperThresholdRate_lt_log_card_of_entropy_optimalOutputPMF_lt hHQ).1⟩

/-- **Remark 1 (Binary channel with unequal column maxima)**
(`\label{rem:gap_sufficient}`, lines 513–514):
for every binary channel $W : \mathrm{Bool} \to \mathrm{PMF}\;\mathrm{Bool}$ with
$\max_x W(0 \mid x) \ne \max_x W(1 \mid x)$, we have $H(Q^\star) < \log 2$ and
$R^\star < \log 2$. -/
theorem upperThresholdRate_lt_log_two_of_colMax_ne
    {W : DiscreteChannel Bool Bool} (hne : colMax W false ≠ colMax W true) :
    pmfShannonEntropyReal (optimalOutputPMF W) < Real.log 2 ∧
      upperThresholdRate W < Real.log 2 := by
  have hcard : (Fintype.card Bool : ℝ) = 2 := by
    rw [Fintype.card_bool, Nat.cast_ofNat]
  have hHQ_le : pmfShannonEntropyReal (optimalOutputPMF W) ≤ Real.log 2 := by
    rw [← hcard]
    exact pmfShannonEntropyReal_le_log_card (optimalOutputPMF W)
  have hHQ_ne : pmfShannonEntropyReal (optimalOutputPMF W) ≠ Real.log 2 := by
    intro hEq
    rw [← hcard] at hEq
    have hunif : optimalOutputPMF W = PMF.uniformFintype Bool :=
      (pmfShannonEntropyReal_eq_log_card_iff (optimalOutputPMF W)).mp hEq
    have hfalse_eq_true :
        (optimalOutputPMF W false).toReal = (optimalOutputPMF W true).toReal := by
      rw [hunif, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
    rw [toReal_optimalOutputPMF_apply, toReal_optimalOutputPMF_apply] at hfalse_eq_true
    exact hne (mul_left_cancel₀ (Real.exp_pos _).ne' hfalse_eq_true)
  have hHQ_lt : pmfShannonEntropyReal (optimalOutputPMF W) < Real.log 2 :=
    lt_of_le_of_ne hHQ_le hHQ_ne
  have hRstar_lt : upperThresholdRate W < Real.log 2 := by
    rw [← hcard] at hHQ_lt ⊢
    exact (upperThresholdRate_lt_log_card_of_entropy_optimalOutputPMF_lt hHQ_lt).1
  exact ⟨hHQ_lt, hRstar_lt⟩

/-! ### Section IV-A: Consequences of Theorem 1 and Corollary 1 for Modulo-Additive Channels -/

/-- For a modulo-additive channel $W(y \mid x) = N(y - x)$ on a finite abelian group $G$,
$K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R)$ for every rate $R \le \log |G|$
(Section IV-A, line 524). -/
theorem omuraExponent_moduloAdditiveChannel_eq_dueckKornerExponent
    {G : Type*} [AddCommGroup G] [Fintype G]
    (N : PMF G) {R : ℝ} (hR : R ≤ Real.log (Fintype.card G : ℝ)) :
    omuraExponent (moduloAdditiveChannel N) R =
      (dueckKornerExponent (moduloAdditiveChannel N) R : EReal) := by
  rw [omuraExponent_eq_dueckKornerExponent_iff, upperThresholdRate_moduloAdditiveChannel]
  exact hR

/-- For a modulo-additive channel on $G$, for every rate
$R \ge R_\star = \log(|G| / m)$,
$K_{\mathrm{DK}}(R) = R - \log(|G| N_{\max})$ (Section IV-A, lines 533–537). -/
theorem dueckKornerExponent_moduloAdditiveChannel_of_lowerCriticalRate_le
    {G : Type*} [AddCommGroup G] [Fintype G]
    (N : PMF G) {R : ℝ}
    (hR : Real.log ((Fintype.card G : ℝ) / (noiseModeCount N : ℝ)) ≤ R) :
    dueckKornerExponent (moduloAdditiveChannel N) R =
      R - Real.log ((Fintype.card G : ℝ) * noiseMax N) := by
  have hR_ge : lowerCriticalRate (moduloAdditiveChannel N) ≤ R := by
    rwa [lowerCriticalRate_moduloAdditiveChannel]
  rw [(dueckKornerExponent_eq_endpointLine_iff (moduloAdditiveChannel N) R).mpr hR_ge,
    endpointLine_def, renyiCapacityInf_moduloAdditiveChannel]

/-- For a modulo-additive channel on $G$, on the interval
$[R_\star, R^\star] = [\log(|G| / m), \log |G|]$, both $K_{\mathrm{DK}}(R)$ and
$K_{\mathrm{O}}(R)$ equal $R - \log(|G| N_{\max})$ (Section IV-A, lines 533–537). -/
theorem omuraExponent_moduloAdditiveChannel_of_mem_Icc
    {G : Type*} [AddCommGroup G] [Fintype G]
    (N : PMF G) {R : ℝ}
    (hR : R ∈ Set.Icc
      (Real.log ((Fintype.card G : ℝ) / (noiseModeCount N : ℝ)))
      (Real.log (Fintype.card G : ℝ))) :
    omuraExponent (moduloAdditiveChannel N) R =
      ((R - Real.log ((Fintype.card G : ℝ) * noiseMax N) : ℝ) : EReal) := by
  have hIcc : R ∈ Set.Icc
      (lowerCriticalRate (moduloAdditiveChannel N))
      (upperThresholdRate (moduloAdditiveChannel N)) := by
    rwa [lowerCriticalRate_moduloAdditiveChannel, upperThresholdRate_moduloAdditiveChannel]
  rw [(omuraExponent_eq_endpointLine_iff (moduloAdditiveChannel N) R).mpr hIcc,
    endpointLine_def, renyiCapacityInf_moduloAdditiveChannel]

/-- At the maximal rate $R = \log |G|$, the common value of $K_{\mathrm{DK}}(\log |G|)$ and
$K_{\mathrm{O}}(\log |G|)$ for a modulo-additive channel is $\log(1 / N_{\max})$
(Section IV-A, lines 540–541). -/
theorem dueckKornerExponent_moduloAdditiveChannel_log_card
    {G : Type*} [AddCommGroup G] [Fintype G] (N : PMF G) :
    dueckKornerExponent (moduloAdditiveChannel N) (Real.log (Fintype.card G : ℝ)) =
      Real.log (1 / noiseMax N) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNmax_pos : 0 < noiseMax N := noiseMax_pos N
  have hRstar : lowerCriticalRate (moduloAdditiveChannel N) ≤ Real.log (Fintype.card G : ℝ) := by
    rw [← upperThresholdRate_moduloAdditiveChannel N]
    exact lowerCriticalRate_le_upperThresholdRate (moduloAdditiveChannel N)
  rw [(dueckKornerExponent_eq_endpointLine_iff (moduloAdditiveChannel N) _).mpr hRstar,
    endpointLine_def, renyiCapacityInf_moduloAdditiveChannel,
    Real.log_mul hcard_pos.ne' hNmax_pos.ne', one_div, Real.log_inv]
  ring

/-- At the maximal rate $R = \log |G|$, Omura's strong converse exponent of a modulo-additive
channel equals $\log(1 / N_{\max})$ (Section IV-A, lines 540–541). -/
theorem omuraExponent_moduloAdditiveChannel_log_card
    {G : Type*} [AddCommGroup G] [Fintype G] (N : PMF G) :
    omuraExponent (moduloAdditiveChannel N) (Real.log (Fintype.card G : ℝ)) =
      ((Real.log (1 / noiseMax N) : ℝ) : EReal) := by
  rw [omuraExponent_moduloAdditiveChannel_eq_dueckKornerExponent N le_rfl,
    dueckKornerExponent_moduloAdditiveChannel_log_card]

/-! ### Section IV-B: Consequences of Theorem 1 for the Binary Erasure Channel -/

/-- For the binary erasure channel with erasure probability $\epsilon \in (0, 1)$,
$K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R)$ if and only if $R \le h(1 / (2 - \epsilon))$
(Section IV-B, line 576). -/
theorem omuraExponent_binaryErasureChannel_eq_dueckKornerExponent_iff
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) (R : ℝ) :
    omuraExponent (binaryErasureChannel ε hε0 hε1) R =
      (dueckKornerExponent (binaryErasureChannel ε hε0 hε1) R : EReal) ↔
      R ≤ Real.binEntropy (1 / (2 - ε)) := by
  rw [omuraExponent_eq_dueckKornerExponent_iff,
    upperThresholdRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt]

/-- For the binary erasure channel with $\epsilon \in (0, 1)$, for every rate
$R \ge R_\star = \frac{2(1 - \epsilon)}{2 - \epsilon} \log 2$,
$K_{\mathrm{DK}}(R) = R - \log(2 - \epsilon)$ (Section IV-B, lines 576–581). -/
theorem dueckKornerExponent_binaryErasureChannel_of_lowerCriticalRate_le
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {R : ℝ} (hR : 2 * (1 - ε) / (2 - ε) * Real.log 2 ≤ R) :
    dueckKornerExponent (binaryErasureChannel ε hε0 hε1) R =
      R - Real.log (2 - ε) := by
  have hR_ge : lowerCriticalRate (binaryErasureChannel ε hε0 hε1) ≤ R := by
    rwa [lowerCriticalRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt]
  rw [(dueckKornerExponent_eq_endpointLine_iff (binaryErasureChannel ε hε0 hε1) R).mpr hR_ge,
    endpointLine_def, renyiCapacityInf_binaryErasureChannel]

/-- For the binary erasure channel with $\epsilon \in (0, 1)$, on the interval
$[R_\star, R^\star] = [\frac{2(1 - \epsilon)}{2 - \epsilon} \log 2, h(\frac{1}{2 - \epsilon})]$,
$K_{\mathrm{O}}(R) = K_{\mathrm{DK}}(R) = R - \log(2 - \epsilon)$
(Section IV-B, lines 576–580). -/
theorem omuraExponent_binaryErasureChannel_of_mem_Icc
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {R : ℝ}
    (hR : R ∈ Set.Icc
      (2 * (1 - ε) / (2 - ε) * Real.log 2)
      (Real.binEntropy (1 / (2 - ε)))) :
    omuraExponent (binaryErasureChannel ε hε0 hε1) R =
      ((R - Real.log (2 - ε) : ℝ) : EReal) := by
  have hIcc : R ∈ Set.Icc
      (lowerCriticalRate (binaryErasureChannel ε hε0 hε1))
      (upperThresholdRate (binaryErasureChannel ε hε0 hε1)) := by
    rwa [lowerCriticalRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt,
      upperThresholdRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt]
  rw [(omuraExponent_eq_endpointLine_iff (binaryErasureChannel ε hε0 hε1) R).mpr hIcc,
    endpointLine_def, renyiCapacityInf_binaryErasureChannel]

/-- Value of Dueck and Körner's strong converse exponent of the binary erasure channel at
$R = \log 2$: $K_{\mathrm{DK}}(\log 2) = \log \frac{2}{2 - \epsilon}$
(Section IV-B, line 586). -/
theorem dueckKornerExponent_binaryErasureChannel_log_two
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    dueckKornerExponent (binaryErasureChannel ε hε0 hε1) (Real.log 2) =
      Real.log (2 / (2 - ε)) := by
  have hRstar_lt :
      lowerCriticalRate (binaryErasureChannel ε hε0 hε1) ≤ Real.log 2 :=
    (lowerCriticalRate_le_upperThresholdRate (binaryErasureChannel ε hε0 hε1)).trans
      (upperThresholdRate_binaryErasureChannel_lt_log_two ε hε0 hε1 hε_pos hε_lt).le
  rw [lowerCriticalRate_binaryErasureChannel ε hε0 hε1 hε_pos hε_lt] at hRstar_lt
  rw [dueckKornerExponent_binaryErasureChannel_of_lowerCriticalRate_le
      hε0 hε1 hε_pos hε_lt hRstar_lt,
    Real.log_div two_ne_zero (by linarith)]

/-- Exact positive gap $K_{\mathrm{O}}(\log 2) - K_{\mathrm{DK}}(\log 2) =
\frac{1}{2} \log(1 + \frac{\epsilon^2}{4(1 - \epsilon)}) > 0$ for the binary erasure channel at
rate $R = \log 2$ (Section IV-B, lines 584–588). -/
theorem omuraExponentReal_sub_dueckKornerExponent_binaryErasureChannel_log_two
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    omuraExponentReal (binaryErasureChannel ε hε0 hε1) (Real.log 2) -
      dueckKornerExponent (binaryErasureChannel ε hε0 hε1) (Real.log 2) =
      (1 / 2 : ℝ) * Real.log (1 + ε ^ 2 / (4 * (1 - ε))) ∧
      0 < omuraExponentReal (binaryErasureChannel ε hε0 hε1) (Real.log 2) -
        dueckKornerExponent (binaryErasureChannel ε hε0 hε1) (Real.log 2) := by
  rw [omuraExponentReal_binaryErasureChannel_log_two ε hε0 hε1 hε_lt,
    dueckKornerExponent_binaryErasureChannel_log_two hε0 hε1 hε_pos hε_lt,
    omura_dueckKorner_gap_binaryErasureChannel_log_two hε_lt]
  exact ⟨rfl, omura_dueckKorner_gap_binaryErasureChannel_log_two_pos hε_pos hε_lt⟩

end Papers.arxiv_2610_05791
