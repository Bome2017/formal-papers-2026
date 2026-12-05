module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14731.UpperSingleMachine

/-!
# Single-Machine Local SGD Bound under Uniform Heterogeneity (`\mathcal{P}^{H, B, \sigma}_\zeta`)

This module formalizes Appendix E and the Section 3.3 regime comparison from
`arXiv:2607.14731v1`, proved under standard Lean axioms:
* Lemma 15 (`lsgd_zeta_single_machine_step`), the single-machine-style one-step recursion for
  `D(t)` over `\mathcal{P}^{H, B, \sigma}` derived directly from `descent_seqB_seqD`;
* The uniform-heterogeneity trajectory bound `InZetaClassAt.seqV_le` / `maxV_le`;
* The tuned step-size `zetaStepsize` and Theorems 3 and 8 (`localSGD_zeta_rate`) with explicit
  constant `9`;
* The Section 3.3 / Appendix E regime comparisons `zeta_term_le_of_le` and `sigma_term_le_of_le`.

## Main declarations

* `Papers.arxiv_2607_14731.InProblemClassAt.lsgd_zeta_single_machine_step`: one-step recursion
  for `D(t)` (Lemma 15).
* `Papers.arxiv_2607_14731.InZetaClassAt.seqV_le`,
  `Papers.arxiv_2607_14731.InZetaClassAt.maxV_le`: uniform-heterogeneity trajectory bounds.
* `Papers.arxiv_2607_14731.zetaStepsize`,
  `Papers.arxiv_2607_14731.InZetaClassAt.localSGD_zeta_rate`,
  `Papers.arxiv_2607_14731.InZetaClass.localSGD_zeta_rate`: tuned step-size and convergence
  rate over `\mathcal{P}^{H, B, \sigma}_{\zeta}` (Theorems 3 and 8).
* `Papers.arxiv_2607_14731.zeta_term_le_of_le`,
  `Papers.arxiv_2607_14731.sigma_term_le_of_le`: Section 3.3 / Appendix E regime comparisons
  against Theorem 6 consensus terms.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 3.3 (`\label{thm:lsgd_zeta_informal}`, lines 775–801):
  `InZetaClass.localSGD_zeta_rate`, `zeta_term_le_of_le`, `sigma_term_le_of_le`.
* Appendix E (`\label{thm:lsgd_zeta}`, lines
  1790–2216): `zetaStepsize`, `lsgd_zeta_single_machine_step`, `InZetaClassAt.localSGD_zeta_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. One-Step Recursion and Uniform-Heterogeneity Trajectory Bound (Lemma 15) -/

section ZetaStep

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Lemma 15** (`\label{lem:lsgd_zeta_single_machine_step}`, `neurips_2026.tex`, lines
1840–2082): for `h : InProblemClassAt P H B σ xStar`, `0 < η`, and `η * H ≤ 1 / 4`,
`seqD P K η xStar t ≤ (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η + η * σ ^ 2 +
2 * η * seqV P K η t + 2 * Real.sqrt (seqV P K η t * seqC P K η t)`. -/
theorem lsgd_zeta_single_machine_step (h : InProblemClassAt P H B σ xStar)
    (K : ℕ) {η : ℝ} (hη : 0 < η) (hηH : η * H ≤ 1 / 4) (t : ℕ) :
    seqD P K η xStar t ≤
      (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
        η * σ ^ 2 + 2 * η * seqV P K η t + 2 * Real.sqrt (seqV P K η t * seqC P K η t) := by
  have h1 := (h.descent_seqB_seqD K hη hηH t).1
  have hR := (h.seqR_sandwich K η t).1
  linarith

end InProblemClassAt

namespace InZetaClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Stepwise trajectory heterogeneity bound `seqV P K η t ≤ ζ ^ 2` under
`InZetaClassAt P H B σ ζ xStar`. -/
theorem seqV_le (h : InZetaClassAt P H B σ ζ xStar) (K : ℕ) (η : ℝ) (t : ℕ) :
    seqV P K η t ≤ ζ ^ 2 := by
  rcases inZetaClassAt_iff.mp h with ⟨hP, hUnif⟩
  have hζ := (hasUniformHeterogeneity_iff.mp hUnif).2
  have : IsProbabilityMeasure (P.histLaw t) := hP.isProbabilityMeasure_histLaw t
  rw [seqV_def]
  have hcomm : finAvg (fun m : Fin M ↦ ∫ ω,
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2 ∂(P.histLaw t)) =
      ∫ ω, finAvg (fun m : Fin M ↦
        ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2)
        ∂(P.histLaw t) := by
    simp only [finAvg_def]
    rw [← integral_finsetSum Finset.univ fun m _ ↦
      hP.integrable_norm_gradF_sub_globalGrad_sq K η t m, ← integral_const_mul]
  have hL_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
      ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
      (P.histLaw t) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      hP.integrable_norm_gradF_sub_globalGrad_sq K η t m).const_mul _
  rw [hcomm]
  refine (integral_mono hL_int (integrable_const (ζ ^ 2)) fun ω ↦
    hζ (ghostIter P K η t ω)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Horizon-maximum trajectory heterogeneity bound `maxV P K R η ≤ ζ ^ 2` under
`InZetaClassAt P H B σ ζ xStar`. -/
theorem maxV_le (h : InZetaClassAt P H B σ ζ xStar) (K R : ℕ) (η : ℝ) :
    maxV P K R η ≤ ζ ^ 2 :=
  maxV_le_iff.mpr fun t _ ↦ h.seqV_le K η t

end InZetaClassAt

end ZetaStep

/-! ### 2. Tuned Step-Size and Uniform-Heterogeneity Rate (Theorems 3 & 8) -/

section ZetaRate

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Tuned step-size `\eta = \min\{\frac{1}{4H}, \frac{B}{\sigma \sqrt{KR}},
\frac{B}{\zeta K \sqrt{R}}\}` for Theorem 8 (`neurips_2026.tex`, lines 1800–1808), guarded
against zero denominators. -/
def zetaStepsize (H B σ ζ : ℝ) (K R : ℕ) : ℝ :=
  if 0 < H then
    let t1 := 1 / (4 * H)
    let t2 := if 0 < σ ∧ 0 < K ∧ 0 < R then
      min t1 (B / (σ * Real.sqrt ((K : ℝ) * R))) else t1
    if 0 < ζ ∧ 0 < K ∧ 0 < R then
      min t2 (B / (ζ * (K : ℝ) * Real.sqrt R)) else t2
  else 0

/-- Definitional formula for `zetaStepsize`. -/
theorem zetaStepsize_def (H B σ ζ : ℝ) (K R : ℕ) :
    zetaStepsize H B σ ζ K R =
      if 0 < H then
        let t1 := 1 / (4 * H)
        let t2 := if 0 < σ ∧ 0 < K ∧ 0 < R then
          min t1 (B / (σ * Real.sqrt ((K : ℝ) * R))) else t1
        if 0 < ζ ∧ 0 < K ∧ 0 < R then
          min t2 (B / (ζ * (K : ℝ) * Real.sqrt R)) else t2
      else 0 := by rfl

/-- In the generic positive regime (`0 < H`, `0 < σ`, `0 < ζ`, `0 < K`, `0 < R`, with
arbitrary `0 ≤ B`), `zetaStepsize` equals the literal 3-term minimum from Theorem 8
(`neurips_2026.tex`, lines 1800–1808). -/
@[simp]
theorem zetaStepsize_of_pos {H B σ ζ : ℝ} {K R : ℕ}
    (hH : 0 < H) (hσ : 0 < σ) (hζ : 0 < ζ) (hK : 0 < K) (hR : 0 < R) :
    zetaStepsize H B σ ζ K R =
      min (1 / (4 * H)) (min (B / (σ * Real.sqrt ((K : ℝ) * R)))
        (B / (ζ * (K : ℝ) * Real.sqrt R))) := by
  simp [zetaStepsize_def, hH, hσ, hζ, hK, hR, min_assoc]

private theorem ite_min_nonneg_zeta {a b : ℝ} (p : Prop) [Decidable p]
    (ha : 0 ≤ a) (hb : p → 0 ≤ b) : 0 ≤ (if p then min a b else a) := by
  split_ifs with hp
  · exact le_min ha (hb hp)
  · exact ha

private theorem ite_min_pos_zeta {a b : ℝ} (p : Prop) [Decidable p]
    (ha : 0 < a) (hb : p → 0 < b) : 0 < (if p then min a b else a) := by
  split_ifs with hp
  · exact lt_min ha (hb hp)
  · exact ha

private theorem zetaStepsize_nonneg (H B σ ζ : ℝ) (K R : ℕ) (hB : 0 ≤ B) :
    0 ≤ zetaStepsize H B σ ζ K R := by
  rw [zetaStepsize_def]
  by_cases hH : 0 < H
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
    refine ite_min_nonneg_zeta _ (ite_min_nonneg_zeta _ (by positivity)
      fun h ↦ by have := h.1; positivity)
      fun h ↦ by have := h.1; positivity
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hH hc).elim)]

private theorem zetaStepsize_pos {H B σ ζ : ℝ} {K R : ℕ}
    (hH : 0 < H) (hB : 0 < B) (hK : 0 < K) (hR : 0 < R) :
    0 < zetaStepsize H B σ ζ K R := by
  rw [zetaStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
  refine ite_min_pos_zeta _ (ite_min_pos_zeta _ (by positivity)
    fun h ↦ by have := h.1; positivity)
    fun h ↦ by have := h.1; positivity

namespace InZetaClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Theorem 8** (`\label{thm:lsgd_zeta}`, `neurips_2026.tex`, lines 1797–2213): for any
`h : InZetaClassAt P H B σ ζ xStar`, `1 ≤ K`, and `1 ≤ R`, Local SGD with
`zetaStepsize H B σ ζ K R` satisfies
`\mathbb{E}[F(\hat{x}^{\mathrm{Local\text{-}SGD}}) - F(x^\star)] ≤
  9 * (H * B ^ 2 / (K * R) + σ * B / √(K * R) + ζ * B / √R)`. -/
theorem localSGD_zeta_rate (h : InZetaClassAt P H B σ ζ xStar)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∫ ω, (P.globalObj (localSGDOutput P K R (zetaStepsize H B σ ζ K R) ω) -
        P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      9 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
        ζ * B / Real.sqrt R) := by
  rcases inZetaClassAt_iff.mp h with ⟨hP, hUnif⟩
  have hζ0 : 0 ≤ ζ := (hasUniformHeterogeneity_iff.mp hUnif).1
  have hH0 := hP.H_nonneg
  have hB0 := hP.B_nonneg
  have hσ0 := hP.sigma_nonneg
  have hrhs_nonneg : 0 ≤ 9 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
      ζ * B / Real.sqrt R) := by positivity
  rcases eq_or_lt_of_le hH0 with hH_eq | hH_pos
  · have hzero : (fun ω ↦ P.globalObj (localSGDOutput P K R (zetaStepsize H B σ ζ K R) ω) -
        P.globalObj xStar) = fun _ ↦ 0 := by
      ext ω; rw [hP.globalObj_eq_xStar_of_H_eq_zero hH_eq.symm, sub_self]
    rw [hzero, integral_zero]; exact hrhs_nonneg
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKR_nat : 0 < K * R := Nat.mul_pos hK hR
  have htelescope : ∀ {η : ℝ}, 0 < η → η * H ≤ 1 / 4 →
      ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        B ^ 2 / (η * K * R) + 8 * η * K * ζ ^ 2 + 8 * η * σ ^ 2 := by
    intro η hη hηH
    have hV_ub : maxV P K R η ≤ ζ ^ 2 := h.maxV_le K R η
    have hC_ub : maxC P K R η ≤ 3 * η ^ 2 * (K : ℝ) ^ 2 * ζ ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
      have hC := hP.maxC_le_of_maxV (R := R) hK hη.le (by linarith only [hηH])
      have hmul : 3 * η ^ 2 * (K : ℝ) ^ 2 * maxV P K R η ≤
          3 * η ^ 2 * (K : ℝ) ^ 2 * ζ ^ 2 := mul_le_mul_of_nonneg_left hV_ub (by positivity)
      linarith only [hC, hmul]
    have hsqrt_C : Real.sqrt (maxC P K R η) ≤
        Real.sqrt 3 * η * K * ζ + Real.sqrt 3 * η * Real.sqrt K * σ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, hC_ub.trans ?_⟩
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
      have hcross : 0 ≤ 2 * (Real.sqrt 3 * η * K * ζ) * (Real.sqrt 3 * η * Real.sqrt K * σ) := by
        positivity
      have hexp : (Real.sqrt 3 * η * K * ζ + Real.sqrt 3 * η * Real.sqrt K * σ) ^ 2 =
          3 * η ^ 2 * (K : ℝ) ^ 2 * ζ ^ 2 + 3 * η ^ 2 * K * σ ^ 2 +
            2 * (Real.sqrt 3 * η * K * ζ) * (Real.sqrt 3 * η * Real.sqrt K * σ) := by
        rw [add_sq]
        simp only [mul_pow, hsq3, hsqK]
        ring
      linarith only [hcross, hexp]
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hD_step : ∀ t : ℕ, t ≤ K * R →
        seqD P K η xStar t ≤
          (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
            8 * η * K * ζ ^ 2 + 8 * η * σ ^ 2 := fun t ht ↦ by
      have hrec := hP.lsgd_zeta_single_machine_step K hη hηH t
      have hV_t : seqV P K η t ≤ ζ ^ 2 := (le_maxV ht).trans hV_ub
      have hC_t : seqC P K η t ≤ maxC P K R η := le_maxC ht
      have hVC_t : Real.sqrt (seqV P K η t * seqC P K η t) ≤
          ζ * Real.sqrt (maxC P K R η) := by
        rw [← Real.sqrt_sq hζ0, ← Real.sqrt_mul (sq_nonneg ζ)]
        exact Real.sqrt_le_sqrt (mul_le_mul hV_t hC_t (seqC_nonneg P K η t) (sq_nonneg ζ))
      have hcross : 2 * Real.sqrt (seqV P K η t * seqC P K η t) ≤
          2 * Real.sqrt 3 * η * K * ζ ^ 2 +
            2 * Real.sqrt 3 * η * (Real.sqrt K * ζ * σ) := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_C (by positivity : 0 ≤ 2 * ζ)
        have hm2 := ((mul_le_mul_of_nonneg_left hVC_t zero_le_two).trans_eq
          (mul_assoc _ _ _).symm).trans hm
        refine hm2.trans_eq ?_
        ring
      have hamgm : 2 * (Real.sqrt K * ζ * σ) ≤ K * ζ ^ 2 + σ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt K * ζ - σ) ^ 2 := sq_nonneg _
        have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
        have hexp : (Real.sqrt K * ζ - σ) ^ 2 =
            K * ζ ^ 2 - 2 * (Real.sqrt K * ζ * σ) + σ ^ 2 := by
          rw [sub_sq, mul_pow, hsqK]; ring
        linarith only [hsq, hexp]
      have hcross2 : 2 * Real.sqrt 3 * η * (Real.sqrt K * ζ * σ) ≤
          Real.sqrt 3 * η * (K * ζ ^ 2 + σ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ Real.sqrt 3 * η)
        calc
          2 * Real.sqrt 3 * η * (Real.sqrt K * ζ * σ)
            = Real.sqrt 3 * η * (2 * (Real.sqrt K * ζ * σ)) := by ring
          _ ≤ Real.sqrt 3 * η * (K * ζ ^ 2 + σ ^ 2) := hm
      have h2V : 2 * η * seqV P K η t ≤ 2 * η * K * ζ ^ 2 := by
        have h1 : 2 * η * seqV P K η t ≤ 2 * η * ζ ^ 2 :=
          mul_le_mul_of_nonneg_left hV_t (by positivity)
        have h2 : 2 * η * ζ ^ 2 ≤ 2 * η * K * ζ ^ 2 := by
          calc
            2 * η * ζ ^ 2 = (2 * η * ζ ^ 2) * 1 := by ring
            _ ≤ (2 * η * ζ ^ 2) * K := mul_le_mul_of_nonneg_left hK_ge (by positivity)
            _ = 2 * η * K * ζ ^ 2 := by ring
        exact h1.trans h2
      have hcoef_ζ : 2 + 3 * Real.sqrt 3 ≤ 8 := by linarith only [hsqrt3_le]
      have hcoef_σ : 1 + Real.sqrt 3 ≤ 8 := by linarith only [hsqrt3_le]
      have hζ_term : (2 + 3 * Real.sqrt 3) * (η * K * ζ ^ 2) ≤ 8 * (η * K * ζ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef_ζ (by positivity)
      have hσ_term : (1 + Real.sqrt 3) * (η * σ ^ 2) ≤ 8 * (η * σ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef_σ (by positivity)
      have hid1 : η * σ ^ 2 + 2 * η * K * ζ ^ 2 +
          (2 * Real.sqrt 3 * η * K * ζ ^ 2 + Real.sqrt 3 * η * (K * ζ ^ 2 + σ ^ 2)) =
          (2 + 3 * Real.sqrt 3) * (η * K * ζ ^ 2) + (1 + Real.sqrt 3) * (η * σ ^ 2) := by
        ring
      linarith only [hrec, h2V, hcross, hcross2, hζ_term, hσ_term, hid1]
    have hj := hP.integral_globalObj_localSGDOutput_sub_le hKR_nat η
    have hsum : ∑ t ∈ Finset.range (K * R), seqD P K η xStar t ≤
        (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η +
          ((K : ℝ) * R) * (8 * η * K * ζ ^ 2 + 8 * η * σ ^ 2) := by
      calc
        ∑ t ∈ Finset.range (K * R), seqD P K η xStar t
          ≤ ∑ t ∈ Finset.range (K * R),
              ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
                (8 * η * K * ζ ^ 2 + 8 * η * σ ^ 2)) :=
            Finset.sum_le_sum fun t ht ↦ (hD_step t (Finset.mem_range.mp ht).le).trans_eq (by ring)
        _ = (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η +
              ((K : ℝ) * R) * (8 * η * K * ζ ^ 2 + 8 * η * σ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' _ (K * R),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have hb0 := (hP.seqB_zero K η).2
    have hbT := seqB_nonneg P K η xStar (K * R)
    have h1 : (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η ≤ B ^ 2 / η := by
      gcongr; linarith only [hb0, hbT]
    have h2 := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add h1 le_rfl))
      (by positivity : 0 ≤ ((K * R : ℕ) : ℝ)⁻¹)
    rw [Nat.cast_mul] at h2
    refine hj.trans (h2.trans_eq ?_)
    field_simp [hK_pos.ne', hR_pos.ne', hη.ne']; ring
  set η := zetaStepsize H B σ ζ K R
  set c1 : ℝ := 1 / (4 * H)
  set c2 : ℝ := B / (σ * Real.sqrt ((K : ℝ) * R))
  set c3 : ℝ := B / (ζ * (K : ℝ) * Real.sqrt R)
  set t2 : ℝ := if 0 < σ ∧ 0 < K ∧ 0 < R then min c1 c2 else c1
  have hη_eq : η = if 0 < ζ ∧ 0 < K ∧ 0 < R then min t2 c3 else t2 := by
    dsimp only [η]; rw [zetaStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH_pos).elim)]
  have ht2_le : t2 ≤ c1 := by
    dsimp only [t2]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le_t2 : η ≤ t2 := by
    rw [hη_eq]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le1 : η ≤ c1 := hη_le_t2.trans ht2_le
  have hη_le2 : 0 < σ → η ≤ c2 := fun hσ ↦ by
    have ht2_c2 : t2 ≤ c2 := by
      dsimp only [t2]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hσ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t2.trans ht2_c2
  have hη_le3 : 0 < ζ → η ≤ c3 := fun hζ ↦ by
    rw [hη_eq, ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hζ, hK, hR⟩).elim)]
    exact min_le_right _ _
  have hη_cases : η = c1 ∨ (0 < σ ∧ η = c2) ∨ (0 < ζ ∧ η = c3) := by
    have h2 : t2 = c1 ∨ (0 < σ ∧ t2 = c2) := by
      dsimp only [t2]; split_ifs with hc
      · rcases min_cases c1 c2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h3 : η = t2 ∨ (0 < ζ ∧ η = c3) := by
      rw [hη_eq]; split_ifs with hc
      · rcases min_cases t2 c3 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    rcases h3 with h3a | h3b
    · rw [h3a]
      rcases h2 with h2a | h2b
      · exact Or.inl h2a
      · exact Or.inr (Or.inl h2b)
    · exact Or.inr (Or.inr h3b)
  have hη_nonneg : 0 ≤ η := zetaStepsize_nonneg H B σ ζ K R hB0
  have hηH : η * H ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_right hη_le1 hH_pos.le
    rwa [show c1 * H = 1 / 4 by dsimp only [c1]; field_simp [hH_pos.ne']] at hm
  rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
  · have hxStar0 : xStar = 0 := norm_le_zero_iff.mp (hB_eq ▸ hP.norm_xStar_le)
    by_cases hη0 : η = 0
    · have hint0 : ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar)
          ∂(P.histLaw (K * R)) = 0 := by rw [hη0]; simp [hxStar0]
      exact hint0 ▸ hrhs_nonneg
    · have hη_pos : 0 < η := lt_of_le_of_ne hη_nonneg (Ne.symm hη0)
      have hσ_eq : σ = 0 := by
        by_contra hne
        have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hne)
        have hle := hη_le2 hσ_pos
        dsimp only [c2] at hle
        rw [← hB_eq, zero_div] at hle
        linarith only [hle, hη_pos]
      have hζ_eq : ζ = 0 := by
        by_contra hne
        have hζ_pos : 0 < ζ := lt_of_le_of_ne hζ0 (Ne.symm hne)
        have hle := hη_le3 hζ_pos
        dsimp only [c3] at hle
        rw [← hB_eq, zero_div] at hle
        linarith only [hle, hη_pos]
      have hrate := htelescope hη_pos hηH
      rw [← hB_eq, hσ_eq, hζ_eq] at hrate
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        add_zero] at hrate
      exact hrate.trans hrhs_nonneg
  · have hη_pos : 0 < η := zetaStepsize_pos hH_pos hB_pos hK hR
    have hrate := htelescope hη_pos hηH
    set T1 : ℝ := H * B ^ 2 / ((K : ℝ) * R)
    set T2 : ℝ := σ * B / Real.sqrt ((K : ℝ) * R)
    set T3 : ℝ := ζ * B / Real.sqrt R
    have hT1 : 0 ≤ T1 := by dsimp only [T1]; positivity
    have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
    have hT3 : 0 ≤ T3 := by dsimp only [T3]; positivity
    have hterm_sig : 8 * η * σ ^ 2 ≤ 8 * T2 := by
      rcases eq_or_lt_of_le hσ0 with hσ_eq | hσ_pos
      · have h0 : 8 * η * σ ^ 2 = 0 := by rw [← hσ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT2
      · have hm := mul_le_mul_of_nonneg_left (hη_le2 hσ_pos) (by positivity : 0 ≤ 8 * σ ^ 2)
        have hm' : 8 * η * σ ^ 2 ≤ 8 * σ ^ 2 * c2 := by linarith only [hm]
        refine hm'.trans_eq ?_
        dsimp only [c2, T2]
        have hsqrtKR : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        field_simp [hσ_pos.ne', hsqrtKR]
    have hterm_zeta : 8 * η * K * ζ ^ 2 ≤ 8 * T3 := by
      rcases eq_or_lt_of_le hζ0 with hζ_eq | hζ_pos
      · have h0 : 8 * η * K * ζ ^ 2 = 0 := by rw [← hζ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT3
      · have hm := mul_le_mul_of_nonneg_left (hη_le3 hζ_pos)
          (by positivity : 0 ≤ 8 * (K : ℝ) * ζ ^ 2)
        have hm' : 8 * η * K * ζ ^ 2 ≤ 8 * (K : ℝ) * ζ ^ 2 * c3 := by linarith only [hm]
        refine hm'.trans_eq ?_
        dsimp only [c3, T3]
        have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hζ_pos.ne', hK_pos.ne', hsqrtR]
    have hterm_B : B ^ 2 / (η * K * R) ≤ 4 * T1 + T2 + T3 := by
      have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
      have hsqKR : Real.sqrt ((K : ℝ) * R) ^ 2 = K * R :=
        Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
      have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
      have hsqrtKR : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
      rcases hη_cases with h1 | ⟨hσ_pos, h2⟩ | ⟨hζ_pos, h3⟩
      · have heq : B ^ 2 / (η * K * R) = 4 * T1 := by
          rw [h1]; dsimp only [c1, T1]; field_simp [hH_pos.ne', hK_pos.ne', hR_pos.ne']
        linarith only [heq, hT2, hT3]
      · have heq : B ^ 2 / (η * K * R) = T2 := by
          rw [h2]; dsimp only [c2, T2]
          field_simp [hB_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne', hsqrtKR]
          nlinarith only [hsqKR]
        linarith only [heq, hT1, hT3]
      · have heq : B ^ 2 / (η * K * R) = T3 := by
          rw [h3]; dsimp only [c3, T3]
          field_simp [hB_pos.ne', hζ_pos.ne', hK_pos.ne', hR_pos.ne', hsqrtR]
          nlinarith only [hsqR]
        linarith only [heq, hT1, hT2]
    linarith only [hrate, hterm_sig, hterm_zeta, hterm_B, hT1, hT2, hT3]

end InZetaClassAt

/-- **Theorem 3** (`\label{thm:lsgd_zeta_informal}`, `neurips_2026.tex`, lines 775–780):
existential `\mathcal{P}^{H, B, \sigma}_{\zeta}` form of Theorem 8. -/
theorem InZetaClass.localSGD_zeta_rate {P : ProblemInstance M d 𝒵} {H B σ ζ : ℝ}
    (h : InZetaClass P H B σ ζ) {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B ∧
      ∫ ω, (P.globalObj (localSGDOutput P K R (zetaStepsize H B σ ζ K R) ω) -
          P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        9 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
          ζ * B / Real.sqrt R) := by
  rw [inZetaClass_iff] at h
  rcases h with ⟨xStar, hx⟩
  have hP := (inZetaClassAt_iff.mp hx).1
  exact ⟨xStar, hP.isMinOn, hP.norm_xStar_le, hx.localSGD_zeta_rate hK hR⟩

end ZetaRate

/-! ### 3. Section 3.3 / Appendix E Regime Comparison against Consensus Terms -/

section RegimeComparison

private theorem rpow_third_pow_three_zeta {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_two_thirds_pow_three_zeta {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

/-- **Section 3.3 / Appendix E heterogeneity regime comparison** (`neurips_2026.tex`, lines
786–801, 2215): whenever `1 ≤ R`, `0 ≤ H`, `0 ≤ B`, and `ζ ≤ H * B / Real.sqrt R` (including all
`0 ≤ ζ`), `ζ * B / Real.sqrt R ≤ (H * ζ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem zeta_term_le_of_le {H B ζ : ℝ} {R : ℕ} (hR : 1 ≤ R) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hle : ζ ≤ H * B / Real.sqrt R) :
    ζ * B / Real.sqrt R ≤ (H * ζ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ) := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hcube : (ζ * B / Real.sqrt R) ^ 3 ≤
      ((H * ζ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
    have hmul : ζ * Real.sqrt R ≤ H * B := (le_div_iff₀ hsqrtR_pos).mp hle
    have hmul3 : ζ ^ 3 * B ^ 3 * Real.sqrt R ≤ H * ζ ^ 2 * B ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ζ ^ 2 * B ^ 3)
      linarith only [hm,
        show (ζ * Real.sqrt R) * (ζ ^ 2 * B ^ 3) = ζ ^ 3 * B ^ 3 * Real.sqrt R by ring,
        show (H * B) * (ζ ^ 2 * B ^ 3) = H * ζ ^ 2 * B ^ 4 by ring]
    have hL : (ζ * B / Real.sqrt R) ^ 3 = ζ ^ 3 * B ^ 3 * Real.sqrt R / (R : ℝ) ^ 2 := by
      rw [div_pow, mul_pow,
        div_eq_div_iff (pow_ne_zero 3 hsqrtR_pos.ne') (pow_ne_zero 2 hR_pos.ne')]
      have h4 : Real.sqrt R ^ 4 = (R : ℝ) ^ 2 := by
        rw [show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, hsqR]
      calc (ζ ^ 3 * B ^ 3) * (R : ℝ) ^ 2 = ζ ^ 3 * B ^ 3 * Real.sqrt R ^ 4 := by rw [h4]
        _ = ζ ^ 3 * B ^ 3 * Real.sqrt R * Real.sqrt R ^ 3 := by ring
    have hR_eq : ((H * ζ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / (R : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
        H * ζ ^ 2 * B ^ 4 / (R : ℝ) ^ 2 := by
      rw [div_pow, rpow_third_pow_three_zeta (by positivity),
        rpow_two_thirds_pow_three_zeta hR_pos.le]
    rw [hL, hR_eq]
    gcongr
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- **Section 3.3 / Appendix E noise regime comparison** (`neurips_2026.tex`, lines 786–801,
2215): whenever `1 ≤ K`, `1 ≤ R`, `0 ≤ H`, `0 ≤ B`, and `σ ≤ H * B * Real.sqrt (K / R)`
(including all `0 ≤ σ`), `σ * B / Real.sqrt (K * R) ≤
  (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) / ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))`. -/
theorem sigma_term_le_of_le {H B σ : ℝ} {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hle : σ ≤ H * B * Real.sqrt ((K : ℝ) / R)) :
    σ * B / Real.sqrt ((K : ℝ) * R) ≤
      (H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
        ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsqrtKR_pos : 0 < Real.sqrt ((K : ℝ) * R) := Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)
  have hsqKR : Real.sqrt ((K : ℝ) * R) ^ 2 = K * R :=
    Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
  have hcube : (σ * B / Real.sqrt ((K : ℝ) * R)) ^ 3 ≤
      ((H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
        ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) ^ 3 := by
    have hprod_sqrt : Real.sqrt ((K : ℝ) / R) * Real.sqrt ((K : ℝ) * R) = K := by
      rw [← Real.sqrt_mul (by positivity),
        show ((K : ℝ) / R) * ((K : ℝ) * R) = (K : ℝ) ^ 2 by field_simp [hR_pos.ne'],
        Real.sqrt_sq hK_pos.le]
    have hmul : σ * Real.sqrt ((K : ℝ) * R) ≤ H * B * K := by
      have hm := mul_le_mul_of_nonneg_right hle hsqrtKR_pos.le
      refine hm.trans_eq ?_
      rw [mul_assoc, hprod_sqrt]
    have hmul3 : σ ^ 3 * B ^ 3 * Real.sqrt ((K : ℝ) * R) ≤ H * σ ^ 2 * B ^ 4 * K := by
      have hm := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ σ ^ 2 * B ^ 3)
      linarith only [hm,
        show (σ * Real.sqrt ((K : ℝ) * R)) * (σ ^ 2 * B ^ 3) =
          σ ^ 3 * B ^ 3 * Real.sqrt ((K : ℝ) * R) by ring,
        show (H * B * K) * (σ ^ 2 * B ^ 3) = H * σ ^ 2 * B ^ 4 * K by ring]
    have hL : (σ * B / Real.sqrt ((K : ℝ) * R)) ^ 3 =
        σ ^ 3 * B ^ 3 * Real.sqrt ((K : ℝ) * R) / ((K : ℝ) ^ 2 * R ^ 2) := by
      rw [div_pow, mul_pow, div_eq_div_iff (pow_ne_zero 3 hsqrtKR_pos.ne') (by positivity)]
      have h4 : Real.sqrt ((K : ℝ) * R) ^ 4 = (K : ℝ) ^ 2 * R ^ 2 := by
        rw [show Real.sqrt ((K : ℝ) * R) ^ 4 = (Real.sqrt ((K : ℝ) * R) ^ 2) ^ 2 by ring, hsqKR]
        ring
      calc (σ ^ 3 * B ^ 3) * ((K : ℝ) ^ 2 * R ^ 2)
          = σ ^ 3 * B ^ 3 * Real.sqrt ((K : ℝ) * R) ^ 4 := by rw [h4]
        _ = σ ^ 3 * B ^ 3 * Real.sqrt ((K : ℝ) * R) * Real.sqrt ((K : ℝ) * R) ^ 3 := by ring
    have hR_eq : ((H * σ ^ 2 * B ^ 4) ^ (1 / 3 : ℝ) /
        ((K : ℝ) ^ (1 / 3 : ℝ) * (R : ℝ) ^ (2 / 3 : ℝ))) ^ 3 =
        H * σ ^ 2 * B ^ 4 * K / ((K : ℝ) ^ 2 * R ^ 2) := by
      rw [div_pow, mul_pow, rpow_third_pow_three_zeta (by positivity),
        rpow_third_pow_three_zeta hK_pos.le, rpow_two_thirds_pow_three_zeta hR_pos.le]
      field_simp [hK_pos.ne', hR_pos.ne']
    rw [hL, hR_eq]
    gcongr
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

end RegimeComparison

end Papers.arxiv_2607_14731

end
