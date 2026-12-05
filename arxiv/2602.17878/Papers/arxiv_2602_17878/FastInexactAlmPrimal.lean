module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17878.FastInexactAlmComplexity

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Primal Complexity for Inexact Fast Augmented Lagrangian Method (I-FALM)

Formalization of the repaired primal-solution complexity guarantees for Corollary 2
(`\label{cor:aalm_complexity_pd}`, `\eqref{cmplx:total_pd_alm_1}`), together with the large-`ε_g`
rescaling remark (`cleaned_arxiv_2.19.26.tex:881–884`) and a nontrivial 2D LCQP witness, proved
under standard Lean axioms. (The Mode A and Mode B Erratum 3 disproofs for the unadjusted
Corollary 2 statement and proof inequality live in `FastInexactAlmErrata.lean`.)

## Main declarations

- **Repaired Corollary 2**: `fastInexactAlm_primal_complexity_of_prefix`,
  `fastInexactAlm_primal_complexity`.
- **Rescaling remark (`L881–884`)**: `linearCompositePrimalVal_ifalmRescale`,
  `isEpsPrimalSol_of_ifalmRescale`, `ifalm_rescaled_primal_complexity`.
- **Non-vacuity witness**: `exists_nontrivial_ifalm_complexity_witness`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`): Subsection 3.2
(`\label{cor:aalm_complexity_pd}`, remark at lines 881–884) and
Appendix E.2 (`\label{proof:aalm_complexity_pd}`, lines 2727–2751).

## Formalization Notes

- Statement and proof discrepancy in `\label{cor:aalm_complexity_pd}`
  (`cleaned_arxiv_2.19.26.tex:839–848`) and `\label{proof:aalm_complexity_pd}` (lines 2727–2751),
  witnessed by counterexamples in `FastInexactAlmErrata.lean`
  (`exists_counterexample_cor_aalm_complexity_pd_literal_precond`,
  `exists_counterexample_cor_aalm_complexity_pd_proof_bound`).
- Repaired Corollary 2 here sets `R_hi := ifalmRCalUpper (max 1 ‖lamStar‖) D` and runs Theorem 3 at
  `ε = ε_g / (2 * (D + R_hi))`, giving `max ‖lamStar‖ (‖lam (k + 1)‖ + D) ≤ 2 * (D + R_hi)` and
  preserving the `\eqref{cmplx:total_pd_alm_1}` asymptotic dependence on `(hatR, D, L_f, ‖A‖, ε_g)`.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Repaired Corollary 2 -/

section RepairedCorollary2

private lemma ifalm_primal_sum_le {L_f A_norm D ε_g hatR : ℝ}
    (hLf_pos : 0 < L_f) (hA_pos : 0 < A_norm) (hD1 : 1 ≤ D) (hε_g : 0 < ε_g) (hhatR : 1 ≤ hatR) :
    let R_hi := ifalmRCalUpper hatR D
    let ε := ε_g / (2 * (D + R_hi))
    let L_out := Real.log (max 1 (4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε)))
    let L_in := Real.log (max 1 (1600 * D ^ 2 *
      (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2))))
    let L_out_p := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * A_norm ^ 2 /
      (L_f * ε_g)))
    let L_in_p := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
      (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2))))
    440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε +
        Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) +
        Real.sqrt (D * L_f) / Real.sqrt ε) * (1 + L_out) * (1 + L_in) ≤
      18200000000000 * Real.sqrt (hatR + D) *
        (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
          Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
          Real.sqrt (D * L_f) / Real.sqrt ε_g) * (1 + L_out_p) * (1 + L_in_p) := by
  dsimp only
  set R_hi : ℝ := ifalmRCalUpper hatR D
  set M : ℝ := 2 * (D + R_hi)
  set ε : ℝ := ε_g / M
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hHD_ge2 : 2 ≤ hatR + D := by linarith
  have hHD_pos : 0 < hatR + D := by linarith
  have hM_eq : M = 2 * D + 41150592 * (hatR + D) := by
    dsimp only [M, R_hi]; rw [ifalmRCalUpper_def]; ring
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hM_le : M ≤ 41150594 * (hatR + D) := by rw [hM_eq]; linarith
  have hε_pos : 0 < ε := div_pos hε_g hM_pos
  have hsqrtHD_ge1 : 1 ≤ Real.sqrt (hatR + D) := Real.one_le_sqrt.2 (by linarith)
  have hsqrtM_le : Real.sqrt M ≤ 6415 * Real.sqrt (hatR + D) := by
    have h1 : M ≤ 6415 ^ 2 * (hatR + D) := by nlinarith
    calc Real.sqrt M ≤ Real.sqrt (6415 ^ 2 * (hatR + D)) := Real.sqrt_le_sqrt h1
      _ = 6415 * Real.sqrt (hatR + D) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hT2 : Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε ≤
      41150594 * Real.sqrt (hatR + D) * (Real.sqrt D * (D + hatR) * A_norm / ε_g) := by
    have hrad : Real.sqrt (D ^ 2 + D * hatR) = Real.sqrt D * Real.sqrt (hatR + D) := by
      rw [← Real.sqrt_mul hD_pos.le]; congr 1; ring
    have hdiv : A_norm / ε = M * A_norm / ε_g := by
      dsimp only [ε]; field_simp [hε_g.ne', hM_pos.ne']
    calc Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε
        = (Real.sqrt D * Real.sqrt (hatR + D)) * (M * A_norm / ε_g) := by
            rw [hrad, ← hdiv]; ring
      _ ≤ (Real.sqrt D * Real.sqrt (hatR + D)) * ((41150594 * (hatR + D)) * A_norm / ε_g) := by
            gcongr
      _ = 41150594 * Real.sqrt (hatR + D) * (Real.sqrt D * (D + hatR) * A_norm / ε_g) := by ring
  have hT3 : Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) ≤
      6415 * Real.sqrt (hatR + D) * (Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g)) := by
    have hdiv : Real.sqrt (L_f * ε) = Real.sqrt (L_f * ε_g) / Real.sqrt M := by
      dsimp only [ε]; rw [mul_div_assoc', Real.sqrt_div (mul_nonneg hLf_pos.le hε_g.le)]
    rw [hdiv, div_div_eq_mul_div]
    calc Real.sqrt (D + hatR) * A_norm * Real.sqrt M / Real.sqrt (L_f * ε_g)
        ≤ Real.sqrt (D + hatR) * A_norm * (6415 * Real.sqrt (hatR + D)) /
            Real.sqrt (L_f * ε_g) := by gcongr
      _ = 6415 * Real.sqrt (hatR + D) *
            (Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g)) := by ring
  have hT4 : Real.sqrt (D * L_f) / Real.sqrt ε ≤
      6415 * Real.sqrt (hatR + D) * (Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
    have hdiv : Real.sqrt ε = Real.sqrt ε_g / Real.sqrt M := by
      dsimp only [ε]; exact Real.sqrt_div hε_g.le M
    rw [hdiv, div_div_eq_mul_div]
    calc Real.sqrt (D * L_f) * Real.sqrt M / Real.sqrt ε_g
        ≤ Real.sqrt (D * L_f) * (6415 * Real.sqrt (hatR + D)) / Real.sqrt ε_g := by gcongr
      _ = 6415 * Real.sqrt (hatR + D) * (Real.sqrt (D * L_f) / Real.sqrt ε_g) := by ring
  have hmain : 440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε +
        Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) +
        Real.sqrt (D * L_f) / Real.sqrt ε) ≤
      18200000000000 * Real.sqrt (hatR + D) *
        (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
          Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
          Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
    have h1 : (1 : ℝ) ≤ 41150594 * Real.sqrt (hatR + D) := by linarith
    have h6 : (6415 : ℝ) ≤ 41150594 := by norm_num
    have hrt3_nn : 0 ≤ Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) := by positivity
    have hrt4_nn : 0 ≤ Real.sqrt (D * L_f) / Real.sqrt ε_g := by positivity
    have hsum : 1 + Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε +
          Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) +
          Real.sqrt (D * L_f) / Real.sqrt ε ≤
        41150594 * Real.sqrt (hatR + D) *
          (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
            Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
            Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
      have h3' : 6415 * Real.sqrt (hatR + D) *
            (Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g)) ≤
          41150594 * Real.sqrt (hatR + D) *
            (Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g)) := by gcongr
      have h4' : 6415 * Real.sqrt (hatR + D) * (Real.sqrt (D * L_f) / Real.sqrt ε_g) ≤
          41150594 * Real.sqrt (hatR + D) * (Real.sqrt (D * L_f) / Real.sqrt ε_g) := by gcongr
      linarith
    calc 440000 * (1 + Real.sqrt (D ^ 2 + D * hatR) * A_norm / ε +
            Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε) +
            Real.sqrt (D * L_f) / Real.sqrt ε)
        ≤ 440000 * (41150594 * Real.sqrt (hatR + D) *
            (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
              Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
              Real.sqrt (D * L_f) / Real.sqrt ε_g)) := by gcongr
      _ ≤ 18200000000000 * Real.sqrt (hatR + D) *
            (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
              Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
              Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
          set S_rhs := Real.sqrt (hatR + D) *
              (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
                Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
                Real.sqrt (D * L_f) / Real.sqrt ε_g)
          have hnn : 0 ≤ S_rhs := by positivity
          have h1 : 440000 * (41150594 * Real.sqrt (hatR + D) *
              (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
                Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
                Real.sqrt (D * L_f) / Real.sqrt ε_g)) = 18106261360000 * S_rhs := by
            dsimp only [S_rhs]; ring
          have h2 : 18200000000000 * Real.sqrt (hatR + D) *
              (1 + Real.sqrt D * (D + hatR) * A_norm / ε_g +
                Real.sqrt (D + hatR) * A_norm / Real.sqrt (L_f * ε_g) +
                Real.sqrt (D * L_f) / Real.sqrt ε_g) = 18200000000000 * S_rhs := by
            dsimp only [S_rhs]; ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have hL_out : Real.log (max 1 (4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε))) ≤
      Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * A_norm ^ 2 / (L_f * ε_g))) := by
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 ?_)
    have heq : 4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε) =
        4536 ^ 2 * M * (hatR + D) * A_norm ^ 2 / (L_f * ε_g) := by
      dsimp only [ε]; field_simp [hLf_pos.ne', hε_g.ne', hM_pos.ne']
    rw [heq]
    calc 4536 ^ 2 * M * (hatR + D) * A_norm ^ 2 / (L_f * ε_g)
        ≤ 4536 ^ 2 * (41150594 * (hatR + D)) * (hatR + D) * A_norm ^ 2 / (L_f * ε_g) := by gcongr
      _ = 4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * A_norm ^ 2 / (L_f * ε_g) := by ring
  have hL_in : Real.log (max 1 (1600 * D ^ 2 *
        (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)))) ≤
      Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
        (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2)))) := by
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 ?_)
    have heq : 1600 * D ^ 2 * (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)) =
        1600 * M ^ 2 * D ^ 2 * (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2)) := by
      dsimp only [ε]; field_simp [hLf_pos.ne', hε_g.ne', hM_pos.ne']
    have hM2 : M ^ 2 ≤ 41150594 ^ 2 * (hatR + D) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hM_pos.le hM_le 2
    rw [heq]
    calc 1600 * M ^ 2 * D ^ 2 * (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2))
        ≤ 1600 * (41150594 ^ 2 * (hatR + D) ^ 2) * D ^ 2 *
            (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2)) := by gcongr
      _ = 1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
            (A_norm ^ 2 / ε_g ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε_g ^ 2)) := by ring
  have h1L_out_nn : 0 ≤ 1 + Real.log (max 1 (4536 ^ 2 * (hatR + D) * A_norm ^ 2 / (L_f * ε))) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  have h1L_in_nn : 0 ≤ 1 + Real.log (max 1 (1600 * D ^ 2 *
      (A_norm ^ 2 / ε ^ 2 + A_norm ^ 4 / (L_f ^ 2 * ε ^ 2)))) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  have h1L_out_p_nn : 0 ≤ 1 + Real.log (max 1
      (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * A_norm ^ 2 / (L_f * ε_g))) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  exact mul_le_mul (mul_le_mul hmain (add_le_add le_rfl hL_out) h1L_out_nn (by positivity))
    (add_le_add le_rfl hL_in) h1L_in_nn (mul_nonneg (by positivity) h1L_out_p_nn)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Repaired Corollary 2 (`\label{cor:aalm_complexity_pd}`, `\eqref{cmplx:total_pd_alm_1}`) along
any valid Algorithm 4 prefix at tightened tolerance `ε := ε_g / (2 * (D + R_hi))` where
`R_hi := ifalmRCalUpper (max 1 ‖lamStar‖) D` uniformly bounds `R_cal`: taking the first stopping
iterate `k < K` bounds `‖lam (k + 1)‖ + D ≤ 2 * (D + R_hi)`, yielding an `ε_g`-primal solution
within the `\eqref{cmplx:total_pd_alm_1}` total ACG iteration bound. -/
theorem fastInexactAlm_primal_complexity_of_prefix
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε_g γ_d α : ℝ} {lamStar : F} {x tx : ℕ → E} {nu lam tnu : ℕ → F}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε_g : 0 < ε_g)
    (hlamStar : linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b)
    (hε_g_le :
      let R_hi := ifalmRCalUpper (max 1 ‖lamStar‖) D
      ε_g ≤ 2 * ‖A‖ ^ 2 * (D + R_hi) / L_f)
    (hγ_d_pos : 0 < γ_d) (hα0 : 0 ≤ α)
    (hα_cond :
      let hatR := max 1 ‖lamStar‖
      let ε := ε_g / (2 * (D + ifalmRCalUpper hatR D))
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
        ((15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)))
    (hγ_d_eq :
      let hatR := max 1 ‖lamStar‖
      let ε := ε_g / (2 * (D + ifalmRCalUpper hatR D))
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - σ) + 1)
      γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal))
    (hpref :
      let hatR := max 1 ‖lamStar‖
      let ε := ε_g / (2 * (D + ifalmRCalUpper hatR D))
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
      let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
        (2 / Real.sqrt (1 - σ) + 1)
      IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu
        (ifalmOuterBound ρ γ_d D ε R_cal)) :
    let hatR := max 1 ‖lamStar‖
    let R_hi := ifalmRCalUpper hatR D
    let ε := ε_g / (2 * (D + R_hi))
    let ρ := L_f / ‖A‖ ^ 2
    let ε₀ := ρ⁻¹
    let σ : ℝ := 1 / 4
    let γ_p := ε / (2 * D)
    let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
    let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
      (2 / Real.sqrt (1 - σ) + 1)
    let K := ifalmOuterBound ρ γ_d D ε R_cal
    let L_out := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * ‖A‖ ^ 2 / (L_f * ε_g)))
    let L_in := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
      (‖A‖ ^ 2 / ε_g ^ 2 + ‖A‖ ^ 4 / (L_f ^ 2 * ε_g ^ 2))))
    ∃ k < K,
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
      IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
      IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) ∧
      ((∑ i ∈ Finset.range (k + 1),
          ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
        18200000000000 * Real.sqrt (hatR + D) *
          (1 + Real.sqrt D * (D + hatR) * ‖A‖ / ε_g +
            Real.sqrt (D + hatR) * ‖A‖ / Real.sqrt (L_f * ε_g) +
            Real.sqrt (D * L_f) / Real.sqrt ε_g) * (1 + L_out) * (1 + L_in) := by
  dsimp only at hε_g_le hα_cond hγ_d_eq hpref ⊢
  set hatR : ℝ := max 1 ‖lamStar‖
  set R_hi : ℝ := ifalmRCalUpper hatR D
  set M : ℝ := 2 * (D + R_hi)
  set ε : ℝ := ε_g / M
  set ρ : ℝ := L_f / ‖A‖ ^ 2
  set ε₀ : ℝ := ρ⁻¹
  set σ : ℝ := 1 / 4
  set γ_p : ℝ := ε / (2 * D)
  set tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
  set R_cal : ℝ := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
    (2 / Real.sqrt (1 - σ) + 1)
  set K : ℕ := ifalmOuterBound ρ γ_d D ε R_cal
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) hA.symm
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos hA_pos
  have hρ_pos : 0 < ρ := div_pos hLf_pos hA2_pos
  have hε₀_pos : 0 < ε₀ := inv_pos.2 hρ_pos
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hhatR_ge1 : 1 ≤ hatR := le_max_left _ _
  have hR_hi_pos : 0 < R_hi := by dsimp only [R_hi]; rw [ifalmRCalUpper_def]; positivity
  have hM_ge2 : 2 ≤ M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hε_pos : 0 < ε := div_pos hε_g hM_pos
  have hε_le_ε_g : ε ≤ ε_g := div_le_self hε_g.le (by linarith)
  have hε_le : ε ≤ ‖A‖ ^ 2 / L_f := by
    dsimp only [ε, M, R_hi]
    rw [div_le_div_iff₀ (by positivity) hLf_pos]
    exact ((le_div_iff₀ hLf_pos).1 hε_g_le).trans_eq (by ring)
  obtain ⟨k0, hk0_lt, hk0_stop, _, _⟩ :=
    fastInexactAlm_total_complexity_of_prefix hh hf_conv hf_lip hLf_pos hA hdom_bdd hsl hD1 hD
      hx₀ hε_pos hε_le hlamStar hγ_d_pos hα0 hα_cond hγ_d_eq hpref
  classical
  have hk_ex : ∃ j : ℕ,
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε j (tx j) (x (j + 1)) (tnu j) :=
    ⟨k0, hk0_stop⟩
  obtain ⟨k, hk_stop, hk_first⟩ : ∃ k : ℕ,
      IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
      ∀ j < k, ¬ IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε j (tx j) (x (j + 1)) (tnu j) :=
    ⟨Nat.find hk_ex, Nat.find_spec hk_ex, fun _ hj ↦ Nat.find_min hk_ex hj⟩
  have hk_lt : k < K := by
    by_contra! hle
    exact hk_first k0 (hk0_lt.trans_le hle) hk0_stop
  have hpref_arr := isIfalmPrefix_iff.1 hpref
  have hk_step := hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk_lt
  have hsol := isEpsPrimalDualSol_of_isIfalmStop hh hf_conv hf_lip hD_pos hε_pos hx₀ hD hρ_pos.le
    rfl (ifalmTol_pos hε₀_pos.le hα0 (by dsimp only [σ]; norm_num) hρ_pos hε_pos k).le
    hk_step hk_stop
  have hweak :=
    (exists_linearCompositeDualMax_of_slater hh hf_conv hf_lip.continuous hdom_bdd hsl).2
  have hlamStar_max : ∀ w : F,
      linearCompositeDualObj f h A b w ≤ linearCompositeDualObj f h A b lamStar := fun w ↦
    hlamStar ▸ hweak w
  have hα_910 : α ≤ (9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2 := hα_cond.trans (min_le_left _ _)
  have hR_upper : R_cal ≤ R_hi :=
    ifalmRCal_le_upper hh hf_lip.continuous hdom_bdd hlamStar_max hρ_pos hγ_d_pos hα0 hα_910
      hε_pos hD_pos hx₀ hD rfl hγ_d_eq
  have h4σρε : 4 * σ * ρ * ε ≤ 1 := hpref_arr.2.2.2.2.2.2.1
  have hγ_d_req := ifalm_gamma_d_req_of_params (f := f) (h := h) (A := A) (b := b) (x₀ := x₀)
    (γ_p := γ_p) hρ_pos hγ_d_pos.le hε_pos hα0 h4σρε hγ_d_eq
  have htnu_dist : ‖tnu k - tildeLamStar‖ ≤ R_cal := by
    rcases k with _ | m
    · have htnu0 : tnu 0 = 0 := by
        rw [(isIfalmStep_iff.1 hk_step).1, floraTildeX_zero hρ_pos,
          hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rw [htnu0, zero_sub, norm_neg]
      have h1 : ‖tildeLamStar‖ ≤ max 1 ‖tildeLamStar‖ := le_max_right _ _
      have h2 : max 1 ‖tildeLamStar‖ ≤ max 1 ‖tildeLamStar‖ *
          (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      have h3 : max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) ≤
          R_cal :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
      exact h1.trans (h2.trans h3)
    · have hpref_m : IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu
          (m + 1) :=
        isIfalmPrefix_iff.2 ⟨hpref_arr.1, hpref_arr.2.1, hpref_arr.2.2.1, hpref_arr.2.2.2.1,
          hpref_arr.2.2.2.2.1, hpref_arr.2.2.2.2.2.1, hpref_arr.2.2.2.2.2.2.1,
          hpref_arr.2.2.2.2.2.2.2.1, hpref_arr.2.2.2.2.2.2.2.2.1,
          hpref_arr.2.2.2.2.2.2.2.2.2.1, hpref_arr.2.2.2.2.2.2.2.2.2.2.1,
          hpref_arr.2.2.2.2.2.2.2.2.2.2.2.1, hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun j hj ↦
            hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j (hj.trans hk_lt)⟩
      have hflora_m := isFloraPrefix_of_ifalmPrefix_not_stop hh hf_conv hf_lip hdom_bdd hD
        hpref_m hγ_d_req (Nat.succ_pos m) hk_first
      have hxStar_t : ∀ w : F,
          ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d tildeLamStar : ℝ) : EReal) ≤
            ((-perturbedDualObj f h A b x₀ 0 γ_p γ_d w : ℝ) : EReal) := fun w ↦
        EReal.coe_le_coe_iff.2 (neg_le_neg (perturbedDualOpt_spec hh hf_lip.continuous hdom_bdd A
          b x₀ 0 γ_p hγ_d_pos w))
      have hdist := flora_norm_tildeX_sub_le_floraRadius_of_prefix hflora_m
        (by dsimp only [σ]; norm_num) (fun _ _ ↦ rfl) hxStar_t le_rfl
      rw [hpref_arr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, zero_sub, norm_neg, floraRadius_def] at hdist
      rwa [(isIfalmStep_iff.1 hk_step).1]
  have htl_le_R : ‖tildeLamStar‖ ≤ R_cal := by
    have h1 : ‖tildeLamStar‖ ≤ max 1 ‖tildeLamStar‖ := le_max_right _ _
    have h2 : max 1 ‖tildeLamStar‖ ≤ max 1 ‖tildeLamStar‖ *
        (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact h1.trans (h2.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  have hlam_next_le : ‖lam (k + 1)‖ ≤ D + 2 * R_hi := by
    have hlam_diff : ‖lam (k + 1) - tnu k‖ = ρ * ‖A (x (k + 1)) - b‖ := by
      rw [(isIfalmStep_iff.1 hk_step).2.2.2.1, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le]
    have hfeas := (isIfalmStop_iff.1 hk_stop).2
    have hρε : ρ * ε ≤ 1 := by dsimp only [σ] at h4σρε; linarith
    have htri : ‖lam (k + 1)‖ ≤
        ‖lam (k + 1) - tnu k‖ + ‖tnu k - tildeLamStar‖ + ‖tildeLamStar‖ := by
      calc ‖lam (k + 1)‖
          = ‖(lam (k + 1) - tnu k) + (tnu k - tildeLamStar) + tildeLamStar‖ := by
              congr 1; abel
        _ ≤ ‖lam (k + 1) - tnu k‖ + ‖tnu k - tildeLamStar‖ + ‖tildeLamStar‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hstep_le1 : ρ * ‖A (x (k + 1)) - b‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hfeas hρ_pos.le).trans hρε
    linarith
  have hmax_le : max ‖lamStar‖ (‖lam (k + 1)‖ + D) ≤ M := by
    refine max_le ?_ (by dsimp only [M]; linarith)
    have hlamStar_le_hi : ‖lamStar‖ ≤ R_hi := by
      calc ‖lamStar‖ ≤ hatR := le_max_right _ _
        _ ≤ 20575296 * (hatR + D) := by nlinarith
        _ = R_hi := (ifalmRCalUpper_def hatR D).symm
    dsimp only [M]; linarith
  have hgap := (abs_compositeObj_sub_primalVal_le_of_isEpsPrimalDualSol hh hf_conv hf_lip
    hdom_bdd hD hsl hlamStar hsol).2
  have hobj_le :
      |TauCeti.compositeObj f h (x (k + 1)) - linearCompositePrimalVal f h A b| ≤ ε_g :=
    hgap.trans ((mul_le_mul_of_nonneg_left hmax_le hε_pos.le).trans_eq
      (div_mul_cancel₀ ε_g hM_pos.ne'))
  obtain ⟨_, hx_dom, _, _, _, hfeas'⟩ := isEpsPrimalDualSol_iff.1 hsol
  have hprimal_sol : IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) :=
    isEpsPrimalSol_iff.2 ⟨hε_g, hx_dom, hobj_le, hfeas'.trans hε_le_ε_g⟩
  have hsum_mono : ((∑ i ∈ Finset.range (k + 1),
      ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
      18200000000000 * Real.sqrt (hatR + D) *
        (1 + Real.sqrt D * (D + hatR) * ‖A‖ / ε_g +
          Real.sqrt (D + hatR) * ‖A‖ / Real.sqrt (L_f * ε_g) +
          Real.sqrt (D * L_f) / Real.sqrt ε_g) *
        (1 + Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * ‖A‖ ^ 2 / (L_f * ε_g)))) *
        (1 + Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
          (‖A‖ ^ 2 / ε_g ^ 2 + ‖A‖ ^ 4 / (L_f ^ 2 * ε_g ^ 2))))) := by
    obtain ⟨k1, _, hk1_stop, _, hbound_k1⟩ :=
      fastInexactAlm_total_complexity_of_prefix hh hf_conv hf_lip hLf_pos hA hdom_bdd hsl hD1 hD
        hx₀ hε_pos hε_le hlamStar hγ_d_pos hα0 hα_cond hγ_d_eq hpref
    have hk_le_k1 : k ≤ k1 := by by_contra! hlt; exact hk_first k1 hlt hk1_stop
    have hsum_sub : ((∑ i ∈ Finset.range (k + 1),
        ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
        ((∑ i ∈ Finset.range (k1 + 1),
          ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hk_le_k1))
    exact hsum_sub.trans (hbound_k1.trans (ifalm_primal_sum_le hLf_pos hA_pos hD1 hε_g hhatR_ge1))
  exact ⟨k, hk_lt, hk_stop, hsol, hprimal_sol, hsum_mono⟩

/-- Full constructive repaired Corollary 2 (`\label{cor:aalm_complexity_pd}`,
`\eqref{cmplx:total_pd_alm_1}`): under bounded domain, Slater's condition, and
`ε_g ≤ 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D) / L_f`, running Algorithm 4 at
`ε = ε_g / (2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D))` finds an `ε_g`-primal solution
within the `\eqref{cmplx:total_pd_alm_1}` total ACG iteration bound. -/
theorem fastInexactAlm_primal_complexity
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε_g : ℝ} (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε_g : 0 < ε_g)
    (hε_g_le : ∀ lamStar : F,
      linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b →
      (∀ w : F, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖w‖) →
      ε_g ≤ 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D) / L_f) :
    ∃ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ lam : F, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖lam‖) ∧
      let hatR := max 1 ‖lamStar‖
      let R_hi := ifalmRCalUpper hatR D
      let ε := ε_g / (2 * (D + R_hi))
      let ρ := L_f / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε / (2 * D)
      ∃ γ_d α : ℝ,
        0 < γ_d ∧ 0 < α ∧
        α ≤ min ((9 / 10) * (1 + Real.sqrt (ρ * γ_d))⁻¹ ^ 2)
          ((15 * D * ε / (28 * ε₀)) ^ Real.sqrt (ρ * ε / D)) ∧
        let tildeLamStar := perturbedDualOpt f h A b x₀ 0 γ_p γ_d
        let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
        γ_d = σ ^ (3 / 2 : ℝ) * ε / (Real.sqrt 3 * R_cal) ∧
        let K := ifalmOuterBound ρ γ_d D ε R_cal
        let L_out := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2 * ‖A‖ ^ 2 /
          (L_f * ε_g)))
        let L_in := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
          (‖A‖ ^ 2 / ε_g ^ 2 + ‖A‖ ^ 4 / (L_f ^ 2 * ε_g ^ 2))))
        ∃ (x tx : ℕ → E) (nu lam tnu : ℕ → F) (k : ℕ),
          x 0 = x₀ ∧ lam 0 = 0 ∧ nu 0 = 0 ∧
          IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d ε₀ α σ ε x tx nu lam tnu K ∧
          k < K ∧
          IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α σ ε k (tx k) (x (k + 1)) (tnu k) ∧
          IsEpsPrimalDualSol grad_f h A b ε (x (k + 1)) (lam (k + 1)) ∧
          IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) ∧
          ((∑ i ∈ Finset.range (k + 1),
              ifalmInnerBound L_f ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε i) : ℕ) : ℝ) ≤
            18200000000000 * Real.sqrt (hatR + D) *
              (1 + Real.sqrt D * (D + hatR) * ‖A‖ / ε_g +
                Real.sqrt (D + hatR) * ‖A‖ / Real.sqrt (L_f * ε_g) +
                Real.sqrt (D * L_f) / Real.sqrt ε_g) * (1 + L_out) * (1 + L_in) := by
  dsimp only
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hmin : ∀ lam : F,
      linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖lam‖ := fun lam hlam ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min lam hlam
  have hε_g_bound := hε_g_le lamStar hlamStar_eq hmin
  set hatR : ℝ := max 1 ‖lamStar‖
  set R_hi : ℝ := ifalmRCalUpper hatR D
  set ε : ℝ := ε_g / (2 * (D + R_hi))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hR_hi_pos : 0 < R_hi := by dsimp only [R_hi]; rw [ifalmRCalUpper_def]; positivity
  have hε_pos : 0 < ε := div_pos hε_g (by positivity)
  have hε_le : ε ≤ ‖A‖ ^ 2 / L_f := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) hLf_pos]
    exact ((le_div_iff₀ hLf_pos).1 hε_g_bound).trans_eq (by ring)
  obtain ⟨γ_d, α, hγ_d_pos, hα_pos, hεε₀, h4σρε, _, hα_lt, hα_cond, hγ_d_eq⟩ :=
    exists_ifalm_params hh hf_conv hf_lip hLf_pos hA hsl hdom_bdd hD1 hD hx₀ hε_pos hε_le
  have hA2_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg A) hA.symm)
  have hρ_pos : 0 < L_f / ‖A‖ ^ 2 := div_pos hLf_pos hA2_pos
  have hL_pos : 0 < L_f + (L_f / ‖A‖ ^ 2) * ‖A‖ ^ 2 := by positivity
  obtain ⟨x, tx, nu, lam, tnu, hx0, hlam0, hnu0, _, hprefs⟩ :=
    exists_ifalmPrefix_of_innerBound hh hf_conv hf_lip hρ_pos hL_pos hγ_d_pos hε_pos hεε₀
      (by norm_num) (by norm_num) h4σρε hα_pos.le hα_lt hD1 hD rfl hx₀
  set R_cal := max 1 ‖perturbedDualOpt f h A b x₀ 0 (ε / (2 * D)) γ_d‖ *
    (1 + Real.sqrt (2 * (L_f / ‖A‖ ^ 2)⁻¹ * floraConstC γ_d (L_f / ‖A‖ ^ 2) α)) *
    (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
  have hpref := hprefs (ifalmOuterBound (L_f / ‖A‖ ^ 2) γ_d D ε R_cal)
  obtain ⟨k, hk_lt, hk_stop, hsol, hprimal_sol, hbound⟩ :=
    fastInexactAlm_primal_complexity_of_prefix hh hf_conv hf_lip hLf_pos hA hdom_bdd hsl hD1 hD
      hx₀ hε_g hlamStar_eq hε_g_bound hγ_d_pos hα_pos.le hα_cond hγ_d_eq hpref
  exact ⟨lamStar, ⟨hlamStar_eq, hmin⟩, γ_d, α, hγ_d_pos, hα_pos, hα_cond, hγ_d_eq, x, tx, nu,
    lam, tnu, k, hx0, hlam0, hnu0, hpref, hk_lt, hk_stop, hsol, hprimal_sol, hbound⟩

end RepairedCorollary2

/-! ### 2. Large-`ε_g` objective-rescaling remark (`cleaned_arxiv_2.19.26.tex:881–884`) -/

section PrimalRescalingRemark

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section
variable [FiniteDimensional ℝ E]

/-- Primal optimal value correspondence under positive objective rescaling:
`linearCompositePrimalVal (χ * f) (ifalmRescaleH χ h) A b` equals
`χ * linearCompositePrimalVal f h A b`. -/
theorem linearCompositePrimalVal_ifalmRescale {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {χ : ℝ} (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hχ : 0 < χ) :
    linearCompositePrimalVal (fun x ↦ χ * f x) (ifalmRescaleH χ h) A b =
      χ * linearCompositePrimalVal f h A b := by
  set f_χ : E → ℝ := fun x ↦ χ * f x
  set h_χ : E → EReal := ifalmRescaleH χ h
  have hh_χ := isClosedProperConvex_ifalmRescaleH hh hχ
  have hdom_iff (z : E) : h_χ z ≠ ⊤ ↔ h z ≠ ⊤ := by
    dsimp only [h_χ]; rw [ifalmRescaleH_def]
    split_ifs with hz
    · simp [hz]
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  have hdom_eq : {z : E | h_χ z ≠ ⊤} = {z : E | h z ≠ ⊤} := Set.ext hdom_iff
  have hbdd_χ : Bornology.IsBounded {z : E | h_χ z ≠ ⊤} := hdom_eq ▸ hdom_bdd
  have hsl_χ : HasLinearCompositeSlater h_χ A b :=
    hasLinearCompositeSlater_iff.2 (by rw [hdom_eq]; exact hasLinearCompositeSlater_iff.1 hsl)
  have hcomp_eq (z : E) (hz : h z ≠ ⊤) :
      TauCeti.compositeObj f_χ h_χ z = χ * TauCeti.compositeObj f h z := by
    simp only [TauCeti.compositeObj_def, f_χ, h_χ, ifalmRescaleH_def, hz, ↓reduceIte,
      EReal.toReal_coe]
    ring
  obtain ⟨x_p, hxp_dom, hxp_feas, hxp_eq, hxp_min⟩ :=
    exists_isMinOn_linearCompositePrimalVal hh hf_cont hdom_bdd hsl
  obtain ⟨x_q, hxq_dom', hxq_feas, hxq_eq, hxq_min⟩ :=
    exists_isMinOn_linearCompositePrimalVal hh_χ (hf_cont.const_mul χ) hbdd_χ hsl_χ
  have hxq_dom : h x_q ≠ ⊤ := (hdom_iff x_q).1 hxq_dom'
  have hxp_dom' : h_χ x_p ≠ ⊤ := (hdom_iff x_p).2 hxp_dom
  exact le_antisymm
    (by rw [← hxp_eq, ← hcomp_eq x_p hxp_dom, ← hxq_eq]; exact hxq_min x_p hxp_dom' hxp_feas)
    (by rw [← hxq_eq, hcomp_eq x_q hxq_dom, ← hxp_eq]
        exact mul_le_mul_of_nonneg_left (hxp_min x_q hxq_dom hxq_feas) hχ.le)

end

/-- Primal approximate solution transfer under objective rescaling (`0 < χ ≤ 1`): a
`(χ * ε_g)`-primal solution to `(χ * f, ifalmRescaleH χ h)` is an `ε_g`-primal solution to
`(f, h)`. -/
theorem isEpsPrimalSol_of_ifalmRescale {f : E → ℝ} {h : E → EReal} {A : E →L[ℝ] F} {b : F}
    {χ φStar ε_g : ℝ} {x : E} (hχ0 : 0 < χ) (hχ1 : χ ≤ 1)
    (hsol : IsEpsPrimalSol (fun z ↦ χ * f z) (ifalmRescaleH χ h) A b (χ * φStar) (χ * ε_g) x) :
    IsEpsPrimalSol f h A b φStar ε_g x := by
  obtain ⟨hχε_pos, hx_dom', hobj, hfeas⟩ := isEpsPrimalSol_iff.1 hsol
  have hε_pos : 0 < ε_g := pos_of_mul_pos_right hχε_pos hχ0.le
  have hx_dom : h x ≠ ⊤ := fun htop ↦ hx_dom' (by rw [ifalmRescaleH_def]; simp [htop])
  have hcomp_eq : TauCeti.compositeObj (fun z ↦ χ * f z) (ifalmRescaleH χ h) x =
      χ * TauCeti.compositeObj f h x := by
    simp only [TauCeti.compositeObj_def, ifalmRescaleH_def, hx_dom, ↓reduceIte, EReal.toReal_coe]
    ring
  rw [hcomp_eq, ← mul_sub, abs_mul, abs_of_pos hχ0] at hobj
  refine isEpsPrimalSol_iff.2 ⟨hε_pos, hx_dom, le_of_mul_le_mul_left hobj hχ0,
    hfeas.trans (mul_le_of_le_one_left hε_pos.le hχ1)⟩

private lemma ifalm_rescaled_primal_sum_le {L_f A_norm D ε_g hatR hatR_χ : ℝ}
    (hLf_pos : 0 < L_f) (hA_pos : 0 < A_norm) (hD1 : 1 ≤ D) (hε_g : 0 < ε_g)
    (hhatR : 1 ≤ hatR) (hhatR_χ : 1 ≤ hatR_χ) (hhatR_le : hatR_χ ≤ hatR) :
    let χ := Real.sqrt (2 * A_norm ^ 2 * (D + ifalmRCalUpper 1 D) / (ε_g * L_f))
    let L_f_χ := χ * L_f
    let ε_g_χ := χ * ε_g
    let L_out_χ := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR_χ + D) ^ 2 * A_norm ^ 2 /
      (L_f_χ * ε_g_χ)))
    let L_in_χ := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR_χ + D) ^ 2 *
      (A_norm ^ 2 / ε_g_χ ^ 2 + A_norm ^ 4 / (L_f_χ ^ 2 * ε_g_χ ^ 2))))
    let L_out_r := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2))
    let L_in_r := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
      (L_f / ε_g + 1)))
    18200000000000 * Real.sqrt (hatR_χ + D) *
        (1 + Real.sqrt D * (D + hatR_χ) * A_norm / ε_g_χ +
          Real.sqrt (D + hatR_χ) * A_norm / Real.sqrt (L_f_χ * ε_g_χ) +
          Real.sqrt (D * L_f_χ) / Real.sqrt ε_g_χ) * (1 + L_out_χ) * (1 + L_in_χ) ≤
      18200000000000 * Real.sqrt (hatR + D) *
        (1 + Real.sqrt (D + hatR) + (D + hatR) * Real.sqrt (L_f / ε_g) +
          Real.sqrt (D * L_f) / Real.sqrt ε_g) * (1 + L_out_r) * (1 + L_in_r) := by
  dsimp only
  set R_min : ℝ := ifalmRCalUpper 1 D
  set S : ℝ := 2 * (D + R_min)
  set χ : ℝ := Real.sqrt (2 * A_norm ^ 2 * (D + R_min) / (ε_g * L_f))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hR_min_ge : 41150592 ≤ R_min := by
    dsimp only [R_min]; rw [ifalmRCalUpper_def]; linarith
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith
  have hS_pos : 0 < S := by linarith
  have hD_le_S : D ≤ S := by dsimp only [S]; linarith
  have hχ_pos : 0 < χ := by dsimp only [χ]; positivity
  have hχ_sq : χ ^ 2 = A_norm ^ 2 * S / (ε_g * L_f) := by
    dsimp only [χ, S]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hL_ε_eq : (χ * L_f) * (χ * ε_g) = A_norm ^ 2 * S := by
    calc (χ * L_f) * (χ * ε_g) = χ ^ 2 * (ε_g * L_f) := by ring
      _ = (A_norm ^ 2 * S / (ε_g * L_f)) * (ε_g * L_f) := by rw [hχ_sq]
      _ = A_norm ^ 2 * S := div_mul_cancel₀ _ (mul_pos hε_g hLf_pos).ne'
  have hT2 : Real.sqrt D * (D + hatR_χ) * A_norm / (χ * ε_g) ≤
      (D + hatR) * Real.sqrt (L_f / ε_g) := by
    have hA_div_sq : (A_norm / (χ * ε_g)) ^ 2 = (L_f / ε_g) / S := by
      rw [div_pow, mul_pow, hχ_sq]; field_simp [hA_pos.ne', hS_pos.ne', hε_g.ne', hLf_pos.ne']
    have hA_div : A_norm / (χ * ε_g) = Real.sqrt (L_f / ε_g) / Real.sqrt S := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ A_norm / (χ * ε_g)), hA_div_sq,
        Real.sqrt_div (by positivity)]
    have hD_div : Real.sqrt D / Real.sqrt S ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 hS_pos)]
      exact Real.sqrt_le_sqrt hD_le_S
    rw [mul_div_assoc, hA_div]
    calc Real.sqrt D * (D + hatR_χ) * (Real.sqrt (L_f / ε_g) / Real.sqrt S)
        = (D + hatR_χ) * (Real.sqrt D / Real.sqrt S) * Real.sqrt (L_f / ε_g) := by ring
      _ ≤ (D + hatR) * 1 * Real.sqrt (L_f / ε_g) := by gcongr
      _ = (D + hatR) * Real.sqrt (L_f / ε_g) := by ring
  have hT3 : Real.sqrt (D + hatR_χ) * A_norm / Real.sqrt ((χ * L_f) * (χ * ε_g)) ≤
      Real.sqrt (D + hatR) := by
    rw [hL_ε_eq, Real.sqrt_mul (sq_nonneg A_norm), Real.sqrt_sq hA_pos.le]
    have hS_ge1 : 1 ≤ Real.sqrt S := Real.one_le_sqrt.2 (by linarith)
    calc Real.sqrt (D + hatR_χ) * A_norm / (A_norm * Real.sqrt S)
        = Real.sqrt (D + hatR_χ) / Real.sqrt S := by field_simp [hA_pos.ne']
      _ ≤ Real.sqrt (D + hatR) / 1 := by gcongr
      _ = Real.sqrt (D + hatR) := div_one _
  have hT4 : Real.sqrt (D * (χ * L_f)) / Real.sqrt (χ * ε_g) =
      Real.sqrt (D * L_f) / Real.sqrt ε_g := by
    have h1 : D * (χ * L_f) = χ * (D * L_f) := by ring
    rw [h1, Real.sqrt_mul hχ_pos.le, Real.sqrt_mul hχ_pos.le]
    field_simp [(Real.sqrt_pos.2 hχ_pos).ne']
  have hL_out :
      Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR_χ + D) ^ 2 * A_norm ^ 2 /
          ((χ * L_f) * (χ * ε_g)))) ≤
        Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2)) := by
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 ?_)
    rw [hL_ε_eq]
    have hS1 : 1 ≤ S := by linarith
    calc 4536 ^ 2 * 41150594 * (hatR_χ + D) ^ 2 * A_norm ^ 2 / (A_norm ^ 2 * S)
        = 4536 ^ 2 * 41150594 * (hatR_χ + D) ^ 2 / S := by field_simp [hA_pos.ne']
      _ ≤ 4536 ^ 2 * 41150594 * (hatR + D) ^ 2 / 1 := by gcongr
      _ = 4536 ^ 2 * 41150594 * (hatR + D) ^ 2 := div_one _
  have hL_in :
      Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR_χ + D) ^ 2 *
          (A_norm ^ 2 / (χ * ε_g) ^ 2 + A_norm ^ 4 / ((χ * L_f) ^ 2 * (χ * ε_g) ^ 2)))) ≤
        Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 * (L_f / ε_g + 1))) := by
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left 1 ?_)
    have hA2_eq : A_norm ^ 2 / (χ * ε_g) ^ 2 = (L_f / ε_g) / S := by
      rw [mul_pow, hχ_sq]; field_simp [hA_pos.ne', hS_pos.ne', hε_g.ne', hLf_pos.ne']
    have hA4_eq : A_norm ^ 4 / ((χ * L_f) ^ 2 * (χ * ε_g) ^ 2) = 1 / S ^ 2 := by
      rw [← mul_pow, hL_ε_eq, mul_pow]; field_simp [hA_pos.ne', hS_pos.ne']
    have hsum_le : A_norm ^ 2 / (χ * ε_g) ^ 2 + A_norm ^ 4 / ((χ * L_f) ^ 2 * (χ * ε_g) ^ 2) ≤
        L_f / ε_g + 1 := by
      rw [hA2_eq, hA4_eq]
      have h1 : (L_f / ε_g) / S ≤ L_f / ε_g := div_le_self (by positivity) (by linarith)
      have h2 : 1 / S ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hS_pos)]; nlinarith
      linarith
    gcongr
  have hmain : Real.sqrt (hatR_χ + D) * (1 + Real.sqrt D * (D + hatR_χ) * A_norm / (χ * ε_g) +
        Real.sqrt (D + hatR_χ) * A_norm / Real.sqrt ((χ * L_f) * (χ * ε_g)) +
        Real.sqrt (D * (χ * L_f)) / Real.sqrt (χ * ε_g)) ≤
      Real.sqrt (hatR + D) * (1 + Real.sqrt (D + hatR) + (D + hatR) * Real.sqrt (L_f / ε_g) +
        Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
    have hrt : Real.sqrt (hatR_χ + D) ≤ Real.sqrt (hatR + D) := Real.sqrt_le_sqrt (by linarith)
    refine mul_le_mul hrt ?_ (by positivity) (by positivity)
    linarith [hT2, hT3, hT4]
  have hmain' : 18200000000000 * Real.sqrt (hatR_χ + D) *
        (1 + Real.sqrt D * (D + hatR_χ) * A_norm / (χ * ε_g) +
          Real.sqrt (D + hatR_χ) * A_norm / Real.sqrt ((χ * L_f) * (χ * ε_g)) +
          Real.sqrt (D * (χ * L_f)) / Real.sqrt (χ * ε_g)) ≤
      18200000000000 * Real.sqrt (hatR + D) *
        (1 + Real.sqrt (D + hatR) + (D + hatR) * Real.sqrt (L_f / ε_g) +
          Real.sqrt (D * L_f) / Real.sqrt ε_g) := by
    calc 18200000000000 * Real.sqrt (hatR_χ + D) * _
        = 18200000000000 * (Real.sqrt (hatR_χ + D) * _) := by ring
      _ ≤ 18200000000000 * (Real.sqrt (hatR + D) * _) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ = 18200000000000 * Real.sqrt (hatR + D) * _ := by ring
  have h1L_out_χ_nn : 0 ≤ 1 + Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR_χ + D) ^ 2 *
      A_norm ^ 2 / ((χ * L_f) * (χ * ε_g)))) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  have h1L_in_χ_nn : 0 ≤ 1 + Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR_χ + D) ^ 2 *
      (A_norm ^ 2 / (χ * ε_g) ^ 2 + A_norm ^ 4 / ((χ * L_f) ^ 2 * (χ * ε_g) ^ 2)))) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  have h1L_out_r_nn : 0 ≤ 1 + Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2)) :=
    add_nonneg zero_le_one (Real.log_nonneg (le_max_left _ _))
  exact mul_le_mul (mul_le_mul hmain' (add_le_add le_rfl hL_out) h1L_out_χ_nn (by positivity))
    (add_le_add le_rfl hL_in) h1L_in_χ_nn (mul_nonneg (by positivity) h1L_out_r_nn)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Objective-rescaling remark for Corollary 2 (`cleaned_arxiv_2.19.26.tex:881–884`) in the
large-`ε_g` regime `2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D) ≤ ε_g * L_f`:
rescaling `(f, h)` by `χ := √(2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) / (ε_g * L_f)) ≤ 1` yields
an Algorithm 4 run at `(χ * f, χ * h)` and accuracy `χ * ε_g` that produces an `ε_g`-primal
solution to the original problem with `‖A‖`-free `O~(√(L_f / ε_g))` ACG complexity (sharpening the
paper's `O~(√(L_f / ε_g) + L_f / ‖A‖)`). -/
theorem ifalm_rescaled_primal_complexity
    {f : E → ℝ} {grad_f : E → E} {h : E → EReal} {A : E →L[ℝ] F} {b : F} {x₀ : E}
    {L_f D ε_g : ℝ} (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hLf_pos : 0 < L_f) (hA : ‖A‖ ≠ 0)
    (hdom_bdd : Bornology.IsBounded {z : E | h z ≠ ⊤}) (hsl : HasLinearCompositeSlater h A b)
    (hD1 : 1 ≤ D) (hD : ∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) (hx₀ : h x₀ ≠ ⊤)
    (hε_g : 0 < ε_g)
    (hregime : ∀ lamStar : F,
      linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b →
      (∀ w : F, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖w‖) →
      2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D) ≤ ε_g * L_f) :
    let χ := Real.sqrt (2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) / (ε_g * L_f))
    let f_χ : E → ℝ := fun z ↦ χ * f z
    let grad_f_χ : E → E := fun z ↦ χ • grad_f z
    let h_χ := ifalmRescaleH χ h
    let L_f_χ := χ * L_f
    let ε_g_χ := χ * ε_g
    ∃ lamStar_χ lamStar : F,
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ w : F, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖w‖) ∧
      (linearCompositeDualObj f_χ h_χ A b lamStar_χ = linearCompositePrimalVal f_χ h_χ A b ∧
        ∀ w : F, linearCompositeDualObj f_χ h_χ A b w = linearCompositePrimalVal f_χ h_χ A b →
          ‖lamStar_χ‖ ≤ ‖w‖) ∧
      ‖lamStar_χ‖ ≤ ‖lamStar‖ ∧
      let hatR := max 1 ‖lamStar‖
      let hatR_χ := max 1 ‖lamStar_χ‖
      let R_hi_χ := ifalmRCalUpper hatR_χ D
      let ε_χ := ε_g_χ / (2 * (D + R_hi_χ))
      let ρ := L_f_χ / ‖A‖ ^ 2
      let ε₀ := ρ⁻¹
      let σ : ℝ := 1 / 4
      let γ_p := ε_χ / (2 * D)
      ∃ γ_d α : ℝ,
        0 < γ_d ∧ 0 < α ∧
        let tildeLamStar := perturbedDualOpt f_χ h_χ A b x₀ 0 γ_p γ_d
        let R_cal := max 1 ‖tildeLamStar‖ * (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d ρ α)) *
          (2 / Real.sqrt (1 - σ) + 1)
        let K := ifalmOuterBound ρ γ_d D ε_χ R_cal
        let L_out_r := Real.log (max 1 (4536 ^ 2 * 41150594 * (hatR + D) ^ 2))
        let L_in_r := Real.log (max 1 (1600 * 41150594 ^ 2 * D ^ 2 * (hatR + D) ^ 2 *
          (L_f / ε_g + 1)))
        ∃ (x tx : ℕ → E) (nu lam tnu : ℕ → F) (k : ℕ),
          IsIfalmPrefix grad_f_χ h_χ A b x₀ L_f_χ D ρ γ_p γ_d ε₀ α σ ε_χ x tx nu lam tnu K ∧
          k < K ∧
          IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) ∧
          ((∑ i ∈ Finset.range (k + 1),
              ifalmInnerBound L_f_χ ρ ‖A‖ D γ_p (ifalmTol ε₀ α σ ρ ε_χ i) : ℕ) : ℝ) ≤
            18200000000000 * Real.sqrt (hatR + D) *
              (1 + Real.sqrt (D + hatR) + (D + hatR) * Real.sqrt (L_f / ε_g) +
                Real.sqrt (D * L_f) / Real.sqrt ε_g) * (1 + L_out_r) * (1 + L_in_r) := by
  dsimp only
  set χ := Real.sqrt (2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) / (ε_g * L_f))
  set f_χ : E → ℝ := fun z ↦ χ * f z
  set grad_f_χ : E → E := fun z ↦ χ • grad_f z
  set h_χ := ifalmRescaleH χ h
  set L_f_χ := χ * L_f
  set ε_g_χ := χ * ε_g
  obtain ⟨lamStar, ⟨hlamStar_eq, hlamStar_min⟩, _⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hdom_bdd hsl 0
  have hmin : ∀ w : F,
      linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
        ‖lamStar‖ ≤ ‖w‖ := fun w hw ↦ by
    simpa only [zero_sub, norm_neg] using hlamStar_min w hw
  have hreg := hregime lamStar hlamStar_eq hmin
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) hA.symm
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hR_min_mono : ifalmRCalUpper 1 D ≤ ifalmRCalUpper (max 1 ‖lamStar‖) D := by
    rw [ifalmRCalUpper_def, ifalmRCalUpper_def]
    gcongr; exact le_max_left _ _
  have hR_min_pos : 0 < ifalmRCalUpper 1 D := by rw [ifalmRCalUpper_def]; positivity
  have hχ_pos : 0 < χ := by dsimp only [χ]; positivity
  have hχ_le1 : χ ≤ 1 := by
    dsimp only [χ]; rw [Real.sqrt_le_one, div_le_one (mul_pos hε_g hLf_pos)]
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hR_min_mono D)
      (by positivity : 0 ≤ 2 * ‖A‖ ^ 2)]
  have hLf_χ_pos : 0 < L_f_χ := mul_pos hχ_pos hLf_pos
  have hε_g_χ_pos : 0 < ε_g_χ := mul_pos hχ_pos hε_g
  have hh_χ := isClosedProperConvex_ifalmRescaleH hh hχ_pos
  have hf_conv_χ : ConvexOn ℝ univ f_χ := hf_conv.smul hχ_pos.le
  have hf_lip_χ : TauCeti.HasLipschitzGrad L_f_χ f_χ grad_f_χ := by
    refine ⟨hLf_χ_pos.le, fun z ↦ ?_, fun y z ↦ ?_⟩
    · simpa only [f_χ, grad_f_χ, map_smul] using (hf_lip.hasFDerivAt z).const_mul χ
    · dsimp only [grad_f_χ]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hχ_pos.le]
      exact (mul_le_mul_of_nonneg_left (hf_lip.lipschitz y z) hχ_pos.le).trans_eq (by ring)
  have hdom_iff (z : E) : h_χ z ≠ ⊤ ↔ h z ≠ ⊤ := by
    dsimp only [h_χ]; rw [ifalmRescaleH_def]
    split_ifs with hz
    · simp [hz]
    · exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  have hdom_eq : {z : E | h_χ z ≠ ⊤} = {z : E | h z ≠ ⊤} := Set.ext hdom_iff
  have hbdd_χ : Bornology.IsBounded {z : E | h_χ z ≠ ⊤} := hdom_eq ▸ hdom_bdd
  have hsl_χ : HasLinearCompositeSlater h_χ A b :=
    hasLinearCompositeSlater_iff.2 (by rw [hdom_eq]; exact hasLinearCompositeSlater_iff.1 hsl)
  have hD_χ : ∀ y z : E, h_χ y ≠ ⊤ → h_χ z ≠ ⊤ → ‖y - z‖ ≤ D := fun y z hy hz ↦
    hD y z ((hdom_iff y).1 hy) ((hdom_iff z).1 hz)
  have hx₀_χ : h_χ x₀ ≠ ⊤ := (hdom_iff x₀).2 hx₀
  have hε_g_χ_le : ∀ wStar : F,
      linearCompositeDualObj f_χ h_χ A b wStar = linearCompositePrimalVal f_χ h_χ A b →
      (∀ w : F, linearCompositeDualObj f_χ h_χ A b w = linearCompositePrimalVal f_χ h_χ A b →
        ‖wStar‖ ≤ ‖w‖) →
      ε_g_χ ≤ 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖wStar‖) D) / L_f_χ := by
    intro wStar _ _
    have hR_le : ifalmRCalUpper 1 D ≤ ifalmRCalUpper (max 1 ‖wStar‖) D := by
      rw [ifalmRCalUpper_def, ifalmRCalUpper_def]; gcongr; exact le_max_left _ _
    have hsq_eq : ε_g_χ * L_f_χ = 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) := by
      calc ε_g_χ * L_f_χ = χ ^ 2 * (ε_g * L_f) := by dsimp only [ε_g_χ, L_f_χ]; ring
        _ = (2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) / (ε_g * L_f)) * (ε_g * L_f) := by
            dsimp only [χ]; rw [Real.sq_sqrt (by positivity)]
        _ = 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper 1 D) :=
            div_mul_cancel₀ _ (mul_pos hε_g hLf_pos).ne'
    rw [le_div_iff₀ hLf_χ_pos, hsq_eq]
    gcongr
  obtain ⟨lamStar_χ, ⟨hlamStar_χ_eq, hlamStar_χ_min⟩, γ_d, α, hγ_d_pos, hα_pos, _, _, x, tx, nu,
      lam, tnu, k, _, _, _, hpref, hk_lt, _, _, hprimal_χ, hbound_χ⟩ :=
    fastInexactAlm_primal_complexity hh_χ hf_conv_χ hf_lip_χ hLf_χ_pos hA hbdd_χ hsl_χ hD1 hD_χ
      hx₀_χ hε_g_χ_pos hε_g_χ_le
  have hrescale := linearCompositeDual_ifalmRescale hh hf_lip.continuous hdom_bdd hsl hχ_pos
    lamStar hlamStar_eq
  have hnorm_le : ‖lamStar_χ‖ ≤ ‖lamStar‖ := by
    calc ‖lamStar_χ‖ ≤ ‖χ • lamStar‖ := hlamStar_χ_min (χ • lamStar) hrescale.1
      _ = χ * ‖lamStar‖ := by rw [norm_smul, Real.norm_of_nonneg hχ_pos.le]
      _ ≤ 1 * ‖lamStar‖ := mul_le_mul_of_nonneg_right hχ_le1 (norm_nonneg _)
      _ = ‖lamStar‖ := one_mul _
  have hprimal_val_eq :
      linearCompositePrimalVal f_χ h_χ A b = χ * linearCompositePrimalVal f h A b :=
    linearCompositePrimalVal_ifalmRescale hh hf_lip.continuous hdom_bdd hsl hχ_pos
  have hprimal_sol : IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x (k + 1)) :=
    isEpsPrimalSol_of_ifalmRescale hχ_pos hχ_le1 (hprimal_val_eq ▸ hprimal_χ)
  have hsum_final := hbound_χ.trans (ifalm_rescaled_primal_sum_le hLf_pos hA_pos hD1 hε_g
    (le_max_left 1 ‖lamStar‖) (le_max_left 1 ‖lamStar_χ‖) (max_le_max_left 1 hnorm_le))
  exact ⟨lamStar_χ, lamStar, ⟨hlamStar_eq, hmin⟩, ⟨hlamStar_χ_eq, hlamStar_χ_min⟩, hnorm_le,
    γ_d, α, hγ_d_pos, hα_pos, x, tx, nu, lam, tnu, k, hpref, hk_lt, hprimal_sol, hsum_final⟩

end PrimalRescalingRemark

/-! ### 3. Nontrivial 2D LCQP witness -/

section IfalmPrimalNonVacuity

/-- Nontrivial linearly constrained quadratic program witness on `EuclideanSpace ℝ (Fin 2)` with
unit-ball regularizer, constraint `x 0 = 1 / 2`, and `b ≠ 0`, jointly instantiating
`fastInexactAlm_total_complexity` and `fastInexactAlm_primal_complexity` with strictly positive
minimum-norm dual multiplier `0 < ‖lamStar‖`. -/
theorem exists_nontrivial_ifalm_complexity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (f : E → ℝ) (grad_f : E → E) (h : E → EReal) (A : E →L[ℝ] ℝ) (b : ℝ)
      (L_f D ε ε_g : ℝ) (x₀ : E) (lamStar : ℝ),
      IsClosedProperConvex h ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f grad_f ∧
      0 < L_f ∧ ‖A‖ ≠ 0 ∧ Bornology.IsBounded {z : E | h z ≠ ⊤} ∧
      HasLinearCompositeSlater h A b ∧
      1 ≤ D ∧ (∀ y z : E, h y ≠ ⊤ → h z ≠ ⊤ → ‖y - z‖ ≤ D) ∧
      0 < ε ∧ ε ≤ ‖A‖ ^ 2 / L_f ∧
      0 < ε_g ∧ ε_g ≤ 2 * ‖A‖ ^ 2 * (D + ifalmRCalUpper (max 1 ‖lamStar‖) D) / L_f ∧
      h x₀ ≠ ⊤ ∧ x₀ ≠ 0 ∧ 0 < ‖lamStar‖ ∧
      (linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
        ∀ w : ℝ, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
          ‖lamStar‖ ≤ ‖w‖) ∧
      (∃ (γ_d₁ α₁ : ℝ) (x₁ tx₁ : ℕ → E) (nu₁ lam₁ tnu₁ : ℕ → ℝ) (k₁ : ℕ),
        0 < γ_d₁ ∧ 0 < α₁ ∧ x₁ 0 = x₀ ∧ lam₁ 0 = 0 ∧ nu₁ 0 = 0 ∧
        let ρ := L_f / ‖A‖ ^ 2
        let ε₀ := ρ⁻¹
        let γ_p := ε / (2 * D)
        let R_cal := max 1 ‖perturbedDualOpt f h A b x₀ 0 γ_p γ_d₁‖ *
          (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d₁ ρ α₁)) *
          (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
        IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p γ_d₁ ε₀ α₁ (1 / 4) ε x₁ tx₁ nu₁ lam₁ tnu₁
          (ifalmOuterBound ρ γ_d₁ D ε R_cal) ∧
        k₁ < ifalmOuterBound ρ γ_d₁ D ε R_cal ∧
        IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p ε₀ α₁ (1 / 4) ε k₁ (tx₁ k₁) (x₁ (k₁ + 1))
          (tnu₁ k₁) ∧
        IsEpsPrimalDualSol grad_f h A b ε (x₁ (k₁ + 1)) (lam₁ (k₁ + 1))) ∧
      (∃ (γ_d₂ α₂ : ℝ) (x₂ tx₂ : ℕ → E) (nu₂ lam₂ tnu₂ : ℕ → ℝ) (k₂ : ℕ),
        0 < γ_d₂ ∧ 0 < α₂ ∧ x₂ 0 = x₀ ∧ lam₂ 0 = 0 ∧ nu₂ 0 = 0 ∧
        let hatR := max 1 ‖lamStar‖
        let ε' := ε_g / (2 * (D + ifalmRCalUpper hatR D))
        let ρ := L_f / ‖A‖ ^ 2
        let ε₀ := ρ⁻¹
        let γ_p' := ε' / (2 * D)
        let R_cal' := max 1 ‖perturbedDualOpt f h A b x₀ 0 γ_p' γ_d₂‖ *
          (1 + Real.sqrt (2 * ε₀ * floraConstC γ_d₂ ρ α₂)) *
          (2 / Real.sqrt (1 - 1 / 4 : ℝ) + 1)
        IsIfalmPrefix grad_f h A b x₀ L_f D ρ γ_p' γ_d₂ ε₀ α₂ (1 / 4) ε' x₂ tx₂ nu₂ lam₂ tnu₂
          (ifalmOuterBound ρ γ_d₂ D ε' R_cal') ∧
        k₂ < ifalmOuterBound ρ γ_d₂ D ε' R_cal' ∧
        IsIfalmStop grad_f h A b x₀ L_f D ρ γ_p' ε₀ α₂ (1 / 4) ε' k₂ (tx₂ k₂) (x₂ (k₂ + 1))
          (tnu₂ k₂) ∧
        IsEpsPrimalDualSol grad_f h A b ε' (x₂ (k₂ + 1)) (lam₂ (k₂ + 1)) ∧
        IsEpsPrimalSol f h A b (linearCompositePrimalVal f h A b) ε_g (x₂ (k₂ + 1))) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let h : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then 0 else ⊤
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let b : ℝ := 1 / 2
  obtain ⟨hh, hbdd, _, _, _⟩ := hasLinearCompositeSlater_zero_id (E := E)
  have hf_lip : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_conv : ConvexOn ℝ univ f := by
    have h0 : (fun x : E ↦ f x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; dsimp only [f]; ring
    exact strongConvexOn_zero.1 ((strongConvexOn_iff_convex.2
      (h0 ▸ convexOn_const (0 : ℝ) convex_univ)).mono zero_le_one)
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ ‖x‖ ≤ 1 := by dsimp only [h]; split_ifs with hx <;> simp [hx]
  have hD : ∀ x y : E, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ (2 : ℝ) := fun x y hx hy ↦
    (norm_sub_le x y).trans (by linarith [(hdom_iff x).1 hx, (hdom_iff y).1 hy])
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
  have hx₀_dom : h x₀ ≠ ⊤ := (hdom_iff x₀).2 hx₀_norm.le
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀_norm
  have hnormA : ‖A‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound A zero_le_one fun z ↦ ?_) ?_
    · rw [one_mul]
      change |z 0| ≤ ‖z‖
      have hsq : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_two, sq_abs]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 1)]
      exact le_of_sq_le_sq hsq (norm_nonneg z)
    · have h1 := ContinuousLinearMap.le_opNorm A x₀
      have hAx₀ : ‖A x₀‖ = 1 := by change |(1 : ℝ)| = 1; norm_num
      rwa [hx₀_norm, mul_one, hAx₀] at h1
  let x_sl : E := WithLp.toLp 2 ![1 / 2, 0]
  have hx_sl_norm : ‖x_sl‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : x_sl 0 = 1 / 2 := by simp [x_sl]
    have h1 : x_sl 1 = 0 := by simp [x_sl]
    rw [h0, h1, Real.norm_of_nonneg (by norm_num), norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
  have hx_sl_A : A x_sl = b := by change x_sl 0 = b; simp [x_sl, b]
  have hsl : HasLinearCompositeSlater h A b := by
    refine hasLinearCompositeSlater_iff.2 ⟨x_sl, interior_subset_intrinsicInterior ?_, hx_sl_A⟩
    rw [mem_interior]
    refine ⟨Metric.ball (0 : E) 1, fun z hz ↦ (hdom_iff z).2 ?_, Metric.isOpen_ball, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
    · rw [Metric.mem_ball, dist_zero_right, hx_sl_norm]; norm_num
  have hε_le : (1 / 2 : ℝ) ≤ ‖A‖ ^ 2 / 1 := by rw [hnormA]; norm_num
  have hε_g_le : ∀ wStar : ℝ,
      linearCompositeDualObj f h A b wStar = linearCompositePrimalVal f h A b →
      (∀ w : ℝ, linearCompositeDualObj f h A b w = linearCompositePrimalVal f h A b →
        ‖wStar‖ ≤ ‖w‖) →
      (1 / 2 : ℝ) ≤ 2 * ‖A‖ ^ 2 * (2 + ifalmRCalUpper (max 1 ‖wStar‖) 2) / 1 :=
    fun wStar _ _ ↦ by
      rw [hnormA, ifalmRCalUpper_def]
      have : (1 : ℝ) ≤ max 1 ‖wStar‖ := le_max_left _ _
      nlinarith
  obtain ⟨lamStar₁, ⟨hlamStar₁_eq, hlamStar₁_min⟩, γ_d₁, α₁, hγ_d₁, hα₁, _, _, x₁, tx₁, nu₁,
      lam₁, tnu₁, k₁, hx₁_0, hlam₁_0, hnu₁_0, hpref₁, hk₁_lt, hk₁_stop, hsol₁, _⟩ :=
    fastInexactAlm_total_complexity (b := b) (L_f := 1) (D := 2) (ε := 1 / 2) hh hf_conv hf_lip
      one_pos (by rw [hnormA]; norm_num) hbdd hsl (by norm_num) hD hx₀_dom (by norm_num) hε_le
  obtain ⟨lamStar₂, ⟨hlamStar₂_eq, hlamStar₂_min⟩, γ_d₂, α₂, hγ_d₂, hα₂, _, _, x₂, tx₂, nu₂,
      lam₂, tnu₂, k₂, hx₂_0, hlam₂_0, hnu₂_0, hpref₂, hk₂_lt, hk₂_stop, hsol₂, hprimal₂, _⟩ :=
    fastInexactAlm_primal_complexity (b := b) (L_f := 1) (D := 2) (ε_g := 1 / 2) hh hf_conv hf_lip
      one_pos (by rw [hnormA]; norm_num) hbdd hsl (by norm_num) hD hx₀_dom (by norm_num) hε_g_le
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_closest_linearCompositeDualMax hh hf_conv hf_lip.continuous hbdd hsl (0 : ℝ)
  have hlamStar_eq_12 : lamStar₁ = lamStar₂ :=
    (huniq lamStar₁ ⟨hlamStar₁_eq, fun lam hlam ↦ by
      simpa only [zero_sub, norm_neg] using hlamStar₁_min lam hlam⟩).trans
      (huniq lamStar₂ ⟨hlamStar₂_eq, fun lam hlam ↦ by
        simpa only [zero_sub, norm_neg] using hlamStar₂_min lam hlam⟩).symm
  rw [← hlamStar_eq_12] at hpref₂ hk₂_lt hk₂_stop hsol₂
  have h0_dom : h (0 : E) ≠ ⊤ := (hdom_iff 0).2 (by simp)
  have hdual0 : linearCompositeDualObj f h A b 0 ≤ 0 :=
    (linearCompositeDualObj_le_linearLagrangian hh hf_lip.continuous hbdd A b 0 h0_dom).trans_eq
      (by simp [linearLagrangian_def, TauCeti.compositeObj_def, f])
  have hprimal_ge : (1 / 8 : ℝ) ≤ linearCompositePrimalVal f h A b := by
    rw [linearCompositePrimalVal_def]
    refine le_csInf ⟨TauCeti.compositeObj f h x_sl, x_sl,
      (hdom_iff x_sl).2 (by rw [hx_sl_norm]; norm_num), hx_sl_A, rfl⟩ ?_
    rintro r ⟨z, hz_dom, hz_A, rfl⟩
    have hz_le : ‖z‖ ≤ 1 := (hdom_iff z).1 hz_dom
    have hz0 : h z = 0 := by simp only [h, hz_le, ↓reduceIte]
    have hz_sq : (z 0) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 1)]
    have hz_val : z 0 = 1 / 2 := hz_A
    rw [hz_val] at hz_sq
    simp only [TauCeti.compositeObj_def, hz0, EReal.toReal_zero, add_zero, f]
    linarith
  have hlamStar_ne : lamStar₁ ≠ 0 := fun h0 ↦ by rw [h0] at hlamStar₁_eq; linarith
  exact ⟨f, id, h, A, b, 1, 2, 1 / 2, 1 / 2, x₀, lamStar₁, hh, hf_conv, hf_lip, one_pos,
    by rw [hnormA]; norm_num, hbdd, hsl, by norm_num, hD, by norm_num, hε_le, by norm_num,
    hε_g_le lamStar₁ hlamStar₁_eq hlamStar₁_min, hx₀_dom, hx₀_ne, norm_pos_iff.2 hlamStar_ne,
    ⟨hlamStar₁_eq, hlamStar₁_min⟩,
    ⟨γ_d₁, α₁, x₁, tx₁, nu₁, lam₁, tnu₁, k₁, hγ_d₁, hα₁, hx₁_0, hlam₁_0, hnu₁_0, hpref₁, hk₁_lt,
      hk₁_stop, hsol₁⟩,
    ⟨γ_d₂, α₂, x₂, tx₂, nu₂, lam₂, tnu₂, k₂, hγ_d₂, hα₂, hx₂_0, hlam₂_0, hnu₂_0, hpref₂, hk₂_lt,
      hk₂_stop, hsol₂, hprimal₂⟩⟩

end IfalmPrimalNonVacuity

end Papers.arxiv_2602_17878

end
