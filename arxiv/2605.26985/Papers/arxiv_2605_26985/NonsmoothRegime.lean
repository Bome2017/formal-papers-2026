module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2605_26985.NonsmoothSpectral

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Nonsmooth-Regime Convergence and Uniqueness of ACV-I/II and APDTR-I/II

Formalizes the Lyapunov convergence theorem (Theorem 3) and solution uniqueness (`Corollary 3`,
part 1)
of `arXiv:2605.26985v1` in a subspace-parameterized form shared with the linearly constrained
specialization (`S = ⊤` with `λ_S = lambdaMinAdj K`, and `S = K.range` with
`λ_S = lambdaMinPlus K`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.acv_apdtr_convergence_nonsmooth_on`: subspace-restricted unified
  linear Lyapunov contraction for `ACV-I`, `ACV-II`, `APDTR-I`, and `APDTR-II`.
- `Papers.arxiv_2605_26985.acv_apdtr_convergence_nonsmooth`: Theorem 3.
- `Papers.arxiv_2605_26985.acv_apdtr_unique_nonsmooth_on`,
  `Papers.arxiv_2605_26985.acv_apdtr_unique_nonsmooth`: subspace-restricted and global solution
  uniqueness (`Corollary 3`, part 1).

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 5.2 (`lines 964–1005`) & Appendix D.3 (`lines 1869–2038`):
  - Theorem 3:
    `acv_apdtr_convergence_nonsmooth`.
  - Corollary 3 (`\label{cor:acv_and_apdtr_complexity_non_smooth}`, uniqueness):
    `acv_apdtr_unique_nonsmooth`.

## Formalization Notes

None in Section 5.2. Note that Appendix D.3 (`main.tex:1888`) writes a typographical swap
`D_f(z^{k+1}; z^k)` before restoring the true direction `D_f(z^k; z^{k+1})` at `main.tex:1901`;
the formalization uses the true `z`-descent inequality from `DescentLemmas`.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Theorem 3 and Corollary 3 uniqueness (general and subspace-restricted forms) -/

section NonsmoothConvergenceAndUniqueness

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma adjoint_inner_swap (K : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    ⟪ContinuousLinearMap.adjoint K y, x⟫_ℝ = ⟪y, K x⟫_ℝ := by
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma five_sum_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d e : H) :
    ‖a + b + c + d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have h1 : 0 ≤ ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖a - e‖ ^ 2 + ‖b - c‖ ^ 2 +
      ‖b - d‖ ^ 2 + ‖b - e‖ ^ 2 + ‖c - d‖ ^ 2 + ‖c - e‖ ^ 2 + ‖d - e‖ ^ 2 := by positivity
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left] at h1 ⊢
  linarith

private lemma norm_adjoint_apply_le (K : H₁ →L[ℝ] H₂) (u : H₂) :
    ‖ContinuousLinearMap.adjoint K u‖ ≤ ‖K‖ * ‖u‖ := by
  rcases eq_or_ne (ContinuousLinearMap.adjoint K u) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖ContinuousLinearMap.adjoint K u‖ := norm_pos_iff.mpr hne
    have hsq : ‖ContinuousLinearMap.adjoint K u‖ ^ 2 ≤
        ‖K‖ * ‖u‖ * ‖ContinuousLinearMap.adjoint K u‖ := by
      calc ‖ContinuousLinearMap.adjoint K u‖ ^ 2
          = ⟪u, K (ContinuousLinearMap.adjoint K u)⟫_ℝ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
        _ ≤ ‖u‖ * ‖K (ContinuousLinearMap.adjoint K u)‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖K‖ * ‖ContinuousLinearMap.adjoint K u‖) :=
              mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
        _ = ‖K‖ * ‖u‖ * ‖ContinuousLinearMap.adjoint K u‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

private lemma one_step_adj_yNext_bound (m : SplittingMethod) {η_x η_y η_z : ℝ}
    {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁} {h : H₂ → EReal}
    (hg_conv : ConvexOn ℝ univ g) (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀;
    let x := (s k).1;
    let xNext := (s (k + 1)).1;
    let y := (s k).2.1;
    let yNext := (s (k + 1)).2.1;
    let z := (s k).2.2;
    let zNext := (s (k + 1)).2.2;
    -(δ / (2 * η_x)) * ‖xNext - x‖ ^ 2 ≤
      -(δ * η_x / 10) * ‖ContinuousLinearMap.adjoint K (yNext - yStar)‖ ^ 2 +
        (δ * η_x / 2) * ‖ContinuousLinearMap.adjoint K (yNext - y)‖ ^ 2 +
        (δ * η_x / 2) * ‖gradg xNext - gradg xStar‖ ^ 2 +
        (δ * η_x / 2) * ‖gradf zNext - gradf zStar‖ ^ 2 +
        (δ * η_x / 2) * ‖gradf zNext - gradf z‖ ^ 2 := by
  intro s x xNext y yNext z zNext
  have hopt : -(ContinuousLinearMap.adjoint K yStar + gradf zStar) = gradg xStar :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv
      (hg_diff xStar)).mp hsol.1
  have hopt_zero : gradg xStar + ContinuousLinearMap.adjoint K yStar + gradf zStar = 0 := by
    rw [← hopt]; abel
  have hfinish : ∀ (a₂ a₃ a₄ a₅ : H₁),
      ‖ContinuousLinearMap.adjoint K (yNext - yStar)‖ ^ 2 ≤
        5 * (‖η_x⁻¹ • (xNext - x)‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2) →
      ‖a₂‖ = ‖ContinuousLinearMap.adjoint K (yNext - y)‖ →
      ‖a₃‖ = ‖gradg xNext - gradg xStar‖ →
      ‖a₄‖ = ‖gradf zNext - gradf zStar‖ →
      ‖a₅‖ = ‖gradf zNext - gradf z‖ →
      -(δ / (2 * η_x)) * ‖xNext - x‖ ^ 2 ≤
        -(δ * η_x / 10) * ‖ContinuousLinearMap.adjoint K (yNext - yStar)‖ ^ 2 +
          (δ * η_x / 2) * ‖ContinuousLinearMap.adjoint K (yNext - y)‖ ^ 2 +
          (δ * η_x / 2) * ‖gradg xNext - gradg xStar‖ ^ 2 +
          (δ * η_x / 2) * ‖gradf zNext - gradf zStar‖ ^ 2 +
          (δ * η_x / 2) * ‖gradf zNext - gradf z‖ ^ 2 := by
    intro a₂ a₃ a₄ a₅ h5 h₂ h₃ h₄ h₅
    rw [h₂, h₃, h₄, h₅, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_x), mul_pow] at h5
    have hmul := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ δ * η_x / 10)
    have hη_ne : η_x ≠ 0 := hη_x.ne'
    have hid1 : δ * η_x / 10 * (5 * (η_x⁻¹ ^ 2 * ‖xNext - x‖ ^ 2)) =
        δ / (2 * η_x) * ‖xNext - x‖ ^ 2 := by field_simp [hη_ne]; ring
    linarith
  cases m
  · have hstep := acvIStep_fst_sub_eq (gradf := gradf) hg_conv hg_diff h K hη_x η_y η_z (s k)
    have hstep' : xNext - x =
        -η_x • (gradg xNext + ContinuousLinearMap.adjoint K y + gradf z) := hstep
    have hdecomp : ContinuousLinearMap.adjoint K (yNext - yStar) =
        (-(η_x⁻¹ • (xNext - x))) +
          ContinuousLinearMap.adjoint K (yNext - y) +
          (-(gradg xNext - gradg xStar)) +
          (-(gradf zNext - gradf zStar)) +
          (gradf zNext - gradf z) := by
      have hx_inv : -(η_x⁻¹ • (xNext - x)) =
          gradg xNext + ContinuousLinearMap.adjoint K y + gradf z := by
        rw [hstep', smul_smul, mul_neg, inv_mul_cancel₀ hη_x.ne', neg_one_smul, neg_neg]
      rw [hx_inv]; simp only [map_sub]
      calc ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K yStar
          = (gradg xNext + ContinuousLinearMap.adjoint K y + gradf z) +
              (ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y) -
              (gradg xNext - gradg xStar) - (gradf zNext - gradf zStar) +
              (gradf zNext - gradf z) -
              (gradg xStar + ContinuousLinearMap.adjoint K yStar + gradf zStar) := by abel
        _ = _ := by rw [hopt_zero, sub_zero]; abel
    refine hfinish (ContinuousLinearMap.adjoint K (yNext - y))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (gradf zNext - gradf z)
      ?_ rfl (norm_neg _) (norm_neg _) rfl
    have h5 := five_sum_norm_sq_le (-(η_x⁻¹ • (xNext - x)))
      (ContinuousLinearMap.adjoint K (yNext - y))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (gradf zNext - gradf z)
    rw [← hdecomp] at h5
    simpa only [norm_neg] using h5
  · have hstep := acvIIStep_fst_sub_eq (gradf := gradf) hg_conv hg_diff h K hη_x η_y η_z (s k)
    have hstep' : xNext - x =
        -η_x • (gradg xNext + ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - y) + gradf z) :=
      hstep
    have hdecomp : ContinuousLinearMap.adjoint K (yNext - yStar) =
        (-(η_x⁻¹ • (xNext - x))) +
          (-(ContinuousLinearMap.adjoint K (yNext - y))) +
          (-(gradg xNext - gradg xStar)) +
          (-(gradf zNext - gradf zStar)) +
          (gradf zNext - gradf z) := by
      have hx_inv : -(η_x⁻¹ • (xNext - x)) =
          gradg xNext + ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - y) + gradf z := by
        rw [hstep', smul_smul, mul_neg, inv_mul_cancel₀ hη_x.ne', neg_one_smul, neg_neg]
      rw [hx_inv]; simp only [map_sub, map_add, two_smul]
      calc ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K yStar
          = (gradg xNext + (ContinuousLinearMap.adjoint K yNext +
                ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y) + gradf z) +
              (-(ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y)) -
              (gradg xNext - gradg xStar) - (gradf zNext - gradf zStar) +
              (gradf zNext - gradf z) -
              (gradg xStar + ContinuousLinearMap.adjoint K yStar + gradf zStar) := by abel
        _ = _ := by rw [hopt_zero, sub_zero]; abel
    refine hfinish (-(ContinuousLinearMap.adjoint K (yNext - y)))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (gradf zNext - gradf z)
      ?_ (norm_neg _) (norm_neg _) (norm_neg _) rfl
    have h5 := five_sum_norm_sq_le (-(η_x⁻¹ • (xNext - x)))
      (-(ContinuousLinearMap.adjoint K (yNext - y)))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (gradf zNext - gradf z)
    rw [← hdecomp] at h5
    simpa only [norm_neg] using h5
  · have hstep := apdtrIStep_fst_sub_eq (gradf := gradf) hg_conv hg_diff h K hη_x η_y η_z (s k)
    have hstep' : xNext - x =
        -η_x • (gradg xNext + ContinuousLinearMap.adjoint K y +
          ((2 : ℝ) • gradf zNext - gradf z)) := hstep
    have hdecomp : ContinuousLinearMap.adjoint K (yNext - yStar) =
        (-(η_x⁻¹ • (xNext - x))) +
          ContinuousLinearMap.adjoint K (yNext - y) +
          (-(gradg xNext - gradg xStar)) +
          (-(gradf zNext - gradf zStar)) +
          (-(gradf zNext - gradf z)) := by
      have hx_inv : -(η_x⁻¹ • (xNext - x)) =
          gradg xNext + ContinuousLinearMap.adjoint K y +
            ((2 : ℝ) • gradf zNext - gradf z) := by
        rw [hstep', smul_smul, mul_neg, inv_mul_cancel₀ hη_x.ne', neg_one_smul, neg_neg]
      rw [hx_inv]; simp only [map_sub, two_smul]
      calc ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K yStar
          = (gradg xNext + ContinuousLinearMap.adjoint K y +
                (gradf zNext + gradf zNext - gradf z)) +
              (ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y) -
              (gradg xNext - gradg xStar) - (gradf zNext - gradf zStar) -
              (gradf zNext - gradf z) -
              (gradg xStar + ContinuousLinearMap.adjoint K yStar + gradf zStar) := by abel
        _ = _ := by rw [hopt_zero, sub_zero]; abel
    refine hfinish (ContinuousLinearMap.adjoint K (yNext - y))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (-(gradf zNext - gradf z))
      ?_ rfl (norm_neg _) (norm_neg _) (norm_neg _)
    have h5 := five_sum_norm_sq_le (-(η_x⁻¹ • (xNext - x)))
      (ContinuousLinearMap.adjoint K (yNext - y))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (-(gradf zNext - gradf z))
    rw [← hdecomp] at h5
    simpa only [norm_neg] using h5
  · have hstep := apdtrIIStep_fst_sub_eq (gradf := gradf) hg_conv hg_diff h K hη_x η_y η_z (s k)
    have hstep' : xNext - x =
        -η_x • (gradg xNext + ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - y) +
          ((2 : ℝ) • gradf zNext - gradf z)) := hstep
    have hdecomp : ContinuousLinearMap.adjoint K (yNext - yStar) =
        (-(η_x⁻¹ • (xNext - x))) +
          (-(ContinuousLinearMap.adjoint K (yNext - y))) +
          (-(gradg xNext - gradg xStar)) +
          (-(gradf zNext - gradf zStar)) +
          (-(gradf zNext - gradf z)) := by
      have hx_inv : -(η_x⁻¹ • (xNext - x)) =
          gradg xNext + ContinuousLinearMap.adjoint K ((2 : ℝ) • yNext - y) +
            ((2 : ℝ) • gradf zNext - gradf z) := by
        rw [hstep', smul_smul, mul_neg, inv_mul_cancel₀ hη_x.ne', neg_one_smul, neg_neg]
      rw [hx_inv]; simp only [map_sub, map_add, two_smul]
      calc ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K yStar
          = (gradg xNext + (ContinuousLinearMap.adjoint K yNext +
                ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y) +
                (gradf zNext + gradf zNext - gradf z)) +
              (-(ContinuousLinearMap.adjoint K yNext - ContinuousLinearMap.adjoint K y)) -
              (gradg xNext - gradg xStar) - (gradf zNext - gradf zStar) -
              (gradf zNext - gradf z) -
              (gradg xStar + ContinuousLinearMap.adjoint K yStar + gradf zStar) := by abel
        _ = _ := by rw [hopt_zero, sub_zero]; abel
    refine hfinish (-(ContinuousLinearMap.adjoint K (yNext - y)))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (-(gradf zNext - gradf z))
      ?_ (norm_neg _) (norm_neg _) (norm_neg _) (norm_neg _)
    have h5 := five_sum_norm_sq_le (-(η_x⁻¹ • (xNext - x)))
      (-(ContinuousLinearMap.adjoint K (yNext - y)))
      (-(gradg xNext - gradg xStar)) (-(gradf zNext - gradf zStar)) (-(gradf zNext - gradf z))
    rw [← hdecomp] at h5
    simpa only [norm_neg] using h5

private lemma one_step_lyapunovPsi_nonsmooth_on (m : SplittingMethod)
    {L_f L_g μ_g η_x η_y η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : 0 < L_g) (hμ_g : 0 ≤ μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep_y : 8 * ‖K‖ ^ 2 * η_x * η_y ≤ 1) (hstep_z : 8 * L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (S : Submodule ℝ H₂) {lamS : ℝ}
    (hlam_bound : ∀ u ∈ S, lamS * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2)
    (s₀ : H₁ × H₂ × H₁) (k : ℕ)
    (hy_mem : (splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀ (k + 1)).2.1 -
      yStar ∈ S) :
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    let δ := min (1 / 2 : ℝ) (1 / (η_x * (L_g + L_f)))
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
        (s (k + 1)).2.2 ≤
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 -
        (μ_g / 2) * ‖(s (k + 1)).1 - xStar‖ ^ 2 -
        (δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 -
        bregmanDivergence f (s (k + 1)).2.2 zStar := by
  intro s δ
  let gE : H₁ → EReal := fun x ↦ (g x : EReal)
  have hg_conv : ConvexOn ℝ univ g := strongConvexOn_zero.mp (hg_sc.mono hμ_g)
  have hh_conj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hh_conj_sc : TauCeti.IsStrongConvexEReal (0 : ℝ)
      (TauCeti.fenchelConjugate (innerₗ H₂) h) :=
    TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hh_conj_prop.ne_bot
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_sum : δ * η_x * (L_g + L_f) ≤ 1 := by
    have hle : δ ≤ 1 / (η_x * (L_g + L_f)) := min_le_right _ _
    simpa only [mul_assoc] using (le_div_iff₀ (by positivity)).mp hle
  have hδ_Lg : δ * η_x / 2 ≤ 1 / (2 * L_g) := by
    have h1 : δ * η_x * L_g ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hδ_Lf : δ * L_f * η_x ≤ 1 := by nlinarith
  have hstep_drop : 0 ≤ 1 - δ - 2 * ‖K‖ ^ 2 * η_x * η_y - 2 * L_f * η_x * η_z := by linarith
  have hstep_x_drop :
      0 ≤ (1 - δ - 2 * ‖K‖ ^ 2 * η_x * η_y - 2 * L_f * η_x * η_z) / (2 * η_x) *
        ‖(s (k + 1)).1 - (s k).1‖ ^ 2 := by positivity
  have hK_adj_norm (u : H₂) :
      ‖ContinuousLinearMap.adjoint K u‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le K u) 2
    rwa [mul_pow] at hsq
  have hgradf_star :=
    (smoothness_bregman hL_f hf_conv hf_smooth zStar (s (k + 1)).2.2).1
  rw [norm_sub_rev] at hgradf_star
  have hgradf_prev :=
    (smoothness_bregman hL_f hf_conv hf_smooth (s k).2.2 (s (k + 1)).2.2).1
  rw [norm_sub_rev] at hgradf_prev
  have hK_yNext := hlam_bound _ hy_mem
  have hδ_yNext :
      -(δ * η_x / 10) * ‖ContinuousLinearMap.adjoint K ((s (k + 1)).2.1 - yStar)‖ ^ 2 ≤
        -(δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hK_yNext (by positivity : 0 ≤ δ * η_x / 10)
    linarith
  have hδ_yDiff :
      (δ * η_x / 2) * ‖ContinuousLinearMap.adjoint K ((s (k + 1)).2.1 - (s k).2.1)‖ ^ 2 ≤
        1 / (4 * η_y) * ‖(s (k + 1)).2.1 - (s k).2.1‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hK_adj_norm ((s (k + 1)).2.1 - (s k).2.1))
      (by positivity : 0 ≤ δ * η_x / 2)
    have hc : δ * η_x / 2 * ‖K‖ ^ 2 ≤ 1 / (4 * η_y) := by
      have hδ8 : δ * η_x * ‖K‖ ^ 2 * (4 * η_y) ≤ 1 := by
        calc δ * η_x * ‖K‖ ^ 2 * (4 * η_y) ≤ (1 / 2) * η_x * ‖K‖ ^ 2 * (4 * η_y) := by
              gcongr
          _ = 2 * ‖K‖ ^ 2 * η_x * η_y := by ring
          _ ≤ 1 := by linarith
      rw [show δ * η_x / 2 * ‖K‖ ^ 2 = (δ * η_x * ‖K‖ ^ 2) / 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h1.trans (by nlinarith [sq_nonneg ‖(s (k + 1)).2.1 - (s k).2.1‖])
  have hδ_gDiff :
      (δ * η_x / 2) * ‖gradg (s (k + 1)).1 - gradg xStar‖ ^ 2 ≤
        1 / (2 * L_g) * ‖gradg (s (k + 1)).1 - gradg xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hδ_Lg (sq_nonneg _)
  have hδ_fStar :
      (δ * η_x / 2) * ‖gradf (s (k + 1)).2.2 - gradf zStar‖ ^ 2 ≤
        bregmanDivergence f zStar (s (k + 1)).2.2 := by
    calc (δ * η_x / 2) * ‖gradf (s (k + 1)).2.2 - gradf zStar‖ ^ 2
        = (δ * L_f * η_x) * (1 / (2 * L_f) * ‖gradf (s (k + 1)).2.2 - gradf zStar‖ ^ 2) := by
            field_simp [hL_f.ne']
      _ ≤ 1 * bregmanDivergence f zStar (s (k + 1)).2.2 :=
            mul_le_mul hδ_Lf hgradf_star (by positivity) zero_le_one
      _ = bregmanDivergence f zStar (s (k + 1)).2.2 := one_mul _
  have hδ_fPrev :
      (δ * η_x / 2) * ‖gradf (s (k + 1)).2.2 - gradf (s k).2.2‖ ^ 2 ≤
        1 / (2 * η_z) * bregmanDivergence f (s k).2.2 (s (k + 1)).2.2 := by
    have h8 : δ * L_f * η_x ≤ 1 / (2 * η_z) := by
      rw [le_div_iff₀ (by positivity)]
      calc δ * L_f * η_x * (2 * η_z) ≤ (1 / 2) * L_f * η_x * (2 * η_z) := by gcongr
        _ = L_f * η_x * η_z := by ring
        _ ≤ 1 := by linarith
    calc (δ * η_x / 2) * ‖gradf (s (k + 1)).2.2 - gradf (s k).2.2‖ ^ 2
        = (δ * L_f * η_x) *
            (1 / (2 * L_f) * ‖gradf (s (k + 1)).2.2 - gradf (s k).2.2‖ ^ 2) := by
            field_simp [hL_f.ne']
      _ ≤ (1 / (2 * η_z)) * bregmanDivergence f (s k).2.2 (s (k + 1)).2.2 :=
            mul_le_mul h8 hgradf_prev (by positivity) (by positivity)
  have hadj_bound := one_step_adj_yNext_bound m (η_y := η_y) (η_z := η_z) hg_conv
    hg_smooth.hasFDerivAt K hη_x hsol s₀ k hδ_pos.le
  have h5_combined :
      -(δ / (2 * η_x)) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 ≤
        -(δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
          1 / (4 * η_y) * ‖(s (k + 1)).2.1 - (s k).2.1‖ ^ 2 +
          1 / (2 * L_g) * ‖gradg (s (k + 1)).1 - gradg xStar‖ ^ 2 +
          bregmanDivergence f zStar (s (k + 1)).2.2 +
          1 / (2 * η_z) * bregmanDivergence f (s k).2.2 (s (k + 1)).2.2 := by
    linarith
  have hK_quad :
      ‖K‖ ^ 2 * η_x * η_y * (1 / (2 * (1 / 2 : ℝ) * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2) =
        (2 * ‖K‖ ^ 2 * η_x * η_y) / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 := by
    field_simp [hη_x.ne']
  have hL_quad :
      L_f * η_x * η_z * (1 / (2 * (1 / 2 : ℝ) * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2) =
        (2 * L_f * η_x * η_z) / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 := by
    field_simp [hη_x.ne']
  have hsplit_norm :
      1 / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 =
        (1 - δ - 2 * ‖K‖ ^ 2 * η_x * η_y - 2 * L_f * η_x * η_z) / (2 * η_x) *
            ‖(s (k + 1)).1 - (s k).1‖ ^ 2 +
          (δ / (2 * η_x)) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 +
          (2 * ‖K‖ ^ 2 * η_x * η_y) / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 +
          (2 * L_f * η_x * η_z) / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 := by
    ring
  have ha_y_half : (1 - (1 / 2 : ℝ)) / (2 * η_y) = 1 / (4 * η_y) := by ring
  have ha_z_half : (1 - (1 / 2 : ℝ)) / η_z = 1 / (2 * η_z) := by ring
  cases m
  · have hx := descent_acvI_x_smooth hμ_g hL_g hg_sc hg_smooth hη_x η_y η_z hsol (s k)
    have hy := descent_acvI_y hh_prop hh_conv hh_lsc hh_conj_sc hη_x hη_y
      (by norm_num : (0 : ℝ) < 1 / 2) hsol (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (acvIStep_y gradf gE h K η_x η_y η_z (s k))
    have hz := descent_z_extrap hL_f hf_conv hf_smooth hη_x hη_z
      (by norm_num : (0 : ℝ) < 1 / 2) hsol.2.2 (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (acvIStep_z gradf gE h K η_x η_y η_z (s k))
    rw [zero_mul, sub_zero, ha_y_half, hK_quad] at hy
    rw [ha_z_half, hL_quad] at hz
    have hs_eq : s (k + 1) = acvIStep gradf gE h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_acvI, SplittingMethod.zSign_acvI, neg_one_mul]
    linarith
  · have hx := descent_acvII_x_smooth hμ_g hL_g hg_sc hg_smooth hη_x η_y η_z hsol (s k)
    have hy := descent_acvII_y hh_prop hh_conv hh_lsc hh_conj_sc hη_x hη_y
      (by norm_num : (0 : ℝ) < 1 / 2) hsol (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (acvIIStep_y gradf gE h K η_x η_y η_z (s k))
    have hz := descent_z_extrap hL_f hf_conv hf_smooth hη_x hη_z
      (by norm_num : (0 : ℝ) < 1 / 2) hsol.2.2 (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (acvIIStep_z gradf gE h K η_x η_y η_z (s k))
    rw [zero_mul, sub_zero, ha_y_half, hK_quad] at hy
    rw [ha_z_half, hL_quad] at hz
    have hs_eq : s (k + 1) = acvIIStep gradf gE h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_acvII, SplittingMethod.zSign_acvII,
      one_mul, neg_one_mul]
    linarith
  · have hx := descent_apdtrI_x_smooth hμ_g hL_g hg_sc hg_smooth hη_x η_y η_z hsol (s k)
    have hy := descent_acvI_y hh_prop hh_conv hh_lsc hh_conj_sc hη_x hη_y
      (by norm_num : (0 : ℝ) < 1 / 2) hsol (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (apdtrIStep_y gradf gE h K η_x η_y η_z (s k))
    have hz := descent_z_plain hL_f hf_conv hf_smooth hη_x hη_z
      (by norm_num : (0 : ℝ) < 1 / 2) hsol.2.2 (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (apdtrIStep_z gradf gE h K η_x η_y η_z (s k))
    rw [zero_mul, sub_zero, ha_y_half, hK_quad] at hy
    rw [ha_z_half, hL_quad] at hz
    have hs_eq : s (k + 1) = apdtrIStep gradf gE h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_apdtrI, SplittingMethod.zSign_apdtrI,
      neg_one_mul, one_mul]
    linarith
  · have hx := descent_apdtrII_x_smooth hμ_g hL_g hg_sc hg_smooth hη_x η_y η_z hsol (s k)
    have hy := descent_acvII_y hh_prop hh_conv hh_lsc hh_conj_sc hη_x hη_y
      (by norm_num : (0 : ℝ) < 1 / 2) hsol (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (apdtrIIStep_y gradf gE h K η_x η_y η_z (s k))
    have hz := descent_z_plain hL_f hf_conv hf_smooth hη_x hη_z
      (by norm_num : (0 : ℝ) < 1 / 2) hsol.2.2 (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (apdtrIIStep_z gradf gE h K η_x η_y η_z (s k))
    rw [zero_mul, sub_zero, ha_y_half, hK_quad] at hy
    rw [ha_z_half, hL_quad] at hz
    have hs_eq : s (k + 1) = apdtrIIStep gradf gE h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_apdtrII, SplittingMethod.zSign_apdtrII,
      one_mul]
    linarith

/-- **Subspace-restricted nonsmooth-regime Lyapunov convergence**: shared core for Theorem 3
(`S = ⊤`, `lamS = lambdaMinAdj K`) and Section 5.3 (`S = K.range`, `lamS = lambdaMinPlus K`). -/
theorem acv_apdtr_convergence_nonsmooth_on (m : SplittingMethod)
    {L_f L_g μ_g η_x η_y η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : 0 < L_g) (hμ_g : 0 ≤ μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep_y : 8 * ‖K‖ ^ 2 * η_x * η_y ≤ 1) (hstep_z : 8 * L_f * η_x * η_z ≤ 1)
    (S : Submodule ℝ H₂) {lamS : ℝ} (hlam_pos : 0 < lamS)
    (hlam_bound : ∀ u ∈ S, lamS * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁)
    (hy_mem : ∀ k : ℕ,
      (splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀ (k + 1)).2.1 -
        yStar ∈ S) :
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    let θ := max (2 / (2 + μ_g * η_x))
      (max (40 / (40 + lamS * η_x * η_y))
        (max (20 / (20 + (lamS / (L_g + L_f)) * η_y)) (2 / (2 + η_z))))
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2) ∧
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
        θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
          (s 0).2.2) := by
  intro s θ
  have hstep_sum : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1 := by linarith
  have h1step : ∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2 := by
    intro k
    have hdesc := one_step_lyapunovPsi_nonsmooth_on m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc
      hg_smooth hh_prop hh_conv hh_lsc K hη_x hη_y hη_z hstep_y hstep_z hsol S
      hlam_bound s₀ k (hy_mem k)
    have hb_next := lyapunovPsi_bounds m hL_f hf_conv hf_smooth K hη_x hη_y hη_z hstep_sum
      xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1 (s (k + 1)).2.2
    have hb_curr := lyapunovPsi_bounds m hL_f hf_conv hf_smooth K hη_x hη_y hη_z hstep_sum
      xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2
    have hD_next_nonneg : 0 ≤ bregmanDivergence f (s (k + 1)).2.2 zStar :=
      le_trans (by positivity)
        (smoothness_bregman hL_f hf_conv hf_smooth (s (k + 1)).2.2 zStar).1
    set δ := min (1 / 2 : ℝ) (1 / (η_x * (L_g + L_f)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    set c := min (μ_g * η_x / 2) (min (δ * lamS * η_x * η_y / 20) (η_z / 2))
    have hc_nn : 0 ≤ c := le_min (by positivity) (le_min (by positivity) (by positivity))
    have hc_psi : c * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
        (s (k + 1)).2.1 (s (k + 1)).2.2 ≤
        (μ_g / 2) * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
          (δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
          bregmanDivergence f (s (k + 1)).2.2 zStar := by
      have hc1 : c / η_x ≤ μ_g / 2 := by
        rw [div_le_iff₀ hη_x]
        exact (min_le_left _ _).trans_eq (by ring)
      have hc2 : c / η_y ≤ δ * η_x * lamS / 10 := by
        rw [div_le_iff₀ hη_y]
        have hle := (min_le_right (μ_g * η_x / 2)
          (min (δ * lamS * η_x * η_y / 20) (η_z / 2))).trans
          (min_le_left (δ * lamS * η_x * η_y / 20) (η_z / 2))
        have h20 : δ * lamS * η_x * η_y / 20 ≤ δ * η_x * lamS / 10 * η_y := by
          have hnn : 0 ≤ δ * η_x * lamS * η_y := by positivity
          linarith
        exact hle.trans h20
      have hc3 : 2 * c / η_z ≤ 1 := by
        rw [div_le_one hη_z]
        have hle := (min_le_right (μ_g * η_x / 2)
          (min (δ * lamS * η_x * η_y / 20) (η_z / 2))).trans
          (min_le_right (δ * lamS * η_x * η_y / 20) (η_z / 2))
        linarith
      calc c * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
            (s (k + 1)).2.1 (s (k + 1)).2.2
          ≤ c * (1 / η_x * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
              1 / η_y * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              2 / η_z * bregmanDivergence f (s (k + 1)).2.2 zStar) :=
            mul_le_mul_of_nonneg_left hb_next.2 hc_nn
        _ = (c / η_x) * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
              (c / η_y) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              (2 * c / η_z) * bregmanDivergence f (s (k + 1)).2.2 zStar := by ring
        _ ≤ (μ_g / 2) * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
              (δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              1 * bregmanDivergence f (s (k + 1)).2.2 zStar :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)))
              (mul_le_mul_of_nonneg_right hc3 hD_next_nonneg)
        _ = (μ_g / 2) * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
              (δ * η_x * lamS / 10) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              bregmanDivergence f (s (k + 1)).2.2 zStar := by ring
    have hdiv : lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
        (s (k + 1)).2.1 (s (k + 1)).2.2 ≤
        1 / (1 + c) * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1
          (s k).2.1 (s k).2.2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    have hinv_le : 1 / (1 + c) ≤ θ := by
      dsimp only [c]
      rcases le_total (μ_g * η_x / 2) (min (δ * lamS * η_x * η_y / 20) (η_z / 2)) with h1 | h23
      · rw [min_eq_left h1,
          show 1 / (1 + μ_g * η_x / 2) = 2 / (2 + μ_g * η_x) by
            field_simp [show (2 + μ_g * η_x : ℝ) ≠ 0 by positivity]]
        exact le_max_left _ _
      · rw [min_eq_right h23]
        rcases le_total (δ * lamS * η_x * η_y / 20) (η_z / 2) with h2 | h3
        · rw [min_eq_left h2]
          rcases le_total (1 / 2 : ℝ) (1 / (η_x * (L_g + L_f))) with hd1 | hd2
          · have hd_eq : δ = 1 / 2 := min_eq_left hd1
            rw [hd_eq, show 1 / (1 + (1 / 2 : ℝ) * lamS * η_x * η_y / 20) =
                40 / (40 + lamS * η_x * η_y) by
              field_simp [show (40 + lamS * η_x * η_y : ℝ) ≠ 0 by positivity]; ring]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          · have hd_eq : δ = 1 / (η_x * (L_g + L_f)) := min_eq_right hd2
            have heq : 1 / (1 + δ * lamS * η_x * η_y / 20) =
                20 / (20 + (lamS / (L_g + L_f)) * η_y) := by
              rw [hd_eq]
              field_simp [hη_x.ne', show (L_g + L_f : ℝ) ≠ 0 by positivity,
                show (20 * (L_g + L_f) + lamS * η_y : ℝ) ≠ 0 by positivity]
            rw [heq]
            exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
        · rw [min_eq_right h3,
            show 1 / (1 + η_z / 2) = 2 / (2 + η_z) by
              field_simp [show (2 + η_z : ℝ) ≠ 0 by positivity]]
          exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le hb_curr.1)
  refine ⟨h1step, fun k ↦ ?_⟩
  have hθ_nonneg : 0 ≤ θ := le_trans (by positivity) (le_max_left _ _)
  induction k with
  | zero => simp
  | succ k ih =>
    calc lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2
        ≤ θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
            (s k).2.2 := h1step k
      _ ≤ θ * (θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1
            (s 0).2.1 (s 0).2.2) :=
          mul_le_mul_of_nonneg_left ih hθ_nonneg
      _ = θ ^ (k + 1) * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1
            (s 0).2.1 (s 0).2.2 := by ring

/-- **Nonsmooth-regime Lyapunov convergence for `ACV-I`, `ACV-II`, `APDTR-I`, and `APDTR-II`
(`Theorem 3`)**: when `λ_min(K K*) > 0`, `g` is
`L_g`-smooth and `μ_g`-strongly convex (`L_g > 0`, `μ_g ≥ 0`), and stepsizes satisfy
`8 ‖K‖² η_x η_y ≤ 1` and `8 L_f η_x η_z ≤ 1`, then `Ψ_{k+1} ≤ θ * Ψ_k` and `Ψ_k ≤ θ ^ k * Ψ_0`. -/
theorem acv_apdtr_convergence_nonsmooth (m : SplittingMethod)
    {L_f L_g μ_g η_x η_y η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : 0 < L_g) (hμ_g : 0 ≤ μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (hlam : 0 < lambdaMinAdj K)
    (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep_y : 8 * ‖K‖ ^ 2 * η_x * η_y ≤ 1) (hstep_z : 8 * L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) :
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    let θ := max (2 / (2 + μ_g * η_x))
      (max (40 / (40 + lambdaMinAdj K * η_x * η_y))
        (max (20 / (20 + (lambdaMinAdj K / (L_g + L_f)) * η_y)) (2 / (2 + η_z))))
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2) ∧
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
        θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
          (s 0).2.2) :=
  acv_apdtr_convergence_nonsmooth_on m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth
    hh_prop hh_conv hh_lsc K hη_x hη_y hη_z hstep_y hstep_z ⊤ hlam
    (fun u _ ↦ lambdaMinAdj_mul_norm_sq_le K u) hsol s₀ (fun _ ↦ Submodule.mem_top)

/-- Subspace-restricted solution uniqueness (`Corollary 3` and `Corollary 4`, part 1). -/
theorem acv_apdtr_unique_nonsmooth_on {μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    {g : H₁ → ℝ} {gradg : H₁ → H₁} {h : H₂ → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (S : Submodule ℝ H₂) {lamS : ℝ} (hlam_pos : 0 < lamS)
    (hlam_bound : ∀ u ∈ S, lamS * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2)
    {x₁ x₂ z₁ z₂ : H₁} {y₁ y₂ : H₂}
    (h₁ : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K x₁ y₁ z₁)
    (h₂ : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K x₂ y₂ z₂)
    (hy_mem : y₁ - y₂ ∈ S) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨hg₁, hh₁, rfl⟩ := h₁
  obtain ⟨hg₂, hh₂, rfl⟩ := h₂
  have hh_conj_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hh_conj_sc : TauCeti.IsStrongConvexEReal (0 : ℝ)
      (TauCeti.fenchelConjugate (innerₗ H₂) h) :=
    TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hh_conj_prop.ne_bot
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h)
  have hmono_g :=
    strong_convexity_subdifferential_mono (TauCeti.isStrongConvexEReal_coe hg_sc) hg₁ hg₂
  have hmono_h := strong_convexity_subdifferential_mono hh_conj_sc hh₁ hh₂
  have hf1 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₁) x₂
  have hf2 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₂) x₁
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at hf1
  have hmono_f : 0 ≤ ⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by rw [inner_sub_left]; linarith
  have hin_g : ⟪-(ContinuousLinearMap.adjoint K y₁ + gradf x₁) -
      -(ContinuousLinearMap.adjoint K y₂ + gradf x₂), x₁ - x₂⟫_ℝ =
      -⟪K x₁ - K x₂, y₁ - y₂⟫_ℝ - ⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by
    rw [show -(ContinuousLinearMap.adjoint K y₁ + gradf x₁) -
        -(ContinuousLinearMap.adjoint K y₂ + gradf x₂) =
        -(ContinuousLinearMap.adjoint K (y₁ - y₂) + (gradf x₁ - gradf x₂)) by
          rw [map_sub]; abel,
      inner_neg_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      real_inner_comm (y₁ - y₂)]
    ring
  rw [hin_g] at hmono_g
  have hx_sq : ‖x₁ - x₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖]
  have hx : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx_sq))
  subst hx
  have hg_conv : ConvexOn ℝ univ g := strongConvexOn_zero.mp (hg_sc.mono hμ_g.le)
  have heq₁ : -(ContinuousLinearMap.adjoint K y₁ + gradf x₁) = gradg x₁ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv (hg_diff x₁)).mp hg₁
  have heq₂ : -(ContinuousLinearMap.adjoint K y₂ + gradf x₁) = gradg x₁ :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hg_conv (hg_diff x₁)).mp hg₂
  have hadj0 : ContinuousLinearMap.adjoint K (y₁ - y₂) = 0 := by
    rw [map_sub]
    have hneg : -(ContinuousLinearMap.adjoint K y₁ + gradf x₁) =
        -(ContinuousLinearMap.adjoint K y₂ + gradf x₁) := heq₁.trans heq₂.symm
    have heq' : ContinuousLinearMap.adjoint K y₁ + gradf x₁ =
        ContinuousLinearMap.adjoint K y₂ + gradf x₁ := neg_inj.mp hneg
    exact sub_eq_zero.mpr (add_right_cancel heq')
  have hy_sq : lamS * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by
    have hle := hlam_bound _ hy_mem
    rwa [hadj0, norm_zero, zero_pow two_ne_zero] at hle
  have hy_sq0 : ‖y₁ - y₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y₁ - y₂‖]
  have hy : y₁ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy_sq0))
  exact ⟨rfl, hy, rfl⟩

/-- **Solution uniqueness (`Corollary 3`,
part 1)**: when `λ_min(K K*) > 0`, `0 < μ_g`, and `g` is differentiable and `μ_g`-strongly
convex, the solution of `\label{eq:main_optimality_condition}` is unique. -/
theorem acv_apdtr_unique_nonsmooth {μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    {g : H₁ → ℝ} {gradg : H₁ → H₁} {h : H₂ → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_diff : ∀ x : H₁, HasFDerivAt g (innerSL ℝ (gradg x)) x)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (K : H₁ →L[ℝ] H₂) (hlam : 0 < lambdaMinAdj K)
    {x₁ x₂ z₁ z₂ : H₁} {y₁ y₂ : H₂}
    (h₁ : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K x₁ y₁ z₁)
    (h₂ : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  acv_apdtr_unique_nonsmooth_on hf_conv hf_diff hμ_g hg_sc hg_diff hh_prop hh_conv hh_lsc K
    ⊤ hlam (fun u _ ↦ lambdaMinAdj_mul_norm_sq_le K u) h₁ h₂ Submodule.mem_top

end NonsmoothConvergenceAndUniqueness

end Papers.arxiv_2605_26985
