module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omatharv Bharat Vaidya, Ashwin Vinod,
   Pedram Akbarian, Aditya Sai Ellendula, Connor T. Jerzak, Nhat Ho, "ExpertMuon-Compass:
   Alignment-Guided Step Sizes for Mixture-of-Experts Training", arXiv:2610.04140 (v1),
   https://arxiv.org/abs/2610.04140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04140.Perturbation
public import Papers.arxiv_2610_04140.NewtonSchulz

/-!
# End-to-End Gradient Stability, Algorithm 1 Invariants, and Witnesses

This module connects the five-step Newton-Schulz Lipschitz bound, cosine score perturbation,
and main Compass update stability theorem into an end-to-end clipped-gradient perturbation bound,
formalizes the schedule, auxiliary matrix, AdamW, and full-step invariants of Algorithm 1, and
provides non-degenerate joint non-vacuity and geometric witness theorems.

## Main declarations

* `frobenius_norm_nesterovDir_nsMap_sub_le`, `compass_gradient_stability`,
  `compass_gradient_lipschitz`: end-to-end gradient-to-update perturbation bounds.
* `thm_cth_stability_zero_lr`, `thm_cth_stability_defaults`: zero-learning-rate specialization
  and default-constant instantiation of `thm_cth_stability`.
* `scheduledLR_one`, `scheduledLR_last`, `scheduledLR_mem_Icc`, `matched_weight_decay_per_step`,
  `nesterovDir_zero_prev`, `compassFamilyStep_inactive`, `compassFamilyStep_zero_lr`,
  `compassFamilyStep_active_invariants`, `compassAuxMatrixStep_invariants`,
  `adamwUpdate_invariants`: Algorithm 1 and schedule invariants.
* `thm_cth_stability_nonvacuous`, `expert_scale_gt_one_witness`,
  `scalarRadius_preserves_dir_vs_diagonal_witness`, `nsMap_ne_polar_witness`: non-vacuity and
  geometric counterexample witnesses.

## Source correspondence

Formalizes `arXiv:2610.04140v1`:
* `theory_main.tex`: Remark following Theorem `thm:cth-stability`.
* `theory_supplement.tex`: Subsection `sec:cth-routing` (`lines 220-237`), Remark on polar
  factor (`line 359`).
* `Main_Chapters/03-method.tex`: Equations `eq:momentum`, `eq:normmatch`, `eq:update`.
* `Main_Chapters/04-experiments.tex`: Equation `eq:schedule` and matched weight decay.
* `Main_Chapters/06-supplementary.tex`: Subsection `sec:properties` (`c_e α_e > 1`),
  Subsection `sec:extended-arithmetic`, Equation `eq:aux-moments`.
* `Main_Chapters/10-current-details.tex`: Algorithm `alg:compass` and matched decay rule.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04140

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. End-to-End Gradient-to-Update Stability (`sec:cth-routing`) -/

section GradientToUpdate

/-- Direction perturbation under fixed prior momentum `Mprev`:
`‖N₅(D) - N₅(D')‖_F ≤ 2 (4.25)⁵ (1 + β) ‖G - G'‖_F / (min(‖D‖_F, ‖D'‖_F) + ε_NS)`. -/
theorem frobenius_norm_nesterovDir_nsMap_sub_le {m n : ℕ} {β εNS : ℝ} (hβ : 0 ≤ 1 + β)
    (hε : 0 < εNS) (Mprev G G' : Matrix (Fin m) (Fin n) ℝ) :
    ‖nsMap εNS (nesterovDir β Mprev G) - nsMap εNS (nesterovDir β Mprev G')‖ ≤
      2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G - G'‖ /
        (min ‖nesterovDir β Mprev G‖ ‖nesterovDir β Mprev G'‖ + εNS) := by
  have hns := frobenius_norm_nsMap_sub_le hε (nesterovDir β Mprev G) (nesterovDir β Mprev G')
  rw [nesterovDir_sub_eq, norm_smul, Real.norm_of_nonneg hβ] at hns
  exact hns.trans_eq (by ring)

/-- End-to-end gradient-to-update stability bound combining `prop:cth-polynomial`,
`lem:cth-cosine`, and `thm:cth-stability` (`theory_supplement.tex:220-235`). -/
theorem compass_gradient_stability {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {β εNS εCos εScore τ lam s : ℝ} (hβ : 0 ≤ 1 + β) (hεNS : 0 < εNS) (hεCos : 0 < εCos)
    (hεScore : 0 < εScore) (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : 0 ≤ s)
    (Mprev G G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let D : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nesterovDir β (Mprev e) (G e)
    let D' : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nesterovDir β (Mprev e) (G' e)
    let O : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nsMap εNS (D e)
    let O' : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nsMap εNS (D' e)
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O' G'
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O e) (G e) r
    let b' : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O' e) (G' e) r
    let δO_ub : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G e - G' e‖ / (min ‖D e‖ ‖D' e‖ + εNS)
    let δa_ub : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      2 * (‖G e‖ * ‖O e - O' e‖ + ‖O' e‖ * ‖G e - G' e‖) / (‖O e‖ * ‖G e‖ + εCos)
    let δb_ub : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦
        2 * (‖rowVec (G e) r‖ * ‖O e - O' e‖ + ‖rowVec (O' e) r‖ * ‖G e - G' e‖) /
          (‖rowVec (O e) r‖ * ‖rowVec (G e) r‖ + εCos)
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    0 < A ∧ 0 < B ∧
    (∀ e, ‖O e - O' e‖ ≤
      2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G e - G' e‖ / (min ‖D e‖ ‖D' e‖ + εNS)) ∧
    familyMean (fun e ↦ ‖V e - V' e‖) ≤
      s * (3 * δO_ub + 2 * R * δa_ub / A + 2 * lam * R * δb_ub / B) := by
  intro D D' O O' V V' a a' b b' δO_ub δa_ub δb_ub R A B
  have hdir : ∀ e : Fin E, ‖O e - O' e‖ ≤
      2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G e - G' e‖ / (min ‖D e‖ ‖D' e‖ + εNS) := fun e ↦
    frobenius_norm_nesterovDir_nsMap_sub_le hβ hεNS (Mprev e) (G e) (G' e)
  have h := compassUpdate_mean_sub_le hEpos hm δO_ub δa_ub δb_ub R hεCos hεScore hE hτ hlam0
    hlam1 hs O G O' G'
    (fun e ↦ (hdir e).trans (Finset.le_sup' (f := fun j ↦
      2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G j - G' j‖ / (min ‖D j‖ ‖D' j‖ + εNS))
      (Finset.mem_univ e)))
    (fun e ↦ (abs_expertScore_sub_le hεCos εScore (O e) (G e) (O' e) (G' e)).trans
      (Finset.le_sup' (f := fun j ↦
        2 * (‖G j‖ * ‖O j - O' j‖ + ‖O' j‖ * ‖G j - G' j‖) / (‖O j‖ * ‖G j‖ + εCos))
        (Finset.mem_univ e)))
    (fun e r ↦ (abs_rowScore_sub_le hεCos εScore (O e) (G e) (O' e) (G' e) r).trans
      ((Finset.le_sup' (f := fun r' ↦
        2 * (‖rowVec (G e) r'‖ * ‖O e - O' e‖ + ‖rowVec (O' e) r'‖ * ‖G e - G' e‖) /
          (‖rowVec (O e) r'‖ * ‖rowVec (G e) r'‖ + εCos)) (Finset.mem_univ r)).trans
        (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r' ↦
          2 * (‖rowVec (G j) r'‖ * ‖O j - O' j‖ + ‖rowVec (O' j) r'‖ * ‖G j - G' j‖) /
            (‖rowVec (O j) r'‖ * ‖rowVec (G j) r'‖ + εCos)) (Finset.mem_univ e))))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact ⟨h.1, h.2.1, hdir, h.2.2.2⟩

private lemma div_mul_assoc_eq (a b c : ℝ) : a * c / b = (a / b) * c :=
  (div_mul_eq_mul_div a b c).symm

private lemma add_mul_right_eq (Gmax C_O R δG : ℝ) :
    Gmax * (C_O * δG) + R * δG = (Gmax * C_O + R) * δG := by
  ring

private lemma two_mul_div_eq (X δG εCos : ℝ) :
    2 * (X * δG) / εCos = (2 * X / εCos) * δG := by
  ring

private lemma lipschitz_rhs_ring (s C_O δG R C_s A lam B : ℝ) :
    s * (3 * (C_O * δG) + 2 * R * (C_s * δG) / A + 2 * lam * R * (C_s * δG) / B) =
      s * (3 * C_O + 2 * R * C_s / A + 2 * lam * R * C_s / B) * δG := by
  ring

/-- Explicit Lipschitz bound on the Compass update mean error in terms of the maximum gradient
perturbation `δG = max_e ‖G_e - G'_e‖_F`. -/
theorem compass_gradient_lipschitz {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {β εNS εCos εScore τ lam s : ℝ} (hβ : 0 ≤ 1 + β) (hεNS : 0 < εNS) (hεCos : 0 < εCos)
    (hεScore : 0 < εScore) (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : 0 ≤ s)
    (Mprev G G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let D : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nesterovDir β (Mprev e) (G e)
    let D' : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nesterovDir β (Mprev e) (G' e)
    let O : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nsMap εNS (D e)
    let O' : Fin E → Matrix (Fin m) (Fin n) ℝ := fun e ↦ nsMap εNS (D' e)
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ lam s O' G'
    let δG : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖G e - G' e‖
    let Dmin : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ min ‖D e‖ ‖D' e‖
    let Gmax : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖G e‖
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O e) (G e) r
    let b' : Fin E → Fin m → ℝ := fun e r ↦ rowScore εCos εScore (O' e) (G' e) r
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    let C_O : ℝ := 2 * (4.25 : ℝ) ^ 5 * (1 + β) / (Dmin + εNS)
    let C_s : ℝ := 2 * (Gmax * C_O + R) / εCos
    familyMean (fun e ↦ ‖V e - V' e‖) ≤
      s * (3 * C_O + 2 * R * C_s / A + 2 * lam * R * C_s / B) * δG := by
  intro D D' O O' V V' δG Dmin Gmax R a a' b b' A B C_O C_s
  have : Nonempty (Fin E) := Fin.pos_iff_nonempty.mp hEpos
  have hδGnn : 0 ≤ δG := (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j ↦ ‖G j - G' j‖) (Finset.mem_univ ⟨0, hEpos⟩))
  have hDmin : 0 < Dmin + εNS := add_pos_of_nonneg_of_pos
    (Finset.le_inf' Finset.univ_nonempty _ fun e _ ↦ le_min (norm_nonneg _) (norm_nonneg _))
    hεNS
  have hGmax : 0 ≤ Gmax := (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j ↦ ‖G j‖) (Finset.mem_univ ⟨0, hEpos⟩))
  have hRnn : 0 ≤ R := (norm_nonneg _).trans
    (Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ ⟨0, hEpos⟩))
  have hCO : 0 ≤ C_O := div_nonneg (mul_nonneg (by norm_num) hβ) hDmin.le
  have hO_e : ∀ e : Fin E, ‖O e - O' e‖ ≤ C_O * δG := fun e ↦ by
    have h1 := frobenius_norm_nesterovDir_nsMap_sub_le hβ hεNS (Mprev e) (G e) (G' e)
    have hGe : ‖G e - G' e‖ ≤ δG :=
      Finset.le_sup' (f := fun j ↦ ‖G j - G' j‖) (Finset.mem_univ e)
    have hDe : Dmin + εNS ≤ min ‖D e‖ ‖D' e‖ + εNS :=
      add_le_add (Finset.inf'_le (f := fun j ↦ min ‖D j‖ ‖D' j‖) (Finset.mem_univ e)) le_rfl
    calc ‖O e - O' e‖
        ≤ 2 * (4.25 : ℝ) ^ 5 * (1 + β) * ‖G e - G' e‖ / (min ‖D e‖ ‖D' e‖ + εNS) := h1
      _ ≤ 2 * (4.25 : ℝ) ^ 5 * (1 + β) * δG / (min ‖D e‖ ‖D' e‖ + εNS) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGe (mul_nonneg (by norm_num) hβ))
            (add_pos_of_nonneg_of_pos (le_min (norm_nonneg _) (norm_nonneg _)) hεNS).le
      _ ≤ 2 * (4.25 : ℝ) ^ 5 * (1 + β) * δG / (Dmin + εNS) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) hβ) hδGnn) hDmin hDe
      _ = C_O * δG := div_mul_assoc_eq _ _ _
  have ha_e : ∀ e : Fin E, |a e - a' e| ≤ C_s * δG := fun e ↦ by
    have hG : ‖G e‖ ≤ Gmax := Finset.le_sup' (f := fun j ↦ ‖G j‖) (Finset.mem_univ e)
    have hR : ‖O' e‖ ≤ R := Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e)
    have hGe : ‖G e - G' e‖ ≤ δG :=
      Finset.le_sup' (f := fun j ↦ ‖G j - G' j‖) (Finset.mem_univ e)
    have hnum : ‖G e‖ * ‖O e - O' e‖ + ‖O' e‖ * ‖G e - G' e‖ ≤ (Gmax * C_O + R) * δG :=
      (add_le_add (mul_le_mul hG (hO_e e) (norm_nonneg _) hGmax)
        (mul_le_mul hR hGe (norm_nonneg _) hRnn)).trans_eq (add_mul_right_eq Gmax C_O R δG)
    refine (abs_expertScore_sub_le hεCos εScore (O e) (G e) (O' e) (G' e)).trans ?_
    calc 2 * (‖G e‖ * ‖O e - O' e‖ + ‖O' e‖ * ‖G e - G' e‖) / (‖O e‖ * ‖G e‖ + εCos)
        ≤ 2 * ((Gmax * C_O + R) * δG) / (‖O e‖ * ‖G e‖ + εCos) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum two_pos.le) (by positivity)
      _ ≤ 2 * ((Gmax * C_O + R) * δG) / εCos :=
          div_le_div_of_nonneg_left
            (mul_nonneg two_pos.le (mul_nonneg (add_nonneg (mul_nonneg hGmax hCO) hRnn) hδGnn))
            hεCos (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = C_s * δG := two_mul_div_eq (Gmax * C_O + R) δG εCos
  have hb_er : ∀ e : Fin E, ∀ r : Fin m, |b e r - b' e r| ≤ C_s * δG := fun e r ↦ by
    have hG : ‖rowVec (G e) r‖ ≤ Gmax :=
      (norm_rowVec_le_frobenius (G e) r).trans
        (Finset.le_sup' (f := fun j ↦ ‖G j‖) (Finset.mem_univ e))
    have hR : ‖rowVec (O' e) r‖ ≤ R :=
      (norm_rowVec_le_frobenius (O' e) r).trans
        (Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
    have hGe : ‖G e - G' e‖ ≤ δG :=
      Finset.le_sup' (f := fun j ↦ ‖G j - G' j‖) (Finset.mem_univ e)
    have hnum : ‖rowVec (G e) r‖ * ‖O e - O' e‖ + ‖rowVec (O' e) r‖ * ‖G e - G' e‖ ≤
        (Gmax * C_O + R) * δG :=
      (add_le_add (mul_le_mul hG (hO_e e) (norm_nonneg _) hGmax)
        (mul_le_mul hR hGe (norm_nonneg _) hRnn)).trans_eq (add_mul_right_eq Gmax C_O R δG)
    refine (abs_rowScore_sub_le hεCos εScore (O e) (G e) (O' e) (G' e) r).trans ?_
    calc 2 * (‖rowVec (G e) r‖ * ‖O e - O' e‖ + ‖rowVec (O' e) r‖ * ‖G e - G' e‖) /
          (‖rowVec (O e) r‖ * ‖rowVec (G e) r‖ + εCos)
        ≤ 2 * ((Gmax * C_O + R) * δG) / (‖rowVec (O e) r‖ * ‖rowVec (G e) r‖ + εCos) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum two_pos.le) (by positivity)
      _ ≤ 2 * ((Gmax * C_O + R) * δG) / εCos :=
          div_le_div_of_nonneg_left
            (mul_nonneg two_pos.le (mul_nonneg (add_nonneg (mul_nonneg hGmax hCO) hRnn) hδGnn))
            hεCos (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = C_s * δG := two_mul_div_eq (Gmax * C_O + R) δG εCos
  have h := compassUpdate_mean_sub_le hEpos hm (C_O * δG) (C_s * δG) (C_s * δG) R hεCos hεScore
    hE hτ hlam0 hlam1 hs O G O' G' hO_e ha_e hb_er
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact h.2.2.2.trans_eq (lipschitz_rhs_ring s C_O δG R C_s A lam B)

private lemma zero_lr_rhs_ring (s δO R δa A δb B : ℝ) :
    s * (3 * δO + 2 * R * δa / A + 2 * 0 * R * δb / B) = s * (3 * δO + 2 * R * δa / A) := by
  ring

/-- At the end of training (`λ = 0`), row factors collapse to `1` and the row perturbation
term vanishes (`theory_main.tex:24`). -/
theorem thm_cth_stability_zero_lr {E m n : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    {εCos εScore τ s : ℝ} (hεCos : 0 < εCos) (hεScore : 0 < εScore)
    (hE : (E : ℝ) * εScore ≤ 1) (hτ : 0 ≤ τ) (hs : 0 ≤ s)
    (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ 0 s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ := compassUpdate εCos εScore τ 0 s O' G'
    let a : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore εCos εScore (O' e) (G' e)
    let δO : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O e - O' e‖
    let δa : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    (∀ e r, rowFactor 0 (rowScore εCos εScore (O e) (G e)) r = 1) ∧
    familyMean (fun e ↦ ‖V e - V' e‖) ≤ s * (3 * δO + 2 * R * δa / A) := by
  intro V V' a a' δO δa R A
  refine ⟨fun _ _ ↦ rowFactor_zero _ _, ?_⟩
  let δb : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦
      |rowScore εCos εScore (O e) (G e) r - rowScore εCos εScore (O' e) (G' e) r|
  have h := compassUpdate_mean_sub_le hEpos hm δO δa δb R hεCos hεScore hE hτ le_rfl zero_le_one
    hs O G O' G'
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O j - O' j‖) (Finset.mem_univ e))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e))
    (fun e r ↦ (Finset.le_sup' (f := fun r' ↦
      |rowScore εCos εScore (O e) (G e) r' - rowScore εCos εScore (O' e) (G' e) r'|)
        (Finset.mem_univ r)).trans
      (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r' ↦
        |rowScore εCos εScore (O j) (G j) r' - rowScore εCos εScore (O' j) (G' j) r'|)
        (Finset.mem_univ e)))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact h.2.2.2.trans_eq (zero_lr_rhs_ring s δO R δa A δb _)

/-- Instantiation of `thm_cth_stability` with the paper's default constants (`E ≤ 64`,
cosine schedule multiplier `λ_t`, and shape factor `s = 0.2 √(max m n)`). -/
theorem thm_cth_stability_defaults {E m n T t : ℕ} (hEpos : 0 < E) (hm : 0 < m)
    (hE64 : E ≤ 64) (O G O' G' : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let lam := cosineMultiplier T t
    let s := shapeFactor m n
    let V : Fin E → Matrix (Fin m) (Fin n) ℝ :=
      compassUpdate epsCosDefault epsScoreDefault tauDefault lam s O G
    let V' : Fin E → Matrix (Fin m) (Fin n) ℝ :=
      compassUpdate epsCosDefault epsScoreDefault tauDefault lam s O' G'
    let a : Fin E → ℝ := fun e ↦ expertScore epsCosDefault epsScoreDefault (O e) (G e)
    let a' : Fin E → ℝ := fun e ↦ expertScore epsCosDefault epsScoreDefault (O' e) (G' e)
    let b : Fin E → Fin m → ℝ := fun e r ↦ rowScore epsCosDefault epsScoreDefault (O e) (G e) r
    let b' : Fin E → Fin m → ℝ :=
      fun e r ↦ rowScore epsCosDefault epsScoreDefault (O' e) (G' e) r
    let δO : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O e - O' e‖
    let δa : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
    let δb : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun r ↦ |b e r - b' e r|
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
    let A : ℝ := min (cappedFamilyMean a) (cappedFamilyMean a')
    let B : ℝ := Finset.univ.inf' ⟨⟨0, hEpos⟩, Finset.mem_univ _⟩
      fun e ↦ min (rowMean (b e)) (rowMean (b' e))
    0 < A ∧ 0 < B ∧ 0 < s ∧
    familyMean (fun e ↦ ‖V e - V' e‖) ≤
      s * (3 * δO + 2 * R * δa / A + 2 * lam * R * δb / B) := by
  intro lam s V V' a a' b b' δO δa δb R A B
  have hE : (E : ℝ) * epsScoreDefault ≤ 1 := by
    have hE' : (E : ℝ) ≤ 64 := Nat.cast_le.mpr hE64
    rw [epsScoreDefault_def]; nlinarith
  have hs : 0 < s := shapeFactor_pos (m := m) (n := n) (Or.inl hm)
  have h := compassUpdate_mean_sub_le hEpos hm δO δa δb R epsCosDefault_pos epsScoreDefault_pos hE
    tauDefault_nonneg (cosineMultiplier_nonneg T t) (cosineMultiplier_le_one T t) hs.le O G O' G'
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O j - O' j‖) (Finset.mem_univ e))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e))
    (fun e r ↦ (Finset.le_sup' (f := fun r' ↦ |b e r' - b' e r'|) (Finset.mem_univ r)).trans
      (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun r' ↦ |b j r' - b' j r'|) (Finset.mem_univ e)))
    (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖O' j‖) (Finset.mem_univ e))
  exact ⟨h.1, h.2.1, hs, h.2.2.2⟩

end GradientToUpdate

/-! ### 2. Schedule, Matched Weight Decay, and Algorithm 1 Invariants -/

section AlgorithmInvariants

/-- At step `t = 1`, the scheduled learning rate equals `η_max`. -/
theorem scheduledLR_one (ηMax : ℝ) (T : ℕ) :
    scheduledLR ηMax T 1 = ηMax := by
  rw [scheduledLR_def, cosineMultiplier_one T, mul_one]

/-- At step `t = T` with `T ≥ 2`, the scheduled learning rate reaches `0`. -/
theorem scheduledLR_last (ηMax : ℝ) (T : ℕ) (hT : 2 ≤ T) :
    scheduledLR ηMax T T = 0 := by
  rw [scheduledLR_def, cosineMultiplier_last T hT, mul_zero]

/-- For `η_max ≥ 0`, `0 ≤ scheduledLR ηMax T t ≤ η_max`. -/
theorem scheduledLR_mem_Icc {ηMax : ℝ} (hη : 0 ≤ ηMax) (T t : ℕ) :
    0 ≤ scheduledLR ηMax T t ∧ scheduledLR ηMax T t ≤ ηMax := by
  rw [scheduledLR_def]
  exact ⟨mul_nonneg hη (cosineMultiplier_nonneg T t),
    mul_le_of_le_one_right hη (cosineMultiplier_le_one T t)⟩

/-- NorMuon per-step weight decay rule `ω = 1.6e-4 / η_max` yields `η_t ω = 1.6e-4 λ_t`
(`10-current-details.tex:61`) and `1 - 0.016 * 0.01 = 1 - 1.6e-4` (`04-experiments.tex:36`). -/
theorem matched_weight_decay_per_step {ηMax : ℝ} (hη : ηMax ≠ 0) (T t : ℕ) :
    scheduledLR ηMax T t * (1.6e-4 / ηMax) = 1.6e-4 * cosineMultiplier T t ∧
    (1 - (0.016 : ℝ) * 0.01 = 1 - 1.6e-4) := by
  refine ⟨?_, by norm_num⟩
  rw [scheduledLR_def]; field_simp [hη]

/-- At step `1` from zero initial momentum `M₀ = 0`, `D₁ = (1 + β) G₁`. -/
theorem nesterovDir_zero_prev {m n : ℕ} (β : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    nesterovDir β (0 : Matrix (Fin m) (Fin n) ℝ) G = (1 + β) • G := by
  rw [nesterovDir_eq_expanded, smul_zero, add_zero]

/-- Inactive experts (`hasGrad e = false`) are excluded from updates and keep their weights and
momentum unchanged (`Main_Chapters/03-method.tex`, Algorithm `alg:compass`). -/
theorem compassFamilyStep_inactive {E m n : ℕ} (β ω η εNS εCos εScore τ lam s : ℝ)
    (hasGrad : Fin E → Bool) (W Mprev G : Fin E → Matrix (Fin m) (Fin n) ℝ)
    {e : Fin E} (he : hasGrad e = false) :
    (compassFamilyStep β ω η εNS εCos εScore τ lam s hasGrad W Mprev G).1 e = W e ∧
    (compassFamilyStep β ω η εNS εCos εScore τ lam s hasGrad W Mprev G).2 e = Mprev e := by
  simp [compassFamilyStep_def, he]

/-- At the final step (`η = 0`), `compassFamilyStep` leaves all weights unchanged while updating
active momentum buffers (`Main_Chapters/06-supplementary.tex:109`). -/
theorem compassFamilyStep_zero_lr {E m n : ℕ} (β ω εNS εCos εScore τ lam s : ℝ)
    (hasGrad : Fin E → Bool) (W Mprev G : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    (compassFamilyStep β ω 0 εNS εCos εScore τ lam s hasGrad W Mprev G).1 = W := by
  ext e i j
  rw [compassFamilyStep_def]
  dsimp only
  split_ifs with h
  · simp [weightUpdate_def]
  · rfl

/-- Active-expert invariants for one Compass family step (`alg:compass`, `sec:properties`):
active family factors are positive with unit mean, row factors lie in `(0, 1]`, scalar radii lie
in `[0, 1]`, and each active update direction `V_e` satisfies
`‖V_e‖_F ≤ s c_e · 1.21 √(rank D_e)`. -/
theorem compassFamilyStep_active_invariants {E m n : ℕ} (hm : 0 < m)
    {β ω η εNS εCos εScore τ lam s : ℝ} (hεNS : 0 < εNS) (hεScore : 0 < εScore)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : 0 ≤ s) (hasGrad : Fin E → Bool)
    (hact : ∃ e : Fin E, hasGrad e = true)
    (hE : (Fintype.card {e : Fin E // hasGrad e = true} : ℝ) * εScore ≤ 1)
    (W Mprev G : Fin E → Matrix (Fin m) (Fin n) ℝ) :
    let Oactive : {e : Fin E // hasGrad e = true} → Matrix (Fin m) (Fin n) ℝ := fun e ↦
      nsMap εNS (nesterovDir β (Mprev e.1) (G e.1))
    let Gactive : {e : Fin E // hasGrad e = true} → Matrix (Fin m) (Fin n) ℝ := fun e ↦ G e.1
    let a := fun e ↦ expertScore εCos εScore (Oactive e) (Gactive e)
    let b := fun e r ↦ rowScore εCos εScore (Oactive e) (Gactive e) r
    let c := familyFactor εScore a
    let h := fun e ↦ rowFactor lam (b e)
    let α := fun e ↦ scalarRadius τ (h e) (Oactive e)
    let V := compassUpdate εCos εScore τ lam s Oactive Gactive
    familyMean c = 1 ∧ (∀ e, 0 < c e) ∧ (∀ e r, 0 < h e r ∧ h e r ≤ 1) ∧
    (∀ e, 0 ≤ α e ∧ α e ≤ 1) ∧
    (∀ e, ‖V e‖ ≤ s * c e * (1.21 * Real.sqrt ((nesterovDir β (Mprev e.1) (G e.1)).rank : ℝ))) ∧
    (∀ e : {e : Fin E // hasGrad e = true},
      (compassFamilyStep β ω η εNS εCos εScore τ lam s hasGrad W Mprev G).1 e.1 =
        weightUpdate η ω (W e.1) (V e) ∧
      (compassFamilyStep β ω η εNS εCos εScore τ lam s hasGrad W Mprev G).2 e.1 =
        momentumUpdate β (Mprev e.1) (G e.1)) := by
  intro Oactive Gactive a b c h α V
  rcases hact with ⟨e₀, he₀⟩
  have : Nonempty {e : Fin E // hasGrad e = true} := ⟨⟨e₀, he₀⟩⟩
  have ha (e) : εScore ≤ a e := epsScore_le_expertScore _ _ _ _
  have haPos (e) : 0 < a e := hεScore.trans_le (ha e)
  have hbPos (e r) : 0 < b e r := hεScore.trans_le (epsScore_le_rowScore _ _ _ _ r)
  have hcmean : familyMean c = 1 := familyMean_familyFactor_eq_one hεScore hE ha
  have hcpos (e) : 0 < c e := familyFactor_pos hεScore haPos e
  have hh_bounds (e r) : 0 < h e r ∧ h e r ≤ 1 :=
    ⟨rowFactor_pos hm hlam1 (hbPos e) r, rowFactor_le_one hlam0 (b e) r⟩
  have hh_abs (e r) : |h e r| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hh_bounds e r).1], (hh_bounds e r).2⟩
  have hα_bounds (e) : 0 ≤ α e ∧ α e ≤ 1 :=
    ⟨scalarRadius_nonneg τ (h e) (Oactive e), scalarRadius_le_one (hh_abs e) (Oactive e)⟩
  refine ⟨hcmean, hcpos, hh_bounds, hα_bounds, fun e ↦ ?_, fun e ↦ ?_⟩
  · have hV : V e = (s * c e * α e) • Oactive e := compassUpdate_def _ _ _ _ _ _ _ e
    rw [hV, norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hs (hcpos e).le)
      (hα_bounds e).1)]
    have hO := frobenius_norm_nsMap_le hεNS (nesterovDir β (Mprev e.1) (G e.1))
    have hscO : s * c e * α e * ‖Oactive e‖ ≤ s * c e * 1 * ‖Oactive e‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hα_bounds e).2 (mul_nonneg hs (hcpos e).le))
        (norm_nonneg _)
    calc s * c e * α e * ‖Oactive e‖
        ≤ s * c e * 1 * ‖Oactive e‖ := hscO
      _ = (s * c e) * ‖Oactive e‖ := by ring
      _ ≤ (s * c e) * (1.21 * Real.sqrt ((nesterovDir β (Mprev e.1) (G e.1)).rank : ℝ)) :=
          mul_le_mul_of_nonneg_left hO (mul_nonneg hs (hcpos e).le)
  · constructor <;> simp [compassFamilyStep_def, e.2, V, Oactive, Gactive]

/-- Auxiliary attention/router matrix step (`alg:compass`): inactive matrices stay fixed, and
active updates preserve momentum rank and satisfy the `1.21 s √(rank)` norm bound. -/
theorem compassAuxMatrixStep_invariants {p q : ℕ} (rule : AuxMomentumRule)
    {β ω η εNS s : ℝ} (hεNS : 0 < εNS) (hs : 0 ≤ s)
    (W Mprev G : Matrix (Fin p) (Fin q) ℝ) :
    (compassAuxMatrixStep rule false β ω η εNS s W Mprev G = (W, Mprev)) ∧
    (let res := compassAuxMatrixStep rule true β ω η εNS s W Mprev G
     let dir := match rule with
       | .heavyBall => momentumUpdate β Mprev G
       | .nesterov => nesterovDir β Mprev G
     res.2 = momentumUpdate β Mprev G ∧
     (nsMap εNS dir).rank = dir.rank ∧
     ‖s • nsMap εNS dir‖ ≤ s * (1.21 * Real.sqrt (dir.rank : ℝ))) := by
  refine ⟨by simp [compassAuxMatrixStep_def], ?_⟩
  dsimp only
  refine ⟨by simp [compassAuxMatrixStep_def], rank_nsMap_eq hεNS _, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (frobenius_norm_nsMap_le hεNS _) hs

/-- Auxiliary AdamW step invariants (`eq:aux-moments`, `06-supplementary.tex:97-105`):
inactive parameters keep `(θ, m, v, τ)`, while active updates with `0 ≤ β₁, β₂ < 1`,
`0 < εA`, and `vPrev ≥ 0` keep bias denominators and `√v̂ + εA` strictly positive. -/
theorem adamwUpdate_invariants {d : ℕ} {ηAux ω β₁ β₂ εA : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hεA : 0 < εA)
    (τPrev : ℕ) (θ mPrev vPrev g : EuclideanSpace ℝ (Fin d))
    (hv : ∀ i, 0 ≤ vPrev.ofLp i) :
    adamwUpdate false ηAux ω β₁ β₂ εA τPrev θ mPrev vPrev g = (θ, mPrev, vPrev, τPrev) ∧
    (let res := adamwUpdate true ηAux ω β₁ β₂ εA τPrev θ mPrev vPrev g
     0 < 1 - β₁ ^ (τPrev + 1) ∧ 0 < 1 - β₂ ^ (τPrev + 1) ∧
     (∀ i, 0 ≤ res.2.2.1.ofLp i) ∧ res.2.2.2 = τPrev + 1 ∧
     (∀ i, 0 < Real.sqrt (((1 / (1 - β₂ ^ (τPrev + 1))) • res.2.2.1).ofLp i) + εA ∧
       εA ≤ Real.sqrt (((1 / (1 - β₂ ^ (τPrev + 1))) • res.2.2.1).ofLp i) + εA)) := by
  refine ⟨by simp [adamwUpdate_def], ?_⟩
  have hb1 : β₁ ^ (τPrev + 1) < 1 := pow_lt_one₀ hβ₁0 hβ₁1 (Nat.succ_ne_zero τPrev)
  have hb2 : β₂ ^ (τPrev + 1) < 1 := pow_lt_one₀ hβ₂0 hβ₂1 (Nat.succ_ne_zero τPrev)
  have hd1 : 0 < 1 - β₁ ^ (τPrev + 1) := sub_pos.mpr hb1
  have hd2 : 0 < 1 - β₂ ^ (τPrev + 1) := sub_pos.mpr hb2
  have hvnew : ∀ i : Fin d, 0 ≤ (adamwMoments β₁ β₂ mPrev vPrev g).2.ofLp i := fun i ↦ by
    rw [adamwMoments_def]
    exact add_nonneg (mul_nonneg hβ₂0 (hv i))
      (mul_nonneg (sub_nonneg.mpr hβ₂1.le) (mul_self_nonneg _))
  refine ⟨hd1, hd2, fun i ↦ by simpa [adamwUpdate_def] using hvnew i,
    by simp [adamwUpdate_def], fun i ↦ ⟨add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hεA,
      le_add_of_nonneg_left (Real.sqrt_nonneg _)⟩⟩

end AlgorithmInvariants

/-! ### 3. Joint Non-Vacuity and Geometric Witnesses -/

section Witnesses

private lemma entry_abs_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (j : Fin n) : |A r j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs]
  have hL : ‖rowVec A r‖ ^ 2 = ∑ k : Fin n, A r k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [rowVec_apply, Real.norm_eq_abs, sq_abs]
  have hr : A r j ^ 2 ≤ ‖rowVec A r‖ ^ 2 := by
    rw [hL]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (A r k)) (Finset.mem_univ j)
  exact hr.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_rowVec_le_frobenius A r))

private noncomputable def witnessO : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def witnessO' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def witnessG (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (-1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def witnessG' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma witness_contra {s c1 α1 α1' : ℝ} (hs : 0 < s) (hc1p : 0 < c1) (hc1 : c1 < 2)
    (hα1 : α1 ≤ 1) (hα1' : 0.5 ≤ α1') (h : s * c1 * α1 = s * 1 * α1' * 5) : False := by
  have hm : c1 * α1 ≤ c1 * 1 := mul_le_mul_of_nonneg_left hα1 hc1p.le
  nlinarith

private lemma gt_one_of_bounds {c0 α0 : ℝ} (hc0 : 1.99 ≤ c0) (hα0 : 0.9 ≤ α0) :
    1 < c0 * α0 := by
  nlinarith

/-- Joint non-vacuity of `thm_cth_stability` and `thm_cth_stability_defaults` on a
non-degenerate `E = 2, m = 2, n = 2` family with default constants (`lam = 0.5`), where
`O ≠ O'`, `G ≠ G'`, and the resulting Compass updates satisfy `V ≠ V'`. -/
theorem thm_cth_stability_nonvacuous :
    ∃ (O G O' G' : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      O 0 ≠ 0 ∧ O 1 ≠ 0 ∧ O ≠ O' ∧ G ≠ G' ∧
      compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5 (shapeFactor 2 2) O G ≠
        compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5 (shapeFactor 2 2) O' G' ∧
      (let a := fun e ↦ expertScore epsCosDefault epsScoreDefault (O e) (G e)
       let a' := fun e ↦ expertScore epsCosDefault epsScoreDefault (O' e) (G' e)
       let b := fun e r ↦ rowScore epsCosDefault epsScoreDefault (O e) (G e) r
       let b' := fun e r ↦ rowScore epsCosDefault epsScoreDefault (O' e) (G' e) r
       let δO := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun e ↦ ‖O e - O' e‖
       let δa := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun e ↦ |a e - a' e|
       let δb := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun e ↦
         Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun r ↦ |b e r - b' e r|
       let R := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun e ↦ ‖O' e‖
       let A := min (cappedFamilyMean a) (cappedFamilyMean a')
       let B := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩
         fun e ↦ min (rowMean (b e)) (rowMean (b' e))
       0 < A ∧ 0 < B ∧
       familyMean (fun e ↦
         ‖compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5 (shapeFactor 2 2) O G e -
           compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5
             (shapeFactor 2 2) O' G' e‖) ≤
         shapeFactor 2 2 * (3 * δO + 2 * R * δa / A + 2 * 0.5 * R * δb / B)) := by
  refine ⟨witnessO, witnessG, witnessO', witnessG', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [witnessO] at this
  · intro h; have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [witnessO] at this
  · intro h; have := congrFun (congrFun (congrFun h 0) 0) 0
    simp [witnessO, witnessO'] at this
  · intro h; have := congrFun (congrFun (congrFun h 1) 0) 0
    simp [witnessG, witnessG'] at this; norm_num at this
  · intro h
    have h1 := congrFun (congrFun (congrFun h 1) 0) 0
    set s := shapeFactor 2 2
    have hs : 0 < s := shapeFactor_pos (m := 2) (n := 2) (Or.inl (by norm_num))
    set a : Fin 2 → ℝ := fun e ↦
      expertScore epsCosDefault epsScoreDefault (witnessO e) (witnessG e)
    set a' : Fin 2 → ℝ := fun e ↦
      expertScore epsCosDefault epsScoreDefault (witnessO' e) (witnessG' e)
    set c := familyFactor epsScoreDefault a
    set c' := familyFactor epsScoreDefault a'
    set hrow := rowFactor 0.5
      (rowScore epsCosDefault epsScoreDefault (witnessO 1) (witnessG 1))
    set hrow' := rowFactor 0.5
      (rowScore epsCosDefault epsScoreDefault (witnessO' 1) (witnessG' 1))
    set α1 := scalarRadius tauDefault hrow (witnessO 1)
    set α1' := scalarRadius tauDefault hrow' (witnessO' 1)
    have hE : (Fintype.card (Fin 2) : ℝ) * epsScoreDefault ≤ 1 := by
      rw [Fintype.card_fin, epsScoreDefault_def]; norm_num
    have hcmean : familyMean c = 1 := familyMean_familyFactor_eq_one epsScoreDefault_pos hE
      fun e ↦ epsScore_le_expertScore _ _ _ _
    have hc0_pos : 0 < c 0 := familyFactor_pos epsScoreDefault_pos
      (fun e ↦ epsScoreDefault_pos.trans_le (epsScore_le_expertScore _ _ _ _)) 0
    have hc1_pos : 0 < c 1 := familyFactor_pos epsScoreDefault_pos
      (fun e ↦ epsScoreDefault_pos.trans_le (epsScore_le_expertScore _ _ _ _)) 1
    have hc1_lt : c 1 < 2 := by
      rw [familyMean_def, Fin.sum_univ_two, Fintype.card_fin] at hcmean
      linarith
    have hh_abs : ∀ r : Fin 2, |hrow r| ≤ 1 := fun r ↦ by
      have hrp : 0 < hrow r := rowFactor_pos (by norm_num) (by norm_num)
        (fun r' ↦ epsScoreDefault_pos.trans_le (epsScore_le_rowScore _ _ _ _ r')) r
      exact abs_le.mpr ⟨by linarith [hrp], rowFactor_le_one (by norm_num) _ r⟩
    have hα1_le : α1 ≤ 1 := scalarRadius_le_one hh_abs (witnessO 1)
    have hc'mean : familyMean c' = 1 := familyMean_familyFactor_eq_one epsScoreDefault_pos hE
      fun e ↦ epsScore_le_expertScore _ _ _ _
    have hc'eq : c' 0 = c' 1 := by
      have ha'eq : a' = fun _ ↦ expertScore epsCosDefault epsScoreDefault
          ((5 : ℝ) • 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
      simp only [c', familyFactor_def, cappedNormalizedScore_def, normalizedExpertScore_def, ha'eq]
    have hc'1_eq : c' 1 = 1 := by
      rw [familyMean_def, Fin.sum_univ_two, Fintype.card_fin, hc'eq] at hc'mean
      linarith
    have hnormO' : (5 : ℝ) ≤ ‖witnessO' 1‖ := by
      have hent := entry_abs_le_frobenius (witnessO' 1) 0 0
      rw [show (witnessO' 1) 0 0 = 5 by simp [witnessO']] at hent
      norm_num at hent; exact hent
    have hα1'_ge : (0.5 : ℝ) ≤ α1' := by
      have hh'ge : ∀ r : Fin 2, 1 - (0.5 : ℝ) ≤ hrow' r := fun r ↦
        one_sub_le_rowFactor (by norm_num) (by norm_num)
          (fun r' ↦ epsScoreDefault_pos.trans_le (epsScore_le_rowScore _ _ _ _ r')) r
      have h1_ge : 1 - (0.5 : ℝ) ≤ α1' := one_sub_le_scalarRadius tauDefault_nonneg (by norm_num)
        hh'ge (by linarith) (by rw [tauDefault_def]; linarith)
      linarith
    have hV1_eq : compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5 s
        witnessO witnessG 1 0 0 = s * c 1 * α1 := by
      rw [compassUpdate_def]; simp [witnessO, s, c, a, hrow, α1]
    have hV1'_eq : compassUpdate epsCosDefault epsScoreDefault tauDefault 0.5 s
        witnessO' witnessG' 1 0 0 = s * c' 1 * α1' * 5 := by
      rw [compassUpdate_def]; simp [witnessO', s, c', a', hrow', α1']
    rw [hV1_eq, hV1'_eq, hc'1_eq] at h1
    exact witness_contra hs hc1_pos hc1_lt hα1_le hα1'_ge h1
  · intro a a' b b' δO δa δb R A B
    have h := compassUpdate_mean_sub_le (lam := 0.5) (by norm_num) (by norm_num) δO δa δb R
      epsCosDefault_pos epsScoreDefault_pos (by rw [epsScoreDefault_def]; norm_num)
      tauDefault_nonneg (by norm_num) (by norm_num) (shapeFactor_nonneg 2 2)
      witnessO witnessG witnessO' witnessG'
      (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖witnessO j - witnessO' j‖) (Finset.mem_univ e))
      (fun e ↦ Finset.le_sup' (f := fun j ↦ |a j - a' j|) (Finset.mem_univ e))
      (fun e r ↦ (Finset.le_sup' (f := fun r' ↦ |b e r' - b' e r'|) (Finset.mem_univ r)).trans
        (Finset.le_sup' (f := fun j ↦ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
          fun r' ↦ |b j r' - b' j r'|) (Finset.mem_univ e)))
      (fun e ↦ Finset.le_sup' (f := fun j ↦ ‖witnessO' j‖) (Finset.mem_univ e))
    exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Concrete witness that the expert scale `c_e α_e` can strictly exceed `1` while the family
factors average to `1` and scalar radii remain in `[0, 1]` (`06-supplementary.tex:135`). -/
theorem expert_scale_gt_one_witness :
    let O : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then 1 else -1
    let a := fun e ↦ expertScore epsCosDefault epsScoreDefault (O e) (G e)
    let c := familyFactor epsScoreDefault a
    let α := fun e ↦ scalarRadius tauDefault
      (rowFactor 0.1 (rowScore epsCosDefault epsScoreDefault (O e) (G e))) (O e)
    familyMean c = 1 ∧ (∀ e, 0 ≤ α e ∧ α e ≤ 1) ∧ 1 < c 0 * α 0 := by
  intro O G a c α
  have hE : (Fintype.card (Fin 2) : ℝ) * epsScoreDefault ≤ 1 := by
    rw [Fintype.card_fin, epsScoreDefault_def]; norm_num
  have hcmean : familyMean c = 1 := familyMean_familyFactor_eq_one epsScoreDefault_pos hE
    fun e ↦ epsScore_le_expertScore _ _ _ _
  have hα_bounds : ∀ e : Fin 2, 0 ≤ α e ∧ α e ≤ 1 := fun e ↦ by
    refine ⟨scalarRadius_nonneg _ _ _, scalarRadius_le_one (fun r ↦ ?_) _⟩
    have hrp : 0 < rowFactor 0.1 (rowScore epsCosDefault epsScoreDefault (O e) (G e)) r :=
      rowFactor_pos (by norm_num) (by norm_num)
        (fun r' ↦ epsScoreDefault_pos.trans_le (epsScore_le_rowScore _ _ _ _ r')) r
    exact abs_le.mpr ⟨by linarith [hrp], rowFactor_le_one (by norm_num) _ r⟩
  have hinner1 : ⟪O 1, G 1⟫_ℝ ≤ 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [O, G, Fin.sum_univ_two]
  have hinner0 : ⟪O 0, G 0⟫_ℝ = 2 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [O, G, Fin.sum_univ_two]; norm_num
  have hnorm0 : ‖O 0‖ ≤ 2 ∧ ‖G 0‖ ≤ 2 := by
    have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two]; norm_num
    have hle : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    exact ⟨hle, hle⟩
  have ha0_ge : (0.4 : ℝ) ≤ a 0 := by
    dsimp only [a]
    rw [expertScore_def, smoothedCosine_def, hinner0, epsCosDefault_def, epsScoreDefault_def]
    have hden : ‖O 0‖ * ‖G 0‖ + 1e-12 ≤ 2 * 2 + 1e-12 :=
      add_le_add (mul_le_mul hnorm0.1 hnorm0.2 (norm_nonneg _) (by norm_num)) le_rfl
    have hcos : (0.4 : ℝ) ≤ 2 / (‖O 0‖ * ‖G 0‖ + 1e-12) := by
      have hp : 0 < ‖O 0‖ * ‖G 0‖ + (1e-12 : ℝ) := by positivity
      rw [le_div_iff₀ hp]; linarith
    linarith [le_max_left (2 / (‖O 0‖ * ‖G 0‖ + 1e-12)) 0]
  have hmean_a : (0.2 : ℝ) ≤ familyMean a := by
    rw [familyMean_def, Fin.sum_univ_two, Fintype.card_fin]
    have ha1 : 0 ≤ a 1 := epsScoreDefault_pos.le.trans (epsScore_le_expertScore _ _ _ _)
    linarith
  have hc1_le : c 1 ≤ 0.01 := by
    have hbound := familyFactor_le_of_inner_nonpos epsCosDefault_pos.le epsScoreDefault_pos hE
      hinner1
    have hnum : (Fintype.card (Fin 2) : ℝ) * epsScoreDefault = 2e-6 := by
      rw [Fintype.card_fin, epsScoreDefault_def]; norm_num
    rw [hnum] at hbound
    exact hbound.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmean_a).trans
      (by norm_num))
  have hc0_ge : (1.99 : ℝ) ≤ c 0 := by
    rw [familyMean_def, Fin.sum_univ_two, Fintype.card_fin] at hcmean
    linarith
  have hnormO0_ge : (1 : ℝ) ≤ ‖O 0‖ := by
    have hent := entry_abs_le_frobenius (O 0) 0 0
    rw [show (O 0) 0 0 = 1 by simp [O]] at hent
    norm_num at hent; exact hent
  have hα0_ge : (0.9 : ℝ) ≤ α 0 := by
    have hh0 : ∀ r : Fin 2, 1 - (0.1 : ℝ) ≤
        rowFactor 0.1 (rowScore epsCosDefault epsScoreDefault (O 0) (G 0)) r := fun r ↦
      one_sub_le_rowFactor (by norm_num) (by norm_num)
        (fun r' ↦ epsScoreDefault_pos.trans_le (epsScore_le_rowScore _ _ _ _ r')) r
    have h1 : 1 - (0.1 : ℝ) ≤ α 0 := one_sub_le_scalarRadius tauDefault_nonneg (by norm_num) hh0
      (by linarith) (by rw [tauDefault_def]; linarith)
    linarith
  exact ⟨hcmean, hα_bounds, gt_one_of_bounds hc0_ge hα0_ge⟩

/-- Concrete geometric witness for Figure `fig:geometry` (`06-supplementary.tex:146-152`) with
row factors `h = (0.4, 1)`: `scalarRadius` matches the Frobenius norm of `diag(h) O` while
preserving the direction of `O`, whereas `diag(h) O` is not collinear with `O`. -/
theorem scalarRadius_preserves_dir_vs_diagonal_witness :
    let h : Fin 2 → ℝ := fun r ↦ if r = 0 then 0.4 else 1
    let O : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ‖scalarRadius tauDefault h O • O‖ = ‖Matrix.diagonal h * O‖ ∧
    (∀ κ : ℝ, Matrix.diagonal h * O ≠ κ • O) := by
  intro h O
  have hnorm : (1 : ℝ) ≤ ‖O‖ := by
    have hent := entry_abs_le_frobenius O 0 0
    rw [show O 0 0 = 1 by simp [O]] at hent
    norm_num at hent; exact hent
  refine ⟨norm_scalarRadius_smul_eq_norm_diagonal_mul tauDefault_nonneg h
    (by rw [tauDefault_def]; linarith), fun κ hcol ↦ ?_⟩
  have h00 := congrFun (congrFun hcol 0) 0
  have h10 := congrFun (congrFun hcol 1) 0
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [h, O, Matrix.diagonal_mul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ↓reduceIte, h1ne] at h00 h10
  linarith

private noncomputable def rankOneDiag (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun r : Fin 2 ↦ if r = 0 then a else 0

private lemma nsStep_rankOneDiag (a : ℝ) :
    nsStep (rankOneDiag a) = rankOneDiag (nsPolyReal a) := by
  have hT : (rankOneDiag a)ᵀ = rankOneDiag a := by
    simp [rankOneDiag, Matrix.diagonal_transpose]
  have hmul : ∀ x y : ℝ, rankOneDiag x * rankOneDiag y = rankOneDiag (x * y) := fun x y ↦ by
    simp only [rankOneDiag, Matrix.diagonal_mul_diagonal]
    congr 1; funext r; split_ifs <;> ring
  have hsmul : ∀ c x : ℝ, c • rankOneDiag x = rankOneDiag (c * x) := fun c x ↦ by
    ext i j
    simp only [rankOneDiag, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; split_ifs <;> ring
    · simp [hij]
  rw [nsStep_def, hT, hmul a a, hmul (a * a) (a * a), Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, hmul (a * a) a, hmul (a * a * (a * a)) a, hsmul, hsmul, hsmul]
  ext i j
  simp only [rankOneDiag, Matrix.add_apply, Matrix.diagonal_apply, nsPolyReal_def]
  by_cases hij : i = j
  · subst hij; split_ifs <;> ring
  · simp [hij]

/-- Concrete witness that `nsMap` is in general not the polar factor (`theory_supplement.tex:359`):
on a rank-one matrix `D` with `‖D‖_F = 10⁴ ≫ ε_NS`, `nsMap epsNSDefault D` has rank `1` and top
singular value strictly between `0.68` and `0.71` (close to `P₅(1) ≈ 0.6964`, not `1`). -/
theorem nsMap_ne_polar_witness :
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun r : Fin 2 ↦ if r = 0 then (1e4 : ℝ) else 0
    D.rank = 1 ∧ (nsMap epsNSDefault D).rank = 1 ∧
    (0.68 : ℝ) < Matrix.spectralNorm (nsMap epsNSDefault D) ∧
    Matrix.spectralNorm (nsMap epsNSDefault D) < 0.71 ∧
    Matrix.spectralNorm (nsMap epsNSDefault D) ≠ 1 := by
  intro D
  have hDeq : D = rankOneDiag 1e4 := rfl
  have hDrank : D.rank = 1 := by
    rw [hDeq, rankOneDiag, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by norm_num⟩, fun ⟨r, hr⟩ ↦ Subtype.ext ?_⟩
    fin_cases r
    · rfl
    · exfalso; exact hr (by simp)
  have hnormD : ‖D‖ = 1e4 := by
    have hsq : ‖D‖ ^ 2 = (1e4 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, hDeq]
      simp [rankOneDiag, Fin.sum_univ_two]; norm_num
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg D) (by norm_num)).mp hsq.le)
      ((sq_le_sq₀ (by norm_num) (norm_nonneg D)).mp hsq.ge)
  set x₀ : ℝ := (1e4 : ℝ) / (1e4 + epsNSDefault)
  have hinit : nsInit epsNSDefault D = rankOneDiag x₀ := by
    rw [nsInit_def, hnormD, hDeq]
    ext i j
    simp only [rankOneDiag, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · simp only [↓reduceIte, h0, x₀]; ring
      · simp [h0]
    · simp [hij]
  have hiter : ∀ k : ℕ, nsStep^[k] (rankOneDiag x₀) = rankOneDiag (nsPolyReal^[k] x₀) :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          nsStep_rankOneDiag]
  have hns : nsMap epsNSDefault D = rankOneDiag (nsPoly5 x₀) := by
    rw [nsMap_eq_iterate, hinit, hiter 5, ← nsPoly5_def]
  have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [x₀]; rw [epsNSDefault_def]
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by norm_num)⟩
  have hdiff_x₀ : |x₀ - 1| ≤ 1e-10 := by
    dsimp only [x₀]; rw [epsNSDefault_def]; norm_num
  have hiter_lip : ∀ k : ℕ,
      |nsPolyReal^[k] x₀ - nsPolyReal^[k] 1| ≤ (4.25 : ℝ) ^ k * |x₀ - 1| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : nsPolyReal^[k] x₀ ∈ Set.Icc (-1.21 : ℝ) 1.21 := by
        have hm : 0 ≤ nsPolyReal^[k] x₀ ∧ nsPolyReal^[k] x₀ ≤ 1.21 := by
          clear ih; induction k with
          | zero => exact ⟨hx₀_mem.1, hx₀_mem.2.trans (by norm_num)⟩
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact ⟨nsPolyReal_nonneg_of_nonneg ihm.1, nsPolyReal_le_of_mem_Icc ihm.1 ihm.2⟩
        exact ⟨by linarith [hm.1], hm.2⟩
      have hk1 : nsPolyReal^[k] 1 ∈ Set.Icc (-1.21 : ℝ) 1.21 := by
        have hm : 0 ≤ nsPolyReal^[k] 1 ∧ nsPolyReal^[k] 1 ≤ 1.21 := by
          clear ih hk0; induction k with
          | zero => norm_num
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact ⟨nsPolyReal_nonneg_of_nonneg ihm.1, nsPolyReal_le_of_mem_Icc ihm.1 ihm.2⟩
        exact ⟨by linarith [hm.1], hm.2⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (abs_nsPolyReal_sub_le hk0 hk1).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have h5_close : |nsPoly5 x₀ - nsPoly5 1| < 0.001 := by
    rw [nsPoly5_def, nsPoly5_def]
    exact (hiter_lip 5).trans_lt
      ((mul_le_mul_of_nonneg_left hdiff_x₀ (by positivity)).trans_lt (by norm_num))
  have hp5_bounds := nsPoly5_one_bounds
  have hx5_bounds : (0.68 : ℝ) < nsPoly5 x₀ ∧ nsPoly5 x₀ < 0.71 := by
    rw [abs_lt] at h5_close
    exact ⟨by linarith [hp5_bounds.1, h5_close.1], by linarith [hp5_bounds.2, h5_close.2]⟩
  have hspec_le : Matrix.spectralNorm (nsMap epsNSDefault D) ≤ nsPoly5 x₀ := by
    refine (Matrix.spectralNorm_le_frobenius_norm _).trans ?_
    rw [hns]
    have hsq : ‖rankOneDiag (nsPoly5 x₀)‖ ^ 2 = (nsPoly5 x₀) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [rankOneDiag, Fin.sum_univ_two, sq]
    have hx5_nn : 0 ≤ nsPoly5 x₀ := by linarith [hx5_bounds.1]
    exact ((sq_le_sq₀ (norm_nonneg _) hx5_nn).mp hsq.le)
  have hspec_ge : nsPoly5 x₀ ≤ Matrix.spectralNorm (nsMap epsNSDefault D) := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = (1 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e0, Real.norm_eq_abs, sq_abs]
      exact le_antisymm ((sq_le_sq₀ (norm_nonneg e0) zero_le_one).mp hsq.le)
        ((sq_le_sq₀ zero_le_one (norm_nonneg e0)).mp hsq.ge)
    have happ : ‖(nsMap epsNSDefault D).toEuclideanLin e0‖ = nsPoly5 x₀ := by
      have hsq : ‖(nsMap epsNSDefault D).toEuclideanLin e0‖ ^ 2 = (nsPoly5 x₀) ^ 2 := by
        rw [hns, EuclideanSpace.norm_sq_eq]
        have h0 : ((rankOneDiag (nsPoly5 x₀)).toEuclideanLin e0).ofLp 0 = nsPoly5 x₀ := by
          change ((rankOneDiag (nsPoly5 x₀)) *ᵥ e0.ofLp) 0 = nsPoly5 x₀
          rw [rankOneDiag, Matrix.mulVec_diagonal]; simp [e0]
        have h1 : ((rankOneDiag (nsPoly5 x₀)).toEuclideanLin e0).ofLp 1 = 0 := by
          change ((rankOneDiag (nsPoly5 x₀)) *ᵥ e0.ofLp) 1 = 0
          rw [rankOneDiag, Matrix.mulVec_diagonal]; simp [e0]
        rw [Fin.sum_univ_two, h0, h1]
        simp [Real.norm_eq_abs, sq_abs]
      have hx5_nn : 0 ≤ nsPoly5 x₀ := by linarith [hx5_bounds.1]
      exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hx5_nn).mp hsq.le)
        ((sq_le_sq₀ hx5_nn (norm_nonneg _)).mp hsq.ge)
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (nsMap epsNSDefault D) e0
    rw [happ, he0, mul_one] at hle
    exact hle
  have hspec_eq : Matrix.spectralNorm (nsMap epsNSDefault D) = nsPoly5 x₀ :=
    le_antisymm hspec_le hspec_ge
  refine ⟨hDrank, (rank_nsMap_eq epsNSDefault_pos D).trans hDrank, ?_, ?_, ?_⟩
  · linarith [hspec_eq, hx5_bounds.1]
  · linarith [hspec_eq, hx5_bounds.2]
  · linarith [hspec_eq, hx5_bounds.2]

end Witnesses

end Papers.arxiv_2610_04140
