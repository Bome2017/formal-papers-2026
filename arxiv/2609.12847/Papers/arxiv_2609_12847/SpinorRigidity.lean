module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.BoundaryHardy
public import Papers.arxiv_2609_12847.HardyMajorization
public import Papers.arxiv_2609_12847.OuterFactor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spinor Rigidity, Affine-to-Radial Reduction, and Full Radial Classification

This module establishes the holomorphic spinor rigidity theorem for $0 < \lambda \le 2$
(Theorem 2.11), reduces affine normalized spinors for $\lambda \neq 1$ to explicit radial
spherical bubbles, proves vanishing of the projective potential and complete radial-bubble
classification for every radial solution on the unit disk, and derives the full five-regime
radial classification for all $\lambda > 0$ (Corollary 1.6) in Jingbo Dou, Yunyun Hu, and
Keqing Peng, *Classification of solutions to the Liouville equation with a nonlinear Robin
boundary condition on the unit disk* (`arXiv:2609.12847`).

## Main declarations

- **Affine rigidity**:
  `Papers.arxiv_2609_12847.isAffine_of_eulerPhi_eq_zero`,
  `Papers.arxiv_2609_12847.isAffine_of_const_spinorOuterFactor`,
  `Papers.arxiv_2609_12847.spinor_is_affine_of_pos_le_two`.
- **Affine-spinor reduction**:
  `Papers.arxiv_2609_12847.affine_spinor_radial_classification`.
- **Radial PDE classification**:
  `Papers.arxiv_2609_12847.projPotential_eq_zero_of_isRadial`,
  `Papers.arxiv_2609_12847.uZ_sq_sub_uZZ_zero_of_isRadial`,
  `Papers.arxiv_2609_12847.radialBubble_eq_iff_on_closedBall`,
  `Papers.arxiv_2609_12847.isRadial_sol_eq_radialBubble`.
- **Full radial classification for all $\lambda > 0$**:
  `Papers.arxiv_2609_12847.radial_classification_of_pos_lt_two`,
  `Papers.arxiv_2609_12847.radial_classification_of_eq_two`,
  `Papers.arxiv_2609_12847.radial_classification_of_two_lt_lt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radial_classification_of_eq_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.not_isRadial_sol_of_gt_one_add_sqrt_two`,
  `Papers.arxiv_2609_12847.radial_classification_all_lambda`.

## Source correspondence

- `arXiv:2609.12847`, Subsection 2.4 ("Proof of Theorem 1.1"):
  - Theorem 2.11: `spinor_is_affine_of_pos_le_two`,
    `isAffine_of_eulerPhi_eq_zero`, `isAffine_of_const_spinorOuterFactor`.
  - Proof of Theorem 1.1, Case 2: `affine_spinor_radial_classification`.
- `arXiv:2609.12847`, Section 4 ("Proof of Theorem 1.5 and Corollary 1.6"):
  - Vanishing of $q = u_z^2 - u_{zz}$ (`\eqref{radial-q-zero}`):
    `projPotential_eq_zero_of_isRadial`, `uZ_sq_sub_uZZ_zero_of_isRadial`.
  - Radial bubble reduction (`\eqref{classi-p-two}`--`\eqref{lam-R-equation}`):
    `radialBubble_eq_iff_on_closedBall`, `isRadial_sol_eq_radialBubble`.
  - Corollary 1.6: `radial_classification_all_lambda`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2609_12847

/-! ### Private analytic helpers -/

private lemma closedBall_mem_nhds_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

private lemma eqOn_closedBall_of_eqOn_ball {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (h : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn f g (Metric.closedBall (0 : ℂ) 1) :=
  h.of_subset_closure hf hg Metric.ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])

private lemma eq_const_on_ball_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = f 0 := by
  refine (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hf (fun w hw ↦ ?_)
    hz (Metric.mem_ball_self zero_lt_one)
  have hdw : DifferentiableAt ℂ f w := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hdw.hasDerivAt.hasFDerivAt.fderiv, hd w hw]
  ext; simp

private lemma hasDerivAt_affine_spinor (A₀ A₁ : Fin 2 → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ A₀ + w • A₁) A₁ z := by
  have h := ((hasDerivAt_id' z).smul_const A₁).const_add A₀
  simpa only [one_smul] using h

private lemma eq_const_on_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : f x = f y := by
  have hle : ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b → u < v → f u = f v := by
    intro u v hu hv huv
    have hcont : ContinuousOn f (Set.Icc u v) := fun t ht ↦
      (hf t ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) huv hcont
      fun t ht ↦ hf t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have hsub : f v - f u = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr huv.ne')
    linarith
  rcases lt_trichotomy x y with h | rfl | h
  · exact hle x y hx hy h
  · rfl
  · exact (hle y x hy hx h).symm

private lemma eq_zero_val_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 x)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : f r = f 0 := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hr0
      (hcont.mono (Set.Icc_subset_Icc_right hr.2)) fun t ht ↦ hf t ⟨ht.1, ht.2.trans_le hr.2⟩
    have hdiff : f r - f 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hr0.ne')
    linarith

/-! ### 1. Affine rigidity from vanishing `eulerPhi` or constant `spinorOuterFactor` -/

/-- If a Wronskian-normalized spinor `Y ∈ A^∞(𝔻; ℂ²)` has identically vanishing projective
quadratic differential `Φ = z² det(Y', Y'')` on the open unit disk, then `Y` is affine on the
closed unit disk. -/
theorem isAffine_of_eulerPhi_eq_zero {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hPhi : ∀ z ∈ Metric.ball (0 : ℂ) 1, eulerPhi Y z = 0) :
    ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁ := by
  have hq0 : wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) = 0 := by
    rw [← taylorCoeff_two_eulerPhi hY, taylorCoeff_def]
    have heq : Set.EqOn (eulerPhi Y) (fun _ ↦ (0 : ℂ)) (Metric.ball (0 : ℂ) 1) := hPhi
    rw [heq.iteratedDeriv_of_isOpen Metric.isOpen_ball 2 (Metric.mem_ball_self zero_lt_one),
      iteratedDeriv_const]
    simp
  have hd2_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv Y) z = 0 := by
    intro z hz
    have hq : wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) = 0 := by
      rcases eq_or_ne z 0 with rfl | hz0
      · exact hq0
      · have h0 := hPhi z hz
        rw [eulerPhi_def] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hz0)
    have hiter : deriv (deriv Y) z = iteratedDeriv 2 Y z := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    rw [hiter, ← holoDerivWithin_two_eq_iteratedDeriv hY hz,
      holoDerivWithin_two_eq_wronskianDet_smul hY hW (Metric.ball_subset_closedBall hz),
      hq, zero_smul]
  have hd_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv Y z = deriv Y 0 := fun z hz ↦
    eq_const_on_ball_of_deriv_eq_zero (hY.differentiableOn.deriv Metric.isOpen_ball) hd2_zero hz
  let G : ℂ → Fin 2 → ℂ := fun z ↦ Y z - (Y 0 + z • deriv Y 0)
  have hG_holo : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    hY.differentiableOn.sub
      ((differentiableOn_const (Y 0)).add (differentiableOn_id.smul_const (deriv Y 0)))
  have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv G z = 0 := fun z hz ↦ by
    have hdY : HasDerivAt Y (deriv Y z) z :=
      (hY.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    rw [(hdY.fun_sub (hasDerivAt_affine_spinor (Y 0) (deriv Y 0) z)).deriv, hd_const z hz, sub_self]
  have hball : Set.EqOn Y (fun z ↦ Y 0 + z • deriv Y 0) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have hGz : G z = G 0 := eq_const_on_ball_of_deriv_eq_zero hG_holo hG_deriv hz
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0] at hGz
    exact sub_eq_zero.mp hGz
  have hcont_aff : ContinuousOn (fun z : ℂ ↦ Y 0 + z • deriv Y 0) (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  exact ⟨Y 0, deriv Y 0, fun z hz ↦ eqOn_closedBall_of_eqOn_ball hY.continuousOn hcont_aff hball hz⟩

/-- If the scalar outer factor `spinorOuterFactor Y` of a Wronskian-normalized Robin spinor
`Y ∈ A^∞(𝔻; ℂ²)` is constant on the closed unit disk, then `Y` is affine on the closed unit
disk. -/
theorem isAffine_of_const_spinorOuterFactor {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hconst : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      spinorOuterFactor Y z = spinorOuterFactor Y 0) :
    ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁ := by
  refine isAffine_of_eulerPhi_eq_zero hY hW fun z hz ↦ ?_
  have hev : spinorOuterFactor Y =ᶠ[𝓝 z] fun _ ↦ spinorOuterFactor Y 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hconst w (Metric.ball_subset_closedBall hw)
  have hDg : eulerDeriv (spinorOuterFactor Y) z = 0 := by
    rw [eulerDeriv_eq_smul_deriv_of_mem_ball (isAInfty_spinorOuterFactor hY hW).differentiableOn hz,
      hev.deriv_eq, deriv_const, smul_zero]
  have hmul : eulerDeriv (spinorOuterLog Y) z * spinorOuterFactor Y z = 0 := by
    rw [← eulerDeriv_spinorOuterFactor hY hW (Metric.ball_subset_closedBall hz), hDg]
  have hDh : eulerDeriv (spinorOuterLog Y) z = 0 :=
    (mul_eq_zero.mp hmul).resolve_right
      (spinorOuterFactor_ne_zero Y z (Metric.ball_subset_closedBall hz))
  rw [eulerPhi_eq_mul_eulerDeriv_spinorOuterLog hY hW hbdry (Metric.ball_subset_closedBall hz),
    hDh, mul_zero]

/-! ### 2. Theorem 2.11: Spinor rigidity for `0 < λ ≤ 2` -/

/-- Holomorphic spinor rigidity for `0 < λ ≤ 2`: every spinor `Y ∈ A^∞(𝔻; ℂ²)` satisfying
`det(Y', Y) = 1` in `𝔻` and `∂_r |Y|² = λ |Y|² - 2` on `S¹` is affine on the closed unit disk,
i.e., `Y(z) = A₀ + z • A₁` for some `A₀, A₁ ∈ ℂ²`. -/
theorem spinor_is_affine_of_pos_le_two {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hlam0 : 0 < lam) (hlam2 : lam ≤ 2)
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁ := by
  by_cases hlam1 : lam = 1
  · subst hlam1
    refine isAffine_of_eulerPhi_eq_zero hY hW fun z hz ↦ ?_
    rw [eulerPhi_eq_mul_eulerDeriv_spinorOuterLog hY hW hbdry (Metric.ball_subset_closedBall hz)]
    simp
  let g : ℂ → ℂ := spinorOuterFactor Y
  let X : ℂ → Fin 2 → ℂ := spinorInnerFactor Y
  let b : ℕ → ℂ := taylorCoeff g
  let A : ℕ → Fin 2 → ℂ := fun n j ↦ taylorCoeff (fun w ↦ Y w j) n
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) * ((n : ℝ) - 1)
  have hg_ainf : IsAInfty g := isAInfty_spinorOuterFactor hY hW
  have hX_ainf : IsAInfty X := isAInfty_spinorInnerFactor hY hW
  have hb1 : b 1 = 0 := taylorCoeff_one_spinorOuterFactor_eq_zero hY hW hbdry hlam1
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by
    rcases n with _ | m
    · simp [w]
    · simp only [w, Nat.cast_succ, add_sub_cancel_right]; positivity
  have hw_mono : Monotone w := fun m n hmn ↦ by
    dsimp only [w]
    rcases m with _ | m
    · simpa only [Nat.cast_zero, zero_mul] using hw_nonneg n
    · have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
  have hA_sum : Summable (fun n : ℕ ↦ w n * ∑ j : Fin 2, ‖A n j‖ ^ 2) := by
    have hj : ∀ j : Fin 2, Summable (fun n : ℕ ↦ w n * ‖A n j‖ ^ 2) := fun j ↦ by
      have h2 := summable_pow_mul_norm_taylorCoeff_sq
        (hY.eval j).differentiableOn (hY.eval j).contDiffOn 2
      have h1 := summable_pow_mul_norm_taylorCoeff_sq
        (hY.eval j).differentiableOn (hY.eval j).contDiffOn 1
      exact (h2.sub h1).congr fun n ↦ by dsimp only [w, A]; ring
    simpa only [Finset.mul_sum] using summable_sum fun j (_ : j ∈ Finset.univ) ↦ hj j
  have hb1_sum : Summable (fun n : ℕ ↦ (n : ℝ) * ‖b n‖ ^ 2) := by
    simpa only [pow_one] using
      summable_pow_mul_norm_taylorCoeff_sq hg_ainf.differentiableOn hg_ainf.contDiffOn 1
  have hb_sum : Summable (fun n : ℕ ↦ w n * ‖b n‖ ^ 2) := by
    have h2 := summable_pow_mul_norm_taylorCoeff_sq hg_ainf.differentiableOn hg_ainf.contDiffOn 2
    exact (h2.sub hb1_sum).congr fun n ↦ by dsimp only [w, b]; ring
  have hfirst :
      ∑' n : ℕ, w n * (∑ j : Fin 2, ‖A n j‖ ^ 2) = (lam - 1) * ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 :=
    spinor_first_moment_identity hY hW hbdry
  have hmaj :
      ∑' n : ℕ, w n * ‖b n‖ ^ 2 ≤ ∑' n : ℕ, w n * (∑ j : Fin 2, ‖A n j‖ ^ 2) :=
    spinor_spectral_majorization_weighted hY hW hw_nonneg hw_mono hA_sum hb_sum
  have hle_lin : ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 ≤ ∑' n : ℕ, w n * ‖b n‖ ^ 2 := by
    refine hb1_sum.tsum_le_tsum (fun n ↦ ?_) hb_sum
    match n with
    | 0 => simp [w]
    | 1 => simp [w, hb1]
    | m + 2 =>
      dsimp only [w]
      have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hS_nonneg : 0 ≤ ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
  rcases hlam2.lt_or_eq with hlam_lt | rfl
  · have hS_zero : ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 = 0 := by nlinarith
    have hbn_zero : ∀ n : ℕ, n ≠ 0 → b n = 0 := fun n hn0 ↦ by
      have hterm_le : (n : ℝ) * ‖b n‖ ^ 2 ≤ 0 :=
        hS_zero ▸ le_hasSum hb1_sum.hasSum n fun _ _ ↦ by positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖b n‖]))
    have hg_ball : Set.EqOn g (fun _ ↦ g 0) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [← (hasSum_taylorCoeff_mul_pow hg_ainf.differentiableOn hz).tsum_eq,
        tsum_eq_single 0 fun n hn ↦ by
          rw [show taylorCoeff g n = b n from rfl, hbn_zero n hn, zero_mul]]
      simp
    exact isAffine_of_const_spinorOuterFactor hY hW hbdry fun z hz ↦
      eqOn_closedBall_of_eqOn_ball hg_ainf.continuousOn continuousOn_const hg_ball hz
  · have heq :
        ∑' n : ℕ, w n * (∑ j : Fin 2, ‖A n j‖ ^ 2) = ∑' n : ℕ, w n * ‖b n‖ ^ 2 := by
      linarith
    have hpart := spinor_spectral_majorization_eq_partial hY hW hw_nonneg hw_mono
      hA_sum hb_sum heq (N := 1) (by norm_num [w])
    let Xc : ℕ → Fin 2 → ℂ := fun n j ↦ taylorCoeff (fun z ↦ X z j) n
    have hA0 : ∀ j : Fin 2, A 0 j = b 0 * Xc 0 j := fun j ↦ by
      simpa [A, b, Xc, g, X] using taylorCoeff_eq_sum_spinorFactor hY hW j 0
    have hA1 : ∀ j : Fin 2, A 1 j = b 0 * Xc 1 j := fun j ↦ by
      have h := taylorCoeff_eq_sum_spinorFactor hY hW j 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self] at h
      change A 1 j = b 0 * Xc 1 j + b 1 * Xc 0 j at h
      rw [h, hb1, zero_mul, add_zero]
    have hX01_scaled :
        ‖b 0‖ ^ 2 * ((∑ j : Fin 2, ‖Xc 0 j‖ ^ 2) + ∑ j : Fin 2, ‖Xc 1 j‖ ^ 2) = ‖b 0‖ ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hpart
      change (∑ j : Fin 2, ‖A 0 j‖ ^ 2) + (∑ j : Fin 2, ‖A 1 j‖ ^ 2) =
        ‖b 0‖ ^ 2 + ‖b 1‖ ^ 2 at hpart
      simp_rw [hA0, hA1, norm_mul, mul_pow, ← Finset.mul_sum] at hpart
      rw [hb1, norm_zero, zero_pow two_ne_zero, add_zero, ← mul_add] at hpart
      exact hpart
    have hb0_ne : ‖b 0‖ ^ 2 ≠ 0 := by
      have hb0 : b 0 ≠ 0 := by
        simpa [b, g] using spinorOuterFactor_ne_zero Y 0 (Metric.mem_closedBall_self zero_le_one)
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb0)
    have hX01 : (∑ j : Fin 2, ‖Xc 0 j‖ ^ 2) + ∑ j : Fin 2, ‖Xc 1 j‖ ^ 2 = 1 :=
      mul_left_cancel₀ hb0_ne (by simpa only [mul_one] using hX01_scaled)
    have hX_summable : Summable (fun n : ℕ ↦ ∑ j : Fin 2, ‖Xc n j‖ ^ 2) :=
      summable_sum fun j _ ↦ by
        simpa only [pow_zero, one_mul] using summable_pow_mul_norm_taylorCoeff_sq
          (hX_ainf.eval j).differentiableOn (hX_ainf.eval j).contDiffOn 0
    have hX_total : ∑' n : ℕ, ∑ j : Fin 2, ‖Xc n j‖ ^ 2 = 1 :=
      tsum_sum_norm_taylorCoeff_spinorInnerFactor_sq hY hW
    have hX_tail_zero : ∑' k : ℕ, ∑ j : Fin 2, ‖Xc (k + 2) j‖ ^ 2 = 0 := by
      have hsplit := hX_summable.sum_add_tsum_nat_add 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsplit
      linarith
    have hXc_zero : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin 2, Xc n j = 0 := fun n hn j ↦ by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
      have hsum_le : ∑ i : Fin 2, ‖Xc (k + 2) i‖ ^ 2 ≤ 0 :=
        hX_tail_zero ▸ le_hasSum ((summable_nat_add_iff 2).mpr hX_summable).hasSum k
          fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hj_le : ‖Xc (k + 2) j‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (f := fun i : Fin 2 ↦ ‖Xc (k + 2) i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum_le
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj_le (sq_nonneg _)))
    let X₀ : Fin 2 → ℂ := fun j ↦ Xc 0 j
    let X₁ : Fin 2 → ℂ := fun j ↦ Xc 1 j
    have hX_aff : ∀ z ∈ Metric.ball (0 : ℂ) 1, X z = X₀ + z • X₁ := fun z hz ↦ by
      ext j
      rw [← (hasSum_taylorCoeff_mul_pow (hX_ainf.eval j).differentiableOn hz).tsum_eq,
        tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
          simp only [Finset.mem_range, not_lt] at hn
          change Xc n j * z ^ n = 0
          rw [hXc_zero n hn j, zero_mul]]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, X₀, X₁]
      ring
    have hg_sq_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ^ 2 = g 0 ^ 2 := by
      have hinv : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z ^ 2)⁻¹ = wronskianDet X₁ X₀ := fun z hz ↦ by
        have hX_ev : X =ᶠ[𝓝 z] fun w ↦ X₀ + w • X₁ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          exact hX_aff w hw
        have hdX : deriv X z = X₁ :=
          hX_ev.deriv_eq.trans (hasDerivAt_affine_spinor X₀ X₁ z).deriv
        have hdet := wronskianDet_spinorInnerFactor hY hW hz
        change wronskianDet (deriv X z) (X z) = (g z ^ 2)⁻¹ at hdet
        rw [← hdet, hdX, hX_aff z hz, wronskianDet_def, wronskianDet_def]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      intro z hz
      exact inv_injective ((hinv z hz).trans (hinv 0 (Metric.mem_ball_self zero_lt_one)).symm)
    have hdg_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 0 := fun z hz ↦ by
      have hg_at : DifferentiableAt ℂ g z :=
        hg_ainf.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hsq_d : HasDerivAt (fun w ↦ g w ^ 2) (2 * g z * deriv g z) z := by
        simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc] using
          hg_at.hasDerivAt.fun_pow 2
      have hev : (fun w ↦ g w ^ 2) =ᶠ[𝓝 z] fun _ ↦ g 0 ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact hg_sq_const w hw
      have h0 : 2 * g z * deriv g z = 0 := by
        rw [← hsq_d.deriv, hev.deriv_eq, deriv_const]
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero two_ne_zero (spinorOuterFactor_ne_zero Y z (Metric.ball_subset_closedBall hz)))
    have hg_ball : Set.EqOn g (fun _ ↦ g 0) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      eq_const_on_ball_of_deriv_eq_zero hg_ainf.differentiableOn hdg_zero hz
    exact isAffine_of_const_spinorOuterFactor hY hW hbdry fun z hz ↦
      eqOn_closedBall_of_eqOn_ball hg_ainf.continuousOn continuousOn_const hg_ball hz

/-! ### 3. Affine-spinor to radial bubble reduction (`λ ≠ 1`) -/

private lemma vecNormSq_add_smul (A₀ A₁ : Fin 2 → ℂ) (w : ℂ) :
    vecNormSq (A₀ + w • A₁) =
      vecNormSq A₀ + ‖w‖ ^ 2 * vecNormSq A₁ + 2 * (w * hermInner A₁ A₀).re := by
  simp only [vecNormSq_def, hermInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma radialDeriv_vecNormSq_affine (A₀ A₁ : Fin 2 → ℂ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z =
      2 * vecNormSq A₁ + 2 * (z * hermInner A₁ A₀).re := by
  have hY : IsAInfty (fun w : ℂ ↦ A₀ + w • A₁) :=
    (isAInfty_const A₀).add (isAInfty_id.smul (isAInfty_const A₁))
  have hrad := hasDerivWithinAt_radial_of_contDiffOn
    ((contDiffOn_vecNormSq_of_isAInfty hY).of_le (by simp)) hz
  have hnorm1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hray_eq : (fun r : ℝ ↦ vecNormSq (A₀ + ((r : ℂ) * z) • A₁)) =
      fun r : ℝ ↦ vecNormSq A₀ + r ^ 2 * vecNormSq A₁ + 2 * r * (z * hermInner A₁ A₀).re := by
    funext r
    rw [vecNormSq_add_smul, norm_mul, Complex.norm_real, hnorm1, mul_one,
      Real.norm_eq_abs, sq_abs, mul_assoc, Complex.re_ofReal_mul]; ring
  have hpoly : HasDerivAt
      (fun r : ℝ ↦ vecNormSq A₀ + r ^ 2 * vecNormSq A₁ + 2 * r * (z * hermInner A₁ A₀).re)
      (2 * vecNormSq A₁ + 2 * (z * hermInner A₁ A₀).re) (1 : ℝ) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * vecNormSq A₁) (2 * vecNormSq A₁) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (vecNormSq A₁)
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r * (z * hermInner A₁ A₀).re)
        (2 * (z * hermInner A₁ A₀).re) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)).mul_const (z * hermInner A₁ A₀).re
    exact (h1.const_add (vecNormSq A₀)).add h2
  have hu : UniqueDiffWithinAt ℝ (Set.Iic (1 : ℝ)) 1 := uniqueDiffWithinAt_Iic (1 : ℝ)
  exact (hrad.derivWithin hu).symm.trans ((hray_eq.symm ▸ hpoly.hasDerivWithinAt).derivWithin hu)

/-- Affine-spinor reduction to radial spherical bubbles for `λ ≠ 1`: if an affine normalized
spinor `Y(z) = A₀ + z • A₁` with `det(A₁, A₀) = 1` represents `e^{-u} = |Y|² / 2` on the closed
unit disk and satisfies `∂_r |Y|² = λ |Y|² - 2` on `S¹`, then `u` coincides on `closedBall 0 1`
with `radialBubble R` for `R = |A₁|² > 0` satisfying `radialParamEq lam R`. -/
theorem affine_spinor_radial_classification {lam : ℝ} {u : ℂ → ℝ} {A₀ A₁ : Fin 2 → ℂ}
    (hlam : lam ≠ 1)
    (hdet : wronskianDet A₁ A₀ = 1)
    (hrep : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      vecNormSq (A₀ + z • A₁) / 2 = Real.exp (-u z))
    (hbdy : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (A₀ + w • A₁)) z = lam * vecNormSq (A₀ + z • A₁) - 2) :
    ∃ R : ℝ, 0 < R ∧ radialParamEq lam R ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := by
  let c : ℂ := hermInner A₁ A₀
  let K : ℝ := lam * (vecNormSq A₀ + vecNormSq A₁) - 2 * vecNormSq A₁ - 2
  have hmode : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 2 * (1 - lam) * (z * c).re = K := fun z hz ↦ by
    have h1 := hbdy z hz
    rw [radialDeriv_vecNormSq_affine A₀ A₁ hz, vecNormSq_add_smul,
      mem_sphere_zero_iff_norm.mp hz, one_pow, one_mul] at h1
    dsimp only [c, K]; linarith
  have h1 : 2 * (1 - lam) * c.re = K := by simpa only [one_mul] using hmode 1 (by simp)
  have hm1 : -(2 * (1 - lam) * c.re) = K := by
    simpa only [neg_one_mul, Complex.neg_re, mul_neg] using hmode (-1) (by simp)
  have hI : -(2 * (1 - lam) * c.im) = K := by
    simpa only [Complex.I_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, mul_neg] using hmode Complex.I (by simp)
  have hK : K = 0 := by linarith
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hc0 : hermInner A₁ A₀ = 0 := Complex.ext
    ((mul_eq_zero.mp (by linarith : (1 - lam) * c.re = 0)).resolve_left h1lam)
    ((mul_eq_zero.mp (by linarith : (1 - lam) * c.im = 0)).resolve_left h1lam)
  have hgram := gram_identity A₁ A₀
  rw [hc0, hdet, norm_zero, zero_pow two_ne_zero, sub_zero, norm_one, one_pow] at hgram
  set R : ℝ := vecNormSq A₁
  have hR_pos : 0 < R := (vecNormSq_nonneg A₁).lt_of_ne' fun h0 ↦ by
    rw [show R = 0 from h0, zero_mul] at hgram; norm_num at hgram
  have hA0_eq : vecNormSq A₀ = R⁻¹ := eq_inv_of_mul_eq_one_right hgram
  have hparam : radialParamEq lam R := by
    rw [radialParamEq_iff]
    dsimp only [K] at hK
    rw [hA0_eq] at hK
    linear_combination congrArg (R * ·) hK - lam * mul_inv_cancel₀ hR_pos.ne'
  refine ⟨R, hR_pos, hparam, fun z hz ↦ ?_⟩
  have hrep_z := hrep z hz
  rw [vecNormSq_add_smul, hc0, mul_zero, Complex.zero_re, mul_zero, add_zero, hA0_eq] at hrep_z
  have hexp_neg : Real.exp (-u z) = (1 + R ^ 2 * ‖z‖ ^ 2) / (2 * R) := by
    rw [← hrep_z]; field_simp [hR_pos.ne']; ring
  have hexp_pos : Real.exp (u z) = 2 * R / (1 + R ^ 2 * ‖z‖ ^ 2) := by
    rw [show u z = -(-u z) by ring, Real.exp_neg, hexp_neg, inv_div]
  rw [radialBubble_def, ← hexp_pos, Real.log_exp]

/-! ### 4. Radial PDE classification -/

private lemma dZ_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfg : f =ᶠ[𝓝 z] g) : dZ f z = dZ g z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  rw [dZ_def, dZ_def, fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds, hfg.fderiv_eq]

private lemma dZBar_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hfg : f =ᶠ[𝓝 z] g) : dZBar f z = dZBar g z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  rw [dZBar_def, dZBar_def, fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds,
    hfg.fderiv_eq]

private lemma dZ_const_mul_ball (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hf : DifferentiableAt ℝ f z) :
    dZ (fun w ↦ c * f w) z = c * dZ f z := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hfd : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
    simpa only [smul_eq_mul] using (hf.hasFDerivAt.fun_const_smul c).fderiv
  rw [dZ_def, dZ_def, fderivWithin_of_mem_nhds hnhds, fderivWithin_of_mem_nhds hnhds, hfd]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma dZ_comp_const_mul_ball {f : ℂ → ℂ} {ζ z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f (ζ * z)) :
    dZ (fun w ↦ f (ζ * w)) z = ζ * dZ f (ζ * z) := by
  have hrot := ((hasDerivAt_id' z).const_mul ζ).hasFDerivAt.restrictScalars ℝ
  have hcomp := (hf.hasFDerivAt.comp z hrot).fderiv
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ f (ζ * z)
  have happ : ∀ v : ℂ, fderiv ℝ (fun w ↦ f (ζ * w)) z v = L (ζ * v) := fun v ↦ by
    change fderiv ℝ (f ∘ fun w ↦ ζ * w) z v = L (ζ * v)
    rw [hcomp]
    simp [L, mul_comm]
  have hζ_dec : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by apply Complex.ext <;> simp
  have hζI_dec : ζ * Complex.I = (-ζ.im) • (1 : ℂ) + ζ.re • Complex.I := by
    apply Complex.ext <;> simp
  have hL1 : L (ζ * 1) = (ζ.re : ℂ) * L 1 + (ζ.im : ℂ) * L Complex.I := by
    conv_lhs => rw [mul_one, hζ_dec]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hLI : L (ζ * Complex.I) = -(ζ.im : ℂ) * L 1 + (ζ.re : ℂ) * L Complex.I := by
    conv_lhs => rw [hζI_dec]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
  rw [dZ_def, dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz),
    fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hζz), happ 1, happ Complex.I,
    hL1, hLI]
  change (2 : ℂ)⁻¹ *
      (((ζ.re : ℂ) * L 1 + (ζ.im : ℂ) * L Complex.I) -
        Complex.I * (-(ζ.im : ℂ) * L 1 + (ζ.re : ℂ) * L Complex.I)) =
    ζ * ((2 : ℂ)⁻¹ * (L 1 - Complex.I * L Complex.I))
  conv_rhs => rw [← Complex.re_add_im ζ]
  linear_combination (2 : ℂ)⁻¹ * (ζ.im : ℂ) * L Complex.I * Complex.I_sq

private lemma iteratedDeriv_comp_const_mul_ball {f : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv n (fun w ↦ f (ζ * w)) z = ζ ^ n * iteratedDeriv n f (ζ * z) := by
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (0 : ℂ) 1) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ihk => simpa only [iteratedDeriv_succ] using ihk.deriv Metric.isOpen_ball
  intro n
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_mul, hζ, one_mul] using hz
    have hev : iteratedDeriv n (fun w ↦ f (ζ * w)) =ᶠ[𝓝 z]
        fun w ↦ ζ ^ n * iteratedDeriv n f (ζ * w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw; exact ih w hw
    have hd_at : DifferentiableAt ℂ (iteratedDeriv n f) (ζ * z) :=
      (hdiff_iter n).differentiableAt (Metric.isOpen_ball.mem_nhds hζz)
    have hrot : HasDerivAt (fun w : ℂ ↦ ζ * w) ζ z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul ζ
    have hcomp := (hd_at.hasDerivAt.comp z hrot).const_mul (ζ ^ n)
    change HasDerivAt (fun w ↦ ζ ^ n * iteratedDeriv n f (ζ * w)) _ z at hcomp
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, iteratedDeriv_succ, pow_succ]; ring

/-- Every radial smooth solution `u` of the Liouville-Robin problem on the unit disk has
identically vanishing projective potential `projPotential u = u_{zz} - u_z² = 0` on the closed
unit disk. -/
theorem projPotential_eq_zero_of_isRadial {lam : ℝ} {u : ℂ → ℝ}
    (hsol : IsLiouvilleRobinSol lam u) (hrad : IsRadial u) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, projPotential u z = 0 := by
  have hrot := isRadial_iff_rotation_invariant.mp hrad
  have huC_cd : ContDiffOn ℝ ∞ (fun w ↦ (u w : ℂ)) (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsol.contDiffOn
  have huZ_cd : ContDiffOn ℝ ∞ (uZ u) (Metric.closedBall (0 : ℂ) 1) := by
    rw [show uZ u = dZ (fun w ↦ (u w : ℂ)) from funext (uZ_def u)]
    exact contDiffOn_dZ huC_cd
  have hphi_ainf : IsAInfty (projPotential u) := isAInfty_projPotential hsol
  have hphi_rot : ∀ (α : ℝ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      let ζ := Complex.exp (Complex.I * (α : ℂ))
      projPotential u (ζ * z) = (ζ⁻¹) ^ 2 * projPotential u z := by
    intro α z hz ζ
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, mul_comm Complex.I]
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hmem_rot : ∀ w ∈ Metric.ball (0 : ℂ) 1, ζ * w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, one_mul] using hw
    have huZ_rot : ∀ w ∈ Metric.ball (0 : ℂ) 1, uZ u (ζ * w) = ζ⁻¹ * uZ u w := fun w hw ↦ by
      have hev : (fun t ↦ (u (ζ * t) : ℂ)) =ᶠ[𝓝 w] fun t ↦ (u t : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with t ht
        rw [hrot α t (Metric.ball_subset_closedBall ht)]
      have hdiff : DifferentiableAt ℝ (fun t ↦ (u t : ℂ)) (ζ * w) :=
        (huC_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball (hmem_rot w hw))).differentiableAt
          (by simp)
      have h1 : ζ * uZ u (ζ * w) = uZ u w := by
        rw [uZ_def, uZ_def, ← dZ_comp_const_mul_ball hw (hmem_rot w hw) hdiff,
          dZ_congr_of_mem_ball hw hev]
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
    have huZZ_rot : uZZ u (ζ * z) = (ζ⁻¹) ^ 2 * uZZ u z := by
      have hev : (fun t ↦ uZ u (ζ * t)) =ᶠ[𝓝 z] fun t ↦ ζ⁻¹ * uZ u t := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht; exact huZ_rot t ht
      have hdiff_z : DifferentiableAt ℝ (uZ u) z :=
        (huZ_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball hz)).differentiableAt (by simp)
      have hdiff_ζz : DifferentiableAt ℝ (uZ u) (ζ * z) :=
        (huZ_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball (hmem_rot z hz))).differentiableAt
          (by simp)
      have h1 : ζ * uZZ u (ζ * z) = ζ⁻¹ * uZZ u z := by
        rw [uZZ_def, uZZ_def, ← dZ_comp_const_mul_ball hz (hmem_rot z hz) hdiff_ζz,
          dZ_congr_of_mem_ball hz hev, dZ_const_mul_ball _ hz hdiff_z]
      calc uZZ u (ζ * z) = ζ⁻¹ * (ζ * uZZ u (ζ * z)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
        _ = (ζ⁻¹) ^ 2 * uZZ u z := by rw [h1]; ring
    rw [projPotential_def, projPotential_def, huZZ_rot, huZ_rot z hz]; ring
  have hcoeff_zero : ∀ n : ℕ, taylorCoeff (projPotential u) n = 0 := fun n ↦ by
    let α : ℝ := Real.pi / ((n + 2 : ℕ) : ℝ)
    let ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, mul_comm Complex.I]
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hEq : Set.EqOn (fun w ↦ projPotential u (ζ * w))
        (fun w ↦ (ζ⁻¹) ^ 2 * projPotential u w) (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      hphi_rot α w hw
    have hiter1 : iteratedDeriv n (fun w ↦ projPotential u (ζ * w)) 0 =
        ζ ^ n * iteratedDeriv n (projPotential u) 0 := by
      simpa only [mul_zero] using iteratedDeriv_comp_const_mul_ball hζ_norm
        hphi_ainf.differentiableOn n 0 (Metric.mem_ball_self zero_lt_one)
    have hiter2 : iteratedDeriv n (fun w ↦ projPotential u (ζ * w)) 0 =
        (ζ⁻¹) ^ 2 * iteratedDeriv n (projPotential u) 0 := by
      rw [hEq.iteratedDeriv_of_isOpen Metric.isOpen_ball n (Metric.mem_ball_self zero_lt_one),
        iteratedDeriv_const_mul_field]
    have hpow_neg1 : ζ ^ (n + 2) = -1 := by
      dsimp only [ζ, α]
      rw [← Complex.exp_nat_mul]
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
      have hexp_arg : ((n + 2 : ℕ) : ℂ) * (Complex.I * ((Real.pi / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)) =
          (Real.pi : ℂ) * Complex.I := by push_cast at hn2 ⊢; field_simp [hn2]
      rw [hexp_arg, Complex.exp_pi_mul_I]
    have hmul : ζ ^ (n + 2) * iteratedDeriv n (projPotential u) 0 =
        iteratedDeriv n (projPotential u) 0 := by
      calc ζ ^ (n + 2) * iteratedDeriv n (projPotential u) 0
          = ζ ^ 2 * (ζ ^ n * iteratedDeriv n (projPotential u) 0) := by rw [pow_add]; ring
        _ = ζ ^ 2 * ((ζ⁻¹) ^ 2 * iteratedDeriv n (projPotential u) 0) := by rw [← hiter1, hiter2]
        _ = (ζ * ζ⁻¹) ^ 2 * iteratedDeriv n (projPotential u) 0 := by ring
        _ = iteratedDeriv n (projPotential u) 0 := by rw [mul_inv_cancel₀ hζ_ne]; ring
    rw [hpow_neg1, neg_one_mul] at hmul
    have hiter_zero : iteratedDeriv n (projPotential u) 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hmul :
        (2 : ℂ) * iteratedDeriv n (projPotential u) 0 = 0)).resolve_left two_ne_zero
    rw [taylorCoeff_def, hiter_zero, zero_div]
  have hball : Set.EqOn (projPotential u) (fun _ ↦ (0 : ℂ)) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [← (hasSum_taylorCoeff_mul_pow hphi_ainf.differentiableOn hz).tsum_eq]
    simp [hcoeff_zero]
  exact fun z hz ↦ eqOn_closedBall_of_eqOn_ball hphi_ainf.continuousOn continuousOn_const hball hz

/-- For any radial smooth solution `u` of the Liouville-Robin problem, the projective potential
vanishes at the origin: `u_z(0)² - u_{zz}(0) = 0`. -/
theorem uZ_sq_sub_uZZ_zero_of_isRadial {lam : ℝ} {u : ℂ → ℝ}
    (hsol : IsLiouvilleRobinSol lam u) (hrad : IsRadial u) :
    uZ u 0 ^ 2 - uZZ u 0 = 0 := by
  have h0 := projPotential_eq_zero_of_isRadial hsol hrad 0 (Metric.mem_closedBall_self zero_le_one)
  rw [projPotential_def] at h0
  linear_combination -h0

/-- Two radial spherical bubbles `radialBubble R₁` and `radialBubble R₂` with `R₁, R₂ > 0`
coincide on the closed unit disk if and only if `R₁ = R₂`. -/
theorem radialBubble_eq_iff_on_closedBall {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, radialBubble R₁ z = radialBubble R₂ z) ↔ R₁ = R₂ := by
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ h ▸ rfl⟩
  have h0 := h 0 (Metric.mem_closedBall_self zero_le_one)
  simp only [radialBubble_def, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, div_one] at h0
  have hexp := congrArg Real.exp h0
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  linarith

private lemma re_four_mul_dZ_dZ_ofReal {p : ℂ → ℝ}
    (hp : ContDiffOn ℝ ∞ p (Metric.closedBall (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (4 * dZ (dZ (fun w ↦ (p w : ℂ))) z).re =
      fderiv ℝ (fderiv ℝ p) z 1 1 - fderiv ℝ (fderiv ℝ p) z Complex.I Complex.I := by
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hp2 : ContDiffAt ℝ 2 p z := (hp.contDiffAt hnhds).of_le (by simp)
  have hdp : DifferentiableAt ℝ (fderiv ℝ p) z :=
    (hp2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv_ofReal : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ v : ℂ,
      fderiv ℝ (fun t ↦ (p t : ℂ)) w v = (fderiv ℝ p w v : ℂ) := fun w hw v ↦ by
    have hdw : DifferentiableAt ℝ p w :=
      (hp.contDiffAt (closedBall_mem_nhds_of_mem_ball hw)).differentiableAt (by simp)
    change fderiv ℝ (Complex.ofRealCLM ∘ p) w v = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp w hdw.hasFDerivAt).fderiv]; rfl
  have hev : dZ (fun w ↦ (p w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ p w 1 : ℂ) - Complex.I * (fderiv ℝ p w Complex.I : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw),
      hfderiv_ofReal w hw 1, hfderiv_ofReal w hw Complex.I]
  have hterm : ∀ v : ℂ, HasFDerivAt (fun w ↦ (fderiv ℝ p w v : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ fderiv ℝ p w v) z)) z := fun v ↦
    Complex.ofRealCLM.hasFDerivAt.comp z (hdp.clm_apply (differentiableAt_const v)).hasFDerivAt
  have hH : ∀ u v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ p w v) z u = fderiv ℝ (fderiv ℝ p) z u v := by
    intro u v; rw [fderiv_clm_apply hdp (differentiableAt_const v)]; simp
  have hd_rhs : HasFDerivAt
      (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ p w 1 : ℂ) - Complex.I * (fderiv ℝ p w Complex.I : ℂ)))
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ fderiv ℝ p w 1) z) -
        Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ (fun w ↦ fderiv ℝ p w Complex.I) z)))) z := by
    simpa only [smul_eq_mul] using
      ((hterm 1).fun_sub ((hterm Complex.I).fun_const_smul Complex.I)).fun_const_smul (2 : ℂ)⁻¹
  rw [dZ_congr_of_mem_ball hz hev, dZ_def, fderivWithin_of_mem_nhds hnhds, hd_rhs.fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, hH]
  set a : ℝ := fderiv ℝ (fderiv ℝ p) z 1 1
  set b : ℝ := fderiv ℝ (fderiv ℝ p) z 1 Complex.I
  set c : ℝ := fderiv ℝ (fderiv ℝ p) z Complex.I 1
  set d : ℝ := fderiv ℝ (fderiv ℝ p) z Complex.I Complex.I
  have hval : (4 : ℂ) * ((2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((a : ℂ) - Complex.I * (b : ℂ)) -
      Complex.I * ((2 : ℂ)⁻¹ * ((c : ℂ) - Complex.I * (d : ℂ))))) =
      ((a - d : ℝ) : ℂ) - Complex.I * ((b + c : ℝ) : ℂ) := by
    push_cast; linear_combination (d : ℂ) * Complex.I_sq
  rw [hval]; simp

private lemma radial_p_eq_quadratic {p : ℂ → ℝ}
    (hp_cd : ContDiffOn ℝ ∞ p (Metric.closedBall (0 : ℂ) 1))
    (hp_rad : IsRadial p)
    (hp_zz : ∀ z ∈ Metric.ball (0 : ℂ) 1, dZ (dZ (fun w ↦ (p w : ℂ))) z = 0) :
    ∃ β : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, p z = p 0 + β * ‖z‖ ^ 2 := by
  rw [isRadial_def] at hp_rad
  let g : ℝ → ℝ := fun r ↦ p (r : ℂ)
  have hmem_Ioo : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun r hr ↦ by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      using ⟨hr.1, hr.2⟩
  have hg_cd : ContDiffOn ℝ ∞ g (Set.Ioo (-1 : ℝ) 1) :=
    hp_cd.comp Complex.ofRealCLM.contDiff.contDiffOn fun r hr ↦
      Metric.ball_subset_closedBall (hmem_Ioo r hr)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hp_cd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun r hr ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr.1] using hr.2
  have hg_deriv : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (fderiv ℝ p (r : ℂ) 1) r := fun r hr ↦ by
    have hdp : DifferentiableAt ℝ p (r : ℂ) :=
      (hp_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball (hmem_Ioo r hr))).differentiableAt
        (by simp)
    exact hdp.hasFDerivAt.comp_hasDerivAt r (Complex.ofRealCLM.hasDerivAt (x := r))
  have hdg_diff : ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv g) r := fun r hr ↦ by
    have hg2 : ContDiffAt ℝ 2 g r :=
      (hg_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], hr.2⟩)).of_le (by simp)
    have h := ((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
    simpa only [fderiv_apply_one_eq_deriv] using h
  have hg_ode : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv g) r = deriv g r / r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hmem_Ioo r ⟨by linarith, hr.2⟩
    have hre0 : fderiv ℝ (fderiv ℝ p) (r : ℂ) 1 1 -
        fderiv ℝ (fderiv ℝ p) (r : ℂ) Complex.I Complex.I = 0 := by
      rw [← re_four_mul_dZ_dZ_ofReal hp_cd hr_ball, hp_zz (r : ℂ) hr_ball, mul_zero,
        Complex.zero_re]
    have hp2 : ContDiffAt ℝ 2 p (r : ℂ) :=
      (hp_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball hr_ball)).of_le (by simp)
    have hdp : DifferentiableAt ℝ (fderiv ℝ p) (r : ℂ) :=
      (hp2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hH11 : deriv (deriv g) r = fderiv ℝ (fderiv ℝ p) (r : ℂ) 1 1 := by
      have hev : deriv g =ᶠ[𝓝 r] fun t ↦ fderiv ℝ p (t : ℂ) 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hr.2⟩ : r ∈ Set.Ioo (-1 : ℝ) 1)]
          with t ht; exact (hg_deriv t ht).deriv
      have hcomp := (hdp.hasFDerivAt.comp_hasDerivAt r
        (Complex.ofRealCLM.hasDerivAt (x := r))).clm_apply (hasDerivAt_const r (1 : ℂ))
      change HasDerivAt (fun t : ℝ ↦ fderiv ℝ p (t : ℂ) 1) _ r at hcomp
      rw [hev.deriv_eq, hcomp.deriv]; simp
    have hH22 : fderiv ℝ (fderiv ℝ p) (r : ℂ) Complex.I Complex.I = deriv g r / r := by
      let γ : ℝ → ℂ := fun y ↦ (r : ℂ) + (y : ℂ) * Complex.I
      let ρ : ℝ → ℝ := fun y ↦ Real.sqrt (r ^ 2 + y ^ 2)
      have hρ_pos : ∀ y : ℝ, 0 < r ^ 2 + y ^ 2 := fun y ↦ by positivity
      have hρ_lt : ∀ y ∈ Metric.ball (0 : ℝ) (1 - r), ρ y < 1 := fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hy
        have hsq : r ^ 2 + y ^ 2 < 1 := by
          have h1 : y ^ 2 < (1 - r) ^ 2 := by nlinarith [hy.1, hy.2]
          nlinarith [hr.1, hr.2]
        exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa only [one_pow] using hsq)
      have hγ_norm : ∀ y : ℝ, ‖γ y‖ = ρ y := fun y ↦ by
        dsimp only [γ, ρ]; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      have hγ_ball : ∀ y ∈ Metric.ball (0 : ℝ) (1 - r), γ y ∈ Metric.ball (0 : ℂ) 1 := fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right, hγ_norm]; exact hρ_lt y hy
      have hρ_deriv : ∀ y : ℝ, HasDerivAt ρ (y / ρ y) y := fun y ↦ by
        have hinner : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (r ^ 2)
        have hsq := (Real.hasDerivAt_sqrt (hρ_pos y).ne').comp y hinner
        change HasDerivAt ρ (1 / (2 * Real.sqrt (r ^ 2 + y ^ 2)) * (2 * y)) y at hsq
        convert hsq using 1
        dsimp only [ρ]
        have hpos : 0 < Real.sqrt (r ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (hρ_pos y)
        field_simp [hpos.ne']
      have hγ_d : ∀ y : ℝ, HasDerivAt γ Complex.I y := fun y ↦ by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (r : ℂ)
      have hev_d : (fun y : ℝ ↦ fderiv ℝ p (γ y) Complex.I) =ᶠ[𝓝 (0 : ℝ)]
          fun y : ℝ ↦ y * (deriv g (ρ y) / ρ y) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hr.2)] with y hy
        have hdp_y : DifferentiableAt ℝ p (γ y) :=
          (hp_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball (hγ_ball y hy))).differentiableAt
            (by simp)
        have h1 : HasDerivAt (fun s ↦ p (γ s)) (fderiv ℝ p (γ y) Complex.I) y :=
          hdp_y.hasFDerivAt.comp_hasDerivAt y (hγ_d y)
        have hρ_mem : ρ y ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [Real.sqrt_nonneg (r ^ 2 + y ^ 2)], hρ_lt y hy⟩
        have h2 : HasDerivAt (fun s ↦ g (ρ s)) (deriv g (ρ y) * (y / ρ y)) y :=
          (hg_deriv (ρ y) hρ_mem).differentiableAt.hasDerivAt.comp y (hρ_deriv y)
        have hev_y : (fun s ↦ p (γ s)) =ᶠ[𝓝 y] fun s ↦ g (ρ s) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with s hs
          have hρ_cb : (ρ s : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
            simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, ρ,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact (hρ_lt s hs).le
          have hnorm_eq : ‖γ s‖ = ‖(ρ s : ℂ)‖ := by
            rw [hγ_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact hp_rad (γ s) (ρ s : ℂ)
            (Metric.ball_subset_closedBall (hγ_ball s hs)) hρ_cb hnorm_eq
        rw [(h1.congr_of_eventuallyEq hev_y.symm).unique h2]; ring
      have hρ0 : ρ 0 = r := by simp [ρ, Real.sqrt_sq hr.1.le]
      have hψ_diff : DifferentiableAt ℝ (fun y : ℝ ↦ deriv g (ρ y) / ρ y) 0 := by
        have hdg0 : DifferentiableAt ℝ (deriv g) (ρ 0) := by rw [hρ0]; exact hdg_diff r hr
        exact (hdg0.comp (0 : ℝ) (hρ_deriv 0).differentiableAt).fun_div
          (hρ_deriv 0).differentiableAt (by rw [hρ0]; exact hr.1.ne')
      have hrhs_d : HasDerivAt (fun y : ℝ ↦ y * (deriv g (ρ y) / ρ y)) (deriv g r / r) 0 := by
        simpa [hρ0] using (hasDerivAt_id' (0 : ℝ)).fun_mul hψ_diff.hasDerivAt
      have hlhs_d : HasDerivAt (fun y : ℝ ↦ fderiv ℝ p (γ y) Complex.I)
          (fderiv ℝ (fderiv ℝ p) (r : ℂ) Complex.I Complex.I) 0 := by
        have hγ0 : γ 0 = (r : ℂ) := by simp [γ]
        have hdp0 : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) (r : ℂ)) (γ 0) := by
          rw [hγ0]; exact hdp.hasFDerivAt
        have hcomp := hdp0.comp_hasDerivAt (0 : ℝ) (hγ_d 0)
        simpa [hγ0] using hcomp.clm_apply (hasDerivAt_const (0 : ℝ) Complex.I)
      exact (hlhs_d.congr_of_eventuallyEq hev_d.symm).unique hrhs_d
    linarith
  have hh_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ deriv g t / t) 0 r := by
    intro r hr
    have hq := (hdg_diff r hr).hasDerivAt.fun_div (hasDerivAt_id' r) hr.1.ne'
    convert hq using 1
    rw [hg_ode r hr]; field_simp [hr.1.ne']; ring
  set c : ℝ := deriv g (1 / 2) / (1 / 2)
  have hdg_lin : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv g r = c * r := fun r hr ↦
    (div_eq_iff hr.1.ne').mp (eq_const_on_Ioo_of_hasDerivAt_zero hh_deriv hr
      (by constructor <;> norm_num))
  set β : ℝ := c / 2
  have hdiff_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ g t - β * t ^ 2) 0 r := by
    intro r hr
    have h1 := (hg_deriv r ⟨by linarith [hr.1], hr.2⟩).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ β * t ^ 2) (β * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul β
    convert h1.fun_sub h2 using 1
    rw [hdg_lin r hr]; dsimp only [β]; ring
  have hsub_cont : ContinuousOn (fun t : ℝ ↦ g t - β * t ^ 2) (Set.Icc 0 1) :=
    hg_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  refine ⟨β, fun z hz ↦ ?_⟩
  have hconst_r := eq_zero_val_on_Icc_of_hasDerivAt_zero hsub_cont hdiff_zero
    ⟨norm_nonneg z, by simpa using hz⟩
  have hgr : g ‖z‖ = g 0 + β * ‖z‖ ^ 2 := by
    simp only [zero_pow two_ne_zero, mul_zero, sub_zero] at hconst_r; linarith
  have hnorm_cb : (‖z‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [hp_rad z (‖z‖ : ℂ) hz hnorm_cb (by simp)]
  simpa only [g, Complex.ofReal_zero] using hgr

private lemma dZ_quadratic_normSq (α β : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZ (fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ)) z = (β : ℂ) * starRingEnd ℂ z ∧
      dZBar (fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ)) z = (β : ℂ) * z := by
  have hreal : HasFDerivAt (fun w : ℂ ↦ α + β * ‖w‖ ^ 2)
      (β • (2 : ℕ) • innerSL ℝ z) z :=
    (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul β).const_add α
  have hC : HasFDerivAt (fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (β • (2 : ℕ) • innerSL ℝ z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hreal
  have hnhds := closedBall_mem_nhds_of_mem_ball hz
  have hf1 : fderiv ℝ (fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ)) z 1 =
      ((2 * β * z.re : ℝ) : ℂ) := by
    rw [hC.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Complex.inner, one_mul, Complex.conj_re]
    push_cast; ring
  have hfI : fderiv ℝ (fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ)) z Complex.I =
      ((2 * β * z.im : ℝ) : ℂ) := by
    rw [hC.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Complex.inner,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul,
      one_mul, zero_sub, neg_neg]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [dZ_def, fderivWithin_of_mem_nhds hnhds, hf1, hfI]; apply Complex.ext <;> simp <;> ring
  · rw [dZBar_def, fderivWithin_of_mem_nhds hnhds, hf1, hfI]; apply Complex.ext <;> simp <;> ring

/-- Every radial smooth solution `u` of the Liouville-Robin problem on the unit disk coincides on
the closed unit disk with an explicit radial bubble `radialBubble R` for some `R > 0` satisfying
`radialParamEq lam R`. -/
theorem isRadial_sol_eq_radialBubble {lam : ℝ} {u : ℂ → ℝ}
    (hsol : IsLiouvilleRobinSol lam u) (hrad : IsRadial u) :
    ∃ R : ℝ, 0 < R ∧ radialParamEq lam R ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := by
  let p : ℂ → ℝ := fun z ↦ Real.exp (-u z)
  let pC : ℂ → ℂ := fun z ↦ (p z : ℂ)
  have hp_cd : ContDiffOn ℝ ∞ p (Metric.closedBall (0 : ℂ) 1) :=
    Real.contDiff_exp.comp_contDiffOn hsol.contDiffOn.neg
  have hp_rad : IsRadial p := by
    rw [isRadial_def] at hrad ⊢
    intro z w hz hw hzw; dsimp only [p]; rw [hrad z w hz hw hzw]
  have hp_zz : ∀ z ∈ Metric.ball (0 : ℂ) 1, dZ (dZ pC) z = 0 := fun z hz ↦ by
    have hid := p_zz_add_projPotential_mul hsol hz
    dsimp only at hid
    rwa [projPotential_eq_zero_of_isRadial hsol hrad z (Metric.ball_subset_closedBall hz),
      zero_mul, add_zero] at hid
  obtain ⟨β, hp_quad⟩ := radial_p_eq_quadratic hp_cd hp_rad hp_zz
  set α : ℝ := p 0
  have hα_pos : 0 < α := Real.exp_pos (-u 0)
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hpC_ev : pC =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ ((α + β * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_ball] with w hw
    exact congrArg Complex.ofReal (hp_quad w (Metric.ball_subset_closedBall hw))
  have hdZ_ev : dZ pC =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ (β : ℂ) * starRingEnd ℂ w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_ball] with w hw
    have hw_ev : pC =ᶠ[𝓝 w] fun t : ℂ ↦ ((α + β * ‖t‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with t ht
      exact congrArg Complex.ofReal (hp_quad t (Metric.ball_subset_closedBall ht))
    rw [dZ_congr_of_mem_ball hw hw_ev, (dZ_quadratic_normSq α β hw).1]
  have hdZ0 : dZ pC 0 = 0 := by
    rw [dZ_congr_of_mem_ball h0_ball hpC_ev, (dZ_quadratic_normSq α β h0_ball).1,
      map_zero, mul_zero]
  have hdZBar0 : dZBar pC 0 = 0 := by
    rw [dZBar_congr_of_mem_ball h0_ball hpC_ev, (dZ_quadratic_normSq α β h0_ball).2, mul_zero]
  have hdZBar_dZ0 : dZBar (dZ pC) 0 = (β : ℂ) := by
    rw [dZBar_congr_of_mem_ball h0_ball hdZ_ev, dZBar_def,
      fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball h0_ball)]
    have hconj_d : HasFDerivAt (fun w : ℂ ↦ (β : ℂ) * starRingEnd ℂ w)
        ((β : ℂ) • Complex.conjCLE.toContinuousLinearMap) 0 := by
      simpa only [smul_eq_mul, Complex.conjCLE_apply] using
        (Complex.conjCLE.hasFDerivAt (x := (0 : ℂ))).fun_const_smul (β : ℂ)
    rw [hconj_d.fderiv]
    simp only [smul_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one,
      Complex.conj_I, smul_eq_mul]
    linear_combination -(2 : ℂ)⁻¹ * (β : ℂ) * Complex.I_sq
  have hpid := p_diff_identity hsol h0_ball
  dsimp only at hpid
  change pC 0 * dZBar (dZ pC) 0 - dZ pC 0 * dZBar pC 0 = 1 / 4 at hpid
  rw [hdZBar_dZ0, hdZ0, hdZBar0, mul_zero, sub_zero] at hpid
  have hαβ : α * β = 1 / 4 := by simpa [pC, α] using congrArg Complex.re hpid
  have hβ_pos : 0 < β := by nlinarith
  set R : ℝ := 2 * β
  have hR_pos : 0 < R := by positivity
  have hα_eq : α = (2 * R)⁻¹ := by field_simp [hR_pos.ne']; dsimp only [R]; linarith
  have hβ_eq : β = R / 2 := by dsimp only [R]; ring
  have hu_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := fun z hz ↦ by
    have hpz : Real.exp (-u z) = (1 + R ^ 2 * ‖z‖ ^ 2) / (2 * R) := by
      have hq := hp_quad z hz
      change Real.exp (-u z) = α + β * ‖z‖ ^ 2 at hq
      rw [hq, hα_eq, hβ_eq]; field_simp [hR_pos.ne']
    have hexp : Real.exp (u z) = 2 * R / (1 + R ^ 2 * ‖z‖ ^ 2) := by
      rw [show u z = -(-u z) by ring, Real.exp_neg, hpz, inv_div]
    rw [radialBubble_def, ← hexp, Real.log_exp]
  have hparam : radialParamEq lam R := by
    let lam₀ : ℝ := (2 * R + 2 * R ^ 2) / (1 + R ^ 2)
    have hparam₀ : radialParamEq lam₀ R := by
      rw [radialParamEq_iff]
      dsimp only [lam₀]
      have h1R : 1 + R ^ 2 ≠ 0 := by positivity
      field_simp [h1R]
      ring
    have h1_sp : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hrad_eq : radialDeriv u 1 = radialDeriv (radialBubble R) 1 := by
      have h1_cb : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall h1_sp
      rw [radialDeriv_def, radialDeriv_def, fderivWithin_congr hu_eq (hu_eq 1 h1_cb)]
    have hb := hsol.radialDeriv_add_eq h1_sp
    have hb₀ := (isLiouvilleRobinSol_radialBubble hR_pos hparam₀).radialDeriv_add_eq h1_sp
    rw [hrad_eq, hu_eq 1 (Metric.sphere_subset_closedBall h1_sp)] at hb
    rwa [show lam = lam₀ by linarith]
  exact ⟨R, hR_pos, hparam, hu_eq⟩

/-! ### 5. Corollary 1.6: Full radial classification for all `λ > 0` -/

/-- Radial classification for `0 < λ < 2`: the Liouville-Robin problem admits a unique radial
solution on the closed unit disk, given by `radialBubble (λ / (1 + √(1 + 2λ - λ²)))`. -/
theorem radial_classification_of_pos_lt_two {lam : ℝ} (hlam0 : 0 < lam) (hlam2 : lam < 2) :
    let R := lam / (1 + Real.sqrt (1 + 2 * lam - lam ^ 2))
    IsLiouvilleRobinSol lam (radialBubble R) ∧ IsRadial (radialBubble R) ∧
      ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := by
  intro R
  have hR_pos : 0 < R := div_pos hlam0 (by linarith [Real.sqrt_nonneg (1 + 2 * lam - lam ^ 2)])
  refine ⟨isLiouvilleRobinSol_radialBubble hR_pos
      ((radialParamEq_unique_of_lt_two hlam0 hlam2 hR_pos).mpr rfl),
    isRadial_radialBubble R, fun u hsol hrad ↦ ?_⟩
  obtain ⟨R', hR'_pos, hR'_param, hu_eq⟩ := isRadial_sol_eq_radialBubble hsol hrad
  have hRR' : R' = R := (radialParamEq_unique_of_lt_two hlam0 hlam2 hR'_pos).mp hR'_param
  rwa [← hRR']

/-- Radial classification for `λ = 2`: the Liouville-Robin problem admits a unique radial solution
on the closed unit disk, given by `radialBubble 1`. -/
theorem radial_classification_of_eq_two :
    IsLiouvilleRobinSol 2 (radialBubble 1) ∧ IsRadial (radialBubble 1) ∧
      ∀ u : ℂ → ℝ, IsLiouvilleRobinSol 2 u → IsRadial u →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble 1 z := by
  refine ⟨isLiouvilleRobinSol_radialBubble zero_lt_one (radialParamEq_iff_of_eq_two.mpr rfl),
    isRadial_radialBubble 1, fun u hsol hrad ↦ ?_⟩
  obtain ⟨R, _, hR_param, hu_eq⟩ := isRadial_sol_eq_radialBubble hsol hrad
  rw [radialParamEq_iff_of_eq_two.mp hR_param] at hu_eq
  exact hu_eq

/-- Radial classification for `2 < λ < 1 + √2`: the Liouville-Robin problem admits exactly two
distinct radial solutions on the closed unit disk, given by `radialBubble Rplus` and
`radialBubble Rminus` with `R_± = (1 ± √(1 + 2λ - λ²)) / (λ - 2)`. -/
theorem radial_classification_of_two_lt_lt_one_add_sqrt_two {lam : ℝ}
    (hlam2 : 2 < lam) (hlam_ub : lam < 1 + Real.sqrt 2) :
    let Rplus := (1 + Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2)
    let Rminus := (1 - Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2)
    IsLiouvilleRobinSol lam (radialBubble Rplus) ∧ IsRadial (radialBubble Rplus) ∧
      IsLiouvilleRobinSol lam (radialBubble Rminus) ∧ IsRadial (radialBubble Rminus) ∧
      (∃ z ∈ Metric.closedBall (0 : ℂ) 1, radialBubble Rplus z ≠ radialBubble Rminus z) ∧
      ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble Rplus z) ∨
          (∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble Rminus z) := by
  intro Rplus Rminus
  obtain ⟨hRp_pos, hRm_pos, hne⟩ :=
    radialParamEq_pos_distinct_of_two_lt_lt_one_add_sqrt_two hlam2 hlam_ub
  have hdist : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, radialBubble Rplus z ≠ radialBubble Rminus z := by
    by_contra hall; push Not at hall
    exact hne ((radialBubble_eq_iff_on_closedBall hRp_pos hRm_pos).mp hall)
  refine ⟨isLiouvilleRobinSol_radialBubble hRp_pos
      ((radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two hlam2 hlam_ub).mpr (Or.inl rfl)),
    isRadial_radialBubble Rplus,
    isLiouvilleRobinSol_radialBubble hRm_pos
      ((radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two hlam2 hlam_ub).mpr (Or.inr rfl)),
    isRadial_radialBubble Rminus, hdist, fun u hsol hrad ↦ ?_⟩
  obtain ⟨R, _, hR_param, hu_eq⟩ := isRadial_sol_eq_radialBubble hsol hrad
  rcases (radialParamEq_iff_of_two_lt_lt_one_add_sqrt_two hlam2 hlam_ub).mp hR_param with rfl | rfl
  · exact Or.inl hu_eq
  · exact Or.inr hu_eq

/-- Radial classification for `λ = 1 + √2`: the Liouville-Robin problem admits a unique radial
solution on the closed unit disk, given by `radialBubble (1 + √2)`. -/
theorem radial_classification_of_eq_one_add_sqrt_two :
    let R := 1 + Real.sqrt 2
    IsLiouvilleRobinSol R (radialBubble R) ∧ IsRadial (radialBubble R) ∧
      ∀ u : ℂ → ℝ, IsLiouvilleRobinSol R u → IsRadial u →
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z := by
  intro R
  refine ⟨isLiouvilleRobinSol_radialBubble (by positivity)
      (radialParamEq_iff_of_eq_one_add_sqrt_two.mpr rfl),
    isRadial_radialBubble R, fun u hsol hrad ↦ ?_⟩
  obtain ⟨R', _, hR'_param, hu_eq⟩ := isRadial_sol_eq_radialBubble hsol hrad
  rw [radialParamEq_iff_of_eq_one_add_sqrt_two.mp hR'_param] at hu_eq
  exact hu_eq

/-- Nonexistence of radial solutions for `λ > 1 + √2`: no smooth solution of the Liouville-Robin
problem on the unit disk is radially symmetric. -/
theorem not_isRadial_sol_of_gt_one_add_sqrt_two {lam : ℝ} (hlam : 1 + Real.sqrt 2 < lam)
    (u : ℂ → ℝ) (hsol : IsLiouvilleRobinSol lam u) : ¬ IsRadial u := fun hrad ↦ by
  obtain ⟨R, _, hR_param, _⟩ := isRadial_sol_eq_radialBubble hsol hrad
  exact not_radialParamEq_of_gt_one_add_sqrt_two hlam R hR_param

/-- Complete classification of radial smooth solutions to the Liouville-Robin boundary value
problem on the unit disk across all five regimes of `λ > 0`. -/
theorem radial_classification_all_lambda {lam : ℝ} (hlam : 0 < lam) :
    (lam < 2 →
      let R := lam / (1 + Real.sqrt (1 + 2 * lam - lam ^ 2))
      IsLiouvilleRobinSol lam (radialBubble R) ∧ IsRadial (radialBubble R) ∧
        ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z) ∧
    (lam = 2 →
      IsLiouvilleRobinSol lam (radialBubble 1) ∧ IsRadial (radialBubble 1) ∧
        ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble 1 z) ∧
    (2 < lam → lam < 1 + Real.sqrt 2 →
      let Rplus := (1 + Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2)
      let Rminus := (1 - Real.sqrt (1 + 2 * lam - lam ^ 2)) / (lam - 2)
      IsLiouvilleRobinSol lam (radialBubble Rplus) ∧ IsRadial (radialBubble Rplus) ∧
        IsLiouvilleRobinSol lam (radialBubble Rminus) ∧ IsRadial (radialBubble Rminus) ∧
        (∃ z ∈ Metric.closedBall (0 : ℂ) 1, radialBubble Rplus z ≠ radialBubble Rminus z) ∧
        ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
          (∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble Rplus z) ∨
            (∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble Rminus z)) ∧
    (lam = 1 + Real.sqrt 2 →
      let R := 1 + Real.sqrt 2
      IsLiouvilleRobinSol lam (radialBubble R) ∧ IsRadial (radialBubble R) ∧
        ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → IsRadial u →
          ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z = radialBubble R z) ∧
    (1 + Real.sqrt 2 < lam →
      ∀ u : ℂ → ℝ, IsLiouvilleRobinSol lam u → ¬ IsRadial u) :=
  ⟨fun hlt ↦ radial_classification_of_pos_lt_two hlam hlt,
    fun h2 ↦ h2 ▸ radial_classification_of_eq_two,
    fun hgt hlt ↦ radial_classification_of_two_lt_lt_one_add_sqrt_two hgt hlt,
    fun heq ↦ heq ▸ radial_classification_of_eq_one_add_sqrt_two,
    fun hgt u hsol ↦ not_isRadial_sol_of_gt_one_add_sqrt_two hgt u hsol⟩

end Papers.arxiv_2609_12847

end

end
