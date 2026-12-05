module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2609_12271.QmlLipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.Operations
import Papers.arxiv_2609_12271.LogDetGap
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Cusp Separation, Uniform Convergence, and Classical QML Consistency

Piecewise strict concavity and quantitative cusp separation of the limiting QML objective,
trimmed and untrimmed uniform convergence of the empirical QML objective, and classical QML
breakpoint estimator consistency (`thm:classical_QML_consistency`) under regimewise SLLN `(A2)`,
both for untrimmed minimization when `0 < ε` and for trimmed minimization when `0 ≤ ε` with `(PD)`,
under standard Lean axioms, following Section 3 and Subsection 4.2 of Hubeyb Gurdogan and
Georg Menz, *A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
(`arXiv:2609.12271`).

## Main declarations

- `strictConcaveOn_popQmlObj_left`, `strictConcaveOn_popQmlObj_right`,
  `cusp_separation_popQmlObj`, `popQmlObj_strict_min_at_theta`
- `tendsto_sSup_abs_qmlObj_sub_popQmlObj_trimmedGrid`,
  `tendsto_sSup_abs_qmlObj_zero_sub_popQmlObj_trimmedGrid`,
  `tendsto_sSup_abs_qmlObj_sub_popQmlObj_fullGrid`
- `tendsto_isMinOn_qmlObj_fullGrid`, `tendsto_isMinOn_qmlObj_trimmedGrid`,
  `tendsto_isMinOn_qmlObj_zero_trimmedGrid`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`thm:classical_QML_consistency`, `equ:cusp_separation_J_infty`,
`equ:uniform_convergence_J_n_untrimmed`, `equ:uniform_convergence_J_n`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_12271

/-! ### 1. Strict Concavity and Quantitative Cusp Separation of `J_∞` -/

section CuspSection

private lemma popQmlObj_eq_on_right {q : ℕ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    {θ ε ν : ℝ} (hθ0 : 0 < θ) (hνθ : θ < ν) (hν1 : ν < 1) :
    popQmlObj SigmaLe SigmaGt θ ε ν =
      ν * Real.log ((1 - θ / ν) • (SigmaGt + ε • 1) + (θ / ν) • (SigmaLe + ε • 1)).det +
        (1 - ν) * Real.log (SigmaGt + ε • 1).det := by
  have hnot : ¬ (ν ≤ 0 ∨ 1 ≤ ν) := by push Not; exact ⟨hθ0.trans hνθ, hν1⟩
  simp only [popQmlObj_def, hnot, ite_false,
    show popLeftTarget SigmaLe SigmaGt θ ν + ε • 1 =
      (1 - θ / ν) • (SigmaGt + ε • 1) + (θ / ν) • (SigmaLe + ε • 1) by
      simp only [popLeftTarget_def, not_le_of_gt hνθ, ite_false]
      ext i j; simp; field_simp [(hθ0.trans hνθ).ne']; ring,
    show popRightTarget SigmaLe SigmaGt θ ν + ε • 1 = SigmaGt + ε • 1 by
      simp [popRightTarget_def, not_lt_of_gt hνθ]]

private lemma popQmlObj_eq_on_left {q : ℕ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    {θ ε ν : ℝ} (hν0 : 0 < ν) (hνθ : ν < θ) (hθ1 : θ < 1) :
    popQmlObj SigmaLe SigmaGt θ ε ν =
      (1 - ν) * Real.log ((1 - (1 - θ) / (1 - ν)) • (SigmaLe + ε • 1) +
          ((1 - θ) / (1 - ν)) • (SigmaGt + ε • 1)).det +
        ν * Real.log (SigmaLe + ε • 1).det := by
  have hnot : ¬ (ν ≤ 0 ∨ 1 ≤ ν) := by push Not; exact ⟨hν0, hνθ.trans hθ1⟩
  simp only [popQmlObj_def, hnot, ite_false,
    show popRightTarget SigmaLe SigmaGt θ ν + ε • 1 =
      (1 - (1 - θ) / (1 - ν)) • (SigmaLe + ε • 1) + ((1 - θ) / (1 - ν)) • (SigmaGt + ε • 1) by
      simp only [popRightTarget_def, hνθ, ite_true]
      ext i j; simp; field_simp [(sub_pos.mpr (hνθ.trans hθ1)).ne']; ring,
    show popLeftTarget SigmaLe SigmaGt θ ν + ε • 1 = SigmaLe + ε • 1 by
      simp [popLeftTarget_def, hνθ.le]]
  ring

open scoped MatrixOrder Matrix.Norms.Frobenius in
private lemma strictConcave_right_segment_aux {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef) (hne : A ≠ B)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    StrictConcaveOn ℝ (Set.Ioo θ 1) (fun ν ↦
      ν * Real.log ((1 - θ / ν) • B + (θ / ν) • A).det + (1 - ν) * Real.log B.det) := by
  let g : ℝ → ℝ := fun s ↦ Real.log ((1 - s) • B + s • A).det
  let f : ℝ → ℝ := fun ν ↦ ν * g (θ / ν) + (1 - ν) * Real.log B.det
  have hs_mem : ∀ {ν : ℝ}, ν ∈ Set.Ioo θ 1 → θ / ν ∈ Set.Ioo (0 : ℝ) 1 := fun {ν} hν ↦
    ⟨div_pos hθ.1 (hθ.1.trans hν.1), (div_lt_one (hθ.1.trans hν.1)).mpr hν.1⟩
  have hcont_g : ContinuousOn g (Set.Icc 0 1) := ContinuousOn.log
    (Continuous.comp_continuousOn continuous_id.matrix_det
      ((((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).smul
        (continuousOn_const (c := B))).add (continuousOn_id.smul (continuousOn_const (c := A)))))
    fun s hs ↦ (hB.one_sub_smul_add_smul hA hs).det_pos.ne'
  have hf_cont : ContinuousOn f (Set.Ioo θ 1) := (continuousOn_id.mul (hcont_g.comp
    (continuousOn_const.div continuousOn_id fun ν (hν : ν ∈ Set.Ioo θ 1) ↦
      (hθ.1.trans hν.1).ne') fun ν (hν : ν ∈ Set.Ioo θ 1) ↦
      ⟨(hs_mem hν).1.le, (hs_mem hν).2.le⟩)).add
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul continuousOn_const)
  have hg_d1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g s) s := fun s hs ↦
    (Matrix.hasDerivAt_log_det_segment_at
      (hB.one_sub_smul_add_smul hA ⟨hs.1.le, hs.2.le⟩)).differentiableAt.hasDerivAt
  have hratio_d : ∀ ν ∈ Set.Ioo θ 1, HasDerivAt (fun x : ℝ ↦ θ / x) (-(θ / ν ^ 2)) ν :=
    fun ν hν ↦ ((hasDerivAt_const ν θ).div (hasDerivAt_id ν)
      (hθ.1.trans hν.1).ne').congr_deriv (by simp [neg_div])
  have hf'_eq : Set.EqOn (deriv f)
      (fun ν ↦ g (θ / ν) - (θ / ν) * deriv g (θ / ν) - Real.log B.det) (Set.Ioo θ 1) :=
    fun ν hν ↦ (((((hasDerivAt_id ν).mul ((hg_d1 _ (hs_mem hν)).comp ν (hratio_d ν hν))).add
      (((hasDerivAt_id ν).const_sub 1).mul_const (Real.log B.det))).congr_deriv (by
        dsimp only [Function.comp_apply, id_eq]; field_simp [(hθ.1.trans hν.1).ne']; ring))).deriv
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo θ 1) hf_cont fun ν hν ↦ ?_
  rw [interior_Ioo] at hν; have hs := hs_mem hν
  have hf'_d : HasDerivAt (fun x ↦ g (θ / x) - (θ / x) * deriv g (θ / x) - Real.log B.det)
      (-((θ ^ 2 / ν ^ 3) * ‖CFC.sqrt ((1 - θ / ν) • B + (θ / ν) • A)⁻¹ * (A - B) *
        CFC.sqrt ((1 - θ / ν) • B + (θ / ν) • A)⁻¹‖ ^ 2)) ν :=
    ((((hg_d1 _ hs).comp ν (hratio_d ν hν)).sub ((hratio_d ν hν).mul
      ((hasDerivAt_deriv_log_det_segment hB hA ⟨hs.1.le, hs.2.le⟩).comp ν
        (hratio_d ν hν)))).sub_const (Real.log B.det)).congr_deriv
      (by dsimp only [Function.comp_apply]; field_simp [(hθ.1.trans hν.1).ne']; ring)
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hν)
      fun _ hx ↦ hf'_eq hx), hf'_d.deriv]
  have hX := hB.one_sub_smul_add_smul hA ⟨hs.1.le, hs.2.le⟩
  exact neg_lt_zero.mpr (mul_pos (div_pos (sq_pos_of_pos hθ.1) (pow_pos (hθ.1.trans hν.1) 3))
    (sq_pos_of_pos (lt_of_lt_of_le (mul_pos (inv_pos.mpr (lt_of_lt_of_le hX.minEigenvalue_pos
      hX.isHermitian.minEigenvalue_le_maxEigenvalue)) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (frobenius_norm_inv_sqrt_sandwich_bounds hX (A - B)).1)))

/-- Strict concavity of `popQmlObj SigmaLe SigmaGt θ ε` on `(0, θ)`. -/
theorem strictConcaveOn_popQmlObj_left {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ) :
    StrictConcaveOn ℝ (Set.Ioo 0 θ) (popQmlObj SigmaLe SigmaGt θ ε) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨_, _, hneq, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  obtain ⟨hApd, hBpd⟩ := hasPosDefSecondMoment_regime_posDef hθ hA2 hε hreg
  have h_right := strictConcave_right_segment_aux hBpd hApd
    (fun h ↦ hneq (add_right_cancel h.symm)) (θ := 1 - θ) ⟨sub_pos.mpr hθ.2, by linarith [hθ.1]⟩
  refine ⟨convex_Ioo 0 θ, fun x hx y' hy' hxy a b ha hb hab ↦ ?_⟩
  have h_ineq := h_right.2 (x := 1 - x) (y := 1 - y') ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy'.2], by linarith [hy'.1]⟩ (fun h ↦ hxy (by linarith)) ha hb hab
  have hmem := (convex_Ioo 0 θ) hx hy' ha.le hb.le hab
  simp only [smul_eq_mul] at hmem h_ineq ⊢
  rw [show a * (1 - x) + b * (1 - y') = 1 - (a * x + b * y') by linear_combination hab] at h_ineq
  rw [popQmlObj_eq_on_left hx.1 hx.2 hθ.2, popQmlObj_eq_on_left hy'.1 hy'.2 hθ.2,
    popQmlObj_eq_on_left hmem.1 hmem.2 hθ.2]
  simpa only [sub_sub_cancel] using h_ineq

/-- Strict concavity of `popQmlObj SigmaLe SigmaGt θ ε` on `(θ, 1)`. -/
theorem strictConcaveOn_popQmlObj_right {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ) :
    StrictConcaveOn ℝ (Set.Ioo θ 1) (popQmlObj SigmaLe SigmaGt θ ε) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨_, _, hneq, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  obtain ⟨hApd, hBpd⟩ := hasPosDefSecondMoment_regime_posDef hθ hA2 hε hreg
  have h_right := strictConcave_right_segment_aux hApd hBpd (fun h ↦ hneq (add_right_cancel h)) hθ
  refine ⟨convex_Ioo θ 1, fun x hx y' hy' hxy a b ha hb hab ↦ ?_⟩
  have hmem := (convex_Ioo θ 1) hx hy' ha.le hb.le hab
  have h_ineq := h_right.2 hx hy' hxy ha hb hab
  simp only [smul_eq_mul] at hmem h_ineq ⊢
  rw [popQmlObj_eq_on_right hθ.1 hx.1 hx.2, popQmlObj_eq_on_right hθ.1 hy'.1 hy'.2,
    popQmlObj_eq_on_right hθ.1 hmem.1 hmem.2]
  exact h_ineq

private lemma spectralCeiling_toReal_add_ridge_pos {q : ℕ} [NeZero q]
    {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) : 0 < (spectralCeiling y θ).toReal + ε := by
  have hmε := pos_toReal_floor_add_ridge y hθ hM hε hreg
  have hMc := (hasBoundedSecondMoment_def y θ).mp hM
  have hm_le_M : (spectralFloor y θ).toReal ≤ (spectralCeiling y θ).toReal :=
    EReal.coe_le_coe_iff.mp
      ((ereal_eq_toReal_of_nonneg_lt_top (spectralFloor_nonneg y θ)
          (spectralFloor_lt_top y hθ hMc)) ▸
        (ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc) ▸
        spectralFloor_le_spectralCeiling y hθ)
  linarith

/-- Quantitative cusp separation inequality `equ:cusp_separation_J_infty` on `[0, 1]`. -/
theorem cusp_separation_popQmlObj {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) :
    open scoped Matrix.Norms.Frobenius in
    min θ (1 - θ) / (2 * ((spectralCeiling y θ).toReal + ε) ^ 2) *
        ‖SigmaGt - SigmaLe‖ ^ 2 * |ν - θ| ≤
      popQmlObj SigmaLe SigmaGt θ ε ν - popQmlObj SigmaLe SigmaGt θ ε θ := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  obtain ⟨hApd, hBpd⟩ := hasPosDefSecondMoment_regime_posDef hθ hA2 hε hreg
  have hM := hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2
  have hM_real : (spectralCeiling y θ).toReal =
      max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) := by
    rw [spectralCeiling_eq_of_hasRegimeSLLN y hθ hA2]; rfl
  set Mε := (spectralCeiling y θ).toReal + ε
  have hMε_pos : 0 < Mε := spectralCeiling_toReal_add_ridge_pos hθ hM hε hreg
  have hquad_bound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin q → ℝ,
      z ⬝ᵥ ((1 - s) • (SigmaLe + ε • 1) + s • (SigmaGt + ε • 1)) *ᵥ z ≤ Mε * (z ⬝ᵥ z) := by
    intro s hs z
    have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
    have hmat_le : ∀ {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef),
        Matrix.spectralNorm S ≤ (spectralCeiling y θ).toReal →
        z ⬝ᵥ (S + ε • 1) *ᵥ z ≤ Mε * (z ⬝ᵥ z) := fun {S} hS hSn ↦ by
      open scoped Matrix.Norms.L2Operator in
      have h1 : hS.isHermitian.maxEigenvalue ≤ (spectralCeiling y θ).toReal := by
        rwa [← hS.l2_opNorm_eq_maxEigenvalue, ← Matrix.spectralNorm_eq_l2OpNorm]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      nlinarith [hS.isHermitian.dotProduct_le_maxEigenvalue_mul z]
    have hzA := hmat_le hLe (hM_real ▸ le_max_left _ _)
    have hzB := hmat_le hGt (hM_real ▸ le_max_right _ _)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [sub_nonneg.mpr hs.2.le, hs.1.le]
  open scoped Matrix.Norms.Frobenius in
  have hfinish : ∀ {w t : ℝ}, 0 ≤ w → t ∈ Set.Icc (0 : ℝ) 1 →
      min θ (1 - θ) * |ν - θ| ≤ w * (t * (1 - t)) →
      w * jensenGapLogDet (SigmaLe + ε • 1) (SigmaGt + ε • 1) t =
        popQmlObj SigmaLe SigmaGt θ ε ν - popQmlObj SigmaLe SigmaGt θ ε θ →
      min θ (1 - θ) / (2 * Mε ^ 2) * ‖SigmaGt - SigmaLe‖ ^ 2 * |ν - θ| ≤
        popQmlObj SigmaLe SigmaGt θ ε ν - popQmlObj SigmaLe SigmaGt θ ε θ :=
    fun {w t} hw0 ht hcoef hident ↦ by
      have hgap := jensenGapLogDet_ge hApd hBpd ht hMε_pos hquad_bound
      rw [add_sub_add_right_eq_sub, norm_sub_rev] at hgap; rw [← hident]
      calc min θ (1 - θ) / (2 * Mε ^ 2) * ‖SigmaGt - SigmaLe‖ ^ 2 * |ν - θ|
          = (min θ (1 - θ) * |ν - θ|) / (2 * Mε ^ 2) * ‖SigmaGt - SigmaLe‖ ^ 2 := by ring
        _ ≤ (w * (t * (1 - t))) / (2 * Mε ^ 2) * ‖SigmaGt - SigmaLe‖ ^ 2 := by gcongr
        _ = w * (t * (1 - t) / (2 * Mε ^ 2) * ‖SigmaGt - SigmaLe‖ ^ 2) := by ring
        _ ≤ w * jensenGapLogDet (SigmaLe + ε • 1) (SigmaGt + ε • 1) t :=
            mul_le_mul_of_nonneg_left hgap hw0
  rcases lt_trichotomy ν θ with hlt | rfl | hgt
  · have h1ν : 0 < 1 - ν := sub_pos.mpr (hlt.trans hθ.2)
    have hcoef : 1 - (1 - θ) / (1 - ν) = (θ - ν) / (1 - ν) := by field_simp [h1ν.ne']; ring
    refine hfinish h1ν.le
      ⟨(div_pos (sub_pos.mpr hθ.2) h1ν).le, (div_le_one h1ν).mpr (by linarith : 1 - θ ≤ 1 - ν)⟩
      ?_ ?_
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, show (1 - ν) * (((1 - θ) / (1 - ν)) *
          (1 - (1 - θ) / (1 - ν))) = (1 - θ) * (θ - ν) / (1 - ν) by field_simp [h1ν.ne']; ring]
      refine (le_div_iff₀ h1ν).mpr ?_
      have h1 : 0 ≤ θ - ν := sub_nonneg.mpr hlt.le
      have h2 : 1 - ν ≤ 1 := by linarith [hν.1]
      calc min θ (1 - θ) * (θ - ν) * (1 - ν)
          ≤ (1 - θ) * (θ - ν) * (1 - ν) := by gcongr; exact min_le_right _ _
        _ ≤ (1 - θ) * (θ - ν) * 1 := by gcongr; exact mul_nonneg (by linarith [hθ.2]) h1
        _ = (1 - θ) * (θ - ν) := mul_one _
    · rw [popQmlObj_theta SigmaLe SigmaGt hθ ε, jensenGapLogDet_def, hcoef]
      rcases eq_or_lt_of_le hν.1 with rfl | hν0
      · rw [show ((θ - 0) / (1 - 0)) • (SigmaLe + ε • 1) + ((1 - θ) / (1 - 0)) • (SigmaGt + ε • 1) =
          θ • SigmaLe + (1 - θ) • SigmaGt + ε • 1 by ext i j; simp; ring, popQmlObj_zero]; ring
      · rw [popQmlObj_eq_on_left hν0 hlt hθ.2, hcoef]; field_simp [h1ν.ne']; ring
  · simp
  · have hν0 : 0 < ν := hθ.1.trans hgt
    have hcoef : 1 - (ν - θ) / ν = θ / ν := by field_simp [hν0.ne']; ring
    refine hfinish hν0.le
      ⟨(div_pos (sub_pos.mpr hgt) hν0).le, (div_le_one hν0).mpr (by linarith [hθ.1])⟩ ?_ ?_
    · rw [abs_of_pos (sub_pos.mpr hgt), show ν * (((ν - θ) / ν) * (1 - (ν - θ) / ν)) =
          θ * (ν - θ) / ν by field_simp [hν0.ne']; ring]
      refine (le_div_iff₀ hν0).mpr ?_
      have h1 : 0 ≤ ν - θ := sub_nonneg.mpr hgt.le
      have h2 : ν ≤ 1 := hν.2
      calc min θ (1 - θ) * (ν - θ) * ν
          ≤ θ * (ν - θ) * ν := by gcongr; exact min_le_left _ _
        _ ≤ θ * (ν - θ) * 1 := by gcongr; exact mul_nonneg hθ.1.le h1
        _ = θ * (ν - θ) := mul_one _
    · rw [popQmlObj_theta SigmaLe SigmaGt hθ ε, jensenGapLogDet_def, hcoef]
      rcases eq_or_lt_of_le hν.2 with rfl | hν1
      · rw [show (θ / 1) • (SigmaLe + ε • 1) + ((1 - θ) / 1) • (SigmaGt + ε • 1) =
          θ • SigmaLe + (1 - θ) • SigmaGt + ε • 1 by ext i j; simp; ring, popQmlObj_one]; ring
      · rw [popQmlObj_eq_on_right hθ.1 hgt hν1, show (1 - θ / ν) • (SigmaGt + ε • 1) +
          (θ / ν) • (SigmaLe + ε • 1) = (θ / ν) • (SigmaLe + ε • 1) +
          ((ν - θ) / ν) • (SigmaGt + ε • 1) by ext i j; simp; field_simp [hν0.ne']; ring]
        field_simp [hν0.ne']; ring

/-- Strict uniqueness of the global minimizer `θ` of `popQmlObj` on `[0, 1]`. -/
theorem popQmlObj_strict_min_at_theta {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) (hne : ν ≠ θ) :
    popQmlObj SigmaLe SigmaGt θ ε θ < popQmlObj SigmaLe SigmaGt θ ε ν := by
  have hq : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨_, _, hSig_ne, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have hMε_pos := spectralCeiling_toReal_add_ridge_pos hθ
    (hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2) hε hreg
  open scoped Matrix.Norms.Frobenius in
  have hpos : 0 < min θ (1 - θ) / (2 * ((spectralCeiling y θ).toReal + ε) ^ 2) *
      ‖SigmaGt - SigmaLe‖ ^ 2 * |ν - θ| :=
    mul_pos (mul_pos (div_pos (lt_min hθ.1 (sub_pos.mpr hθ.2)) (mul_pos two_pos
      (sq_pos_of_pos hMε_pos))) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hSig_ne.symm))))
      (abs_pos.mpr (sub_ne_zero.mpr hne))
  linarith [cusp_separation_popQmlObj hθ hA2 hε hreg hν]

end CuspSection

/-! ### 2. Uniform Convergence of `J_n` to `J_∞` -/

section UniformConvergenceSection

private lemma tendsto_empSecondMoment_union {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1)
    {A B : Matrix (Fin q) (Fin q) ℝ}
    (h1 : Filter.Tendsto (fun n ↦ empSecondMoment y n a b) Filter.atTop (nhds A))
    (h2 : Filter.Tendsto (fun n ↦ empSecondMoment y n b c) Filter.atTop (nhds B)) :
    Filter.Tendsto (fun n ↦ empSecondMoment y n a c) Filter.atTop
      (nhds (((b - a) / (c - a)) • A + ((c - b) / (c - a)) • B)) := by
  have hcL := tendsto_card_macroBlock_div ha hab.le (hbc.le.trans hc)
  have hcR := tendsto_card_macroBlock_div (ha.trans hab.le) hbc.le hc
  have hden : Filter.Tendsto (fun n ↦ (((macroBlock n a b).card : ℝ) +
      (macroBlock n b c).card) / n) Filter.atTop (nhds (c - a)) := by
    simpa only [add_div, show (b - a) + (c - b) = c - a by ring] using hcL.add hcR
  have hrat : ∀ {f : ℕ → ℝ} {L : ℝ}, Filter.Tendsto (fun n ↦ f n / n) Filter.atTop (nhds L) →
      Filter.Tendsto (fun n ↦ f n / (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card))
        Filter.atTop (nhds (L / (c - a))) := fun {f L} hf ↦
    (hf.div hden (sub_pos.mpr (hab.trans hbc)).ne').congr' (Filter.eventually_atTop.mpr ⟨1,
      fun n hn ↦ by
        simp [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]⟩)
  refine ((hrat hcL |>.smul h1).add (hrat hcR |>.smul h2)).congr' ?_
  filter_upwards [macroBlock_nonempty_eventually ha hab (hbc.le.trans hc),
    macroBlock_nonempty_eventually (ha.trans hab.le) hbc hc] with n hnL hnR
  exact (empSecondMoment_union y n hab.le hbc.le hnL hnR).symm

private lemma tendsto_empSecondMoment_zero_one {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : Filter.Tendsto (fun n ↦ empSecondMoment y n 0 1)
      Filter.atTop (nhds (θ • SigmaLe + (1 - θ) • SigmaGt)) := by
  obtain ⟨_, _, _, hL, hR⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  simpa using tendsto_empSecondMoment_union le_rfl hθ.1 hθ.2 le_rfl
    (hL 0 θ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩))
    (hR θ 1 (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩))

private lemma tendsto_empSecondMoment_left_pop {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ ν : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hν : ν ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n ↦ empSecondMoment y n 0 ν) Filter.atTop
      (nhds (popLeftTarget SigmaLe SigmaGt θ ν)) := by
  obtain ⟨_, _, _, hL, hR⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  rw [popLeftTarget_def]; by_cases hνθ : ν ≤ θ <;> simp only [hνθ, ↓reduceIte]
  · exact hL 0 ν (inLeftRegime_iff.mpr ⟨le_rfl, hν.1, hνθ⟩)
  · simpa using tendsto_empSecondMoment_union le_rfl hθ.1 (lt_of_not_ge hνθ) hν.2.le
      (hL 0 θ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩))
      (hR θ ν (inRightRegime_iff.mpr ⟨le_rfl, lt_of_not_ge hνθ, hν.2.le⟩))

private lemma tendsto_empSecondMoment_right_pop {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ ν : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hν : ν ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n ↦ empSecondMoment y n ν 1) Filter.atTop
      (nhds (popRightTarget SigmaLe SigmaGt θ ν)) := by
  obtain ⟨_, _, _, hL, hR⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  rw [popRightTarget_def]; by_cases hνθ : ν < θ <;> simp only [hνθ, ↓reduceIte]
  · simpa using tendsto_empSecondMoment_union hν.1.le hνθ hθ.2 le_rfl
      (hL ν θ (inLeftRegime_iff.mpr ⟨hν.1.le, hνθ, le_rfl⟩))
      (hR θ 1 (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩))
  · exact hR ν 1 (inRightRegime_iff.mpr ⟨le_of_not_gt hνθ, hν.2, le_rfl⟩)

private lemma tendsto_qmlObj_popQmlObj {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ ε : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    {ν : ℝ} (hν : ν ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n ↦ qmlObj y ε n ν) Filter.atTop
      (nhds (popQmlObj SigmaLe SigmaGt θ ε ν)) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨hmε, hm_eq, _⟩ := regime_ridge_floor_pos_and_spec hθ hA2 hε hreg
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have htL : Filter.Tendsto (fun n ↦ Real.log (empSecondMoment y n 0 ν + ε • 1).det)
      Filter.atTop (nhds (Real.log (popLeftTarget SigmaLe SigmaGt θ ν + ε • 1).det)) :=
    (Real.continuousAt_log (det_add_ridge_ne_zero_of_minEigenvalue hmε
      (popLeftTarget_posSemidef hLe hGt hθ) (hm_eq.symm ▸ popLeftTarget_minEigenvalue_ge hLe hGt hθ)
      )).tendsto.comp (continuous_id.matrix_det.continuousAt.tendsto.comp
        ((tendsto_empSecondMoment_left_pop hθ hA2 hν).add tendsto_const_nhds))
  have htR : Filter.Tendsto (fun n ↦ Real.log (empSecondMoment y n ν 1 + ε • 1).det)
      Filter.atTop (nhds (Real.log (popRightTarget SigmaLe SigmaGt θ ν + ε • 1).det)) :=
    (Real.continuousAt_log (det_add_ridge_ne_zero_of_minEigenvalue hmε
      (popRightTarget_posSemidef hLe hGt hθ)
      (hm_eq.symm ▸ popRightTarget_minEigenvalue_ge hLe hGt hθ))).tendsto.comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp
        ((tendsto_empSecondMoment_right_pop hθ hA2 hν).add tendsto_const_nhds))
  have hnot : ¬ (ν ≤ 0 ∨ 1 ≤ ν) := by push Not; exact hν
  simpa only [qmlObj_def, popQmlObj_def, hnot, ite_false] using
    ((tendsto_const_nhds (x := ν)).mul htL).add ((tendsto_const_nhds (x := 1 - ν)).mul htR)

private lemma csSup_image_abs_sub_nonneg {f g : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (hne : S.Nonempty) : 0 ≤ sSup ((fun ν ↦ |f ν - g ν|) '' S) :=
  let ⟨ν₀, hν₀⟩ := hne; (abs_nonneg _).trans (le_csSup (hS.image _).bddAbove ⟨ν₀, hν₀, rfl⟩)

/-- Uniform convergence on the trimmed grid `trimmedGrid n δ` (`equ:uniform_convergence_J_n`),
for any `0 ≤ ε` with `0 < ε ∨ HasPosDefSecondMoment y θ`. -/
theorem tendsto_sSup_abs_qmlObj_sub_popQmlObj_trimmedGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε δ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    Filter.Tendsto (fun n ↦ sSup ((fun ν ↦
        |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' trimmedGrid n δ))
      Filter.atTop (nhds 0) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  have hM := hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2
  have hW : withinSeparation y θ < ⊤ :=
    withinSeparation_eq_zero_of_hasRegimeSLLN y hθ hA2 ▸ EReal.zero_lt_top
  set C := qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
    (withinSeparation y θ).toReal
  have hC0 : 0 ≤ C := qmlLipschitzConst_nonneg (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ))
    (EReal.toReal_nonneg (withinSeparation_nonneg y hθ))
    (regime_ridge_floor_pos_and_spec hθ hA2 hε hreg).1
  set R : ℕ → ℝ := fun n ↦ sSup {r : ℝ | ∃ ν₁ ∈ Set.Icc δ (1 - δ),
    ∃ ν₂ ∈ Set.Icc δ (1 - δ), r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|}
  rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 - 2 * δ) * (2 * C + 1) / (γ / 4))
  have hK1 : 1 ≤ K := Nat.succ_le_of_lt (by
    exact_mod_cast (div_pos (mul_pos (by linarith [hδ.2]) (by linarith)) (by linarith)).trans hK)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  set η := (1 - 2 * δ) / (K : ℝ)
  have hη_pos : 0 < η := div_pos (by linarith [hδ.2]) hK_pos
  have h2Cη : 2 * C * η < γ / 4 := by
    have h2 : (1 - 2 * δ) * (2 * C + 1) < (K : ℝ) * (γ / 4) := (div_lt_iff₀ (by linarith)).mp hK
    calc 2 * C * η = (1 - 2 * δ) * (2 * C) / (K : ℝ) := by dsimp [η]; ring
      _ < γ / 4 := by rw [div_lt_iff₀ hK_pos]; nlinarith [show 0 < 1 - 2 * δ by linarith [hδ.2]]
  let gridFin : Finset ℝ := (Finset.range (K + 1)).image (fun j : ℕ ↦ δ + (j : ℝ) * η)
  have hgrid_mem : ∀ μ ∈ gridFin, μ ∈ Set.Icc δ (1 - δ) := fun μ hμ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hμ
    have hjK : (j : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlen : (j : ℝ) * η ≤ 1 - 2 * δ :=
      (show (j : ℝ) * η = (j : ℝ) / K * (1 - 2 * δ) by dsimp [η]; ring).trans_le
        (mul_le_of_le_one_left (by linarith [hδ.2]) ((div_le_one hK_pos).mpr hjK))
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hη_pos.le], by linarith⟩
  have hgrid_ev : ∀ᶠ n in Filter.atTop, ∀ μ ∈ gridFin,
      |qmlObj y ε n μ - popQmlObj SigmaLe SigmaGt θ ε μ| < γ / 4 :=
    Filter.eventually_all_finset gridFin |>.mpr fun μ hμ ↦ by
      have hm := hgrid_mem μ hμ
      exact (by simpa using ((tendsto_qmlObj_popQmlObj hθ hA2 hε hreg
        ⟨hδ.1.trans_le hm.1, hm.2.trans_lt (by linarith [hδ.1])⟩).sub
        (tendsto_const_nhds (x := popQmlObj SigmaLe SigmaGt θ ε μ))).abs :
        Filter.Tendsto (fun n ↦ |qmlObj y ε n μ - popQmlObj SigmaLe SigmaGt θ ε μ|)
          Filter.atTop (nhds 0)).eventually (gt_mem_nhds (by linarith))
  have hR_ev := (tendsto_sSup_lipschitzDefect_zero y hθ hM hW hε hreg hδ).eventually
    (gt_mem_nhds (by linarith : (0 : ℝ) < γ / 4))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (trimmedGrid_nonempty_eventually hδ.2 |>.and (hgrid_ev.and hR_ev))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hne_g, hpt_n, hR_n⟩ := hN n hn
  have htg_fin : (trimmedGrid n δ).Finite :=
    (fullGrid_finite n).subset (by rw [trimmedGrid_def]; exact Set.inter_subset_left)
  have hsup_le : sSup ((fun ν ↦
      |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' trimmedGrid n δ) ≤ 3 * γ / 4 := by
    refine csSup_le (Set.Nonempty.image _ hne_g) ?_; rintro _ ⟨ν, hν, rfl⟩
    have hν_Icc : ν ∈ Set.Icc δ (1 - δ) := (trimmedGrid_def n δ ▸ hν).2
    let j := min K (Nat.floor ((ν - δ) / η))
    have hμ_in : δ + (j : ℝ) * η ∈ gridFin :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)), rfl⟩
    set μ := δ + (j : ℝ) * η
    have hdist : |ν - μ| ≤ η := by
      have hdiv_le : (ν - δ) / η ≤ K := by
        rw [div_le_iff₀ hη_pos, show (K : ℝ) * η = 1 - 2 * δ by dsimp [η]; field_simp [hK_pos.ne']]
        linarith [hν_Icc.2]
      have hj_eq : j = Nat.floor ((ν - δ) / η) :=
        min_eq_right (Nat.floor_le_of_le (by exact_mod_cast hdiv_le))
      have hm1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hν_Icc.1) hη_pos.le)) hη_pos.le
      have hm2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((ν - δ) / η)) hη_pos
      rw [div_mul_cancel₀ _ hη_pos.ne'] at hm1 hm2
      rw [abs_le]; constructor <;> dsimp [μ] <;> rw [hj_eq] <;> linarith
    have hdef : |qmlObj y ε n ν - qmlObj y ε n μ| - C * |μ - ν| ≤ R n :=
      le_csSup (bddAbove_lipschitzDefectSet y hδ.1.le hδ.2.le n)
        ⟨ν, hν_Icc, μ, hgrid_mem μ hμ_in, rfl⟩
    have hinf := abs_popQmlObj_sub_le hθ hA2 hε hreg
      ⟨hδ.1.le.trans (hgrid_mem μ hμ_in).1, (hgrid_mem μ hμ_in).2.trans (by linarith [hδ.1])⟩
      ⟨hδ.1.le.trans hν_Icc.1, hν_Icc.2.trans (by linarith [hδ.1])⟩
    have h1 := abs_sub_le (qmlObj y ε n ν) (qmlObj y ε n μ) (popQmlObj SigmaLe SigmaGt θ ε ν)
    have h2 := abs_sub_le (qmlObj y ε n μ) (popQmlObj SigmaLe SigmaGt θ ε μ)
      (popQmlObj SigmaLe SigmaGt θ ε ν)
    have hC_mul := mul_le_mul_of_nonneg_left hdist hC0
    have hpt_μ := hpt_n μ hμ_in; rw [abs_sub_comm μ ν] at hdef; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (csSup_image_abs_sub_nonneg htg_fin hne_g)]; linarith

/-- Trimmed uniform convergence at `ε = 0` under `(A2)` and `(PD)` (`equ:uniform_convergence_J_n`).
-/
theorem tendsto_sSup_abs_qmlObj_zero_sub_popQmlObj_trimmedGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ δ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt)
    (hPD : have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    Filter.Tendsto (fun n ↦ sSup ((fun ν ↦
        |qmlObj y 0 n ν - popQmlObj SigmaLe SigmaGt θ 0 ν|) '' trimmedGrid n δ))
      Filter.atTop (nhds 0) :=
  tendsto_sSup_abs_qmlObj_sub_popQmlObj_trimmedGrid y hθ hA2 le_rfl (Or.inr hPD) hδ

private lemma spectralNorm_sum_vecMulVec_le {q n : ℕ} (z : Fin n → Fin q → ℝ)
    (F : Finset (Fin n)) : Matrix.spectralNorm (∑ t ∈ F, Matrix.vecMulVec (z t) (z t)) ≤
      ∑ t ∈ F, ‖WithLp.toLp 2 (z t)‖ ^ 2 := by
  have htri : ∀ (S : Finset (Fin n)), Matrix.spectralNorm (∑ t ∈ S, Matrix.vecMulVec (z t) (z t)) ≤
      ∑ t ∈ S, Matrix.spectralNorm (Matrix.vecMulVec (z t) (z t)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [Matrix.spectralNorm_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add le_rfl ih)
  refine (htri F).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  open scoped Matrix.Norms.Frobenius in
  refine (Matrix.spectralNorm_le_frobenius_norm _).trans_eq ?_
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (sq_nonneg ‖WithLp.toLp 2 (z t)‖)]
  congr 1; simp only [Matrix.vecMulVec_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    Real.rpow_two, sq_abs]
  calc ∑ i : Fin q, ∑ j : Fin q, (z t i * z t j) ^ 2
      = (∑ i : Fin q, z t i ^ 2) * (∑ j : Fin q, z t j ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [← Real.rpow_natCast, Nat.cast_ofNat, Real.rpow_two, sq]

private lemma tendsto_abs_log_det_sub_of_psd {q : ℕ} [NeZero q] {ε : ℝ} (hε : 0 < ε)
    {A B : ℕ → Matrix (Fin q) (Fin q) ℝ} (hA : ∀ n, (A n).PosSemidef)
    (hB : ∀ᶠ n in Filter.atTop, (B n).PosSemidef)
    (hd : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (A n - B n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ |Real.log (A n + ε • 1).det - Real.log (B n + ε • 1).det|)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa using hd.const_mul ((q : ℝ) / ε))
  filter_upwards [hB] with n hBn
  simpa [div_eq_mul_inv, add_sub_add_right_eq_sub] using abs_log_det_sub_le_spectralNorm
    (Matrix.PosDef.posSemidef_add (hA n) (Matrix.PosDef.one.smul hε))
    (Matrix.PosDef.posSemidef_add hBn (Matrix.PosDef.one.smul hε))
    (spectralNorm_inv_segment_le_of_minEigenvalue (hA n) hBn hε
      (by linarith [(hA n).isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp (hA n)])
      (by linarith [hBn.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hBn]))

private lemma fullGrid_block_cards {n k : ℕ} {ν : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (hν : ν = (k : ℝ) / (n : ℝ)) : (macroBlock n 0 ν).Nonempty ∧ (macroBlock n ν 1).Nonempty ∧
      ((macroBlock n 0 ν).card : ℝ) = n * ν ∧ ((macroBlock n ν 1).card : ℝ) = n * (1 - ν) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn : k ≤ n := by omega
  have hfl : Nat.floor (ν * n) = k := by rw [hν, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast]
  refine ⟨⟨⟨0, by omega⟩, (mem_macroBlock_iff n 0 ν _).mpr ?_⟩,
    ⟨⟨k, by omega⟩, (mem_macroBlock_iff n ν 1 _).mpr ?_⟩, ?_, ?_⟩
  · rw [zero_mul, Nat.floor_zero, hfl]; exact ⟨le_rfl, hk1⟩
  · rw [one_mul, Nat.floor_natCast, hfl]; exact ⟨le_rfl, by omega⟩
  · rw [card_macroBlock (by rw [hν]; exact div_le_one_of_le₀ (by exact_mod_cast hkn) hn_pos.le),
      zero_mul, Nat.floor_zero, Nat.sub_zero, hfl, hν, mul_div_cancel₀ _ hn_pos.ne']
  · rw [card_macroBlock le_rfl, one_mul, Nat.floor_natCast, hfl, Nat.cast_sub hkn, hν]
    field_simp [hn_pos.ne']

private lemma tendsto_spectralNorm_tri_zero {q : ℕ} {A B C D : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hAB : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (A n - B n)) Filter.atTop (nhds 0))
    (hBC : Filter.Tendsto (fun n ↦ B n - C n) Filter.atTop (nhds 0))
    (hCD : Filter.Tendsto (fun n ↦ C n - D n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ Matrix.spectralNorm (A n - D n)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (A n - B n) +
      Matrix.spectralNorm (B n - C n) + Matrix.spectralNorm (C n - D n))
      Filter.atTop (nhds 0) := by
    rw [← add_zero (0 : ℝ), ← add_zero (0 : ℝ)]
    exact (hAB.add (by simpa using tendsto_spectralNorm_of_tendsto hBC)).add
      (by simpa using tendsto_spectralNorm_of_tendsto hCD)
  refine squeeze_zero (fun _ ↦ Matrix.spectralNorm_nonneg _) (fun n ↦ ?_) h0
  rw [show A n - D n = (A n - B n) + (B n - C n) + (C n - D n) by abel]
  exact (Matrix.spectralNorm_add_le ((A n - B n) + (B n - C n)) (C n - D n)).trans
    (add_le_add (Matrix.spectralNorm_add_le (A n - B n) (B n - C n)) le_rfl)

private lemma spectralNorm_sub_of_convex_decomp {q : ℕ}
    {E E₀ S : Matrix (Fin q) (Fin q) ℝ} {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hdecomp : E = w • E₀ + S) : Matrix.spectralNorm (E₀ - E) ≤
      ((1 - w) / w) * Matrix.spectralNorm E + w⁻¹ * Matrix.spectralNorm S := by
  have hE₀ : E₀ = w⁻¹ • (E - S) := by
    rw [show E - S = w • E₀ by rw [hdecomp]; abel, smul_smul, inv_mul_cancel₀ hw0.ne', one_smul]
  rw [show E₀ - E = ((1 - w) / w) • E - w⁻¹ • S by
    rw [hE₀]; ext i j; simp; field_simp [hw0.ne']; ring]
  refine (Matrix.spectralNorm_sub_le _ _).trans ?_
  rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hw1) hw0.le), abs_of_nonneg (inv_nonneg.mpr hw0.le)]

private lemma empSecondMoment_sub_zero_one_norm_le {q n k : ℕ}
    (y : ∀ m : ℕ, Fin m → Fin q → ℝ) {ν : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (hν : ν = (k : ℝ) / (n : ℝ)) :
    Matrix.spectralNorm (empSecondMoment y n ν 1 - empSecondMoment y n 0 1) ≤
      (ν / (1 - ν)) * Matrix.spectralNorm (empSecondMoment y n 0 1) +
        (1 / (1 - ν)) * boundaryEnergy y n (min n (Nat.floor (ν * n))) 0 ∧
    Matrix.spectralNorm (empSecondMoment y n 0 ν - empSecondMoment y n 0 1) ≤
      ((1 - ν) / ν) * Matrix.spectralNorm (empSecondMoment y n 0 1) +
        (1 / ν) * boundaryEnergy y n 0 (n - min n (Nat.floor (ν * n))) := by
  have hfg : ν ∈ fullGrid n := by rw [fullGrid_def]; exact ⟨k, hk1, hk2, hν⟩
  have hIoo := fullGrid_subset_Ioo n hfg
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hIoo.2
  obtain ⟨hL_ne, hR_ne, hcL_eq, hcR_eq⟩ := fullGrid_block_cards hk1 hk2 hν
  have hmin_eq : min n (Nat.floor (ν * n)) = k := by
    rw [hν, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast, min_eq_right (by omega)]
  have hunion := empSecondMoment_union y n hIoo.1.le hIoo.2.le hL_ne hR_ne
  rw [hcL_eq, hcR_eq, show n * ν + n * (1 - ν) = n by ring] at hunion
  set SL := ∑ t ∈ macroBlock n 0 ν, Matrix.vecMulVec (y n t) (y n t)
  set SR := ∑ t ∈ macroBlock n ν 1, Matrix.vecMulVec (y n t) (y n t)
  have h01_L : empSecondMoment y n 0 1 = (1 - ν) • empSecondMoment y n ν 1 + (n : ℝ)⁻¹ • SL := by
    rw [hunion, empSecondMoment_eq_inv_card_smul_sum y n 0 ν, hcL_eq, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn_pos.ne', hIoo.1.ne']; ring
  have h01_R : empSecondMoment y n 0 1 = ν • empSecondMoment y n 0 ν + (n : ℝ)⁻¹ • SR := by
    rw [hunion, empSecondMoment_eq_inv_card_smul_sum y n ν 1, hcR_eq, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hn_pos.ne', h1ν_pos.ne']; ring
  constructor
  · have hSL : Matrix.spectralNorm ((n : ℝ)⁻¹ • SL) ≤
        boundaryEnergy y n (min n (Nat.floor (ν * n))) 0 := by
      rw [Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), boundaryEnergy_def,
        hmin_eq, show Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < k) = macroBlock n 0 ν by
          ext t; simp [hν, div_mul_cancel₀ _ hn_pos.ne'],
        show Finset.univ.filter (fun t : Fin n ↦ n - 0 ≤ (t : ℕ)) = ∅ by
          ext t; simp [Nat.not_le_of_lt t.2], Finset.sum_empty, add_zero]
      exact mul_le_mul_of_nonneg_left (spectralNorm_sum_vecMulVec_le (y n) _)
        (inv_nonneg.mpr hn_pos.le)
    simpa [one_div, sub_sub_cancel] using (spectralNorm_sub_of_convex_decomp h1ν_pos
      (by linarith [hIoo.1]) h01_L).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hSL (inv_nonneg.mpr h1ν_pos.le)))
  · have hSR : Matrix.spectralNorm ((n : ℝ)⁻¹ • SR) ≤
        boundaryEnergy y n 0 (n - min n (Nat.floor (ν * n))) := by
      rw [Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), boundaryEnergy_def,
        hmin_eq, show Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < 0) = ∅ by ext t; simp,
        show Finset.univ.filter (fun t : Fin n ↦ n - (n - k) ≤ (t : ℕ)) = macroBlock n ν 1 by
          ext t; simp [show n - (n - k) = k by omega, hν, div_mul_cancel₀ _ hn_pos.ne', t.2],
        Finset.sum_empty, zero_add]
      exact mul_le_mul_of_nonneg_left (spectralNorm_sum_vecMulVec_le (y n) _)
        (inv_nonneg.mpr hn_pos.le)
    simpa [one_div] using (spectralNorm_sub_of_convex_decomp hIoo.1 hIoo.2.le h01_R).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSR (inv_nonneg.mpr hIoo.1.le)))

private lemma convex_combo_sub_abs_le {w a₁ a₂ b₁ b₂ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    |w * a₁ + (1 - w) * b₁ - (w * a₂ + (1 - w) * b₂)| ≤ w * |a₁| + w * |a₂| + |b₁ - b₂| := by
  have htri : |w * a₁ + (1 - w) * b₁ - (w * a₂ + (1 - w) * b₂)| ≤
      w * |a₁| + w * |a₂| + (1 - w) * |b₁ - b₂| := by
    rw [show w * a₁ + (1 - w) * b₁ - (w * a₂ + (1 - w) * b₂) =
      (w * a₁ - w * a₂) + (1 - w) * (b₁ - b₂) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq
      (by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw0, abs_of_pos (sub_pos.mpr hw1)])
  linarith [mul_le_of_le_one_left (abs_nonneg (b₁ - b₂)) (by linarith : 1 - w ≤ 1)]

private lemma tendsto_abs_log_det_edge_diff {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε)
    {E T : ℕ → Matrix (Fin q) (Fin q) ℝ} (hE : ∀ n, (E n).PosSemidef)
    (hT : ∀ᶠ n in Filter.atTop, (T n).PosSemidef)
    (hEmp : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (E n - empSecondMoment y n 0 1))
      Filter.atTop (nhds 0))
    (hPop : Filter.Tendsto T Filter.atTop (nhds (θ • SigmaLe + (1 - θ) • SigmaGt))) :
    Filter.Tendsto (fun n ↦ |Real.log (E n + ε • 1).det - Real.log (T n + ε • 1).det|)
      Filter.atTop (nhds 0) :=
  let _ : NeZero q := neZero_of_hasRegimeSLLN hA2
  tendsto_abs_log_det_sub_of_psd hε hE hT (tendsto_spectralNorm_tri_zero
    (C := fun _ ↦ θ • SigmaLe + (1 - θ) • SigmaGt) hEmp
    (by simpa using ((tendsto_empSecondMoment_zero_one hθ hA2).sub
      (tendsto_const_nhds (x := θ • SigmaLe + (1 - θ) • SigmaGt))))
    (by simpa using ((tendsto_const_nhds (x := θ • SigmaLe + (1 - θ) • SigmaGt)).sub hPop)))

private lemma tendsto_emp_sub_zero_one_of_be {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) {E : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {w d be : ℕ → ℝ} (hw : Filter.Tendsto w Filter.atTop (nhds 0))
    (hd : Filter.Tendsto d Filter.atTop (nhds 1)) (hbe : Filter.Tendsto be Filter.atTop (nhds 0))
    (hub : ∀ᶠ n in Filter.atTop, Matrix.spectralNorm (E n - empSecondMoment y n 0 1) ≤
      (w n / d n) * Matrix.spectralNorm (empSecondMoment y n 0 1) + (1 / d n) * be n) :
    Filter.Tendsto (fun n ↦ Matrix.spectralNorm (E n - empSecondMoment y n 0 1))
      Filter.atTop (nhds 0) :=
  squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Matrix.spectralNorm_nonneg _) hub
    (by simpa using (Filter.Tendsto.add
      ((hw.div hd one_ne_zero).mul
        (tendsto_spectralNorm_of_tendsto (tendsto_empSecondMoment_zero_one hθ hA2)))
      (((tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero).mul hbe)))

private lemma tendsto_abs_qmlObj_sub_popQmlObj_seq_zero {q : ℕ}
    {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ |qmlObj y ε n (ν n) - popQmlObj SigmaLe SigmaGt θ ε (ν n)|)
      Filter.atTop (nhds 0) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  have hM := hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2
  have hW : withinSeparation y θ < ⊤ :=
    withinSeparation_eq_zero_of_hasRegimeSLLN y hθ hA2 ▸ EReal.zero_lt_top
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have hν_lt_θ : ∀ᶠ n in Filter.atTop, 0 < ν n ∧ ν n < θ :=
    (hgrid.mono fun n hn ↦ (fullGrid_subset_Ioo n hn).1).and (hν.eventually (gt_mem_nhds hθ.1))
  have hL_pop : Filter.Tendsto (fun n ↦
      ν n * |Real.log (popLeftTarget SigmaLe SigmaGt θ (ν n) + ε • 1).det|)
      Filter.atTop (nhds 0) :=
    (by simpa using hν.mul_const |Real.log (SigmaLe + ε • 1).det| : Filter.Tendsto (fun n ↦
      ν n * |Real.log (SigmaLe + ε • 1).det|) Filter.atTop (nhds 0)).congr'
      (by filter_upwards [hν_lt_θ] with n hn; simp [popLeftTarget_def, hn.2.le])
  have h1ν : Filter.Tendsto (fun n ↦ 1 - ν n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hν
  have hbe := tendsto_boundaryEnergy_sequential y hθ hM hW
    (k := fun n ↦ min n (Nat.floor (ν n * n))) (l := fun _ ↦ 0)
    (fun n ↦ min_le_left _ _) (fun _ ↦ Nat.zero_le _) (hν.congr' (by
      filter_upwards [hgrid] with n hn; obtain ⟨k, _, hk2, hνn⟩ := fullGrid_def n ▸ hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [hνn, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast, min_eq_right (by omega)])) (by simp)
  have hR_emp_diff := tendsto_emp_sub_zero_one_of_be hθ hA2 hν h1ν hbe (hgrid.mono fun n hn ↦
    let ⟨_, hk1, hk2, hνn⟩ := fullGrid_def n ▸ hn
    (empSecondMoment_sub_zero_one_norm_le y hk1 hk2 hνn).1)
  have hR_pop_tend : Filter.Tendsto (fun n ↦ popRightTarget SigmaLe SigmaGt θ (ν n))
      Filter.atTop (nhds (θ • SigmaLe + (1 - θ) • SigmaGt)) := by
    have h1 : Filter.Tendsto (fun n ↦ ((θ - ν n) / (1 - ν n)) • SigmaLe +
        ((1 - θ) / (1 - ν n)) • SigmaGt) Filter.atTop
        (nhds (θ • SigmaLe + (1 - θ) • SigmaGt)) := by
      simpa using Filter.Tendsto.add
        ((((tendsto_const_nhds (x := θ)).sub hν).div h1ν one_ne_zero).smul
          (tendsto_const_nhds (x := SigmaLe)))
        (((tendsto_const_nhds (x := 1 - θ)).div h1ν one_ne_zero).smul
          (tendsto_const_nhds (x := SigmaGt)))
    exact h1.congr' (by filter_upwards [hν_lt_θ] with n hn; simp [popRightTarget_def, hn.2])
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hgrid.mono fun n hn ↦ ?_) (by simpa using (Filter.Tendsto.add
      ((tendsto_mul_abs_log_det_left_zero y hθ hM hW hε hgrid hν).add hL_pop)
      (tendsto_abs_log_det_edge_diff hθ hA2 hε (fun n ↦ posSemidef_empSecondMoment y n (ν n) 1)
        (hgrid.mono fun _ _ ↦ popRightTarget_posSemidef hLe hGt hθ) hR_emp_diff hR_pop_tend)))
  have hIoo := fullGrid_subset_Ioo n hn
  have hnot : ¬ (ν n ≤ 0 ∨ 1 ≤ ν n) := by push Not; exact hIoo
  rw [qmlObj_def, popQmlObj_def]; simp only [hnot, ite_false]
  exact convex_combo_sub_abs_le hIoo.1 hIoo.2

private lemma tendsto_abs_qmlObj_sub_popQmlObj_seq_one {q : ℕ}
    {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε)
    {ν : ℕ → ℝ} (hgrid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n)
    (hν : Filter.Tendsto ν Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ |qmlObj y ε n (ν n) - popQmlObj SigmaLe SigmaGt θ ε (ν n)|)
      Filter.atTop (nhds 0) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  have hM := hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2
  have hW : withinSeparation y θ < ⊤ :=
    withinSeparation_eq_zero_of_hasRegimeSLLN y hθ hA2 ▸ EReal.zero_lt_top
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have h1ν_tend : Filter.Tendsto (fun n ↦ 1 - ν n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hν
  have hθ_lt_ν : ∀ᶠ n in Filter.atTop, θ < ν n ∧ ν n < 1 :=
    (hν.eventually (lt_mem_nhds hθ.2)).and (hgrid.mono fun n hn ↦ (fullGrid_subset_Ioo n hn).2)
  have hR_pop : Filter.Tendsto (fun n ↦
      (1 - ν n) * |Real.log (popRightTarget SigmaLe SigmaGt θ (ν n) + ε • 1).det|)
      Filter.atTop (nhds 0) :=
    (by simpa using h1ν_tend.mul_const |Real.log (SigmaGt + ε • 1).det| : Filter.Tendsto (fun n ↦
      (1 - ν n) * |Real.log (SigmaGt + ε • 1).det|) Filter.atTop (nhds 0)).congr'
      (by filter_upwards [hθ_lt_ν] with n hn; simp [popRightTarget_def, not_lt_of_gt hn.1])
  have hbe := tendsto_boundaryEnergy_sequential y hθ hM hW (k := fun _ ↦ 0)
    (l := fun n ↦ n - min n (Nat.floor (ν n * n))) (fun _ ↦ Nat.zero_le _)
    (fun _ ↦ Nat.sub_le _ _) (by simp) (h1ν_tend.congr' (by
      filter_upwards [hgrid] with n hn; obtain ⟨k, _, hk2, hνn⟩ := fullGrid_def n ▸ hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hkn : k ≤ n := by omega
      rw [hνn, div_mul_cancel₀ _ hn_pos.ne', Nat.floor_natCast, min_eq_right hkn, Nat.cast_sub hkn,
        sub_div, div_self hn_pos.ne']))
  have hL_emp_diff := tendsto_emp_sub_zero_one_of_be hθ hA2 h1ν_tend hν hbe (hgrid.mono fun n hn ↦
    let ⟨_, hk1, hk2, hνn⟩ := fullGrid_def n ▸ hn
    (empSecondMoment_sub_zero_one_norm_le y hk1 hk2 hνn).2)
  have hL_pop_tend : Filter.Tendsto (fun n ↦ popLeftTarget SigmaLe SigmaGt θ (ν n))
      Filter.atTop (nhds (θ • SigmaLe + (1 - θ) • SigmaGt)) := by
    have h1 : Filter.Tendsto (fun n ↦ (θ / ν n) • SigmaLe +
        ((ν n - θ) / ν n) • SigmaGt) Filter.atTop
        (nhds (θ • SigmaLe + (1 - θ) • SigmaGt)) := by
      simpa using Filter.Tendsto.add
        (((tendsto_const_nhds (x := θ)).div hν one_ne_zero).smul
          (tendsto_const_nhds (x := SigmaLe)))
        (((hν.sub (tendsto_const_nhds (x := θ))).div hν one_ne_zero).smul
          (tendsto_const_nhds (x := SigmaGt)))
    exact h1.congr' (by
      filter_upwards [hθ_lt_ν] with n hn; simp [popLeftTarget_def, not_le_of_gt hn.1])
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hgrid.mono fun n hn ↦ ?_) (by simpa using (Filter.Tendsto.add
      ((tendsto_one_sub_mul_abs_log_det_right_zero y hθ hM hW hε hgrid hν).add hR_pop)
      (tendsto_abs_log_det_edge_diff hθ hA2 hε (fun n ↦ posSemidef_empSecondMoment y n 0 (ν n))
        (hgrid.mono fun _ _ ↦ popLeftTarget_posSemidef hLe hGt hθ) hL_emp_diff hL_pop_tend)))
  have hIoo := fullGrid_subset_Ioo n hn
  have hnot : ¬ (ν n ≤ 0 ∨ 1 ≤ ν n) := by push Not; exact hIoo
  rw [qmlObj_def, popQmlObj_def]; simp only [hnot, ite_false]
  simpa [sub_sub_cancel] using (convex_combo_sub_abs_le (sub_pos.mpr hIoo.2)
    (sub_lt_self _ hIoo.1)).trans_eq' (by ring_nf)

private lemma endpoint_sup_small_of_seq {f : ℕ → ℝ → ℝ} {target : ℝ} {I : ℝ → Set ℝ}
    (hI_dist : ∀ {s : ℝ}, s ∈ Set.Ioo 0 (1 / 2) → ∀ ν ∈ I s, |ν - target| ≤ s)
    (hfallback : ∀ n ≥ 2, ∃ ν ∈ fullGrid n, |ν - target| ≤ 1 / (n : ℝ))
    (hseq : ∀ {ν : ℕ → ℝ}, (∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n) →
      Filter.Tendsto ν Filter.atTop (nhds target) →
      Filter.Tendsto (fun n ↦ f n (ν n)) Filter.atTop (nhds 0)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N : ℕ, ∀ n ≥ N,
      sSup ((fun ν ↦ f n ν) '' (fullGrid n ∩ I s)) < γ := by
  classical
  by_contra! hfail
  have hs_mem : ∀ k : ℕ, 1 / ((k : ℝ) + 3) ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun k ↦
    ⟨one_div_pos.mpr (by positivity), one_div_lt_one_div_of_lt two_pos (by linarith)⟩
  have hstep : ∀ m : ℕ, ∃ n ≥ m, ∃ ν ∈ fullGrid n ∩ I (1 / ((m : ℝ) + 3)),
      γ / 2 < f n ν := fun m ↦ by
    obtain ⟨n, hn, hge⟩ := hfail (1 / ((m : ℝ) + 3)) (hs_mem m) m
    have hne : ((fun ν ↦ f n ν) '' (fullGrid n ∩ I (1 / ((m : ℝ) + 3)))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hge; linarith
    obtain ⟨_, ⟨ν, hν, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (by linarith : γ / 2 < _)
    exact ⟨n, hn, ν, hν, hr⟩
  choose n_raw hn_ge ν_raw hν_mem h_gt using hstep
  let idx : ℕ → ℕ := Nat.rec (n_raw 0) (fun m prev ↦ n_raw (max (prev + 1) (m + 1)))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) (hn_ge (max (idx m + 1) (m + 1)))
  let seq_arg : ℕ → ℕ := fun m ↦ if m = 0 then 0 else max (idx (m - 1) + 1) m
  have hidx_eq : ∀ m, idx m = n_raw (seq_arg m) := fun m ↦ by cases m <;> rfl
  have hm_le_arg : ∀ m, m ≤ seq_arg m := fun m ↦ by cases m <;> simp [seq_arg]
  let ν : ℕ → ℝ := fun n ↦ @dite ℝ (∃ m, idx m = n) (Classical.propDecidable _)
    (fun h ↦ ν_raw (seq_arg (Classical.choose h)))
    (fun _ ↦ if hn : 2 ≤ n then (hfallback n hn).choose else target)
  have hν_pos : ∀ m, ν (idx m) = ν_raw (seq_arg m) := fun m ↦ by
    dsimp [ν]; rw [dite_eq_left ⟨m, rfl⟩]
    exact congrArg (fun j ↦ ν_raw (seq_arg j))
      (hidx_mono.injective (Classical.choose_spec (⟨m, rfl⟩ : ∃ j, idx j = idx m)))
  have hν_grid : ∀ᶠ n in Filter.atTop, ν n ∈ fullGrid n := Filter.eventually_atTop.mpr ⟨2,
    fun n hn ↦ by
      rcases Classical.em (∃ m, idx m = n) with ⟨m, rfl⟩ | hex
      · rw [hν_pos m, hidx_eq m]; exact (hν_mem (seq_arg m)).1
      · dsimp [ν]; rw [dite_eq_right hex, dite_eq_left hn]; exact (hfallback n hn).choose_spec.1⟩
  have hν_tend : Filter.Tendsto ν Filter.atTop (nhds target) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    have hM_inv : 1 / ((M : ℝ) + 1) < δ :=
      (one_div_lt hδ (by positivity)).mp (hM.trans (by linarith))
    refine ⟨max (idx M) (M + 2), fun n hn ↦ ?_⟩; rw [Real.dist_eq]
    rcases Classical.em (∃ m, idx m = n) with ⟨m, rfl⟩ | hex
    · have harg_ge : (M : ℝ) ≤ seq_arg m := Nat.cast_le.mpr
        ((hidx_mono.le_iff_le.mp ((le_max_left _ _).trans hn)).trans (hm_le_arg m))
      rw [hν_pos m]; exact (hI_dist (hs_mem _) _ (hν_mem _).2).trans_lt
        ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hM_inv)
    · have hn2 : 2 ≤ n := (by omega : 2 ≤ M + 2).trans ((le_max_right _ _).trans hn)
      have hnM : (M : ℝ) + 1 ≤ n := by
        exact_mod_cast (by omega : M + 1 ≤ M + 2).trans ((le_max_right (idx M) (M + 2)).trans hn)
      dsimp [ν]; rw [dite_eq_right hex, dite_eq_left hn2]
      exact (hfallback n hn2).choose_spec.2.trans_lt
        ((one_div_le_one_div_of_le (by positivity) hnM).trans_lt hM_inv)
  have hlim := (hseq hν_grid hν_tend).eventually (gt_mem_nhds (by linarith : 0 < γ / 2))
  obtain ⟨m, hm⟩ := (hidx_mono.tendsto_atTop.eventually hlim).exists
  have hgt := h_gt (seq_arg m); rw [← hidx_eq m, ← hν_pos m] at hgt; linarith

private lemma endpoint_sup_small_left {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N : ℕ, ∀ n ≥ N,
      sSup ((fun ν ↦ |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) ''
        (fullGrid n ∩ Set.Ioc 0 s)) < γ :=
  endpoint_sup_small_of_seq (fun _ ν hν ↦ by rw [sub_zero, abs_of_pos hν.1]; exact hν.2)
    (fun n hn ↦ ⟨1 / (n : ℝ), fullGrid_def n ▸ ⟨1, le_rfl, by omega, by simp⟩,
      by rw [sub_zero, abs_of_nonneg (by positivity)]⟩)
    (fun hg ht ↦ tendsto_abs_qmlObj_sub_popQmlObj_seq_zero hθ hA2 hε hg ht) hγ

private lemma endpoint_sup_small_right {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε) {γ : ℝ} (hγ : 0 < γ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ N : ℕ, ∀ n ≥ N,
      sSup ((fun ν ↦ |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) ''
        (fullGrid n ∩ Set.Ico (1 - s) 1)) < γ :=
  endpoint_sup_small_of_seq
    (fun _ ν hν ↦ by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hν.2)]; linarith [hν.1])
    (fun n hn ↦ ⟨((n - 1 : ℕ) : ℝ) / (n : ℝ), fullGrid_def n ▸ ⟨n - 1, by omega, le_rfl, rfl⟩,
      by have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
         rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_div, div_self hn_pos.ne',
           sub_sub_cancel_left, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]⟩)
    (fun hg ht ↦ tendsto_abs_qmlObj_sub_popQmlObj_seq_one hθ hA2 hε hg ht) hγ

/-- Untrimmed uniform convergence on `fullGrid n` (`equ:uniform_convergence_J_n_untrimmed`)
for `0 < ε` under `(A2)`. -/
theorem tendsto_sSup_abs_qmlObj_sub_popQmlObj_fullGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦ sSup ((fun ν ↦
        |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' fullGrid n))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro γ hγ
  obtain ⟨sL, hsL, NL, hNL⟩ := endpoint_sup_small_left hθ hA2 hε (half_pos hγ)
  obtain ⟨sR, hsR, NR, hNR⟩ := endpoint_sup_small_right hθ hA2 hε (half_pos hγ)
  set s := min sL sR
  have hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_min hsL.1 hsR.1, (min_le_left _ _).trans_lt hsL.2⟩
  obtain ⟨NM, hNM⟩ := Filter.eventually_atTop.mp
    ((tendsto_sSup_abs_qmlObj_sub_popQmlObj_trimmedGrid y hθ hA2 hε.le (Or.inl hε) hs).eventually
      (gt_mem_nhds (half_pos hγ)))
  refine ⟨max (max NL NR) (max NM 2), fun n hn ↦ ?_⟩
  have hne_fg : (fullGrid n).Nonempty := ⟨1 / (n : ℝ), fullGrid_def n ▸ ⟨1, le_rfl,
    by have := (le_max_right _ _).trans ((le_max_right (max NL NR) (max NM 2)).trans hn); omega,
    by simp⟩⟩
  have hsub_bdd : ∀ {T : Set ℝ}, T ⊆ fullGrid n →
      BddAbove ((fun ν ↦ |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' T) :=
    fun hT ↦ (((fullGrid_finite n).subset hT).image _).bddAbove
  have hsup_le : sSup ((fun ν ↦
      |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' fullGrid n) ≤ γ / 2 := by
    refine csSup_le (Set.Nonempty.image _ hne_fg) ?_; rintro _ ⟨ν, hν, rfl⟩
    have hIoo := fullGrid_subset_Ioo n hν
    by_cases hleft : ν ≤ s
    · exact (le_csSup (hsub_bdd (T := fullGrid n ∩ Set.Ioc 0 sL) Set.inter_subset_left)
        ⟨ν, ⟨hν, hIoo.1, hleft.trans (min_le_left _ _)⟩, rfl⟩).trans
        (hNL n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))).le
    · by_cases hright : 1 - s ≤ ν
      · exact (le_csSup (hsub_bdd (T := fullGrid n ∩ Set.Ico (1 - sR) 1) Set.inter_subset_left)
          ⟨ν, ⟨hν, by linarith [min_le_right sL sR], hIoo.2⟩, rfl⟩).trans
          (hNR n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))).le
      · exact (le_csSup (hsub_bdd (T := trimmedGrid n s)
          (by rw [trimmedGrid_def]; exact Set.inter_subset_left))
          ⟨ν, trimmedGrid_def n s ▸ ⟨hν, (lt_of_not_ge hleft).le, (lt_of_not_ge hright).le⟩,
            rfl⟩).trans (hNM n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (csSup_image_abs_sub_nonneg (fullGrid_finite n) hne_fg)]
  linarith

end UniformConvergenceSection

/-! ### 3. Classical QML Breakpoint Estimator Consistency -/

section ClassicalConsistencySection

private lemma tendsto_isMinOn_grid_aux {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    {G : ℕ → Set ℝ} (hG_sub : ∀ n, G n ⊆ Set.Icc 0 1) (hG_fin : ∀ n, (G n).Finite)
    (hconv : Filter.Tendsto (fun n ↦ sSup ((fun ν ↦
        |qmlObj y ε n ν - popQmlObj SigmaLe SigmaGt θ ε ν|) '' G n)) Filter.atTop (nhds 0))
    {θ_n : ℕ → ℝ} (hθn_mem : ∀ᶠ n in Filter.atTop, θ_n n ∈ G n)
    (hθn_tend : Filter.Tendsto θ_n Filter.atTop (nhds θ)) {θ_hat : ℕ → ℝ}
    (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ G n ∧ IsMinOn (qmlObj y ε n) (G n) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨_, _, hSig_ne, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have hMε_pos := spectralCeiling_toReal_add_ridge_pos hθ
    (hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2) hε hreg
  open scoped Matrix.Norms.Frobenius in
  set c_inf := min θ (1 - θ) / (2 * ((spectralCeiling y θ).toReal + ε) ^ 2) *
    ‖SigmaGt - SigmaLe‖ ^ 2
  open scoped Matrix.Norms.Frobenius in
  have hc_pos : 0 < c_inf := mul_pos (div_pos (lt_min hθ.1 (sub_pos.mpr hθ.2))
    (mul_pos two_pos (sq_pos_of_pos hMε_pos)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hSig_ne.symm)))
  have hpop_tend : Filter.Tendsto (fun n ↦
      |popQmlObj SigmaLe SigmaGt θ ε (θ_n n) - popQmlObj SigmaLe SigmaGt θ ε θ|)
      Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hθn_mem.mono fun n hn ↦
        abs_popQmlObj_sub_le hθ hA2 hε hreg (hG_sub n hn) ⟨hθ.1.le, hθ.2.le⟩)
      (by simpa using ((((tendsto_const_nhds (x := θ)).sub hθn_tend).abs).const_mul
        (qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
          (withinSeparation y θ).toReal)))
  rw [Metric.tendsto_atTop]; intro γ hγ; set η := c_inf * γ / 4
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hconv.eventually (gt_mem_nhds (by positivity :
    0 < η))).and ((hpop_tend.eventually (gt_mem_nhds (by positivity : 0 < η))).and
    (hθn_mem.and hmin)))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hsup_lt, hpop_lt, hθn_in, hhat_in, hhat_min⟩ := hN n hn
  rw [Real.dist_eq]; by_contra! hge
  have hcusp : c_inf * γ ≤ popQmlObj SigmaLe SigmaGt θ ε (θ_hat n) -
      popQmlObj SigmaLe SigmaGt θ ε θ := (mul_le_mul_of_nonneg_left hge hc_pos.le).trans
    (cusp_separation_popQmlObj hθ hA2 hε hreg (hG_sub n hhat_in))
  have h_err_hat :=
    (le_csSup ((hG_fin n).image _).bddAbove ⟨θ_hat n, hhat_in, rfl⟩).trans_lt hsup_lt
  have h_err_n := (le_csSup ((hG_fin n).image _).bddAbove ⟨θ_n n, hθn_in, rfl⟩).trans_lt hsup_lt
  have hmin_le : qmlObj y ε n (θ_hat n) ≤ qmlObj y ε n (θ_n n) := hhat_min hθn_in
  linarith [hmin_le, (abs_lt.mp h_err_hat).1, (abs_lt.mp h_err_n).2, (abs_lt.mp hpop_lt).2,
    mul_pos hc_pos hγ, show 4 * η = c_inf * γ by dsimp [η]; ring]

private lemma eventually_floor_theta_mem_fullGrid {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∀ᶠ n in Filter.atTop, (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ) ∈ fullGrid n := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    (tendsto_floor_mul_div hθ.1.le).eventually (Ioo_mem_nhds hθ.1 hθ.2)] with n hn1 hIoo
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : 1 ≤ Nat.floor (θ * (n : ℝ)) := by
    by_contra! h0
    rw [(by omega : Nat.floor (θ * (n : ℝ)) = 0), Nat.cast_zero, zero_div] at hIoo
    exact hIoo.1.false
  have hkn : Nat.floor (θ * (n : ℝ)) < n := by rw [div_lt_one hn_pos] at hIoo; exact_mod_cast hIoo.2
  exact fullGrid_def n ▸ ⟨Nat.floor (θ * (n : ℝ)), hk1, by omega, rfl⟩

/-- Consistency of every untrimmed QML breakpoint minimizer (`thm:classical_QML_consistency`(iii))
for `0 < ε` under `(A2)`. -/
theorem tendsto_isMinOn_qmlObj_fullGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 < ε)
    {θ_hat : ℕ → ℝ} (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ fullGrid n ∧
      IsMinOn (qmlObj y ε n) (fullGrid n) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) :=
  tendsto_isMinOn_grid_aux hθ hA2 hε.le (Or.inl hε)
    (fun n ↦ (fullGrid_subset_Ioo n).trans Set.Ioo_subset_Icc_self) fullGrid_finite
    (tendsto_sSup_abs_qmlObj_sub_popQmlObj_fullGrid y hθ hA2 hε)
    (eventually_floor_theta_mem_fullGrid hθ) (tendsto_floor_mul_div hθ.1.le) hmin

/-- Consistency of every trimmed QML breakpoint minimizer (`thm:classical_QML_consistency`(iii))
for `0 ≤ ε` with `0 < ε ∨ HasPosDefSecondMoment y θ` under `(A2)`. -/
theorem tendsto_isMinOn_qmlObj_trimmedGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε δ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    (hδ : δ ∈ Set.Ioo 0 (min θ (1 - θ)))
    {θ_hat : ℕ → ℝ} (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ trimmedGrid n δ ∧
      IsMinOn (qmlObj y ε n) (trimmedGrid n δ) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) := by
  have hθ_Ioo : θ ∈ Set.Ioo δ (1 - δ) :=
    ⟨hδ.2.trans_le (min_le_left _ _), by linarith [hδ.2.trans_le (min_le_right θ (1 - θ))]⟩
  exact tendsto_isMinOn_grid_aux (G := fun n ↦ trimmedGrid n δ) hθ hA2 hε hreg
    (fun n ↦ (by rw [trimmedGrid_def]; exact Set.inter_subset_left :
      trimmedGrid n δ ⊆ fullGrid n).trans ((fullGrid_subset_Ioo n).trans Set.Ioo_subset_Icc_self))
    (fun n ↦ (fullGrid_finite n).subset (by rw [trimmedGrid_def]; exact Set.inter_subset_left))
    (tendsto_sSup_abs_qmlObj_sub_popQmlObj_trimmedGrid y hθ hA2 hε hreg
      ⟨hδ.1, lt_of_lt_of_le hδ.2 (by linarith [min_le_left θ (1 - θ), min_le_right θ (1 - θ)])⟩)
    (by filter_upwards [eventually_floor_theta_mem_fullGrid hθ,
          (tendsto_floor_mul_div hθ.1.le).eventually (Ioo_mem_nhds hθ_Ioo.1 hθ_Ioo.2)] with
          n hg hIoo
        exact trimmedGrid_def n δ ▸ ⟨hg, hIoo.1.le, hIoo.2.le⟩)
    (tendsto_floor_mul_div hθ.1.le) hmin

/-- Consistency of every trimmed QML breakpoint minimizer at `ε = 0` under `(A2)` and `(PD)`
(`thm:classical_QML_consistency`(iii)). -/
theorem tendsto_isMinOn_qmlObj_zero_trimmedGrid {q : ℕ}
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ δ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt)
    (hPD : have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    (hδ : δ ∈ Set.Ioo 0 (min θ (1 - θ)))
    {θ_hat : ℕ → ℝ} (hmin : ∀ᶠ n in Filter.atTop, θ_hat n ∈ trimmedGrid n δ ∧
      IsMinOn (qmlObj y 0 n) (trimmedGrid n δ) (θ_hat n)) :
    Filter.Tendsto θ_hat Filter.atTop (nhds θ) :=
  tendsto_isMinOn_qmlObj_trimmedGrid y hθ hA2 le_rfl (Or.inr hPD) hδ hmin

end ClassicalConsistencySection

end Papers.arxiv_2609_12271
