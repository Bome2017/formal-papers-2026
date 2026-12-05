module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.TangentialInvariants
public import Papers.arxiv_2603_28822.CircumscribedProperties

/-!
# Non-Homothetic Poncelet Sequences and Iteration Dynamics (Section 6)

Formalizes Section 6 (`\label{sec:6}`, unnamed circumellipse
semi-axis corollary, and Section 6.2 `\label{eq:dynamics}`) of `arXiv:2603.28822v1` under standard
Lean axioms (`0` megatheorems), including repairs and genuine-carrier disproofs for the source
errata in `thm:6.1`, `cor:6.1`, and Section 6.2.

## Main declarations

* `tangentialStepC`, `tangentialStepR`, `tangentialSeqC`, `tangentialSeqR`: single-step and
  iterated focal-distance and circumradius recurrence `(c_n, R_n)`.
* `unnamed_cor_6_1_acute`, `unnamed_cor_6_1_obtuse`: concentric tangential circumellipse semi-axis
  formulas `(a ± b)^2 / b` and `(a ± b)^2 / a` (`main.tex:1280-1285`).
* `thm_6_1_repaired`, `thm_6_1_standard_repaired`: repaired Theorem `thm:6.1` under
  `R'^2 ≠ 4 c'^2` (nondegenerate conic `D'`) and `2 |c'| < 3 R'` (nonempty exterior intersection).
* `thm_6_1_fails_degen_ellipse`, `thm_6_1_fails_degen_hyperbola_e2`, `thm_6_1_fails_no_triangle`:
  counterexamples to unrepaired `thm:6.1` (conic degeneration `β' = 0` from elliptic and `e = 2`
  hyperbolic pairs, and nondegenerate hyperbolic `D'` with `3 R' < 2 |c'|` admitting no triangle).
* `cor_6_1_repaired`, `cor_6_1_fails_at_step_two`: repaired `cor:6.1` under step-by-step
  nondegeneracy and eccentricity bounds, plus a counterexample valid at steps `0` and `1`
  (`|c_1| = R_1`) that degenerates (`β_2 = 0`) at step `2`.
* `tangentialDynamicsAuthor`, `tangentialDynamicsTrue`, `poncelet_dynamics_true_ratio`,
  `poncelet_dynamics_author_ne_true`, `tangentialDynamicsAuthor_fixed_points`,
  `tangentialDynamicsTrue_nonzero_fixed_points`, `tangentialDynamics_not_monotone_to_half`:
  Section 6.2 dimensionless dynamics `x_n = c_n / R_n`, sign-factor correction, nonzero fixed points
  `±√7 / 2`, and non-monotonicity from `x_0 = 1/4 ∈ (0, 1/2)`.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace

/-! ### Step Formulas, Recurrence, and Unnamed Circumellipse Corollary -/

section DefinitionsAndUnnamedCorollary

/-- One-step focal-offset recurrence `c' = c (5 R^2 - 4 c^2) / (R^2 - 4 c^2)` (`thm:6.1`). -/
noncomputable def tangentialStepC (c R : ℝ) : ℝ :=
  c * (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2)

/-- One-step circumradius recurrence `R' = 2 R^3 / |R^2 - 4 c^2|` (`thm:6.1`). -/
noncomputable def tangentialStepR (c R : ℝ) : ℝ :=
  2 * R ^ 3 / |R ^ 2 - 4 * c ^ 2|

theorem tangentialStepC_def (c R : ℝ) :
    tangentialStepC c R = c * (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2) := by rfl

theorem tangentialStepR_def (c R : ℝ) :
    tangentialStepR c R = 2 * R ^ 3 / |R ^ 2 - 4 * c ^ 2| := by rfl

/-- Simultaneous iterated pair `(c_n, R_n)` starting at `(c, R)` (`n = 0`). -/
noncomputable def tangentialSeqPair (c R : ℝ) : ℕ → ℝ × ℝ
  | 0 => (c, R)
  | n + 1 =>
    let p := tangentialSeqPair c R n
    (tangentialStepC p.1 p.2, tangentialStepR p.1 p.2)

/-- Iterated focal distance `c_n` starting at `tangentialSeqC c R 0 = c`. -/
noncomputable def tangentialSeqC (c R : ℝ) (n : ℕ) : ℝ :=
  (tangentialSeqPair c R n).1

/-- Iterated circumradius `R_n` starting at `tangentialSeqR c R 0 = R`. -/
noncomputable def tangentialSeqR (c R : ℝ) (n : ℕ) : ℝ :=
  (tangentialSeqPair c R n).2

@[simp]
theorem tangentialSeqC_zero (c R : ℝ) : tangentialSeqC c R 0 = c := by rfl

@[simp]
theorem tangentialSeqR_zero (c R : ℝ) : tangentialSeqR c R 0 = R := by rfl

@[simp]
theorem tangentialSeqC_succ (c R : ℝ) (n : ℕ) :
    tangentialSeqC c R (n + 1) =
      tangentialStepC (tangentialSeqC c R n) (tangentialSeqR c R n) := by rfl

@[simp]
theorem tangentialSeqR_succ (c R : ℝ) (n : ℕ) :
    tangentialSeqR c R (n + 1) =
      tangentialStepR (tangentialSeqC c R n) (tangentialSeqR c R n) := by rfl

theorem tangentialSeqC_one (c R : ℝ) : tangentialSeqC c R 1 = tangentialStepC c R := by rfl

theorem tangentialSeqR_one (c R : ℝ) : tangentialSeqR c R 1 = tangentialStepR c R := by rfl

theorem tangentialSeqR_pos {c R : ℝ} (hR : 0 < R) (n : ℕ)
    (hden : ∀ k : ℕ, k < n → tangentialSeqR c R k ^ 2 ≠ 4 * tangentialSeqC c R k ^ 2) :
    0 < tangentialSeqR c R n := by
  induction n with
  | zero => simpa using hR
  | succ m ih =>
    have hm : 0 < tangentialSeqR c R m := ih fun k hk ↦ hden k (Nat.lt_succ_of_lt hk)
    have hne : tangentialSeqR c R m ^ 2 - 4 * tangentialSeqC c R m ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (hden m (Nat.lt_succ_self m))
    rw [tangentialSeqR_succ, tangentialStepR_def]
    exact div_pos (by positivity) (abs_pos.mpr hne)

/-- Author's dimensionless recurrence map `x ↦ x (5 - 4 x^2) / (2 (1 - 4 x^2))` (`eq:dynamics`). -/
noncomputable def tangentialDynamicsAuthor (x : ℝ) : ℝ :=
  x * (5 - 4 * x ^ 2) / (2 * (1 - 4 * x ^ 2))

/-- Corrected dimensionless recurrence map `x ↦ sgn(1 - 4 x^2) * x (5 - 4 x^2) / 2`. -/
noncomputable def tangentialDynamicsTrue (x : ℝ) : ℝ :=
  (if 0 < 1 - 4 * x ^ 2 then 1 else -1) * x * (5 - 4 * x ^ 2) / 2

theorem tangentialDynamicsAuthor_def (x : ℝ) :
    tangentialDynamicsAuthor x = x * (5 - 4 * x ^ 2) / (2 * (1 - 4 * x ^ 2)) := by rfl

theorem tangentialDynamicsTrue_def (x : ℝ) :
    tangentialDynamicsTrue x =
      (if 0 < 1 - 4 * x ^ 2 then 1 else -1) * x * (5 - 4 * x ^ 2) / 2 := by rfl

/-- Unnamed corollary after `cor:6.1` (`main.tex:1280-1285`, acute case): semi-axes
`(a + b)^2 / b` and `(a + b)^2 / a` of the concentric tangential circumellipse. -/
theorem unnamed_cor_6_1_acute {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hAc : IsAcuteTriangle T) :
    let E := tangentialCircumellipse T.circumsphere D (circumradius_pos T)
    E.IsEllipse ∧ E.center = D.center ∧
      IsInscribedIn (tangentialTriangle hAc.isOblique) E ∧
      E.semiMajor = (D.semiMajor + D.semiMinor) ^ 2 / D.semiMinor ∧
      E.semiMinor = (D.semiMajor + D.semiMinor) ^ 2 / D.semiMajor :=
  tangential_circumellipse_semiAxes_of_center_acute hT hOD hAc

/-- Unnamed corollary after `cor:6.1` (`main.tex:1280-1285`, obtuse case): semi-axes
`(a - b)^2 / b` and `(a - b)^2 / a` of the concentric tangential circumellipse. -/
theorem unnamed_cor_6_1_obtuse {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOD : T.circumcenter = D.center)
    (hOb : IsObtuseTriangle T) :
    let E := tangentialCircumellipse T.circumsphere D (circumradius_pos T)
    E.IsEllipse ∧ E.center = D.center ∧
      IsInscribedIn (tangentialTriangle (isOblique_of_circumscribed_center hT hOD)) E ∧
      E.semiMajor = (D.semiMajor - D.semiMinor) ^ 2 / D.semiMinor ∧
      E.semiMinor = (D.semiMajor - D.semiMinor) ^ 2 / D.semiMajor :=
  tangential_circumellipse_semiAxes_of_center_obtuse hT hOD hOb

end DefinitionsAndUnnamedCorollary

/-! ### Helper Machinery for Focal Conics & Chapple--Euler Verification -/

section FocalConicHelpers

private lemma standardConic_eq_conicAt_zero {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    CentralConic.standardConic α β hα hβ = CentralConic.conicAt 0 α β hα hβ :=
  CentralConic.ext_locus (by
    ext p
    rw [CentralConic.mem_standardConic_locus_iff, CentralConic.mem_conicAt_locus_iff]
    simp)

private lemma standardConic_alpha_eq (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).alpha = α := by
  rw [standardConic_eq_conicAt_zero]; exact CentralConic.conicAt_alpha 0 hα hβ hβα

private lemma standardConic_beta_eq (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).beta = β := by
  rw [standardConic_eq_conicAt_zero]; exact CentralConic.conicAt_beta 0 hα hβ hβα

private lemma standardConic_eccentricity_eq (α β e : ℝ) (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α)
    (he : 0 ≤ e) (hsq : (α - β) / α = e ^ 2) :
    (CentralConic.standardConic α β hα hβ).eccentricity = e := by
  rw [CentralConic.eccentricity_def, CentralConic.linearEccentricity_def,
    CentralConic.semiMajor_def, standardConic_alpha_eq α β hα hβ hβα,
    standardConic_beta_eq α β hα hβ hβα, ← Real.sqrt_div (sub_nonneg.mpr hβα), hsq,
    Real.sqrt_sq he]

private lemma focalQuadEval_vec (α β : ℝ) (hβ : β ≠ 0) (v : Plane) :
    quadEval2
      ((α * β)⁻¹ • Matrix.of ![![β + v 1 ^ 2, -v 0 * v 1], ![-v 0 * v 1, β + v 0 ^ 2]])
      (WithLp.ofLp v) = (v 0 ^ 2 + v 1 ^ 2) / α := by
  rw [quadEval2_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have hpoly : v 0 * ((α * β)⁻¹ * (β + v 1 ^ 2) * v 0 + (α * β)⁻¹ * (-v 0 * v 1) * v 1) +
      v 1 * ((α * β)⁻¹ * (-v 0 * v 1) * v 0 + (α * β)⁻¹ * (β + v 0 ^ 2) * v 1) =
      (α * β)⁻¹ * (β * (v 0 ^ 2 + v 1 ^ 2)) := by ring
  rw [hpoly, _root_.mul_inv_rev, mul_comm β⁻¹ α⁻¹, mul_assoc, inv_mul_cancel_left₀ hβ,
    div_eq_mul_inv, mul_comm]

private noncomputable def makeFocalConic (M₀ F : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0)
    (hdist : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β) : CentralConic where
  center := M₀
  quadForm :=
    let v := F - M₀
    (α * β)⁻¹ • Matrix.of ![![β + v 1 ^ 2, -v 0 * v 1], ![-v 0 * v 1, β + v 0 ^ 2]]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  det_ne_zero := by
    let v := F - M₀
    have hdet : ((α * β)⁻¹ •
        Matrix.of ![![β + v 1 ^ 2, -v 0 * v 1], ![-v 0 * v 1, β + v 0 ^ 2]]).det =
        (α * β)⁻¹ := by
      rw [det_smul, Fintype.card_fin, det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hv : v 0 ^ 2 + v 1 ^ 2 = α - β := hdist
      have hpoly : (β + v 1 ^ 2) * (β + v 0 ^ 2) - -v 0 * v 1 * (-v 0 * v 1) =
          β * (β + (v 0 ^ 2 + v 1 ^ 2)) := by ring
      rw [hpoly, hv, show β + (α - β) = α by ring, mul_comm β α, sq, mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero hα.ne' hβ), mul_one]
    rw [hdet]
    exact inv_ne_zero (mul_ne_zero hα.ne' hβ)
  exists_pos := by
    let v := F - M₀
    by_cases hv0 : v 0 ^ 2 + v 1 ^ 2 = 0
    · refine ⟨![1, 0], ?_⟩
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hαβ : α = β := by have hv' : v 0 ^ 2 + v 1 ^ 2 = α - β := hdist; linarith
      rw [quadEval2_apply]
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      rw [h0, h1, ← hαβ]
      refine lt_of_lt_of_eq (inv_pos.mpr hα) ?_
      field_simp [hα.ne']
      ring
    · refine ⟨WithLp.toLp 2 ![v 0, v 1], ?_⟩
      have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hv0)
      have hv_eta : WithLp.toLp 2 ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      rw [hv_eta, focalQuadEval_vec α β hβ v]
      exact div_pos hv_pos hα

private lemma makeFocalConic_quadForm_eq (M₀ F : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0)
    (hdist : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β) :
    let v := F - M₀
    (makeFocalConic M₀ F α β hα hβ hdist).quadForm =
      (α * β)⁻¹ • Matrix.of ![![β + v 1 ^ 2, -v 0 * v 1], ![-v 0 * v 1, β + v 0 ^ 2]] := by
  rfl

private lemma makeFocalConic_invQuadForm (M₀ F : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0)
    (hdist : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β) :
    let v := F - M₀
    (makeFocalConic M₀ F α β hα hβ hdist).invQuadForm =
      Matrix.of ![![β + v 0 ^ 2, v 0 * v 1], ![v 0 * v 1, β + v 1 ^ 2]] := by
  intro v
  let D := makeFocalConic M₀ F α β hα hβ hdist
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![β + v 0 ^ 2, v 0 * v 1], ![v 0 * v 1, β + v 1 ^ 2]]
  have hv : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β := hdist
  have hdiag : (α * β)⁻¹ * (β * (β + ((F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2))) = 1 := by
    rw [hv, show β + (α - β) = α by ring, mul_comm β α]
    exact inv_mul_cancel₀ (mul_ne_zero hα.ne' hβ)
  have hv0 : v 0 = F 0 - M₀ 0 := rfl
  have hv1 : v 1 = F 1 - M₀ 1 := rfl
  have hmul : D.quadForm * B = 1 := by
    rw [makeFocalConic_quadForm_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, hv0, hv1]
    · linear_combination hdiag
    · ring
    · ring
    · linear_combination hdiag
  rw [CentralConic.invQuadForm_def]
  exact Matrix.inv_eq_right_inv hmul

private lemma makeFocalConic_props (M₀ F : Plane) (α β : ℝ) (hα : 0 < α) (hβ : β ≠ 0)
    (hdist : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β) :
    let D := makeFocalConic M₀ F α β hα hβ hdist
    D.center = M₀ ∧ D.IsFocus F ∧ D.alpha = α ∧ D.beta = β ∧
      D.linearEccentricity = Real.sqrt (α - β) := by
  intro D
  have hinv := makeFocalConic_invQuadForm M₀ F α β hα hβ hdist
  have hβα : β ≤ α := by linarith [sq_nonneg (F 0 - M₀ 0), sq_nonneg (F 1 - M₀ 1)]
  have htr : D.invQuadForm 0 0 + D.invQuadForm 1 1 = α + β := by
    rw [hinv]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      WithLp.ofLp_sub, Pi.sub_apply]
    linarith
  have hdisc : (D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2 =
      (α - β) ^ 2 := by
    rw [hinv]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv : (F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2 = α - β := hdist
    calc ((β + (F 0 - M₀ 0) ^ 2) - (β + (F 1 - M₀ 1) ^ 2)) ^ 2 +
          4 * ((F 0 - M₀ 0) * (F 1 - M₀ 1)) ^ 2
        = ((F 0 - M₀ 0) ^ 2 + (F 1 - M₀ 1) ^ 2) ^ 2 := by ring
      _ = (α - β) ^ 2 := by rw [hv]
  have hsqrt : Real.sqrt
      ((D.invQuadForm 0 0 - D.invQuadForm 1 1) ^ 2 + 4 * D.invQuadForm 0 1 ^ 2) = α - β := by
    rw [hdisc, Real.sqrt_sq (sub_nonneg.mpr hβα)]
  have hα_eq : D.alpha = α := by rw [D.alpha_def, htr, hsqrt]; ring
  have hβ_eq : D.beta = β := by rw [D.beta_def, htr, hsqrt]; ring
  refine ⟨rfl, ?_, hα_eq, hβ_eq, by rw [D.linearEccentricity_def, hα_eq, hβ_eq]⟩
  have hDc : D.center = M₀ := rfl
  rw [CentralConic.isFocus_iff, hinv, hDc]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_sub, Pi.sub_apply]
  exact ⟨by ring, by ring⟩

private lemma focalConic_threePonceletPair (M₀ : Plane) (S' : EuclideanGeometry.Sphere Plane)
    (c' : ℝ) (hR' : 0 < S'.radius) (hdist_c : dist S'.center M₀ = |c'|)
    (hRc' : S'.radius ^ 2 ≠ 4 * c' ^ 2) (hbound' : 2 * |c'| < 3 * S'.radius) :
    let R' := S'.radius
    ∃ D' : CentralConic,
      D'.center = M₀ ∧ D'.IsFocus S'.center ∧
      D'.alpha = R' ^ 2 / 4 ∧ D'.beta = R' ^ 2 / 4 - c' ^ 2 ∧
      D'.linearEccentricity = |c'| ∧ IsThreePonceletPair S' D' := by
  intro R'
  have hα : 0 < R' ^ 2 / 4 := by positivity
  have hβ : R' ^ 2 / 4 - c' ^ 2 ≠ 0 := fun h ↦ hRc' (by linarith)
  have hdist_sq : (S'.center 0 - M₀ 0) ^ 2 + (S'.center 1 - M₀ 1) ^ 2 =
      R' ^ 2 / 4 - (R' ^ 2 / 4 - c' ^ 2) := by
    rw [← dist_sq_plane_eq, hdist_c, sq_abs]
    ring
  let D' := makeFocalConic M₀ S'.center (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2) hα hβ hdist_sq
  obtain ⟨hC', hF', hα', hβ', hecc'⟩ :=
    makeFocalConic_props M₀ S'.center (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2) hα hβ hdist_sq
  have hecc_abs : D'.linearEccentricity = |c'| := by
    rw [hecc', show R' ^ 2 / 4 - (R' ^ 2 / 4 - c' ^ 2) = c' ^ 2 by ring, Real.sqrt_sq_eq_abs]
  refine ⟨D', hC', hF', hα', hβ', hecc_abs, (poncelet_chapple_euler_iff hR' hF').mpr ⟨?_, ?_⟩⟩
  · have hd2 : dist S'.center (Equiv.pointReflection D'.center S'.center) = 2 * |c'| := by
      have hs : S'.center - Equiv.pointReflection D'.center S'.center =
          (2 : ℝ) • (S'.center - D'.center) := by
        rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; ext i; simp; ring
      rw [dist_eq_norm, hs, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm,
        hC', hdist_c]
    rw [dist_self, hd2, mul_assoc 4, D'.conicSign_mul_semiMinor_sq, hβ']
    change (R' ^ 2 - 0 ^ 2) * (R' ^ 2 - (2 * |c'|) ^ 2) =
      4 * (R' ^ 2 / 4 - c' ^ 2) * R' ^ 2
    rw [mul_pow, sq_abs]
    ring
  · by_cases hc0 : c' = 0
    · have hSM : S'.center = M₀ := dist_eq_zero.mp (by rw [hdist_c, hc0, abs_zero])
      refine ⟨S'.center + pt R' 0, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
          ← sq_eq_sq₀ (norm_nonneg _) hR'.le, norm_sq_plane_eq]
        simp only [pt_apply_zero, pt_apply_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        rfl
      · have hsub : S'.center + pt R' 0 - D'.center = pt R' 0 := by
          rw [hC', hSM, add_sub_cancel_left]
        have hq : quadEval2 D'.quadForm (WithLp.ofLp (pt R' 0)) = 4 := by
          rw [makeFocalConic_quadForm_eq, quadEval2_apply]
          simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul, pt_apply_zero, pt_apply_one, mul_zero, add_zero]
          have hv0 : (S'.center - M₀) 0 = 0 := by rw [hSM, sub_self]; simp
          have hv1 : (S'.center - M₀) 1 = 0 := by rw [hSM, sub_self]; simp
          have hR'_ne : R' ≠ 0 := hR'.ne'
          rw [hv0, hv1, hc0]
          field_simp [hR'_ne]; ring
        rw [CentralConic.mem_exteriorRegion_iff, hβ', hsub, hq, hc0]
        nlinarith [sq_pos_of_pos hR']
    · have hc_pos : 0 < |c'| := abs_pos.mpr hc0
      let v := S'.center - M₀
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = c' ^ 2 := by
        change (S'.center 0 - M₀ 0) ^ 2 + (S'.center 1 - M₀ 1) ^ 2 = c' ^ 2
        rw [← dist_sq_plane_eq, hdist_c, sq_abs]
      let u : Plane := |c'|⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, ← dist_eq_norm, hdist_c,
          inv_mul_cancel₀ hc_pos.ne']
      let s : ℝ := if 0 < D'.beta then R' else -R'
      have hs_abs : |s| = R' := by
        dsimp [s]; split_ifs
        · exact abs_of_pos hR'
        · rw [abs_neg]; exact abs_of_pos hR'
      refine ⟨S'.center + s • u, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, hs_abs, hu_norm, mul_one]
      · have hp_sub : S'.center + s • u - D'.center = (|c'| + s) • u := by
          rw [hC', show S'.center + s • u - M₀ = v + s • u by dsimp [v]; abel,
            show v = |c'| • u by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul],
            ← add_smul]
        have hqu : quadEval2 D'.quadForm (WithLp.ofLp u) = (R' ^ 2 / 4)⁻¹ := by
          have hqv : quadEval2 D'.quadForm (WithLp.ofLp v) = c' ^ 2 / (R' ^ 2 / 4) := by
            rw [makeFocalConic_quadForm_eq,
              focalQuadEval_vec (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2) hβ v, hv_sq]
          rw [quadEval2_def, show WithLp.ofLp u = |c'|⁻¹ • WithLp.ofLp v by rfl,
            mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← quadEval2_def, hqv, ← sq_abs c']
          field_simp [hc_pos.ne', hR'.ne']
        rw [CentralConic.mem_exteriorRegion_iff, hp_sub, quadEval2_def, WithLp.ofLp_smul,
          mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← quadEval2_def, hqu]
        have hR2 : (R' ^ 2 / 4) * (R' ^ 2 / 4)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        have hscale : (|c'| + s) * ((|c'| + s) * (R' ^ 2 / 4)⁻¹) - 1 =
            ((|c'| + s) ^ 2 - R' ^ 2 / 4) / (R' ^ 2 / 4) := by
          calc (|c'| + s) * ((|c'| + s) * (R' ^ 2 / 4)⁻¹) - 1
              = (|c'| + s) ^ 2 * (R' ^ 2 / 4)⁻¹ - (R' ^ 2 / 4) * (R' ^ 2 / 4)⁻¹ := by
                rw [hR2]; ring
            _ = ((|c'| + s) ^ 2 - R' ^ 2 / 4) / (R' ^ 2 / 4) := by
                rw [div_eq_mul_inv]; ring
        rw [hscale]
        rcases lt_or_gt_of_ne D'.beta_ne_zero with hneg | hpos
        · have hs_eq : s = -R' := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)
          rw [hs_eq]
          have hlt1 : -(R' / 2) < |c'| + -R' := by
            nlinarith [show R' ^ 2 < 4 * c' ^ 2 by linarith [hβ'], sq_abs c', hR']
          have hlt2 : |c'| + -R' < R' / 2 := by linarith
          have hsq_lt : (|c'| + -R') ^ 2 < R' ^ 2 / 4 := by
            rw [show R' ^ 2 / 4 = (R' / 2) ^ 2 by ring, sq_lt_sq,
              abs_of_pos (half_pos hR')]
            exact abs_lt.mpr ⟨hlt1, hlt2⟩
          exact mul_pos_of_neg_of_neg hneg (div_neg_of_neg_of_pos (sub_neg.mpr hsq_lt) hα)
        · have hs_eq : s = R' := ite_eq_left_iff.mpr fun h ↦ absurd hpos h
          rw [hs_eq]
          have hsq_gt : R' ^ 2 / 4 < (|c'| + R') ^ 2 := by nlinarith
          exact mul_pos hpos (div_pos (sub_pos.mpr hsq_gt) hα)

private lemma standardFocal_isThreePonceletPair (c R : ℝ) (hR : 0 < R)
    (hRc : R ^ 2 ≠ 4 * c ^ 2) (hbound : 2 * |c| < 3 * R) :
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by positivity) (fun h ↦ hRc (by linarith))
    D.IsFocus S.center ∧ IsThreePonceletPair S D := by
  intro S D
  have hF : D.IsFocus S.center := tangential_standardConic_isFocus _ _ (by ring)
  refine ⟨hF, ?_⟩
  have hdist_c : dist S.center 0 = |c| := by
    rw [dist_eq_norm, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_plane_eq,
      sq_abs]
    simp [S]
  obtain ⟨D', hC', hF', hα', hβ', _, hPair⟩ :=
    focalConic_threePonceletPair 0 S c hR hdist_c hRc hbound
  let C := CentralConic.conicAt 0 (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
    (by positivity) (fun h ↦ hRc (by linarith))
  have hD'_eq : D' = C := by
    apply CentralConic.ext
    · rw [CentralConic.conicAt_center]; exact hC'
    · have hinvD' : D'.invQuadForm =
          Matrix.of ![![R ^ 2 / 4, 0], ![0, R ^ 2 / 4 - c ^ 2]] := by
        rw [D'.invQuadForm_eq_of_focus hF', hC', hβ']
        ext i j; fin_cases i <;> fin_cases j <;> simp [S]
      have hinvC : C.invQuadForm = Matrix.of ![![R ^ 2 / 4, 0], ![0, R ^ 2 / 4 - c ^ 2]] :=
        CentralConic.conicAt_invQuadForm 0 _ _
      have h1 : D'.quadForm = D'.invQuadForm⁻¹ := by
        rw [CentralConic.invQuadForm_def,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D'.det_ne_zero)]
      have h2 : C.quadForm = C.invQuadForm⁻¹ := by
        rw [CentralConic.invQuadForm_def,
          Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr C.det_ne_zero)]
      rw [h1, h2, hinvD', hinvC]
  have hDeq : D' = D := hD'_eq.trans (standardConic_eq_conicAt_zero _ _).symm
  exact hDeq ▸ hPair

end FocalConicHelpers

/-! ### Theorem 6.1: Repaired Statement and Disproofs of Unrepaired Statement -/

section Theorem61

/-- For any triangle `T` circumscribed about `D` with focus `T.circumcenter`, `R^2 ≠ 4 c^2`. -/
theorem circumradius_sq_ne_four_mul_eccentricity_sq_of_focus {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    T.circumradius ^ 2 ≠ 4 * D.linearEccentricity ^ 2 := by
  obtain ⟨ha, hb, _, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  rw [D.conicSign_mul_semiMinor_sq] at hb
  intro h
  have hβ : D.beta = 0 := by
    linarith [show D.semiMajor ^ 2 = T.circumradius ^ 2 / 4 by rw [ha]; ring]
  exact D.beta_ne_zero hβ

/-- Parameters `(c', R')` of the tangential circumcircle `(tangentialTriangle hob).circumsphere`
relative to `D.center` when `D.IsFocus T.circumcenter`. -/
theorem tangential_circumsphere_params_of_focus {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter) :
    let hob := isOblique_of_circumscribed_focus hT hOF
    let S' := (tangentialTriangle hob).circumsphere
    let c := D.linearEccentricity
    let R := T.circumradius
    0 < R ∧ R ^ 2 ≠ 4 * c ^ 2 ∧
      S'.radius = tangentialStepR c R ∧ dist S'.center D.center = |tangentialStepC c R| := by
  intro hob S' c R
  have hR : 0 < R := circumradius_pos T
  have hRc : R ^ 2 ≠ 4 * c ^ 2 := circumradius_sq_ne_four_mul_eccentricity_sq_of_focus hT hOF
  obtain ⟨ha, hb, _, _⟩ := semiAxes_of_circumscribed_focus hT hOF
  have ha' : R = 2 * D.semiMajor := ha
  have hc' : c = D.linearEccentricity := rfl
  have hβ_eq : D.conicSign * D.semiMinor ^ 2 = (R ^ 2 - 4 * c ^ 2) / 4 := by
    rw [hb, ha', hc']; ring
  have hb2_eq : D.semiMinor ^ 2 = |R ^ 2 - 4 * c ^ 2| / 4 := by
    rw [D.semiMinor_sq, ← D.conicSign_mul_semiMinor_sq, hβ_eq, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine ⟨hR, hRc, ?_, ?_⟩
  · change (tangentialTriangle hob).circumradius = 2 * R ^ 3 / |R ^ 2 - 4 * c ^ 2|
    rw [tangential_circumradius_of_focus hT hOF, hb2_eq, show D.semiMajor = R / 2 by linarith]
    ring
  · change dist (tangentialTriangle hob).circumcenter D.center =
      |c * (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2)|
    rw [tangential_circumcenter_of_focus hT hOF, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, ← dist_eq_norm, D.dist_focus_center hOF]
    have hk : (4 * D.semiMajor ^ 2 + D.conicSign * D.semiMinor ^ 2) /
        (D.conicSign * D.semiMinor ^ 2) = (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2) := by
      rw [hβ_eq, ha']
      have hden : R ^ 2 - 4 * c ^ 2 ≠ 0 := sub_ne_zero.mpr hRc
      field_simp [hden]
      ring
    have hc_nn : 0 ≤ c := D.linearEccentricity_nonneg
    rw [hk, ← hc', ← abs_of_nonneg hc_nn, ← abs_mul, abs_of_nonneg hc_nn]
    congr 1
    ring

/-- Repaired Theorem `thm:6.1` (coordinate-free): if `T` is circumscribed about `D` with focus
`T.circumcenter`, and if `(c', R')` satisfies `R'^2 ≠ 4 c'^2` and `2 |c'| < 3 R'`, then there
exists a nondegenerate central conic `D'` centered at `D.center` with focus at the tangential
circumcenter and parameters `(c', R')` forming a `3`-Poncelet pair with the tangential
circumcircle of `T`. -/
theorem thm_6_1_repaired {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsCircumscribed T D) (hOF : D.IsFocus T.circumcenter)
    (hRc' : tangentialStepR D.linearEccentricity T.circumradius ^ 2 ≠
      4 * tangentialStepC D.linearEccentricity T.circumradius ^ 2)
    (hbound' : 2 * |tangentialStepC D.linearEccentricity T.circumradius| <
      3 * tangentialStepR D.linearEccentricity T.circumradius) :
    let c' := tangentialStepC D.linearEccentricity T.circumradius
    let R' := tangentialStepR D.linearEccentricity T.circumradius
    let S' := (tangentialTriangle (isOblique_of_circumscribed_focus hT hOF)).circumsphere
    ∃ D' : CentralConic,
      D'.center = D.center ∧ D'.IsFocus S'.center ∧
      D'.alpha = R' ^ 2 / 4 ∧ D'.beta = R' ^ 2 / 4 - c' ^ 2 ∧
      D'.linearEccentricity = |c'| ∧ IsThreePonceletPair S' D' := by
  intro c' R' S'
  obtain ⟨hR, hRc, hS'R, hS'C⟩ := tangential_circumsphere_params_of_focus hT hOF
  have hR' : 0 < S'.radius := by
    rw [hS'R, tangentialStepR_def]
    exact div_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hRc))
  have hRcS : S'.radius ^ 2 ≠ 4 * c' ^ 2 := by rw [hS'R]; exact hRc'
  have hboundS : 2 * |c'| < 3 * S'.radius := by rw [hS'R]; exact hbound'
  obtain ⟨D', hC', hF', hα', hβ', hecc', hPair⟩ :=
    focalConic_threePonceletPair D.center S' c' hR' hS'C hRcS hboundS
  exact ⟨D', hC', hF', by dsimp only [R']; rw [← hS'R, hα'],
    by dsimp only [c', R']; rw [← hS'R, hβ'], hecc', hPair⟩

/-- Repaired Theorem `thm:6.1` (standard focal coordinates): for `0 < R` and `R^2 ≠ 4 c^2`, if
`(c', R') = (tangentialStepC c R, tangentialStepR c R)` satisfies `R'^2 ≠ 4 c'^2` and
`2 |c'| < 3 R'`, then `(S', D')` forms a `3`-Poncelet pair with `D'.IsFocus S'.center`. -/
theorem thm_6_1_standard_repaired {c R : ℝ} (hR : 0 < R) (hRc : R ^ 2 ≠ 4 * c ^ 2)
    (hRc' : tangentialStepR c R ^ 2 ≠ 4 * tangentialStepC c R ^ 2)
    (hbound' : 2 * |tangentialStepC c R| < 3 * tangentialStepR c R) :
    let c' := tangentialStepC c R
    let R' := tangentialStepR c R
    ∃ (hα' : 0 < R' ^ 2 / 4) (hβ' : R' ^ 2 / 4 - c' ^ 2 ≠ 0),
      let S' : EuclideanGeometry.Sphere Plane := { center := pt c' 0, radius := R' }
      let D' := CentralConic.standardConic (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2) hα' hβ'
      D'.IsFocus S'.center ∧ IsThreePonceletPair S' D' := by
  intro c' R'
  have hR' : 0 < R' :=
    div_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hRc))
  exact ⟨by positivity, fun h ↦ hRc' (by linarith),
    standardFocal_isThreePonceletPair c' R' hR' hRc' hbound'⟩

/-- Disproof 1 of unrepaired `thm:6.1` (elliptic conic degeneration `β' = 0`): for `R = 1` and
`c = (√2 - 1) / 2`, `(S, D)` is an elliptic focus-centered `3`-Poncelet pair, yet `R' = 2 |c'|`
so `R'^2 / 4 - c'^2 = 0`. -/
theorem thm_6_1_fails_degen_ellipse :
    let R : ℝ := 1
    let c : ℝ := (Real.sqrt 2 - 1) / 2
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    ∃ (hα : 0 < R ^ 2 / 4) (hβ : R ^ 2 / 4 - c ^ 2 ≠ 0),
      let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2) hα hβ
      D.IsEllipse ∧ D.IsFocus S.center ∧ IsThreePonceletPair S D ∧
        tangentialStepR c R = 2 * |tangentialStepC c R| ∧
        tangentialStepR c R ^ 2 / 4 - tangentialStepC c R ^ 2 = 0 := by
  intro R c S
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt : 2 * c < 1 := by dsimp [c]; linarith
  have h4c2 : 4 * c ^ 2 = 1 - 4 * c := by dsimp [c]; linear_combination hs2
  have hRc : R ^ 2 ≠ 4 * c ^ 2 := by dsimp [R]; linarith
  refine ⟨by norm_num, fun h ↦ hRc (by linarith), ?_⟩
  intro D
  have hβ : D.beta = R ^ 2 / 4 - c ^ 2 :=
    standardConic_beta_eq (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2) (by norm_num) _ (by nlinarith)
  have hEll : D.IsEllipse := by
    rw [CentralConic.isEllipse_iff, hβ]
    dsimp [R]
    nlinarith
  have hbound : 2 * |c| < 3 * R := by rw [abs_of_pos hc_pos]; dsimp [R]; linarith
  obtain ⟨hF, hPair⟩ :=
    standardFocal_isThreePonceletPair c R (by norm_num : (0 : ℝ) < 1) hRc hbound
  have hden : 1 ^ 2 - 4 * c ^ 2 = 4 * c := by linarith
  have hc' : tangentialStepC c R = c + 1 := by
    rw [tangentialStepC_def]
    dsimp [R]
    rw [hden]
    field_simp [hc_pos.ne']
    linarith
  have hR' : tangentialStepR c R = 1 / (2 * c) := by
    rw [tangentialStepR_def]
    dsimp [R]
    rw [hden, abs_of_pos (by positivity : 0 < 4 * c)]
    field_simp [hc_pos.ne']
    ring
  have hrel : tangentialStepR c R = 2 * |tangentialStepC c R| := by
    rw [hc', hR', abs_of_pos (by linarith)]
    field_simp [hc_pos.ne']
    linarith
  refine ⟨hEll, hF, hPair, hrel, ?_⟩
  rw [hrel, mul_pow, sq_abs]
  ring

/-- Disproof 2 of unrepaired `thm:6.1` (hyperbolic `e = 2` conic degeneration `β' = 0`): for
`R = 1` and `c = 1`, `(S, D)` is a hyperbolic `3`-Poncelet pair (`e = 2`), yet `c' = -1/3` and
`R' = 2/3` so `R'^2 / 4 - c'^2 = 0`. -/
theorem thm_6_1_fails_degen_hyperbola_e2 :
    let R : ℝ := 1
    let c : ℝ := 1
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by norm_num) (by norm_num)
    D.IsHyperbola ∧ D.eccentricity = 2 ∧ D.IsFocus S.center ∧ IsThreePonceletPair S D ∧
      tangentialStepC c R = -1 / 3 ∧ tangentialStepR c R = 2 / 3 ∧
      tangentialStepR c R = 2 * |tangentialStepC c R| ∧
      tangentialStepR c R ^ 2 / 4 - tangentialStepC c R ^ 2 = 0 := by
  intro R c S D
  have hβ : D.beta = -3 / 4 :=
    (standardConic_beta_eq (1 ^ 2 / 4) (1 ^ 2 / 4 - 1 ^ 2)
      (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hHyp : D.IsHyperbola := by rw [CentralConic.isHyperbola_iff, hβ]; norm_num
  have hecc : D.eccentricity = 2 :=
    standardConic_eccentricity_eq (1 ^ 2 / 4) (1 ^ 2 / 4 - 1 ^ 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hF, hPair⟩ :=
    standardFocal_isThreePonceletPair 1 1 (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num)
  have hc' : tangentialStepC c R = -1 / 3 := by rw [tangentialStepC_def]; norm_num
  have hR' : tangentialStepR c R = 2 / 3 := by rw [tangentialStepR_def]; norm_num
  refine ⟨hHyp, hecc, hF, hPair, hc', hR', ?_, ?_⟩ <;> rw [hc', hR'] <;> norm_num

/-- Disproof 3 of unrepaired `thm:6.1` (nondegenerate `D'` admitting no circumscribed triangle):
for `R = 1` and `c = 7/5`, `(S, D)` is a hyperbolic `3`-Poncelet pair (`e = 14/5 ∈ (1, 3)`), `D'`
is a nondegenerate hyperbola (`R'^2 / 4 - c'^2 ≠ 0`), yet `3 R' < 2 |c'|` so
`¬ IsThreePonceletPair S' D'`. -/
theorem thm_6_1_fails_no_triangle :
    let R : ℝ := 1
    let c : ℝ := 7 / 5
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let D := CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2)
      (by norm_num) (by norm_num)
    let c' := tangentialStepC c R
    let R' := tangentialStepR c R
    let S' : EuclideanGeometry.Sphere Plane := { center := pt c' 0, radius := R' }
    let D' := CentralConic.standardConic (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2)
      (by norm_num [R', tangentialStepR_def]) (by norm_num [c', R', tangentialStepC_def,
        tangentialStepR_def])
    D.IsHyperbola ∧ D.eccentricity = 14 / 5 ∧ D.IsFocus S.center ∧ IsThreePonceletPair S D ∧
      0 < R' ∧ R' ^ 2 ≠ 4 * c' ^ 2 ∧ D'.IsHyperbola ∧ D'.IsFocus S'.center ∧
      3 * R' < 2 * |c'| ∧ ¬ IsThreePonceletPair S' D' := by
  intro R c S D c' R' S' D'
  have hβ : D.beta = -171 / 100 :=
    (standardConic_beta_eq (1 ^ 2 / 4) (1 ^ 2 / 4 - (7 / 5) ^ 2)
      (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hHyp : D.IsHyperbola := by rw [CentralConic.isHyperbola_iff, hβ]; norm_num
  have hecc : D.eccentricity = 14 / 5 :=
    standardConic_eccentricity_eq (1 ^ 2 / 4) (1 ^ 2 / 4 - (7 / 5) ^ 2) (14 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hF, hPair⟩ :=
    standardFocal_isThreePonceletPair (7 / 5) 1 (by norm_num : (0 : ℝ) < 1)
      (by norm_num) (by norm_num)
  have hc'_val : c' = 497 / 855 := by dsimp [c']; rw [tangentialStepC_def]; norm_num
  have hR'_val : R' = 50 / 171 := by dsimp [R']; rw [tangentialStepR_def]; norm_num
  have hβ' : D'.beta = R' ^ 2 / 4 - c' ^ 2 :=
    standardConic_beta_eq (R' ^ 2 / 4) (R' ^ 2 / 4 - c' ^ 2)
      (by norm_num [R', tangentialStepR_def]) _ (by nlinarith)
  have hHyp' : D'.IsHyperbola := by
    rw [CentralConic.isHyperbola_iff, hβ', hc'_val, hR'_val]; norm_num
  have hF' : D'.IsFocus S'.center := tangential_standardConic_isFocus _ _ (by ring)
  have hbound : 3 * R' < 2 * |c'| := by rw [hc'_val, hR'_val]; norm_num
  have hno : ¬ IsThreePonceletPair S' D' := by
    intro hPair'
    obtain ⟨T', hT'⟩ := (isThreePonceletPair_iff S' D').mp hPair'
    have hineq := poncelet_focus_circumradius_ineq hT' hF'
    have hecc' : D'.linearEccentricity = |c'| := by
      have hd := D'.dist_focus_center hF'
      rw [← hd, CentralConic.standardConic_center, dist_eq_norm, sub_zero,
        ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_plane_eq, sq_abs]
      simp [S']
    rw [hecc'] at hineq
    change 2 * |c'| < 3 * R' at hineq
    linarith
  exact ⟨hHyp, hecc, hF, hPair, by rw [hR'_val]; norm_num, by rw [hc'_val, hR'_val]; norm_num,
    hHyp', hF', hbound, hno⟩

end Theorem61

/-! ### Corollary 6.1: Repaired Iterated Sequence and Step-2 Counterexample -/

section Corollary61

/-- Repaired Corollary `cor:6.1`: if `0 < R` and every iterate `k ≤ n` satisfies `R_k^2 ≠ 4 c_k^2`
and `2 |c_k| < 3 R_k`, then `(S(c_n, R_n), D(c_n, R_n))` is a focus-centered `3`-Poncelet pair
for every `n`. -/
theorem cor_6_1_repaired {c R : ℝ} (hR : 0 < R) (n : ℕ)
    (hvalid : ∀ k : ℕ, k ≤ n →
      tangentialSeqR c R k ^ 2 ≠ 4 * tangentialSeqC c R k ^ 2 ∧
      2 * |tangentialSeqC c R k| < 3 * tangentialSeqR c R k) :
    let cn := tangentialSeqC c R n
    let Rn := tangentialSeqR c R n
    0 < Rn ∧
      ∃ (hα : 0 < Rn ^ 2 / 4) (hβ : Rn ^ 2 / 4 - cn ^ 2 ≠ 0),
        let Sn : EuclideanGeometry.Sphere Plane := { center := pt cn 0, radius := Rn }
        let Dn := CentralConic.standardConic (Rn ^ 2 / 4) (Rn ^ 2 / 4 - cn ^ 2) hα hβ
        Dn.IsFocus Sn.center ∧ IsThreePonceletPair Sn Dn := by
  intro cn Rn
  have hRn : 0 < Rn :=
    tangentialSeqR_pos hR n fun k hk ↦ (hvalid k hk.le).1
  obtain ⟨hRc, hbound⟩ := hvalid n le_rfl
  obtain ⟨hF, hPair⟩ := standardFocal_isThreePonceletPair cn Rn hRn hRc hbound
  exact ⟨hRn, by positivity, fun h ↦ hRc (by linarith), hF, hPair⟩

/-- Disproof of unrepaired `cor:6.1`: at `R = 1` and `c = (√17 - 1) / 4`, both step `0` and step `1`
are valid `3`-Poncelet pairs (`|c_1| = R_1`), yet at step `2` we have `R_2 = 2 |c_2|` (`β_2 = 0`).
-/
theorem cor_6_1_fails_at_step_two :
    let R : ℝ := 1
    let c : ℝ := (Real.sqrt 17 - 1) / 4
    let c₀ := tangentialSeqC c R 0
    let R₀ := tangentialSeqR c R 0
    let c₁ := tangentialSeqC c R 1
    let R₁ := tangentialSeqR c R 1
    let c₂ := tangentialSeqC c R 2
    let R₂ := tangentialSeqR c R 2
    0 < R₀ ∧ R₀ ^ 2 ≠ 4 * c₀ ^ 2 ∧ 2 * |c₀| < 3 * R₀ ∧
    0 < R₁ ∧ R₁ ^ 2 ≠ 4 * c₁ ^ 2 ∧ |c₁| = R₁ ∧ 2 * |c₁| < 3 * R₁ ∧
    (∃ (hα₀ : 0 < R₀ ^ 2 / 4) (hβ₀ : R₀ ^ 2 / 4 - c₀ ^ 2 ≠ 0),
      IsThreePonceletPair { center := pt c₀ 0, radius := R₀ }
        (CentralConic.standardConic (R₀ ^ 2 / 4) (R₀ ^ 2 / 4 - c₀ ^ 2) hα₀ hβ₀)) ∧
    (∃ (hα₁ : 0 < R₁ ^ 2 / 4) (hβ₁ : R₁ ^ 2 / 4 - c₁ ^ 2 ≠ 0),
      IsThreePonceletPair { center := pt c₁ 0, radius := R₁ }
        (CentralConic.standardConic (R₁ ^ 2 / 4) (R₁ ^ 2 / 4 - c₁ ^ 2) hα₁ hβ₁)) ∧
    R₂ = 2 * |c₂| ∧ R₂ ^ 2 / 4 - c₂ ^ 2 = 0 := by
  intro R c c₀ R₀ c₁ R₁ c₂ R₂
  have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hgt4 : 4 < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hlt5 : Real.sqrt 17 < 5 := by nlinarith [Real.sqrt_nonneg 17]
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  have h4c2 : 4 * c ^ 2 = 4 - 2 * c := by dsimp [c]; linear_combination hs17 / 4
  have hc₀ : c₀ = c := rfl
  have hR₀ : R₀ = 1 := rfl
  have h0_pos : 0 < R₀ := by rw [hR₀]; norm_num
  have h0_ne : R₀ ^ 2 ≠ 4 * c₀ ^ 2 := by rw [hR₀, hc₀]; linarith
  have h0_bnd : 2 * |c₀| < 3 * R₀ := by rw [hR₀, hc₀, abs_of_pos hc_pos]; linarith
  have h3m2c : 0 < 3 - 2 * c := by linarith
  have h1_sub : 1 ^ 2 - 4 * c ^ 2 = -(3 - 2 * c) := by linarith
  have hc₁ : c₁ = -2 / (3 - 2 * c) := by
    change tangentialStepC c 1 = -2 / (3 - 2 * c)
    rw [tangentialStepC_def, h1_sub]
    have h2 : c * (5 * 1 ^ 2 - 4 * c ^ 2) = 2 := by
      calc c * (5 * 1 ^ 2 - 4 * c ^ 2) = c * (5 - (4 - 2 * c)) := by rw [one_pow, mul_one, h4c2]
        _ = (4 * c ^ 2 + 2 * c) / 2 := by ring
        _ = 2 := by rw [h4c2]; ring
    rw [h2, div_neg, neg_div]
  have hR₁ : R₁ = 2 / (3 - 2 * c) := by
    change tangentialStepR c 1 = 2 / (3 - 2 * c)
    rw [tangentialStepR_def, h1_sub, abs_neg, abs_of_pos h3m2c]
    ring
  have hc₁_eq : c₁ = -R₁ := by rw [hc₁, hR₁]; ring
  have h1_pos : 0 < R₁ := by rw [hR₁]; exact div_pos (by norm_num) h3m2c
  have h1_abs : |c₁| = R₁ := by rw [hc₁_eq, abs_neg, abs_of_pos h1_pos]
  have h1_ne : R₁ ^ 2 ≠ 4 * c₁ ^ 2 := by
    rw [hc₁_eq]; nlinarith [sq_pos_of_pos h1_pos]
  have h1_bnd : 2 * |c₁| < 3 * R₁ := by rw [h1_abs]; linarith
  have hden2 : R₁ ^ 2 - 4 * (-R₁) ^ 2 = -(3 * R₁ ^ 2) := by ring
  have hc₂ : c₂ = R₁ / 3 := by
    change tangentialStepC c₁ R₁ = R₁ / 3
    rw [tangentialStepC_def, hc₁_eq, hden2]
    field_simp [h1_pos.ne']
    ring
  have hR₂ : R₂ = 2 * R₁ / 3 := by
    change tangentialStepR c₁ R₁ = 2 * R₁ / 3
    rw [tangentialStepR_def, hc₁_eq, hden2, abs_neg, abs_of_pos (by positivity : 0 < 3 * R₁ ^ 2)]
    field_simp [h1_pos.ne']
  have h2_rel : R₂ = 2 * |c₂| := by
    rw [hc₂, hR₂, abs_of_pos (by positivity : 0 < R₁ / 3)]
    ring
  have h2_deg : R₂ ^ 2 / 4 - c₂ ^ 2 = 0 := by rw [h2_rel, mul_pow, sq_abs]; ring
  obtain ⟨_, hPair₀⟩ := standardFocal_isThreePonceletPair c₀ R₀ h0_pos h0_ne h0_bnd
  obtain ⟨_, hPair₁⟩ := standardFocal_isThreePonceletPair c₁ R₁ h1_pos h1_ne h1_bnd
  exact ⟨h0_pos, h0_ne, h0_bnd, h1_pos, h1_ne, h1_abs, h1_bnd,
    ⟨by positivity, fun h ↦ h0_ne (by linarith), hPair₀⟩,
    ⟨by positivity, fun h ↦ h1_ne (by linarith), hPair₁⟩, h2_rel, h2_deg⟩

end Corollary61

/-! ### Section 6.2: Dimensionless Poncelet Iteration Dynamics (`eq:dynamics`) -/

section DynamicsErrata

/-- Exact dimensionless ratio `c' / R'` for `0 < R` and `R^2 ≠ 4 c^2`, showing the missing sign
factor `sgn(1 - 4 x^2)` omitted in `eq:dynamics`. -/
theorem poncelet_dynamics_true_ratio {c R : ℝ} (hR : 0 < R) (hRc : R ^ 2 ≠ 4 * c ^ 2) :
    tangentialStepC c R / tangentialStepR c R = tangentialDynamicsTrue (c / R) := by
  rw [tangentialStepC_def, tangentialStepR_def, tangentialDynamicsTrue_def]
  set x := c / R
  have hc : c = R * x := (mul_div_cancel₀ c hR.ne').symm
  have hx_ne : 1 - 4 * x ^ 2 ≠ 0 := by
    intro h
    apply hRc
    calc R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
      _ = R ^ 2 * (4 * (c / R) ^ 2) := by rw [sub_eq_zero.mp h]
      _ = 4 * c ^ 2 := by field_simp [hR.ne']
  have hden : R ^ 2 - 4 * c ^ 2 = R ^ 2 * (1 - 4 * x ^ 2) := by
    rw [hc]; ring
  have habs : |R ^ 2 - 4 * c ^ 2| = R ^ 2 * |1 - 4 * x ^ 2| := by
    rw [hden, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
  have hratio :
      (c * (5 * R ^ 2 - 4 * c ^ 2) / (R ^ 2 - 4 * c ^ 2)) /
        (2 * R ^ 3 / |R ^ 2 - 4 * c ^ 2|) =
      (|1 - 4 * x ^ 2| / (1 - 4 * x ^ 2)) * x * (5 - 4 * x ^ 2) / 2 := by
    rw [habs, hden, hc, div_div_div_eq,
      show (R * x * (5 * R ^ 2 - 4 * (R * x) ^ 2)) * (R ^ 2 * |1 - 4 * x ^ 2|) =
          (R ^ 3 * R ^ 2) * (|1 - 4 * x ^ 2| * x * (5 - 4 * x ^ 2)) by ring,
      show (R ^ 2 * (1 - 4 * x ^ 2)) * (2 * R ^ 3) =
          (R ^ 3 * R ^ 2) * (2 * (1 - 4 * x ^ 2)) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 3 hR.ne') (pow_ne_zero 2 hR.ne')),
      div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [hratio]
  by_cases hpos : 0 < 1 - 4 * x ^ 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), abs_of_pos hpos, div_self hpos.ne']
  · have hneg : 1 - 4 * x ^ 2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx_ne
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), abs_of_neg hneg, neg_div,
      div_self hneg.ne]

/-- Explicit discrepancy at `c = 1, R = 4` (`x = 1/4`): the true ratio is `19/32`, whereas
`tangentialDynamicsAuthor (1/4) = 19/24`. -/
theorem poncelet_dynamics_author_ne_true :
    tangentialStepC 1 4 / tangentialStepR 1 4 = 19 / 32 ∧
    tangentialDynamicsTrue (1 / 4) = 19 / 32 ∧
    tangentialDynamicsAuthor (1 / 4) = 19 / 24 ∧
    tangentialDynamicsTrue (1 / 4) ≠ tangentialDynamicsAuthor (1 / 4) := by
  rw [tangentialStepC_def, tangentialStepR_def, tangentialDynamicsTrue_def,
    tangentialDynamicsAuthor_def]
  norm_num

/-- Fixed points of the author's formula `tangentialDynamicsAuthor`: `x = 0` is the unique real
fixed point (away from `4 x^2 = 1`). -/
theorem tangentialDynamicsAuthor_fixed_points {x : ℝ} (hx : 4 * x ^ 2 ≠ 1) :
    tangentialDynamicsAuthor x = x ↔ x = 0 := by
  rw [tangentialDynamicsAuthor_def]
  have hden : 2 * (1 - 4 * x ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx.symm)
  rw [div_eq_iff hden]
  have hpoly : x * (5 - 4 * x ^ 2) - x * (2 * (1 - 4 * x ^ 2)) = x * (3 + 4 * x ^ 2) := by ring
  constructor
  · intro h
    have hmul : x * (3 + 4 * x ^ 2) = 0 := by linarith [hpoly]
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  · rintro rfl
    ring

/-- Nonzero fixed points of the true dynamics `tangentialDynamicsTrue`: both `±√7 / 2` lie
strictly inside the Poncelet validity interval `(-3/2, 3/2)` and are fixed points. -/
theorem tangentialDynamicsTrue_nonzero_fixed_points :
    let x₁ := Real.sqrt 7 / 2
    let x₂ := -Real.sqrt 7 / 2
    x₁ ≠ 0 ∧ x₁ ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) ∧ tangentialDynamicsTrue x₁ = x₁ ∧
    x₂ ≠ 0 ∧ x₂ ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) ∧ tangentialDynamicsTrue x₂ = x₂ := by
  intro x₁ x₂
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hgt2 : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hlt3 : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7]
  have hfix : ∀ u : ℝ, 4 * u ^ 2 = 7 → tangentialDynamicsTrue u = u := by
    intro u hu
    have hneg : ¬ (0 < 1 - 4 * u ^ 2) := by linarith
    rw [tangentialDynamicsTrue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), hu]
    ring
  refine ⟨by dsimp [x₁]; positivity, ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩,
    hfix x₁ (by dsimp [x₁]; linear_combination hs7), by dsimp [x₂]; linarith,
    ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩,
    hfix x₂ (by dsimp [x₂]; linear_combination hs7)⟩

/-- Counterexample to monotonicity toward `1/2` on `(0, 1/2)` (`main.tex:1308`): starting at
`x₀ = 1/4 ∈ (0, 1/2)`, both `tangentialDynamicsTrue` and `tangentialDynamicsAuthor` exceed `1/2`
at step `1` (`19/32 > 1/2` and `19/24 > 1/2`) and become negative (`< x₀`) at step `2`. -/
theorem tangentialDynamics_not_monotone_to_half :
    let x₀ : ℝ := 1 / 4
    x₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    (1 / 2 : ℝ) < tangentialDynamicsTrue x₀ ∧
    tangentialDynamicsTrue (tangentialDynamicsTrue x₀) < 0 ∧
    tangentialDynamicsTrue (tangentialDynamicsTrue x₀) < x₀ ∧
    (1 / 2 : ℝ) < tangentialDynamicsAuthor x₀ ∧
    tangentialDynamicsAuthor (tangentialDynamicsAuthor x₀) < 0 ∧
    tangentialDynamicsAuthor (tangentialDynamicsAuthor x₀) < x₀ := by
  simp only [Set.mem_Ioo, tangentialDynamicsTrue_def, tangentialDynamicsAuthor_def]
  norm_num

end DynamicsErrata

end Papers.arxiv_2603_28822
