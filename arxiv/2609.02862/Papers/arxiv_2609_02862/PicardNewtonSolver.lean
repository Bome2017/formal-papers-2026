module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Rebholz, J. Reyes, J. Whitehead,
   "Continuous data assimilation in steady Navier-Stokes equations with unknown viscosity:
   robust and efficient solvers and fast parameter recovery", arXiv:2609.02862,
   https://arxiv.org/abs/2609.02862. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02862.Framework
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CDA-Picard + CDA-Newton Nonlinear Solver Analysis

This module formalizes Section 4 (`sec: Analysis`) of L. Rebholz, J. Reyes, and J. Whitehead,
*Continuous data assimilation in steady Navier–Stokes equations with unknown viscosity:
robust and efficient solvers and fast parameter recovery* (`arXiv:2609.02862`).

## Main declarations

- `IsCdaPicardStep` and `existsUnique_cdaPicardStep`: weak formulation of Step 1 (CDA-Picard,
  `\eqref{CDAPicard}`) and unique solvability via Lax–Milgram (`IsCoercive.existsUnique_forall_eq`).
- `IsCdaNewtonStep` and `existsUnique_cdaNewtonStep`: weak formulation of Step 2 (CDA-Newton,
  `\eqref{CDANewton}`) and unique solvability via Lax–Milgram under small observation spacing `H`.
- `cda_picard_stability`, `cdaPicardBound`, and `norm_le_cdaPicardBound`: a priori stability
  bound (`lem: CDA_P_Stab`, `\eqref{CDAPicard0}`) and uniform gradient bound `C_{u,f}`
  (`\eqref{eq: cuf}`) for the CDA-Picard step.
- `cdaSolverAlpha`: dimensionless data-dependent parameter `α = M * ν_hat⁻¹ * C_{u,f}`.
- `cda_newton_picard_diff`: one-step error bound between the CDA-Newton iterate and its
  CDA-Picard predictor (`Lemma5`).
- `cda_picard_newton_convergence` and `cda_picard_newton_quadratic_decay`: quadratic convergence
  recurrence (`Thm: CDA-Picard_res`, `\eqref{thm3}`) in the weighted `‖·‖_*` norm and doubly
  exponential decay within the convergence basin.

## Source correspondence

- `main2.tex` Section 4 (`sec: Analysis`, lines 343–630), equations `CDAPicard` (lines 349–353)
  and `CDANewton` (lines 357–358), Lemma `lem: CDA_P_Stab` (lines 365–405), equation `eq: cuf`
  (line 410), Lemma `Lemma5` (lines 418–449), and Theorem `Thm: CDA-Picard_res`
  (lines 459–630).

## Source discrepancies

- In `main2.tex:557` (`\eqref{CDAN4b}`), one factor of `ν_hat` is dropped when applying Young's
  inequality (`4 α^4 λ⁻¹ ν_hat` instead of `2 α^4 λ⁻¹ ν_hat^2`), propagating to
  `8 α^4 C_I^2 H^2` instead of `8 α^4 C_I^2 H^2 ν_hat` in `main2.tex:568`. Consequently, the
  mesh condition `H < ν_hat^{1/2} / (16 α^2 C_I)` (`main2.tex:461`) requires `H < 1 / (16 α^2 C_I)`
  when `ν_hat > 1`, and absorbing `(ν_hat / 16) ‖e_{k+1}‖^2 + (λ / 2) ‖ι e_{k+1}‖^2` into
  `‖e_{k+1}‖_*^2` scales the right-hand side by `4` rather than `2` (leading constant `64`
  instead of `32`, and `1024` instead of `512`).
- In `main2.tex:603` (`\eqref{eq: eP3}`), the trilinear continuity constant `M` from Lemma `TRIL`
  and two factors of `2 * ν_hat⁻¹` are omitted, propagating to `128 C_I H ν_hat⁻² α^4 ‖e_k‖_*^4`
  instead of `512 M^2 C_I H ν_hat⁻⁴ α^4 ‖e_k‖_*^4` in `main2.tex:618` and
  `4096 M^2 C_I^2 H^2 α^6 ν_hat⁻⁴ ‖e_k‖_*^6` instead of
  `32768 M^4 C_I^2 H^2 α^6 ν_hat⁻⁶ ‖e_k‖_*^6` in `\eqref{thm3}`.
-/

public section

namespace Papers.arxiv_2609_02862

section AlgebraicHelpers

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma young_four_three {A B ε : ℝ} (hε : 0 < ε) :
    A * B ^ 3 ≤ (27 / 4) * ε⁻¹ ^ 3 * A ^ 4 + (ε / 4) * B ^ 4 := by
  have hsq : 0 ≤ (ε * B - 3 * A) ^ 2 * (2 * (ε * B) ^ 2 + (ε * B + 3 * A) ^ 2) := by
    positivity
  have hrew : 12 * ε ^ 3 * ((27 / 4) * ε⁻¹ ^ 3 * A ^ 4 + (ε / 4) * B ^ 4) =
      81 * A ^ 4 + 3 * ε ^ 4 * B ^ 4 := by field_simp [hε.ne']; ring
  have hid : 12 * ε ^ 3 * (A * B ^ 3) ≤
      12 * ε ^ 3 * ((27 / 4) * ε⁻¹ ^ 3 * A ^ 4 + (ε / 4) * B ^ 4) := by
    rw [hrew]
    linarith [show (ε * B - 3 * A) ^ 2 * (2 * (ε * B) ^ 2 + (ε * B + 3 * A) ^ 2) =
      81 * A ^ 4 + 3 * ε ^ 4 * B ^ 4 - 12 * ε ^ 3 * (A * B ^ 3) by ring]
  exact le_of_mul_le_mul_left hid (by positivity)

private lemma cdaCoercivityConst_eq_nu_div {ν_hat μ C_I H_mesh : ℝ}
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ) :
    cdaCoercivityConst ν_hat μ C_I H_mesh = ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) := by
  rw [cdaCoercivityConst_def, min_eq_right]
  linarith [show ν_hat / (4 * C_I ^ 2 * H_mesh ^ 2) =
    (ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2)) / 2 by ring]

private lemma norm_sq_le_of_star_le {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) {ν_hat lam B : ℝ} (hν : 0 < ν_hat) (hlam : 0 ≤ lam) (φ : V)
    (hB : cdaStarNormSq ι ν_hat lam φ ≤ B) :
    ‖φ‖ ^ 2 ≤ 4 * ν_hat⁻¹ * B := by
  have hgrad := grad_norm_sq_le_cdaStarNormSq ι (ν_hat := ν_hat) hlam φ
  have hmul : 4 * ν_hat⁻¹ * ((ν_hat / 4) * ‖φ‖ ^ 2) ≤ 4 * ν_hat⁻¹ * B := by gcongr; linarith
  have hrew : 4 * ν_hat⁻¹ * ((ν_hat / 4) * ‖φ‖ ^ 2) = ‖φ‖ ^ 2 := by field_simp [hν.ne']
  linarith

private lemma inner_interp_sub_diff {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (a b u χ : V) :
    inner ℝ (I_H (ι (a - u))) (I_H (ι χ)) - inner ℝ (I_H (ι (b - u))) (I_H (ι χ)) =
      inner ℝ (I_H (ι (a - b))) (I_H (ι χ)) := by
  rw [← inner_sub_left, ← map_sub, ← map_sub, show (a - u) - (b - u) = a - b by abel]

private lemma trilinear_diff_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ v₁ u₀ v₀ χ : V) :
    b u₁ v₁ χ - b u₀ v₀ χ = b u₁ (v₁ - v₀) χ + b (u₁ - u₀) v₀ χ := by
  have h1 : b u₁ v₁ χ = b u₁ (v₁ - v₀) χ + b u₁ v₀ χ := by
    conv_lhs => rw [show v₁ = (v₁ - v₀) + v₀ by abel]
    simp only [map_add, LinearMap.add_apply]
  have h2 : b u₁ v₀ χ = b (u₁ - u₀) v₀ χ + b u₀ v₀ χ := by
    conv_lhs => arg 1; arg 1; rw [show u₁ = (u₁ - u₀) + u₀ by abel]
    simp only [map_add, LinearMap.add_apply]
  linarith

end AlgebraicHelpers

section PicardAndNewtonSteps

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak formulation of Step 1 (CDA-Picard, `\eqref{CDAPicard}`, `main2.tex:349-353`):
given `v_k : V`, `v_tilde : V` satisfies
`ν_hat * inner ℝ v_tilde χ + b v_k v_tilde χ + μ * inner ℝ (I_H (ι (v_tilde - u))) (I_H (ι χ))`
`= f χ` for all `χ : V`. -/
@[expose] def IsCdaPicardStep (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H)
    (ν_hat μ : ℝ) (u : V) (f : StrongDual ℝ V) (v_k v_tilde : V) : Prop :=
  ∀ χ : V,
    ν_hat * inner ℝ v_tilde χ + b v_k v_tilde χ +
      μ * inner ℝ (I_H (ι (v_tilde - u))) (I_H (ι χ)) = f χ

theorem isCdaPicardStep_iff (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H)
    (ν_hat μ : ℝ) (u : V) (f : StrongDual ℝ V) (v_k v_tilde : V) :
    IsCdaPicardStep b ι I_H ν_hat μ u f v_k v_tilde ↔
      ∀ χ : V,
        ν_hat * inner ℝ v_tilde χ + b v_k v_tilde χ +
          μ * inner ℝ (I_H (ι (v_tilde - u))) (I_H (ι χ)) = f χ :=
  Iff.rfl

/-- Weak formulation of Step 2 (CDA-Newton, `\eqref{CDANewton}`, `main2.tex:357-358`):
given `v_tilde : V`, `v_next : V` satisfies
`ν_hat * inner ℝ v_next χ + b v_tilde v_next χ + b v_next v_tilde χ - b v_tilde v_tilde χ +`
`μ * inner ℝ (I_H (ι (v_next - u))) (I_H (ι χ)) = f χ` for all `χ : V`. -/
@[expose] def IsCdaNewtonStep (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H)
    (ν_hat μ : ℝ) (u : V) (f : StrongDual ℝ V) (v_tilde v_next : V) : Prop :=
  ∀ χ : V,
    ν_hat * inner ℝ v_next χ + b v_tilde v_next χ + b v_next v_tilde χ -
      b v_tilde v_tilde χ + μ * inner ℝ (I_H (ι (v_next - u))) (I_H (ι χ)) = f χ

theorem isCdaNewtonStep_iff (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H)
    (ν_hat μ : ℝ) (u : V) (f : StrongDual ℝ V) (v_tilde v_next : V) :
    IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde v_next ↔
      ∀ χ : V,
        ν_hat * inner ℝ v_next χ + b v_tilde v_next χ + b v_next v_tilde χ -
          b v_tilde v_tilde χ + μ * inner ℝ (I_H (ι (v_next - u))) (I_H (ι χ)) = f χ :=
  Iff.rfl

private lemma inner_nudging_bound (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (w χ : V) :
    |ν_hat * inner ℝ w χ| + |μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| ≤
      (|ν_hat| + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ := by
  have h1 : |ν_hat * inner ℝ w χ| ≤ |ν_hat| * ‖w‖ * ‖χ‖ := by
    rw [abs_mul, mul_assoc]; gcongr; exact abs_real_inner_le_norm w χ
  have hin : |inner ℝ (I_H (ι w)) (I_H (ι χ))| ≤
      (‖I_H.comp ι‖ * ‖w‖) * (‖I_H.comp ι‖ * ‖χ‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (ContinuousLinearMap.le_opNorm (I_H.comp ι) w)
        (ContinuousLinearMap.le_opNorm (I_H.comp ι) χ) (norm_nonneg _) (by positivity))
  have h3 : |μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| ≤ |μ| * ‖I_H.comp ι‖ ^ 2 * ‖w‖ * ‖χ‖ := by
    rw [abs_mul]
    calc |μ| * |inner ℝ (I_H (ι w)) (I_H (ι χ))|
        ≤ |μ| * ((‖I_H.comp ι‖ * ‖w‖) * (‖I_H.comp ι‖ * ‖χ‖)) := by gcongr
      _ = |μ| * ‖I_H.comp ι‖ ^ 2 * ‖w‖ * ‖χ‖ := by ring
  linarith [show (|ν_hat| + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ =
    |ν_hat| * ‖w‖ * ‖χ‖ + |μ| * ‖I_H.comp ι‖ ^ 2 * ‖w‖ * ‖χ‖ by ring]

private noncomputable def cdaPicardBilin
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (v_k : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun χ ↦
            ν_hat * inner ℝ w χ + b v_k w χ + μ * inner ℝ (I_H (ι w)) (I_H (ι χ))
          map_add' := fun _ _ ↦ by simp only [inner_add_right, map_add]; ring
          map_smul' := fun _ _ ↦ by
            simp only [real_inner_smul_right, map_smul, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left,
          map_add]; ring
      map_smul' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          real_inner_smul_left, map_smul, smul_eq_mul]; ring }
    (|ν_hat| + M * ‖v_k‖ + |μ| * ‖I_H.comp ι‖ ^ 2)
    (fun w χ ↦ by
      rw [Real.norm_eq_abs]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have htri : |ν_hat * inner ℝ w χ + b v_k w χ + μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| ≤
          |ν_hat * inner ℝ w χ| + |μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| + |b v_k w χ| := by
        linarith [abs_add_le (ν_hat * inner ℝ w χ + b v_k w χ)
          (μ * inner ℝ (I_H (ι w)) (I_H (ι χ))),
          abs_add_le (ν_hat * inner ℝ w χ) (b v_k w χ)]
      linarith [inner_nudging_bound ι I_H ν_hat μ w χ, hb.abs_bound_grad v_k w χ,
        show (|ν_hat| + M * ‖v_k‖ + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ =
          (|ν_hat| + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ + M * ‖v_k‖ * ‖w‖ * ‖χ‖ by ring])

private noncomputable def cdaPicardRhs
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (μ : ℝ) (u : V) (f : StrongDual ℝ V) :
    StrongDual ℝ V :=
  f + μ • ((innerSL ℝ (I_H (ι u))).comp (I_H.comp ι))

/-- Unique solvability of Step 1 (CDA-Picard, `\eqref{CDAPicard}`, `main2.tex:349-353`) via the
Lax–Milgram theorem (`IsCoercive.existsUnique_forall_eq`). -/
theorem existsUnique_cdaPicardStep [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 ≤ μ)
    (u : V) (f : StrongDual ℝ V) (v_k : V) :
    ∃! v_tilde : V, IsCdaPicardStep b ι I_H ν_hat μ u f v_k v_tilde := by
  let B := cdaPicardBilin (ι := ι) (b := b) (M := M) I_H ν_hat μ v_k
  let ℓ := cdaPicardRhs ι I_H μ u f
  have hcoerc : IsCoercive B := by
    refine ⟨ν_hat, hν, fun w ↦ ?_⟩
    change ν_hat * ‖w‖ * ‖w‖ ≤
      ν_hat * inner ℝ w w + b v_k w w + μ * inner ℝ (I_H (ι w)) (I_H (ι w))
    rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hnonneg : 0 ≤ μ * ‖I_H (ι w)‖ ^ 2 := by positivity
    nlinarith [sq (‖w‖)]
  obtain ⟨v_tilde, hv_eq, hv_uniq⟩ := hcoerc.existsUnique_forall_eq ℓ
  refine ⟨v_tilde, fun χ ↦ ?_, fun w hw ↦ hv_uniq w fun χ ↦ ?_⟩
  · have h := hv_eq χ
    change ν_hat * inner ℝ v_tilde χ + b v_k v_tilde χ +
        μ * inner ℝ (I_H (ι v_tilde)) (I_H (ι χ)) =
      f χ + μ * inner ℝ (I_H (ι u)) (I_H (ι χ)) at h
    rw [map_sub, map_sub, inner_sub_left]; linarith
  · have h := hw χ
    change ν_hat * inner ℝ w χ + b v_k w χ + μ * inner ℝ (I_H (ι w)) (I_H (ι χ)) =
      f χ + μ * inner ℝ (I_H (ι u)) (I_H (ι χ))
    rw [map_sub, map_sub, inner_sub_left] at h; linarith

private noncomputable def cdaNewtonBilin
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (v_tilde : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun χ ↦
            ν_hat * inner ℝ w χ + b v_tilde w χ + b w v_tilde χ +
              μ * inner ℝ (I_H (ι w)) (I_H (ι χ))
          map_add' := fun _ _ ↦ by simp only [inner_add_right, map_add]; ring
          map_smul' := fun _ _ ↦ by
            simp only [real_inner_smul_right, map_smul, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left,
          map_add]; ring
      map_smul' := fun _ _ ↦ by
        ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          real_inner_smul_left, map_smul, smul_eq_mul]; ring }
    (|ν_hat| + 2 * M * ‖v_tilde‖ + |μ| * ‖I_H.comp ι‖ ^ 2)
    (fun w χ ↦ by
      rw [Real.norm_eq_abs]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have htri : |ν_hat * inner ℝ w χ + b v_tilde w χ + b w v_tilde χ +
            μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| ≤
          |ν_hat * inner ℝ w χ| + |μ * inner ℝ (I_H (ι w)) (I_H (ι χ))| +
            |b v_tilde w χ| + |b w v_tilde χ| := by
        linarith [abs_add_le (ν_hat * inner ℝ w χ + b v_tilde w χ + b w v_tilde χ)
          (μ * inner ℝ (I_H (ι w)) (I_H (ι χ))),
          abs_add_le (ν_hat * inner ℝ w χ + b v_tilde w χ) (b w v_tilde χ),
          abs_add_le (ν_hat * inner ℝ w χ) (b v_tilde w χ)]
      linarith [inner_nudging_bound ι I_H ν_hat μ w χ, hb.abs_bound_grad v_tilde w χ,
        hb.abs_bound_grad w v_tilde χ,
        show (|ν_hat| + 2 * M * ‖v_tilde‖ + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ =
          (|ν_hat| + |μ| * ‖I_H.comp ι‖ ^ 2) * ‖w‖ * ‖χ‖ +
            M * ‖v_tilde‖ * ‖w‖ * ‖χ‖ + M * ‖w‖ * ‖v_tilde‖ * ‖χ‖ by ring])

private noncomputable def cdaNewtonRhs
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    (I_H : H →L[ℝ] H) (μ : ℝ) (u : V) (f : StrongDual ℝ V) (v_tilde : V) :
    StrongDual ℝ V :=
  f + (b v_tilde v_tilde).mkContinuous (M * ‖v_tilde‖ * ‖v_tilde‖)
        (fun χ ↦ hb.abs_bound_grad v_tilde v_tilde χ) +
    μ • ((innerSL ℝ (I_H (ι u))).comp (I_H.comp ι))

/-- Unique solvability of Step 2 (CDA-Newton, `\eqref{CDANewton}`, `main2.tex:357-358`) via the
Lax–Milgram theorem (`IsCoercive.existsUnique_forall_eq`) under the small-`H` and large-`μ`
coercivity regime. -/
theorem existsUnique_cdaNewtonStep [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    (u : V) (f : StrongDual ℝ V) (v_tilde : V)
    (hH_small : 27 * M ^ 4 * ‖v_tilde‖ ^ 4 * C_I ^ 2 * H_mesh ^ 2 ≤ ν_hat ^ 4)
    (hμ_large : (27 / 2) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 ≤ μ) :
    ∃! v_next : V, IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde v_next := by
  let B := cdaNewtonBilin (ι := ι) (b := b) (M := M) I_H ν_hat μ v_tilde
  let ℓ := cdaNewtonRhs (ι := ι) (b := b) (M := M) I_H μ u f v_tilde
  have hCI : 0 < C_I := hI.C_I_pos
  have hH : 0 < H_mesh := hI.H_pos
  have hlam_ge : (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 ≤
      cdaCoercivityConst ν_hat μ C_I H_mesh := by
    rw [cdaCoercivityConst_def, le_min_iff]
    refine ⟨by linarith, (le_div_iff₀ (by positivity)).mpr ?_⟩
    have hmul : (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * (4 * C_I ^ 2 * H_mesh ^ 2) *
        ν_hat ^ 3 ≤ ν_hat * ν_hat ^ 3 := by
      have hrew : (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * (4 * C_I ^ 2 * H_mesh ^ 2) *
          ν_hat ^ 3 = 27 * M ^ 4 * ‖v_tilde‖ ^ 4 * C_I ^ 2 * H_mesh ^ 2 := by
        field_simp [hν.ne']
      rw [hrew]; linarith [show ν_hat * ν_hat ^ 3 = ν_hat ^ 4 by ring]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hcoerc : IsCoercive B := by
    refine ⟨ν_hat / 4, by positivity, fun w ↦ ?_⟩
    change (ν_hat / 4) * ‖w‖ * ‖w‖ ≤
      ν_hat * inner ℝ w w + b v_tilde w w + b w v_tilde w +
        μ * inner ℝ (I_H (ι w)) (I_H (ι w))
    rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hlow :=
      cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ w
    have hneg : -b w v_tilde w ≤ M * ‖ι w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) * ‖v_tilde‖ * ‖w‖ :=
      (neg_le_abs _).trans (hb.abs_bound_left_half w v_tilde w)
    have h43 := young_four_three (A := M * ‖v_tilde‖ * ‖ι w‖ ^ (1 / 2 : ℝ))
      (B := ‖w‖ ^ (1 / 2 : ℝ)) hν
    have hw3 : (‖w‖ ^ (1 / 2 : ℝ)) ^ 3 = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ := by
      calc (‖w‖ ^ (1 / 2 : ℝ)) ^ 3 = ‖w‖ ^ (1 / 2 : ℝ) * (‖w‖ ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ := by rw [rpow_half_sq (norm_nonneg w)]
    have hA4 : (‖ι w‖ ^ (1 / 2 : ℝ)) ^ 4 = ‖ι w‖ ^ 2 := by
      calc (‖ι w‖ ^ (1 / 2 : ℝ)) ^ 4 = ((‖ι w‖ ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
        _ = ‖ι w‖ ^ 2 := by rw [rpow_half_sq (norm_nonneg _)]
    have hB4 : (‖w‖ ^ (1 / 2 : ℝ)) ^ 4 = ‖w‖ ^ 2 := by
      calc (‖w‖ ^ (1 / 2 : ℝ)) ^ 4 = ((‖w‖ ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
        _ = ‖w‖ ^ 2 := by rw [rpow_half_sq (norm_nonneg _)]
    have hyoung : M * ‖ι w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) * ‖v_tilde‖ * ‖w‖ ≤
        (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * ‖ι w‖ ^ 2 + (ν_hat / 4) * ‖w‖ ^ 2 := by
      have hprod : M * ‖ι w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) * ‖v_tilde‖ * ‖w‖ =
          (M * ‖v_tilde‖ * ‖ι w‖ ^ (1 / 2 : ℝ)) * (‖w‖ ^ (1 / 2 : ℝ)) ^ 3 := by rw [hw3]; ring
      have hlhs : (27 / 4) * ν_hat⁻¹ ^ 3 * (M * ‖v_tilde‖ * ‖ι w‖ ^ (1 / 2 : ℝ)) ^ 4 =
          (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * ‖ι w‖ ^ 2 := by
        calc (27 / 4) * ν_hat⁻¹ ^ 3 * (M * ‖v_tilde‖ * ‖ι w‖ ^ (1 / 2 : ℝ)) ^ 4
            = (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * (‖ι w‖ ^ (1 / 2 : ℝ)) ^ 4 := by
              ring
          _ = (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * ‖ι w‖ ^ 2 := by rw [hA4]
      rw [hprod, ← hlhs, ← hB4]; exact h43
    have hι_absorb : (27 / 4) * M ^ 4 * ‖v_tilde‖ ^ 4 * ν_hat⁻¹ ^ 3 * ‖ι w‖ ^ 2 ≤
        cdaCoercivityConst ν_hat μ C_I H_mesh * ‖ι w‖ ^ 2 := by gcongr
    have hsq : (ν_hat / 4) * ‖w‖ * ‖w‖ = (ν_hat / 4) * ‖w‖ ^ 2 := by ring
    linarith
  obtain ⟨v_next, hv_eq, hv_uniq⟩ := hcoerc.existsUnique_forall_eq ℓ
  refine ⟨v_next, fun χ ↦ ?_, fun w hw ↦ hv_uniq w fun χ ↦ ?_⟩
  · have h := hv_eq χ
    change ν_hat * inner ℝ v_next χ + b v_tilde v_next χ + b v_next v_tilde χ +
        μ * inner ℝ (I_H (ι v_next)) (I_H (ι χ)) =
      f χ + b v_tilde v_tilde χ + μ * inner ℝ (I_H (ι u)) (I_H (ι χ)) at h
    rw [map_sub, map_sub, inner_sub_left]; linarith
  · have h := hw χ
    change ν_hat * inner ℝ w χ + b v_tilde w χ + b w v_tilde χ +
        μ * inner ℝ (I_H (ι w)) (I_H (ι χ)) =
      f χ + b v_tilde v_tilde χ + μ * inner ℝ (I_H (ι u)) (I_H (ι χ))
    rw [map_sub, map_sub, inner_sub_left] at h; linarith

end PicardAndNewtonSteps

section StabilityAndOneStep

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A priori stability bound for Step 1 (CDA-Picard, `lem: CDA_P_Stab`, `\eqref{CDAPicard0}`,
`main2.tex:365-405`):
`(ν_hat / 2) * ‖v_tilde‖^2 + lam * ‖ι v_tilde‖^2 ≤ ν_hat⁻¹ * ‖f‖^2 + μ * ‖I_H (ι u)‖^2`. -/
theorem cda_picard_stability
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v_k v_tilde : V}
    (hv : IsCdaPicardStep b ι I_H ν_hat μ u f v_k v_tilde) :
    (ν_hat / 2) * ‖v_tilde‖ ^ 2 + cdaCoercivityConst ν_hat μ C_I H_mesh * ‖ι v_tilde‖ ^ 2 ≤
      ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2 := by
  have heq := hv v_tilde
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, map_sub, map_sub, inner_sub_left,
    real_inner_self_eq_norm_sq] at heq
  have hf_bound : f v_tilde ≤ (ν_hat⁻¹ / 2) * ‖f‖ ^ 2 + (ν_hat / 2) * ‖v_tilde‖ ^ 2 := by
    have h1 : f v_tilde ≤ ‖f‖ * ‖v_tilde‖ :=
      le_trans (Real.le_norm_self (f v_tilde)) (f.le_opNorm v_tilde)
    have h2 : 0 ≤ (ν_hat⁻¹ / 2) * (‖f‖ - ν_hat * ‖v_tilde‖) ^ 2 := by positivity
    have h3 : (ν_hat⁻¹ / 2) * (‖f‖ - ν_hat * ‖v_tilde‖) ^ 2 =
        (ν_hat⁻¹ / 2) * ‖f‖ ^ 2 + (ν_hat / 2) * ‖v_tilde‖ ^ 2 - ‖f‖ * ‖v_tilde‖ := by
      field_simp [hν.ne']; ring
    linarith
  have hI_bound : μ * inner ℝ (I_H (ι u)) (I_H (ι v_tilde)) ≤
      (μ / 2) * ‖I_H (ι u)‖ ^ 2 + (μ / 2) * ‖I_H (ι v_tilde)‖ ^ 2 := by
    have h1 := real_inner_le_norm (I_H (ι u)) (I_H (ι v_tilde))
    have h2 : 0 ≤ (μ / 2) * (‖I_H (ι u)‖ - ‖I_H (ι v_tilde)‖) ^ 2 := by positivity
    nlinarith
  have hlow :=
    cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ v_tilde
  linarith

/-- Uniform gradient bound
`C_{u,f} := (2 * μ * ν_hat⁻¹ * ‖I_H (ι u)‖^2 + 2 * ν_hat⁻¹^2 * ‖f‖^2)^{1/2}`
for Step 1 CDA-Picard iterates (`\eqref{eq: cuf}`, `main2.tex:410`). -/
@[expose] noncomputable def cdaPicardBound (ν_hat μ : ℝ)
    (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) : ℝ :=
  Real.sqrt (2 * μ * ν_hat⁻¹ * ‖I_H (ι u)‖ ^ 2 + 2 * ν_hat⁻¹ ^ 2 * ‖f‖ ^ 2)

theorem cdaPicardBound_def (ν_hat μ : ℝ)
    (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) :
    cdaPicardBound ν_hat μ I_H ι u f =
      Real.sqrt (2 * μ * ν_hat⁻¹ * ‖I_H (ι u)‖ ^ 2 + 2 * ν_hat⁻¹ ^ 2 * ‖f‖ ^ 2) :=
  rfl

theorem cdaPicardBound_nonneg (ν_hat μ : ℝ)
    (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) :
    0 ≤ cdaPicardBound ν_hat μ I_H ι u f :=
  Real.sqrt_nonneg _

/-- Any Step 1 CDA-Picard solution satisfies `‖v_tilde‖ ≤ cdaPicardBound ν_hat μ I_H ι u f`
(`\eqref{eq: cuf}`, `main2.tex:410`). -/
theorem norm_le_cdaPicardBound
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v_k v_tilde : V}
    (hv : IsCdaPicardStep b ι I_H ν_hat μ u f v_k v_tilde) :
    ‖v_tilde‖ ≤ cdaPicardBound ν_hat μ I_H ι u f := by
  have hstab :=
    cda_picard_stability (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ hv
  have hlam_nn : 0 ≤ cdaCoercivityConst ν_hat μ C_I H_mesh :=
    cdaCoercivityConst_nonneg hν.le hμ.le
  have hlam : 0 ≤ cdaCoercivityConst ν_hat μ C_I H_mesh / 2 := by positivity
  have hstab2 : cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh / 2) v_tilde ≤
      (ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2) / 2 := by
    rw [cdaStarNormSq_def]; linarith
  have hsq2 := norm_sq_le_of_star_le ι hν hlam v_tilde hstab2
  have hhalf : ‖v_tilde‖ ^ 2 ≤
      2 * μ * ν_hat⁻¹ * ‖I_H (ι u)‖ ^ 2 + 2 * ν_hat⁻¹ ^ 2 * ‖f‖ ^ 2 := by
    linarith [show 4 * ν_hat⁻¹ * ((ν_hat⁻¹ * ‖f‖ ^ 2 + μ * ‖I_H (ι u)‖ ^ 2) / 2) =
      2 * μ * ν_hat⁻¹ * ‖I_H (ι u)‖ ^ 2 + 2 * ν_hat⁻¹ ^ 2 * ‖f‖ ^ 2 by ring]
  rw [cdaPicardBound_def, ← Real.sqrt_sq (norm_nonneg v_tilde)]
  exact Real.sqrt_le_sqrt hhalf

/-- Data-dependent parameter `α = M * ν_hat⁻¹ * C_{u,f}` (`main2.tex:414`). -/
@[expose] noncomputable def cdaSolverAlpha (M ν_hat μ : ℝ)
    (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) : ℝ :=
  M * ν_hat⁻¹ * cdaPicardBound ν_hat μ I_H ι u f

theorem cdaSolverAlpha_def (M ν_hat μ : ℝ)
    (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) :
    cdaSolverAlpha M ν_hat μ I_H ι u f =
      M * ν_hat⁻¹ * cdaPicardBound ν_hat μ I_H ι u f :=
  rfl

theorem cdaSolverAlpha_nonneg {M : ℝ} (hM : 0 ≤ M) {ν_hat : ℝ} (hν : 0 ≤ ν_hat)
    (μ : ℝ) (I_H : H →L[ℝ] H) (ι : V →L[ℝ] H) (u : V) (f : StrongDual ℝ V) :
    0 ≤ cdaSolverAlpha M ν_hat μ I_H ι u f := by
  unfold cdaSolverAlpha
  have h1 := cdaPicardBound_nonneg ν_hat μ I_H ι u f
  positivity

/-- One-step error estimate between the CDA-Newton iterate `v_next` and its CDA-Picard input
`v_tilde` (`Lemma5`, `main2.tex:418-449`):
`(ν_hat / 4) * ‖v_next - v_tilde‖^2 + lam * ‖ι (v_next - v_tilde)‖^2 ≤`
`ν_hat * α^2 * ‖v_next - v_prev‖^2`. -/
theorem cda_newton_picard_diff
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v_prev v_tilde v_next : V}
    (hpic : IsCdaPicardStep b ι I_H ν_hat μ u f v_prev v_tilde)
    (hnewt : IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde v_next) :
    (ν_hat / 4) * ‖v_next - v_tilde‖ ^ 2 +
      cdaCoercivityConst ν_hat μ C_I H_mesh * ‖ι (v_next - v_tilde)‖ ^ 2 ≤
      ν_hat * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ‖v_next - v_prev‖ ^ 2 := by
  set d := v_next - v_tilde
  set e := v_next - v_prev
  have heq_chi : ∀ χ : V,
      ν_hat * inner ℝ d χ + μ * inner ℝ (I_H (ι d)) (I_H (ι χ)) +
        b v_tilde d χ + b e v_tilde χ = 0 := by
    intro χ
    have hp := (isCdaPicardStep_iff _ _ _ _ _ _ _ _ _).mp hpic χ
    have hn := (isCdaNewtonStep_iff _ _ _ _ _ _ _ _ _).mp hnewt χ
    have hb1 : b v_tilde v_next χ = b v_tilde d χ + b v_tilde v_tilde χ := by
      conv_lhs => rw [show v_next = d + v_tilde by simp [d]]; simp
    have hb2 : b v_next v_tilde χ = b e v_tilde χ + b v_prev v_tilde χ := by
      conv_lhs => arg 1; arg 1; rw [show v_next = e + v_prev by simp [e]]
      simp only [map_add, LinearMap.add_apply]
    have hinner : inner ℝ d χ = inner ℝ v_next χ - inner ℝ v_tilde χ :=
      inner_sub_left (𝕜 := ℝ) v_next v_tilde χ
    have hinterp : inner ℝ (I_H (ι (v_next - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v_tilde - u))) (I_H (ι χ)) = inner ℝ (I_H (ι d)) (I_H (ι χ)) :=
      inner_interp_sub_diff ι I_H v_next v_tilde u χ
    linear_combination hn - hp + ν_hat * hinner - μ * hinterp - hb1 - hb2
  have hd_eq := heq_chi d
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hd_eq
  have hlow :=
    cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ d
  have hv_bound :=
    norm_le_cdaPicardBound (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
      hν hμ hpic
  set Cuf := cdaPicardBound ν_hat μ I_H ι u f
  have hM : 0 ≤ M := hb.M_pos.le
  have hrhs1 : -b e v_tilde d ≤ M * Cuf * ‖e‖ * ‖d‖ := by
    have hneg : -b e v_tilde d ≤ M * ‖e‖ * ‖v_tilde‖ * ‖d‖ :=
      (neg_le_abs _).trans (hb.abs_bound_grad e v_tilde d)
    have hmul : M * ‖e‖ * ‖v_tilde‖ * ‖d‖ ≤ M * ‖e‖ * Cuf * ‖d‖ := by gcongr
    linarith [show M * ‖e‖ * Cuf * ‖d‖ = M * Cuf * ‖e‖ * ‖d‖ by ring]
  have hyoung : M * Cuf * ‖e‖ * ‖d‖ ≤
      ν_hat⁻¹ * M ^ 2 * Cuf ^ 2 * ‖e‖ ^ 2 + (ν_hat / 4) * ‖d‖ ^ 2 := by
    have hsq : 0 ≤ ν_hat⁻¹ * (M * Cuf * ‖e‖ - (ν_hat / 2) * ‖d‖) ^ 2 := by positivity
    have hrew : ν_hat⁻¹ * (M * Cuf * ‖e‖ - (ν_hat / 2) * ‖d‖) ^ 2 =
        ν_hat⁻¹ * M ^ 2 * Cuf ^ 2 * ‖e‖ ^ 2 + (ν_hat / 4) * ‖d‖ ^ 2 -
          M * Cuf * ‖e‖ * ‖d‖ := by field_simp [hν.ne']; ring
    linarith
  have halpha : ν_hat⁻¹ * M ^ 2 * Cuf ^ 2 * ‖e‖ ^ 2 =
      ν_hat * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ‖e‖ ^ 2 := by
    rw [cdaSolverAlpha_def]; field_simp [hν.ne']; ring
  linarith

end StabilityAndOneStep

section QuadraticConvergence

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma picard_diff_star_bound
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    {u : V} {f : StrongDual ℝ V} {v_prev v_cur v_tilde_cur v_tilde_next : V}
    (hpic_cur : IsCdaPicardStep b ι I_H ν_hat μ u f v_prev v_tilde_cur)
    (hpic_next : IsCdaPicardStep b ι I_H ν_hat μ u f v_cur v_tilde_next) :
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh)
        (v_tilde_next - v_tilde_cur) ≤
      2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v_cur - v_prev) := by
  set et := v_tilde_next - v_tilde_cur
  set e := v_cur - v_prev
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  set α := cdaSolverAlpha M ν_hat μ I_H ι u f
  have hCI : 0 < C_I := hI.C_I_pos
  have hH : 0 < H_mesh := hI.H_pos
  have heq_chi : ∀ χ : V,
      ν_hat * inner ℝ et χ + b v_cur et χ + b e v_tilde_cur χ +
        μ * inner ℝ (I_H (ι et)) (I_H (ι χ)) = 0 := fun χ ↦ by
    have hp1 := (isCdaPicardStep_iff _ _ _ _ _ _ _ _ _).mp hpic_next χ
    have hp0 := (isCdaPicardStep_iff _ _ _ _ _ _ _ _ _).mp hpic_cur χ
    have hinner : inner ℝ et χ = inner ℝ v_tilde_next χ - inner ℝ v_tilde_cur χ :=
      inner_sub_left (𝕜 := ℝ) v_tilde_next v_tilde_cur χ
    have hinterp : inner ℝ (I_H (ι (v_tilde_next - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v_tilde_cur - u))) (I_H (ι χ)) = inner ℝ (I_H (ι et)) (I_H (ι χ)) :=
      inner_interp_sub_diff ι I_H v_tilde_next v_tilde_cur u χ
    have hb : b v_cur v_tilde_next χ - b v_prev v_tilde_cur χ =
        b v_cur et χ + b e v_tilde_cur χ :=
      trilinear_diff_split b v_cur v_tilde_next v_prev v_tilde_cur χ
    linear_combination hp1 - hp0 + ν_hat * hinner - μ * hinterp - hb
  have het_eq := heq_chi et
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at het_eq
  have hlow :=
    cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ et
  have hv_bound :=
    norm_le_cdaPicardBound (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
      hν hμ hpic_cur
  have hM : 0 ≤ M := hb.M_pos.le
  have hrhs1 : -b e v_tilde_cur et ≤
      ν_hat * α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) * ‖et‖ := by
    have hneg : -b e v_tilde_cur et ≤
        M * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖v_tilde_cur‖ * ‖et‖ :=
      (neg_le_abs _).trans (hb.abs_bound_left_half e v_tilde_cur et)
    have hstep : M * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) * ‖v_tilde_cur‖ * ‖et‖ ≤
        M * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) *
          cdaPicardBound ν_hat μ I_H ι u f * ‖et‖ := by gcongr
    have hrew : M * ‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ) *
        cdaPicardBound ν_hat μ I_H ι u f * ‖et‖ =
        ν_hat * α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) * ‖et‖ := by
      dsimp [α]; rw [cdaSolverAlpha_def]; field_simp [hν.ne']
    linarith
  have hyoung1 : ν_hat * α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) * ‖et‖ ≤
      α ^ 2 * ν_hat * ‖ι e‖ * ‖e‖ + (ν_hat / 4) * ‖et‖ ^ 2 := by
    have hsq : 0 ≤ ν_hat * (α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) - ‖et‖ / 2) ^ 2 := by
      positivity
    have hrew : ν_hat * (α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) - ‖et‖ / 2) ^ 2 =
        α ^ 2 * ν_hat * ‖ι e‖ * ‖e‖ + (ν_hat / 4) * ‖et‖ ^ 2 -
          ν_hat * α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) * ‖et‖ := by
      calc ν_hat * (α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) - ‖et‖ / 2) ^ 2
          = α ^ 2 * ν_hat * ((‖ι e‖ ^ (1 / 2 : ℝ)) ^ 2 * (‖e‖ ^ (1 / 2 : ℝ)) ^ 2) +
              (ν_hat / 4) * ‖et‖ ^ 2 -
              ν_hat * α * (‖ι e‖ ^ (1 / 2 : ℝ) * ‖e‖ ^ (1 / 2 : ℝ)) * ‖et‖ := by ring
        _ = _ := by rw [rpow_half_sq (norm_nonneg _), rpow_half_sq (norm_nonneg _)]; ring
    linarith
  have hyoung2 : α ^ 2 * ν_hat * ‖ι e‖ * ‖e‖ ≤
      2 * C_I * H_mesh * α ^ 2 * cdaStarNormSq ι ν_hat lam e := by
    have hsq : 0 ≤ α ^ 2 * ν_hat * (C_I * H_mesh / 2) *
        (‖e‖ - (C_I * H_mesh)⁻¹ * ‖ι e‖) ^ 2 := by positivity
    have hrew : 2 * C_I * H_mesh * α ^ 2 * cdaStarNormSq ι ν_hat lam e -
        α ^ 2 * ν_hat * ‖ι e‖ * ‖e‖ =
        α ^ 2 * ν_hat * (C_I * H_mesh / 2) * (‖e‖ - (C_I * H_mesh)⁻¹ * ‖ι e‖) ^ 2 := by
      rw [cdaStarNormSq_def]; dsimp [lam]; rw [cdaCoercivityConst_eq_nu_div hμ_large]
      field_simp [hCI.ne', hH.ne', hν.ne']; ring
    linarith
  rw [cdaStarNormSq_def]; linarith

private lemma predictor_prev_diff_bound
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    {u : V} {f : StrongDual ℝ V} {v_prev v_cur v_tilde_cur v_tilde_next : V}
    (hpic_cur : IsCdaPicardStep b ι I_H ν_hat μ u f v_prev v_tilde_cur)
    (hnewt_cur : IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde_cur v_cur)
    (hpic_next : IsCdaPicardStep b ι I_H ν_hat μ u f v_cur v_tilde_next) :
    ‖v_tilde_next - v_cur‖ ^ 2 ≤
      512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 *
        cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v_cur - v_prev) ^ 2 := by
  set d := v_tilde_next - v_cur
  set et := v_tilde_next - v_tilde_cur
  set e := v_cur - v_prev
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  set α := cdaSolverAlpha M ν_hat μ I_H ι u f
  have hCI : 0 < C_I := hI.C_I_pos
  have hH : 0 < H_mesh := hI.H_pos
  have hM : 0 ≤ M := hb.M_pos.le
  have hα : 0 ≤ α := cdaSolverAlpha_nonneg hM hν.le μ I_H ι u f
  have hlam : 0 ≤ lam := cdaCoercivityConst_nonneg hν.le hμ.le
  have heq_chi : ∀ χ : V,
      ν_hat * inner ℝ d χ + μ * inner ℝ (I_H (ι d)) (I_H (ι χ)) +
        b (v_cur - v_tilde_cur) et χ + b v_tilde_cur d χ = 0 := fun χ ↦ by
    have hp := (isCdaPicardStep_iff _ _ _ _ _ _ _ _ _).mp hpic_next χ
    have hn := (isCdaNewtonStep_iff _ _ _ _ _ _ _ _ _).mp hnewt_cur χ
    have hb1 : b v_cur v_tilde_next χ - b v_cur v_tilde_cur χ =
        b (v_cur - v_tilde_cur) et χ + b v_tilde_cur et χ := by
      have h1 := trilinear_diff_split b v_cur v_tilde_next v_cur v_tilde_cur χ
      rw [sub_self, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero] at h1
      have h2 : b v_cur et χ = b (v_cur - v_tilde_cur) et χ + b v_tilde_cur et χ := by
        conv_lhs => arg 1; arg 1; rw [show v_cur = (v_cur - v_tilde_cur) + v_tilde_cur by abel]
        simp only [map_add, LinearMap.add_apply]
      linarith
    have hb2 : b v_tilde_cur d χ = b v_tilde_cur et χ - b v_tilde_cur (v_cur - v_tilde_cur) χ := by
      rw [show d = et - (v_cur - v_tilde_cur) by dsimp [d, et]; abel]; simp
    have hb3 : b v_tilde_cur v_cur χ - b v_tilde_cur v_tilde_cur χ =
        b v_tilde_cur (v_cur - v_tilde_cur) χ := by simp
    have hinner : inner ℝ d χ = inner ℝ v_tilde_next χ - inner ℝ v_cur χ :=
      inner_sub_left (𝕜 := ℝ) v_tilde_next v_cur χ
    have hinterp : inner ℝ (I_H (ι (v_tilde_next - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v_cur - u))) (I_H (ι χ)) = inner ℝ (I_H (ι d)) (I_H (ι χ)) :=
      inner_interp_sub_diff ι I_H v_tilde_next v_cur u χ
    linear_combination hp - hn + ν_hat * hinner - μ * hinterp - hb1 + hb2 + hb3
  have hd_eq := heq_chi d
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hd_eq
  have hlow :=
    cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ d
  have hneg : -b (v_cur - v_tilde_cur) et d ≤ M * ‖v_cur - v_tilde_cur‖ * ‖et‖ * ‖d‖ :=
    (neg_le_abs _).trans (hb.abs_bound_grad (v_cur - v_tilde_cur) et d)
  have hyoung : M * ‖v_cur - v_tilde_cur‖ * ‖et‖ * ‖d‖ ≤
      ν_hat⁻¹ * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 + (ν_hat / 4) * ‖d‖ ^ 2 := by
    have hsq : 0 ≤ ν_hat⁻¹ * (M * ‖v_cur - v_tilde_cur‖ * ‖et‖ - (ν_hat / 2) * ‖d‖) ^ 2 := by
      positivity
    have hrew : ν_hat⁻¹ * (M * ‖v_cur - v_tilde_cur‖ * ‖et‖ - (ν_hat / 2) * ‖d‖) ^ 2 =
        ν_hat⁻¹ * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 + (ν_hat / 4) * ‖d‖ ^ 2 -
          M * ‖v_cur - v_tilde_cur‖ * ‖et‖ * ‖d‖ := by field_simp [hν.ne']; ring
    linarith
  have hd_sq : ‖d‖ ^ 2 ≤ 4 * ν_hat⁻¹ ^ 2 * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 := by
    have hd_star : cdaStarNormSq ι ν_hat lam d ≤
        ν_hat⁻¹ * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 := by
      rw [cdaStarNormSq_def]; linarith
    linarith [norm_sq_le_of_star_le ι hν hlam d hd_star,
      show 4 * ν_hat⁻¹ * (ν_hat⁻¹ * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2) =
        4 * ν_hat⁻¹ ^ 2 * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 by ring]
  have hdiff_star : ‖v_cur - v_tilde_cur‖ ^ 2 ≤
      16 * α ^ 2 * ν_hat⁻¹ * cdaStarNormSq ι ν_hat lam e := by
    have h1 := norm_sq_le_of_star_le ι hν hlam (v_cur - v_tilde_cur)
      (cda_newton_picard_diff (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
        hν hμ hpic_cur hnewt_cur)
    have h2 := norm_sq_le_of_star_le ι hν hlam e le_rfl
    have hrew1 : 4 * ν_hat⁻¹ * (ν_hat * α ^ 2 * ‖e‖ ^ 2) = 4 * α ^ 2 * ‖e‖ ^ 2 := by
      field_simp [hν.ne']
    calc ‖v_cur - v_tilde_cur‖ ^ 2 ≤ 4 * α ^ 2 * ‖e‖ ^ 2 := by linarith
      _ ≤ 4 * α ^ 2 * (4 * ν_hat⁻¹ * cdaStarNormSq ι ν_hat lam e) := by gcongr
      _ = 16 * α ^ 2 * ν_hat⁻¹ * cdaStarNormSq ι ν_hat lam e := by ring
  have het_sq : ‖et‖ ^ 2 ≤
      8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e := by
    have h1 := norm_sq_le_of_star_le ι hν hlam et
      (picard_diff_star_bound (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
        hν hμ hμ_large hpic_cur hpic_next)
    linarith [show 4 * ν_hat⁻¹ * (2 * C_I * H_mesh * α ^ 2 * cdaStarNormSq ι ν_hat lam e) =
      8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e by ring]
  calc ‖d‖ ^ 2 ≤ 4 * ν_hat⁻¹ ^ 2 * M ^ 2 * ‖v_cur - v_tilde_cur‖ ^ 2 * ‖et‖ ^ 2 := hd_sq
    _ ≤ 4 * ν_hat⁻¹ ^ 2 * M ^ 2 *
          (16 * α ^ 2 * ν_hat⁻¹ * cdaStarNormSq ι ν_hat lam e) *
          (8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e) := by
        have hS : 0 ≤ cdaStarNormSq ι ν_hat lam e := cdaStarNormSq_nonneg ι hν.le hlam e
        gcongr
    _ = 512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 * α ^ 4 *
          cdaStarNormSq ι ν_hat lam e ^ 2 := by ring

private lemma newton_step_star_bound
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    {u : V} {f : StrongDual ℝ V}
    {v_prev v_cur v_next v_tilde_cur v_tilde_next : V}
    (hpic_cur : IsCdaPicardStep b ι I_H ν_hat μ u f v_prev v_tilde_cur)
    (hnewt_cur : IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde_cur v_cur)
    (hpic_next : IsCdaPicardStep b ι I_H ν_hat μ u f v_cur v_tilde_next)
    (hnewt_next : IsCdaNewtonStep b ι I_H ν_hat μ u f v_tilde_next v_next)
    (hH_small_sq : 128 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 * C_I ^ 2 * H_mesh ^ 2 ≤ 1) :
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v_next - v_cur) ≤
      64 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ν_hat⁻¹ ^ 2 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v_cur - v_prev) *
        (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) := by
  set e_next := v_next - v_cur
  set e_cur := v_cur - v_prev
  set et := v_tilde_next - v_tilde_cur
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  set α := cdaSolverAlpha M ν_hat μ I_H ι u f
  have hCI : 0 < C_I := hI.C_I_pos
  have hH : 0 < H_mesh := hI.H_pos
  have hM : 0 ≤ M := hb.M_pos.le
  have hα : 0 ≤ α := cdaSolverAlpha_nonneg hM hν.le μ I_H ι u f
  have hlam : 0 ≤ lam := cdaCoercivityConst_nonneg hν.le hμ.le
  have hlam_pos : 0 < lam := cdaCoercivityConst_pos hν hμ hCI hH
  have heq_chi : ∀ χ : V,
      ν_hat * inner ℝ e_next χ + μ * inner ℝ (I_H (ι e_next)) (I_H (ι χ)) +
        b v_tilde_next e_next χ - b et (v_tilde_cur - v_cur) χ +
        b e_next v_tilde_next χ - b (v_tilde_next - v_cur) et χ = 0 := fun χ ↦ by
    have hn1 := (isCdaNewtonStep_iff _ _ _ _ _ _ _ _ _).mp hnewt_next χ
    have hn0 := (isCdaNewtonStep_iff _ _ _ _ _ _ _ _ _).mp hnewt_cur χ
    have hc1 : b et v_cur χ - b et v_tilde_cur χ = -b et (v_tilde_cur - v_cur) χ := by
      have h1 : b et v_cur χ - b et v_tilde_cur χ = b et (v_cur - v_tilde_cur) χ := by
        simp only [map_sub, LinearMap.sub_apply]
      rw [h1, show v_cur - v_tilde_cur = -(v_tilde_cur - v_cur) by abel]
      simp only [map_neg, LinearMap.neg_apply]
    have hc2 : b v_cur et χ - b v_tilde_next et χ = -b (v_tilde_next - v_cur) et χ := by
      have h1 : b v_cur et χ - b v_tilde_next et χ = b (v_cur - v_tilde_next) et χ := by simp
      rw [h1, show v_cur - v_tilde_next = -(v_tilde_next - v_cur) by abel]; simp
    have hinner : inner ℝ e_next χ = inner ℝ v_next χ - inner ℝ v_cur χ :=
      inner_sub_left (𝕜 := ℝ) v_next v_cur χ
    have hinterp : inner ℝ (I_H (ι (v_next - u))) (I_H (ι χ)) -
        inner ℝ (I_H (ι (v_cur - u))) (I_H (ι χ)) = inner ℝ (I_H (ι e_next)) (I_H (ι χ)) :=
      inner_interp_sub_diff ι I_H v_next v_cur u χ
    have hb1 : b v_tilde_next v_next χ - b v_tilde_cur v_cur χ =
        b v_tilde_next e_next χ + b et v_cur χ :=
      trilinear_diff_split b v_tilde_next v_next v_tilde_cur v_cur χ
    have hb2a : b v_next v_tilde_next χ - b v_cur v_tilde_next χ = b e_next v_tilde_next χ := by
      simp [e_next]
    have hb2b : b v_cur v_tilde_next χ - b v_cur v_tilde_cur χ = b v_cur et χ := by
      simp [et]
    have hb3 : b v_tilde_next v_tilde_next χ - b v_tilde_cur v_tilde_cur χ =
        b v_tilde_next et χ + b et v_tilde_cur χ :=
      trilinear_diff_split b v_tilde_next v_tilde_next v_tilde_cur v_tilde_cur χ
    linear_combination hn1 - hn0 + ν_hat * hinner - μ * hinterp - hb1 - hb2a - hb2b + hb3 -
      hc1 - hc2
  have he_eq := heq_chi e_next
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he_eq
  have hlow :=
    cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh) hν hμ e_next
  have het_sq : ‖et‖ ^ 2 ≤
      8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e_cur := by
    have h1 := norm_sq_le_of_star_le ι hν hlam et
      (picard_diff_star_bound (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
        hν hμ hμ_large hpic_cur hpic_next)
    linarith [show 4 * ν_hat⁻¹ * (2 * C_I * H_mesh * α ^ 2 * cdaStarNormSq ι ν_hat lam e_cur) =
      8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e_cur by ring]
  have hS_ecur : 0 ≤ cdaStarNormSq ι ν_hat lam e_cur := cdaStarNormSq_nonneg ι hν.le hlam e_cur
  have h13 : b et (v_tilde_cur - v_cur) e_next + b (v_tilde_next - v_cur) et e_next ≤
      (ν_hat / 4) * ‖e_next‖ ^ 2 +
        16 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_cur *
          (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) := by
    have ha := (le_abs_self _).trans (hb.abs_bound_grad et (v_tilde_cur - v_cur) e_next)
    have hb' : b (v_tilde_next - v_cur) et e_next ≤
        M * ‖et‖ * ‖v_tilde_next - v_cur‖ * ‖e_next‖ := by
      linarith [(le_abs_self _).trans (hb.abs_bound_grad (v_tilde_next - v_cur) et e_next),
        show M * ‖v_tilde_next - v_cur‖ * ‖et‖ * ‖e_next‖ =
          M * ‖et‖ * ‖v_tilde_next - v_cur‖ * ‖e_next‖ by ring]
    have hy1 : M * ‖et‖ * ‖v_tilde_cur - v_cur‖ * ‖e_next‖ ≤
        (ν_hat / 8) * ‖e_next‖ ^ 2 +
          2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 * ‖v_tilde_cur - v_cur‖ ^ 2 := by
      have hsq : 0 ≤ 2 * ν_hat⁻¹ *
          (M * ‖et‖ * ‖v_tilde_cur - v_cur‖ - (ν_hat / 4) * ‖e_next‖) ^ 2 := by positivity
      have hrew : 2 * ν_hat⁻¹ *
          (M * ‖et‖ * ‖v_tilde_cur - v_cur‖ - (ν_hat / 4) * ‖e_next‖) ^ 2 =
          (ν_hat / 8) * ‖e_next‖ ^ 2 +
            2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 * ‖v_tilde_cur - v_cur‖ ^ 2 -
            M * ‖et‖ * ‖v_tilde_cur - v_cur‖ * ‖e_next‖ := by field_simp [hν.ne']; ring
      linarith
    have hy2 : M * ‖et‖ * ‖v_tilde_next - v_cur‖ * ‖e_next‖ ≤
        (ν_hat / 8) * ‖e_next‖ ^ 2 +
          2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 * ‖v_tilde_next - v_cur‖ ^ 2 := by
      have hsq : 0 ≤ 2 * ν_hat⁻¹ *
          (M * ‖et‖ * ‖v_tilde_next - v_cur‖ - (ν_hat / 4) * ‖e_next‖) ^ 2 := by positivity
      have hrew : 2 * ν_hat⁻¹ *
          (M * ‖et‖ * ‖v_tilde_next - v_cur‖ - (ν_hat / 4) * ‖e_next‖) ^ 2 =
          (ν_hat / 8) * ‖e_next‖ ^ 2 +
            2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 * ‖v_tilde_next - v_cur‖ ^ 2 -
            M * ‖et‖ * ‖v_tilde_next - v_cur‖ * ‖e_next‖ := by field_simp [hν.ne']; ring
      linarith
    have hsub : 2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 *
          (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) ≤
        16 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_cur *
          (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) := by
      calc 2 * ν_hat⁻¹ * M ^ 2 * ‖et‖ ^ 2 *
            (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2)
          ≤ 2 * ν_hat⁻¹ * M ^ 2 *
              (8 * C_I * H_mesh * ν_hat⁻¹ * α ^ 2 * cdaStarNormSq ι ν_hat lam e_cur) *
              (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) := by gcongr
        _ = _ := by ring
    linarith
  have hterm2 : -b e_next v_tilde_next e_next ≤
      (ν_hat / 8) * ‖e_next‖ ^ 2 + (lam / 2) * ‖ι e_next‖ ^ 2 +
        8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat * ‖e_next‖ ^ 2 := by
    have hv_next :=
      norm_le_cdaPicardBound (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
        hν hμ hpic_next
    have hb2 := (neg_le_abs _).trans (hb.abs_bound_right_half e_next v_tilde_next e_next)
    have hb2' : -b e_next v_tilde_next e_next ≤
        α * ν_hat * ‖e_next‖ * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) := by
      have hstep :
          M * ‖e_next‖ * ‖v_tilde_next‖ * ‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ) ≤
          M * ‖e_next‖ * cdaPicardBound ν_hat μ I_H ι u f *
            ‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ) := by gcongr
      have hrew : M * ‖e_next‖ * cdaPicardBound ν_hat μ I_H ι u f *
          ‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ) =
          α * ν_hat * ‖e_next‖ * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) := by
        dsimp [α]; rw [cdaSolverAlpha_def]; field_simp [hν.ne']
      linarith
    have hy2a : α * ν_hat * ‖e_next‖ * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) ≤
        (ν_hat / 8) * ‖e_next‖ ^ 2 + 2 * α ^ 2 * ν_hat * ‖e_next‖ * ‖ι e_next‖ := by
      have hsq : 0 ≤ 2 * ν_hat⁻¹ *
          (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) -
            (ν_hat / 4) * ‖e_next‖) ^ 2 := by positivity
      have hpow : (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ))) ^ 2 =
          α ^ 2 * ν_hat ^ 2 * ‖ι e_next‖ * ‖e_next‖ := by
        calc (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ))) ^ 2
            = α ^ 2 * ν_hat ^ 2 * ((‖ι e_next‖ ^ (1 / 2 : ℝ)) ^ 2 *
                (‖e_next‖ ^ (1 / 2 : ℝ)) ^ 2) := by ring
          _ = α ^ 2 * ν_hat ^ 2 * ‖ι e_next‖ * ‖e_next‖ := by
              rw [rpow_half_sq (norm_nonneg _), rpow_half_sq (norm_nonneg _)]; ring
      have hexp : 2 * ν_hat⁻¹ *
          (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) -
            (ν_hat / 4) * ‖e_next‖) ^ 2 =
          2 * ν_hat⁻¹ * (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ))) ^ 2 +
            (ν_hat / 8) * ‖e_next‖ ^ 2 -
            α * ν_hat * ‖e_next‖ * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) := by
        field_simp [hν.ne']; ring
      have hrew : 2 * ν_hat⁻¹ *
          (α * ν_hat * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) -
            (ν_hat / 4) * ‖e_next‖) ^ 2 =
          (ν_hat / 8) * ‖e_next‖ ^ 2 + 2 * α ^ 2 * ν_hat * ‖e_next‖ * ‖ι e_next‖ -
            α * ν_hat * ‖e_next‖ * (‖ι e_next‖ ^ (1 / 2 : ℝ) * ‖e_next‖ ^ (1 / 2 : ℝ)) := by
        rw [hexp, hpow]; field_simp [hν.ne']; ring
      linarith
    have hy2b : 2 * α ^ 2 * ν_hat * ‖e_next‖ * ‖ι e_next‖ ≤
        (lam / 2) * ‖ι e_next‖ ^ 2 + 8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat * ‖e_next‖ ^ 2 := by
      have hsq : 0 ≤ (2 * lam)⁻¹ * (2 * α ^ 2 * ν_hat * ‖e_next‖ - lam * ‖ι e_next‖) ^ 2 := by
        positivity
      have hlam_part : (2 * lam)⁻¹ * (2 * α ^ 2 * ν_hat * ‖e_next‖) ^ 2 =
          8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat * ‖e_next‖ ^ 2 := by
        dsimp [lam]; rw [cdaCoercivityConst_eq_nu_div hμ_large]
        field_simp [hCI.ne', hH.ne', hν.ne']; ring
      have hexp : (2 * lam)⁻¹ * (2 * α ^ 2 * ν_hat * ‖e_next‖ - lam * ‖ι e_next‖) ^ 2 =
          (2 * lam)⁻¹ * (2 * α ^ 2 * ν_hat * ‖e_next‖) ^ 2 +
            (lam / 2) * ‖ι e_next‖ ^ 2 - 2 * α ^ 2 * ν_hat * ‖e_next‖ * ‖ι e_next‖ := by
        field_simp [hlam_pos.ne']; ring
      have hrew : (2 * lam)⁻¹ * (2 * α ^ 2 * ν_hat * ‖e_next‖ - lam * ‖ι e_next‖) ^ 2 =
          (lam / 2) * ‖ι e_next‖ ^ 2 + 8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat * ‖e_next‖ ^ 2 -
            2 * α ^ 2 * ν_hat * ‖e_next‖ * ‖ι e_next‖ := by
        rw [hexp, hlam_part]; ring
      linarith
    linarith
  have hsmall_term : 8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat * ‖e_next‖ ^ 2 ≤
      (ν_hat / 16) * ‖e_next‖ ^ 2 := by
    have h1 : (8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2) * ν_hat ≤ (1 / 16) * ν_hat := by
      gcongr; linarith
    have h2 : (8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat) * ‖e_next‖ ^ 2 ≤
        (ν_hat / 16) * ‖e_next‖ ^ 2 := by gcongr; linarith
    linarith
  have hquarter : (ν_hat / 16) * ‖e_next‖ ^ 2 + (lam / 2) * ‖ι e_next‖ ^ 2 ≤
      16 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_cur *
        (‖v_tilde_cur - v_cur‖ ^ 2 + ‖v_tilde_next - v_cur‖ ^ 2) := by
    linarith
  rw [cdaStarNormSq_def]
  have hlam_norm : lam * ‖ι e_next‖ ^ 2 ≤ 4 * ((lam / 2) * ‖ι e_next‖ ^ 2) := by
    have : 0 ≤ lam * ‖ι e_next‖ ^ 2 := by positivity
    linarith
  linarith

private lemma hH_dim_sq_le {α C_I H_mesh : ℝ} (hα : 0 ≤ α) (hCI : 0 < C_I) (hH : 0 < H_mesh)
    (hH_dim : 0 < α → H_mesh < 1 / (16 * α ^ 2 * C_I)) :
    128 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · norm_num
  · have hmul : H_mesh * (16 * α ^ 2 * C_I) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (hH_dim hα_pos)
    have hsq : (H_mesh * (16 * α ^ 2 * C_I)) ^ 2 < 1 ^ 2 := by gcongr
    nlinarith [sq_nonneg (α ^ 2 * C_I * H_mesh)]

/-- Quadratic convergence recurrence for the CDA-Picard + CDA-Newton iteration
(`Thm: CDA-Picard_res`, `\eqref{thm3}`, `main2.tex:459-630`).
For every step `n : ℕ` (setting `e_n = v (n + 1) - v n` and `e_{n+1} = v (n + 2) - v (n + 1)`):
1. `‖e_{n+1}‖_*^2 ≤ 64 M^2 C_I H α^2 ν_hat⁻² ‖e_n‖_*^2`
   `* (4 α^2 ‖e_n‖^2 + 512 M^2 C_I H ν_hat⁻⁴ α^4 ‖e_n‖_*^4)`,
2. `‖e_{n+1}‖_*^2 ≤ 1024 M^2 C_I H α^4 ν_hat⁻³ ‖e_n‖_*^4`
   `+ 32768 M^4 C_I^2 H^2 α^6 ν_hat⁻⁶ ‖e_n‖_*^6`.
-/
theorem cda_picard_newton_convergence
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v v_tilde : ℕ → V}
    (hpic : ∀ n : ℕ, IsCdaPicardStep b ι I_H ν_hat μ u f (v n) (v_tilde (n + 1)))
    (hnewt : ∀ n : ℕ, IsCdaNewtonStep b ι I_H ν_hat μ u f (v_tilde (n + 1)) (v (n + 1)))
    (hH_dim : 0 < cdaSolverAlpha M ν_hat μ I_H ι u f →
      H_mesh < 1 / (16 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * C_I))
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (n : ℕ) :
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 2) - v (n + 1)) ≤
      64 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ν_hat⁻¹ ^ 2 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) *
        (4 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ‖v (n + 1) - v n‖ ^ 2 +
          512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 *
            cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 *
            cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 2) ∧
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 2) - v (n + 1)) ≤
      1024 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 * ν_hat⁻¹ ^ 3 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 2 +
      32768 * M ^ 4 * C_I ^ 2 * H_mesh ^ 2 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 6 *
        ν_hat⁻¹ ^ 6 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 3 := by
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  set α := cdaSolverAlpha M ν_hat μ I_H ι u f
  set e_n := v (n + 1) - v n
  set e_next := v (n + 2) - v (n + 1)
  have hM : 0 ≤ M := hb.M_pos.le
  have hα : 0 ≤ α := cdaSolverAlpha_nonneg hM hν.le μ I_H ι u f
  have hlam : 0 ≤ lam := cdaCoercivityConst_nonneg hν.le hμ.le
  have hstep1 := newton_step_star_bound (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
    hν hμ hμ_large (hpic n) (hnewt n) (hpic (n + 1)) (hnewt (n + 1))
    (hH_dim_sq_le hα hI.C_I_pos hI.H_pos hH_dim)
  have hdiff_cur : ‖v_tilde (n + 1) - v (n + 1)‖ ^ 2 ≤ 4 * α ^ 2 * ‖e_n‖ ^ 2 := by
    rw [norm_sub_rev]
    have h1 := norm_sq_le_of_star_le ι hν hlam (v (n + 1) - v_tilde (n + 1))
      (cda_newton_picard_diff (b := b) (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
        hν hμ (hpic n) (hnewt n))
    have hrew : 4 * ν_hat⁻¹ * (ν_hat * α ^ 2 * ‖e_n‖ ^ 2) = 4 * α ^ 2 * ‖e_n‖ ^ 2 := by
      field_simp [hν.ne']
    linarith
  have hdiff_next := predictor_prev_diff_bound (M := M) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
    hν hμ hμ_large (hpic n) (hnewt n) (hpic (n + 1))
  have hS_en : 0 ≤ cdaStarNormSq ι ν_hat lam e_n := cdaStarNormSq_nonneg ι hν.le hlam e_n
  have hCI : 0 ≤ C_I := hI.C_I_pos.le
  have hH : 0 ≤ H_mesh := hI.H_pos.le
  have hpart1 : cdaStarNormSq ι ν_hat lam e_next ≤
      64 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_n *
        (4 * α ^ 2 * ‖e_n‖ ^ 2 +
          512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 * α ^ 4 *
            cdaStarNormSq ι ν_hat lam e_n ^ 2) := by
    calc cdaStarNormSq ι ν_hat lam e_next
        ≤ 64 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_n *
            (‖v_tilde (n + 1) - v (n + 1)‖ ^ 2 + ‖v_tilde (n + 2) - v (n + 1)‖ ^ 2) := hstep1
      _ ≤ 64 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_n *
            (4 * α ^ 2 * ‖e_n‖ ^ 2 +
              512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 * α ^ 4 *
                cdaStarNormSq ι ν_hat lam e_n ^ 2) := by gcongr
  refine ⟨hpart1, ?_⟩
  have he_star := norm_sq_le_of_star_le ι hν hlam e_n le_rfl
  calc cdaStarNormSq ι ν_hat lam e_next
      ≤ 64 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_n *
          (4 * α ^ 2 * ‖e_n‖ ^ 2 +
            512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 * α ^ 4 *
              cdaStarNormSq ι ν_hat lam e_n ^ 2) := hpart1
    _ ≤ 64 * M ^ 2 * C_I * H_mesh * α ^ 2 * ν_hat⁻¹ ^ 2 * cdaStarNormSq ι ν_hat lam e_n *
          (4 * α ^ 2 * (4 * ν_hat⁻¹ * cdaStarNormSq ι ν_hat lam e_n) +
            512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 * α ^ 4 *
              cdaStarNormSq ι ν_hat lam e_n ^ 2) := by gcongr
    _ = 1024 * M ^ 2 * C_I * H_mesh * α ^ 4 * ν_hat⁻¹ ^ 3 * cdaStarNormSq ι ν_hat lam e_n ^ 2 +
          32768 * M ^ 4 * C_I ^ 2 * H_mesh ^ 2 * α ^ 6 * ν_hat⁻¹ ^ 6 *
            cdaStarNormSq ι ν_hat lam e_n ^ 3 := by ring

/-- Variant of `cda_picard_newton_convergence` recovering the source paper's mesh condition
`H < ν_hat^(1/2) / (16 α^2 C_I)` (`main2.tex:461`) whenever `ν_hat ≤ 1`. -/
theorem cda_picard_newton_convergence_of_le_one
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hν_le_one : ν_hat ≤ 1) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v v_tilde : ℕ → V}
    (hpic : ∀ n : ℕ, IsCdaPicardStep b ι I_H ν_hat μ u f (v n) (v_tilde (n + 1)))
    (hnewt : ∀ n : ℕ, IsCdaNewtonStep b ι I_H ν_hat μ u f (v_tilde (n + 1)) (v (n + 1)))
    (hH_small : 0 < cdaSolverAlpha M ν_hat μ I_H ι u f →
      H_mesh < Real.sqrt ν_hat / (16 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * C_I))
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    (n : ℕ) :
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 2) - v (n + 1)) ≤
      64 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ν_hat⁻¹ ^ 2 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) *
        (4 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * ‖v (n + 1) - v n‖ ^ 2 +
          512 * M ^ 2 * C_I * H_mesh * ν_hat⁻¹ ^ 4 *
            cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 *
            cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 2) ∧
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 2) - v (n + 1)) ≤
      1024 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 * ν_hat⁻¹ ^ 3 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 2 +
      32768 * M ^ 4 * C_I ^ 2 * H_mesh ^ 2 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 6 *
        ν_hat⁻¹ ^ 6 *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ^ 3 := by
  have hH_dim : 0 < cdaSolverAlpha M ν_hat μ I_H ι u f →
      H_mesh < 1 / (16 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * C_I) := by
    intro hα
    have hCI : 0 ≤ C_I := hI.C_I_pos.le
    have hden : 0 ≤ 16 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * C_I := by positivity
    have hsqrt : Real.sqrt ν_hat ≤ 1 := Real.sqrt_le_one.mpr hν_le_one
    exact (hH_small hα).trans_le (div_le_div_of_nonneg_right hsqrt hden)
  exact cda_picard_newton_convergence hν hμ hpic hnewt hH_dim hμ_large n

/-- Quadratic contraction corollary for the CDA-Picard + CDA-Newton iteration: whenever the
initial step error `‖v 1 - v 0‖_*^2` lies in the convergence basin (`q < 1`), the squared
weighted step errors decay doubly exponentially as
`‖v (n + 1) - v n‖_*^2 ≤ q ^ (2^n - 1) * ‖v 1 - v 0‖_*^2`. -/
theorem cda_picard_newton_quadratic_decay
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {I_H : H →L[ℝ] H} {C_I H_mesh : ℝ}
    [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ : ℝ} (hν : 0 < ν_hat) (hμ : 0 < μ)
    {u : V} {f : StrongDual ℝ V} {v v_tilde : ℕ → V}
    (hpic : ∀ n : ℕ, IsCdaPicardStep b ι I_H ν_hat μ u f (v n) (v_tilde (n + 1)))
    (hnewt : ∀ n : ℕ, IsCdaNewtonStep b ι I_H ν_hat μ u f (v_tilde (n + 1)) (v (n + 1)))
    (hH_dim : 0 < cdaSolverAlpha M ν_hat μ I_H ι u f →
      H_mesh < 1 / (16 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 2 * C_I))
    (hμ_large : ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ)
    {q : ℝ}
    (hq_def : q =
      (1024 * M ^ 2 * C_I * H_mesh * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 4 *
          ν_hat⁻¹ ^ 3 +
        32768 * M ^ 4 * C_I ^ 2 * H_mesh ^ 2 * cdaSolverAlpha M ν_hat μ I_H ι u f ^ 6 *
          ν_hat⁻¹ ^ 6 *
          cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v 1 - v 0)) *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v 1 - v 0))
    (hq_lt : q < 1) (n : ℕ) :
    cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v (n + 1) - v n) ≤
      q ^ (2 ^ n - 1) *
        cdaStarNormSq ι ν_hat (cdaCoercivityConst ν_hat μ C_I H_mesh) (v 1 - v 0) := by
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  set α := cdaSolverAlpha M ν_hat μ I_H ι u f
  set A := 1024 * M ^ 2 * C_I * H_mesh * α ^ 4 * ν_hat⁻¹ ^ 3
  set B := 32768 * M ^ 4 * C_I ^ 2 * H_mesh ^ 2 * α ^ 6 * ν_hat⁻¹ ^ 6
  set S : ℕ → ℝ := fun k ↦ cdaStarNormSq ι ν_hat lam (v (k + 1) - v k)
  have hCI : 0 ≤ C_I := hI.C_I_pos.le
  have hH : 0 ≤ H_mesh := hI.H_pos.le
  have hM : 0 ≤ M := hb.M_pos.le
  have hα : 0 ≤ α := cdaSolverAlpha_nonneg hM hν.le μ I_H ι u f
  have hlam : 0 ≤ lam := cdaCoercivityConst_nonneg hν.le hμ.le
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦ cdaStarNormSq_nonneg ι hν.le hlam (v (k + 1) - v k)
  have hq_nn : 0 ≤ q := by rw [hq_def]; have h0 := hS_nn 0; positivity
  have hq_le : q ≤ 1 := hq_lt.le
  suffices h : ∀ k : ℕ, S k ≤ S 0 ∧ S k ≤ q ^ (2 ^ k - 1) * S 0 from (h n).2
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := (cda_picard_newton_convergence (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
      hν hμ hpic hnewt hH_dim hμ_large k).2
    have hSk_le_S0 : S k ≤ S 0 := ih.1
    have hSk_pow : S k ≤ q ^ (2 ^ k - 1) * S 0 := ih.2
    have hSk_nn := hS_nn k
    have hS0_nn := hS_nn 0
    have hAB_nn : 0 ≤ A + B * S 0 := by positivity
    have hSk1_quad : S (k + 1) ≤ (A + B * S 0) * S k * S k := by
      calc S (k + 1) ≤ A * S k ^ 2 + B * S k ^ 3 := hrec
        _ = (A + B * S k) * S k * S k := by ring
        _ ≤ (A + B * S 0) * S k * S k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by gcongr) hSk_nn) hSk_nn
    have hSk1_mono : S (k + 1) ≤ S 0 := by
      calc S (k + 1) ≤ (A + B * S 0) * S k * S k := hSk1_quad
        _ ≤ (A + B * S 0) * S 0 * S 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSk_le_S0 hAB_nn) hSk_le_S0 hSk_nn
            (mul_nonneg hAB_nn hS0_nn)
        _ = q * S 0 := by rw [hq_def]
        _ ≤ 1 * S 0 := mul_le_mul_of_nonneg_right hq_le hS0_nn
        _ = S 0 := one_mul _
    refine ⟨hSk1_mono, ?_⟩
    have hexp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hpow_nn : 0 ≤ q ^ (2 ^ k - 1) * S 0 := by positivity
    calc S (k + 1) ≤ (A + B * S 0) * S k * S k := hSk1_quad
      _ ≤ (A + B * S 0) * (q ^ (2 ^ k - 1) * S 0) * (q ^ (2 ^ k - 1) * S 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSk_pow hAB_nn) hSk_pow hSk_nn
            (mul_nonneg hAB_nn hpow_nn)
      _ = q ^ (2 * (2 ^ k - 1)) * q * S 0 := by
          rw [two_mul, pow_add, hq_def]; ring
      _ = q ^ (2 * (2 ^ k - 1) + 1) * S 0 := by rw [← pow_succ]
      _ = q ^ (2 ^ (k + 1) - 1) * S 0 := by rw [hexp]

/-- Counterexample showing that for `ν_hat > 1`, the mesh condition
`H < ν_hat^(1/2) / (16 α^2 C_I)` (`main2.tex:461`) does not control the missing factor of `ν_hat`
in `8 α^4 C_I^2 H^2 ν_hat ≤ ν_hat / 16` (`main2.tex:557, 568`). -/
theorem cda_picard_newton_unscaled_mesh_counterexample :
    ∃ (ν_hat α C_I H_mesh : ℝ),
      0 < ν_hat ∧ 0 < α ∧ 0 < C_I ∧ 0 < H_mesh ∧
      H_mesh < Real.sqrt ν_hat / (16 * α ^ 2 * C_I) ∧
      ν_hat / 16 < 8 * α ^ 4 * C_I ^ 2 * H_mesh ^ 2 * ν_hat := by
  refine ⟨16, 1, 1, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16]
  norm_num

end QuadraticConvergence

end Papers.arxiv_2609_02862
