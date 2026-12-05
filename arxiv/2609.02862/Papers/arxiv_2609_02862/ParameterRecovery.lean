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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_02862.Framework
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Modified Newton Parameter Recovery Algorithm

This module formalizes Section 5 (`sec:paramrec`) and a concrete non-degenerate 3-dimensional
domain instantiation of L. Rebholz, J. Reyes, and J. Whitehead, *Continuous data assimilation in
steady Navier-Stokes equations with unknown viscosity: robust and efficient solvers and fast
parameter recovery* (`arXiv:2609.02862`).

## Main declarations

- `cdaObjective`, `cdaObjective_nonneg`, `cdaObjective_self_eq_zero`: viscosity mismatch objective
  `E(ν_hat) = (1 / 2) * ‖I_H (ι (u - v))‖ ^ 2` (`\eqref{E1}`, `main2.tex:664`).
- `IsCdaSensitivitySolution` and `existsUnique_cdaSensitivitySolution`: linear sensitivity system
  (`\eqref{dv}`, `main2.tex:674`) for `ω = ∂v / ∂ν_hat` and its well-posedness via Lax–Milgram.
- `hasDerivAt_cdaSolution_and_objective`: differentiability `HasDerivAt v ω ν_hat₀` of the CDA-NSE
  solution family and derivative formula `E'(ν_hat₀) = inner ℝ (I_H (ι ω)) (I_H (ι (v - u)))`
  (`main2.tex:668-680`).
- `cdaObjective_double_root_expansion`: local quadratic expansion of `E(ν_hat)` around the true
  viscosity `ν` (`\eqref{E1}`, `main2.tex:652-666`).
- `modifiedNewtonViscosityStep`, `modifiedNewtonIterate`, and
  `modifiedNewton_quadratic_convergence`: the modified Newton update (`\eqref{newt1}`,
  `main2.tex:684, 704`), Algorithm `modnewt` (`\label{modnewt}`, `main2.tex:691-712`), and local
  quadratic convergence for `C^3` double roots.
- `ConcreteVelocity`, `concreteEmbedding`, `concreteConvection`, `concreteInterpolant`, and
  `concrete_instantiation_jointly_valid`: explicit 3D divergence-free velocity instantiation with
  nonzero skew-symmetric trilinear form, nonzero forcing, and distinct viscosities satisfying all
  framework, well-posedness, consistency, and solver thresholds simultaneously.

## Source correspondence

- `main2.tex` Section 5 (`sec:paramrec`, lines 634–713), equations `\eqref{E1}` (line 664),
  `\eqref{dv}` (line 674), `\eqref{newt1}` (line 684), and Algorithm `modnewt` (lines 691–712).
-/

public section

namespace Papers.arxiv_2609_02862

section ObjectiveAndSensitivity

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Viscosity mismatch objective `E(ν_hat) = (1 / 2) * ‖I_H (ι (u - v))‖ ^ 2`
(`\eqref{E1}`, `main2.tex:664`). -/
@[expose] noncomputable def cdaObjective (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u v : V) : ℝ :=
  (1 / 2 : ℝ) * ‖I_H (ι (u - v))‖ ^ 2

theorem cdaObjective_def (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u v : V) :
    cdaObjective ι I_H u v = (1 / 2 : ℝ) * ‖I_H (ι (u - v))‖ ^ 2 :=
  rfl

theorem cdaObjective_nonneg (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u v : V) :
    0 ≤ cdaObjective ι I_H u v := by
  unfold cdaObjective
  positivity

@[simp]
theorem cdaObjective_self_eq_zero (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V) :
    cdaObjective ι I_H u u = 0 := by
  unfold cdaObjective
  simp

theorem cdaObjective_eq_zero_of_eq (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) {u v : V} (h : v = u) :
    cdaObjective ι I_H u v = 0 := by
  subst h
  exact cdaObjective_self_eq_zero ι I_H v

/-- Linear sensitivity equation (`\eqref{dv}`, `main2.tex:674`) for `ω = ∂v / ∂ν_hat`:
`ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ + μ * inner ℝ (I_H (ι ω)) (I_H (ι χ)) = -inner ℝ v χ`
for all `χ ∈ V`. -/
@[expose] def IsCdaSensitivitySolution (ι : V →L[ℝ] H) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (v ω : V) : Prop :=
  ∀ χ : V,
    ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ + μ * inner ℝ (I_H (ι ω)) (I_H (ι χ)) =
      -inner ℝ v χ

theorem isCdaSensitivitySolution_iff (ι : V →L[ℝ] H) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (I_H : H →L[ℝ] H) (ν_hat μ : ℝ) (v ω : V) :
    IsCdaSensitivitySolution ι b I_H ν_hat μ v ω ↔
      ∀ χ : V,
        ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ + μ * inner ℝ (I_H (ι ω)) (I_H (ι χ)) =
          -inner ℝ v χ :=
  Iff.rfl

/-- Coercivity estimate for the linearized CDA-NSE operator
`ω ↦ ν_hat * ‖ω‖ ^ 2 + μ * ‖I_H (ι ω)‖ ^ 2 + b ω v ω` under the small-data / fine-mesh threshold
`cdaCoercivityConst ν_hat μ C_I H_mesh ≥ (27 / 4) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3`. -/
private lemma sensitivity_coercivity_bound
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {I_H : H →L[ℝ] H}
    {M C_I H_mesh : ℝ}
    [hb : IsNavierStokesConvection ι b M] [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ C_v : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 < μ)
    {v : V} (hv_bound : ‖v‖ ≤ C_v)
    (hthresh : (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 ≤
      cdaCoercivityConst ν_hat μ C_I H_mesh)
    (ω : V) :
    (ν_hat / 4) * ‖ω‖ ^ 2 ≤
      ν_hat * ‖ω‖ ^ 2 + μ * ‖I_H (ι ω)‖ ^ 2 + b ω v ω := by
  have hM : 0 < M := hb.M_pos
  have hCv : 0 ≤ C_v := le_trans (norm_nonneg v) hv_bound
  set lam := cdaCoercivityConst ν_hat μ C_I H_mesh
  have hcoerc := cda_coercivity_lower_bound (ι := ι) (I_H := I_H) (C_I := C_I) (H_mesh := H_mesh)
    hν_hat hμ ω
  have hb_abs : |b ω v ω| ≤ M * ‖ι ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (1 / 2 : ℝ) * ‖v‖ * ‖ω‖ :=
    hb.abs_bound_left_half ω v ω
  have hb_le : -b ω v ω ≤ M * C_v * (‖ι ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (3 / 2 : ℝ)) := by
    have h1 : -b ω v ω ≤ |b ω v ω| := neg_le_abs _
    have h2 : M * ‖ι ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (1 / 2 : ℝ) * ‖v‖ * ‖ω‖ ≤
        M * ‖ι ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (1 / 2 : ℝ) * C_v * ‖ω‖ := by
      gcongr
    have h3 : M * ‖ι ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (1 / 2 : ℝ) * C_v * ‖ω‖ =
        M * C_v * (‖ι ω‖ ^ (1 / 2 : ℝ) * (‖ω‖ ^ (1 / 2 : ℝ) * ‖ω‖ ^ (1 : ℝ))) := by
      rw [Real.rpow_one]
      ring
    rw [← Real.rpow_add_of_nonneg (norm_nonneg ω) (by norm_num) (by norm_num)] at h3
    norm_num at h3
    linarith
  set x := ‖ι ω‖ ^ (1 / 2 : ℝ)
  set y := ‖ω‖ ^ (1 / 2 : ℝ)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (norm_nonneg _) _
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  have hx4 : x ^ 4 = ‖ι ω‖ ^ 2 := by
    have hx2 : x ^ 2 = ‖ι ω‖ := by
      dsimp [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = ‖ι ω‖ ^ 2 := by rw [hx2]
  have hy3 : y ^ 3 = ‖ω‖ ^ (3 / 2 : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hy4 : y ^ 4 = ‖ω‖ ^ 2 := by
    have hy2 : y ^ 2 = ‖ω‖ := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = ‖ω‖ ^ 2 := by rw [hy2]
  set c := 3 * M * C_v * ν_hat⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hpoly : 0 ≤ (c * x - y) ^ 2 * (c ^ 2 * x ^ 2 + 2 * c * x * y + 3 * y ^ 2) := by
    positivity
  have hyoung_poly : 4 * c * x * y ^ 3 ≤ c ^ 4 * x ^ 4 + 3 * y ^ 4 := by
    have hid : (c * x - y) ^ 2 * (c ^ 2 * x ^ 2 + 2 * c * x * y + 3 * y ^ 2) =
        c ^ 4 * x ^ 4 - 4 * c * x * y ^ 3 + 3 * y ^ 4 := by ring
    linarith
  have hyoung : M * C_v * (x * y ^ 3) ≤
      (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 * x ^ 4 + (ν_hat / 4) * y ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung_poly (show (0 : ℝ) ≤ ν_hat / 12 by positivity)
    have hlhs : (ν_hat / 12) * (4 * c * x * y ^ 3) = M * C_v * (x * y ^ 3) := by
      dsimp [c]
      field_simp [hν_hat.ne']
      ring
    have hrhs : (ν_hat / 12) * (c ^ 4 * x ^ 4 + 3 * y ^ 4) =
        (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 * x ^ 4 + (ν_hat / 4) * y ^ 4 := by
      dsimp [c]
      field_simp [hν_hat.ne']
      ring
    linarith
  rw [hx4, hy3, hy4] at hyoung
  have hlam_term :
      (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 * ‖ι ω‖ ^ 2 ≤ lam * ‖ι ω‖ ^ 2 := by
    gcongr
  linarith

/-- Bilinear form associated with the linear sensitivity equation `\eqref{dv}`. -/
private noncomputable def sensitivityBilin (ι : V →L[ℝ] H)
    (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (I_H : H →L[ℝ] H)
    (ν_hat μ : ℝ) (v : V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun ω :=
    { toFun := fun χ ↦
        ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ + μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))
      map_add' := fun χ₁ χ₂ ↦ by
        simp only [inner_add_right, map_add]
        ring
      map_smul' := fun r χ ↦ by
        simp only [inner_smul_right, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' ω₁ ω₂ := by
    ext χ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left,
      map_add, LinearMap.add_apply]
    ring
  map_smul' r ω := by
    ext χ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, inner_smul_left,
      map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, RCLike.conj_to_real]
    ring

/-- Well-posedness of the linear sensitivity system (`\eqref{dv}`, `main2.tex:674`) via the
Lax–Milgram theorem (`IsCoercive.existsUnique_forall_eq`). -/
theorem existsUnique_cdaSensitivitySolution [CompleteSpace V]
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {I_H : H →L[ℝ] H}
    {M C_I H_mesh : ℝ}
    [hb : IsNavierStokesConvection ι b M] [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat μ C_v : ℝ} (hν_hat : 0 < ν_hat) (hμ : 0 < μ)
    {v : V} (hv_bound : ‖v‖ ≤ C_v)
    (hthresh : (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 ≤
      cdaCoercivityConst ν_hat μ C_I H_mesh) :
    ∃! ω : V, IsCdaSensitivitySolution ι b I_H ν_hat μ v ω := by
  have hM : 0 < M := hb.M_pos
  set C_B := ν_hat + 2 * M * ‖v‖ + μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2 + 1
  have hC_B_pos : 0 < C_B := by positivity
  have hB_bound : ∀ ω χ : V, |sensitivityBilin ι b I_H ν_hat μ v ω χ| ≤ C_B * ‖ω‖ * ‖χ‖ := by
    intro ω χ
    change |ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ +
      μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))| ≤ _
    have h1 : |ν_hat * inner ℝ ω χ| ≤ ν_hat * ‖ω‖ * ‖χ‖ := by
      rw [abs_mul, abs_of_pos hν_hat]
      calc
        ν_hat * |inner ℝ ω χ| ≤ ν_hat * (‖ω‖ * ‖χ‖) := by
          gcongr
          exact abs_real_inner_le_norm ω χ
        _ = ν_hat * ‖ω‖ * ‖χ‖ := by ring
    have h2 : |b ω v χ| ≤ M * ‖ω‖ * ‖v‖ * ‖χ‖ := hb.abs_bound_grad ω v χ
    have h3 : |b v ω χ| ≤ M * ‖v‖ * ‖ω‖ * ‖χ‖ := hb.abs_bound_grad v ω χ
    have h4 : |μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))| ≤
        μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2 * ‖ω‖ * ‖χ‖ := by
      rw [abs_mul, abs_of_pos hμ]
      have hinner : |inner ℝ (I_H (ι ω)) (I_H (ι χ))| ≤ ‖I_H (ι ω)‖ * ‖I_H (ι χ)‖ :=
        abs_real_inner_le_norm _ _
      have hIω : ‖I_H (ι ω)‖ ≤ ‖I_H‖ * (‖ι‖ * ‖ω‖) :=
        le_trans (I_H.le_opNorm _) (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))
      have hIχ : ‖I_H (ι χ)‖ ≤ ‖I_H‖ * (‖ι‖ * ‖χ‖) :=
        le_trans (I_H.le_opNorm _) (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))
      calc
        μ * |inner ℝ (I_H (ι ω)) (I_H (ι χ))|
          ≤ μ * (‖I_H (ι ω)‖ * ‖I_H (ι χ)‖) := by gcongr
        _ ≤ μ * ((‖I_H‖ * (‖ι‖ * ‖ω‖)) * (‖I_H‖ * (‖ι‖ * ‖χ‖))) := by gcongr
        _ = μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2 * ‖ω‖ * ‖χ‖ := by ring
    calc
      |ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ + μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))|
        ≤ |ν_hat * inner ℝ ω χ + b ω v χ + b v ω χ| +
            |μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))| := abs_add_le _ _
      _ ≤ |ν_hat * inner ℝ ω χ + b ω v χ| + |b v ω χ| +
            |μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))| := by
          linarith [abs_add_le (ν_hat * inner ℝ ω χ + b ω v χ) (b v ω χ)]
      _ ≤ |ν_hat * inner ℝ ω χ| + |b ω v χ| + |b v ω χ| +
            |μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))| := by
          linarith [abs_add_le (ν_hat * inner ℝ ω χ) (b ω v χ)]
      _ ≤ ν_hat * ‖ω‖ * ‖χ‖ + M * ‖ω‖ * ‖v‖ * ‖χ‖ + M * ‖v‖ * ‖ω‖ * ‖χ‖ +
            μ * ‖I_H‖ ^ 2 * ‖ι‖ ^ 2 * ‖ω‖ * ‖χ‖ := by linarith
      _ ≤ C_B * ‖ω‖ * ‖χ‖ := by
          have : 0 ≤ ‖ω‖ * ‖χ‖ := by positivity
          dsimp [C_B]
          nlinarith
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    (sensitivityBilin ι b I_H ν_hat μ v).mkContinuous₂ C_B fun ω χ ↦ by
      rw [Real.norm_eq_abs]
      exact hB_bound ω χ
  have hB : IsCoercive B := by
    refine ⟨ν_hat / 4, by positivity, fun ω ↦ ?_⟩
    rw [LinearMap.mkContinuous₂_apply]
    have hsq : ν_hat / 4 * ‖ω‖ * ‖ω‖ = (ν_hat / 4) * ‖ω‖ ^ 2 := by ring
    rw [hsq]
    change (ν_hat / 4) * ‖ω‖ ^ 2 ≤
      ν_hat * inner ℝ ω ω + b ω v ω + b v ω ω + μ * inner ℝ (I_H (ι ω)) (I_H (ι ω))
    rw [hb.skew_self v ω, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [sensitivity_coercivity_bound (ι := ι) (b := b) (I_H := I_H) (M := M) (C_I := C_I)
      (H_mesh := H_mesh) hν_hat hμ hv_bound hthresh ω]
  convert hB.existsUnique_forall_eq (-innerSL ℝ v) using 2
  simp [IsCdaSensitivitySolution, B, sensitivityBilin]

/-- Differentiability of the CDA-NSE solution branch `v : ℝ → V` and the recovery objective
`cdaObjective ι I_H u (v s) = (1 / 2) * ‖I_H (ι (u - v s))‖ ^ 2` with respect to the viscosity
parameter `s` at `ν_hat₀ > 0` (`main2.tex:668-680`). -/
theorem hasDerivAt_cdaSolution_and_objective
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {I_H : H →L[ℝ] H}
    {M C_I H_mesh : ℝ}
    [hb : IsNavierStokesConvection ι b M] [hI : IsCdaInterpolant ι I_H C_I H_mesh]
    {ν_hat₀ μ C_v : ℝ} (hν_hat₀ : 0 < ν_hat₀) (hμ : 0 < μ)
    (f : StrongDual ℝ V) (u : V) {v : ℝ → V} {ω : V}
    (hv_sol : ∀ᶠ s in nhds ν_hat₀, ∀ χ : V,
      s * inner ℝ (v s) χ + b (v s) (v s) χ +
        μ * inner ℝ (I_H (ι (v s - u))) (I_H (ι χ)) = f χ)
    (hv_bound : ∀ᶠ s in nhds ν_hat₀, ‖v s‖ ≤ C_v)
    (hthresh : (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat₀⁻¹ ^ 3 ≤
      cdaCoercivityConst ν_hat₀ μ C_I H_mesh)
    (hω : IsCdaSensitivitySolution ι b I_H ν_hat₀ μ (v ν_hat₀) ω) :
    HasDerivAt v ω ν_hat₀ ∧
      HasDerivAt (fun s ↦ cdaObjective ι I_H u (v s))
        (inner ℝ (I_H (ι ω)) (I_H (ι (v ν_hat₀ - u)))) ν_hat₀ := by
  have hM : 0 < M := hb.M_pos
  have hv₀_sol : ∀ χ : V,
      ν_hat₀ * inner ℝ (v ν_hat₀) χ + b (v ν_hat₀) (v ν_hat₀) χ +
        μ * inner ℝ (I_H (ι (v ν_hat₀ - u))) (I_H (ι χ)) = f χ :=
    hv_sol.self_of_nhds
  have hv₀_bound : ‖v ν_hat₀‖ ≤ C_v := hv_bound.self_of_nhds
  have hCv : 0 ≤ C_v := le_trans (norm_nonneg _) hv₀_bound
  set L : ℝ := 4 * C_v / ν_hat₀
  have hL : 0 ≤ L := by positivity
  set K : ℝ := (4 / ν_hat₀) * (L + M * L ^ 2)
  have hK : 0 ≤ K := by positivity
  have hrem_ev : ∀ᶠ s in nhds ν_hat₀,
      ‖v s - v ν_hat₀ - (s - ν_hat₀) • ω‖ ≤ K * |s - ν_hat₀| ^ 2 := by
    filter_upwards [hv_sol, hv_bound] with s hs_sol hs_bound
    set δ := v s - v ν_hat₀
    set h := s - ν_hat₀
    have hδ_eq : ∀ χ : V,
        ν_hat₀ * inner ℝ δ χ + b (v s) δ χ + b δ (v ν_hat₀) χ +
          μ * inner ℝ (I_H (ι δ)) (I_H (ι χ)) = -h * inner ℝ (v s) χ := by
      intro χ
      have h1 := hs_sol χ
      have h0 := hv₀_sol χ
      have hvs : v s = δ + v ν_hat₀ := by simp [δ]
      have hinner_δ : inner ℝ δ χ = inner ℝ (v s) χ - inner ℝ (v ν_hat₀) χ :=
        inner_sub_left _ _ _
      have hinner_I : inner ℝ (I_H (ι δ)) (I_H (ι χ)) =
          inner ℝ (I_H (ι (v s - u))) (I_H (ι χ)) -
            inner ℝ (I_H (ι (v ν_hat₀ - u))) (I_H (ι χ)) := by
        have hsub : v s - u - (v ν_hat₀ - u) = δ := by dsimp [δ]; abel
        rw [← hsub, map_sub, map_sub, inner_sub_left]
      have hb_split : b (v s) (v s) χ - b (v ν_hat₀) (v ν_hat₀) χ =
          b (v s) δ χ + b δ (v ν_hat₀) χ := by
        have hfirst : b (v s) (v s) χ = b (v s) δ χ + b (v s) (v ν_hat₀) χ := by
          calc
            b (v s) (v s) χ = b (v s) (δ + v ν_hat₀) χ := by rw [← hvs]
            _ = b (v s) δ χ + b (v s) (v ν_hat₀) χ := by simp
        have hsecond : b (v s) (v ν_hat₀) χ = b δ (v ν_hat₀) χ + b (v ν_hat₀) (v ν_hat₀) χ := by
          calc
            b (v s) (v ν_hat₀) χ = b (δ + v ν_hat₀) (v ν_hat₀) χ := by rw [← hvs]
            _ = b δ (v ν_hat₀) χ + b (v ν_hat₀) (v ν_hat₀) χ := by simp
        linarith
      have hlin_s : s * inner ℝ (v s) χ - ν_hat₀ * inner ℝ (v ν_hat₀) χ =
          ν_hat₀ * inner ℝ δ χ + h * inner ℝ (v s) χ := by
        dsimp [h]
        rw [hinner_δ]
        ring
      calc
        ν_hat₀ * inner ℝ δ χ + b (v s) δ χ + b δ (v ν_hat₀) χ +
            μ * inner ℝ (I_H (ι δ)) (I_H (ι χ))
          = (s * inner ℝ (v s) χ - ν_hat₀ * inner ℝ (v ν_hat₀) χ - h * inner ℝ (v s) χ) +
              (b (v s) (v s) χ - b (v ν_hat₀) (v ν_hat₀) χ) +
              μ * (inner ℝ (I_H (ι (v s - u))) (I_H (ι χ)) -
                inner ℝ (I_H (ι (v ν_hat₀ - u))) (I_H (ι χ))) := by
              rw [hlin_s, hb_split, hinner_I]
              ring
        _ = (s * inner ℝ (v s) χ + b (v s) (v s) χ +
              μ * inner ℝ (I_H (ι (v s - u))) (I_H (ι χ))) -
            (ν_hat₀ * inner ℝ (v ν_hat₀) χ + b (v ν_hat₀) (v ν_hat₀) χ +
              μ * inner ℝ (I_H (ι (v ν_hat₀ - u))) (I_H (ι χ))) -
            h * inner ℝ (v s) χ := by ring
        _ = f χ - f χ - h * inner ℝ (v s) χ := by rw [h1, h0]
        _ = -h * inner ℝ (v s) χ := by ring
    have hδ_le : ‖δ‖ ≤ L * |h| := by
      have hcoerc := sensitivity_coercivity_bound (ι := ι) (b := b) (I_H := I_H) (M := M)
        (C_I := C_I) (H_mesh := H_mesh) hν_hat₀ hμ hv₀_bound hthresh δ
      have hδδ := hδ_eq δ
      rw [hb.skew_self (v s) δ, add_zero, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hδδ
      have hrhs : -h * inner ℝ (v s) δ ≤ |h| * C_v * ‖δ‖ := by
        calc
          -h * inner ℝ (v s) δ ≤ |-h * inner ℝ (v s) δ| := le_abs_self _
          _ = |h| * |inner ℝ (v s) δ| := by rw [abs_mul, abs_neg]
          _ ≤ |h| * (‖v s‖ * ‖δ‖) := by
              gcongr
              exact abs_real_inner_le_norm _ _
          _ ≤ |h| * (C_v * ‖δ‖) := by gcongr
          _ = |h| * C_v * ‖δ‖ := by ring
      have hquad : (ν_hat₀ / 4) * ‖δ‖ ^ 2 ≤ |h| * C_v * ‖δ‖ := by linarith
      by_cases hδ0 : ‖δ‖ = 0
      · rw [hδ0]
        positivity
      · have hδ_pos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg δ) (Ne.symm hδ0)
        have hlin_bound : (ν_hat₀ / 4) * ‖δ‖ ≤ |h| * C_v := by nlinarith
        dsimp [L]
        rw [div_mul_eq_mul_div, le_div_iff₀ hν_hat₀]
        linarith
    set r := δ - h • ω
    have hr_eq : ∀ χ : V,
        ν_hat₀ * inner ℝ r χ + b r (v ν_hat₀) χ + b (v ν_hat₀) r χ +
          μ * inner ℝ (I_H (ι r)) (I_H (ι χ)) = -h * inner ℝ δ χ - b δ δ χ := by
      intro χ
      have h1 := hδ_eq χ
      have h2 := hω χ
      have hvs : v s = v ν_hat₀ + δ := by simp [δ]
      have hr_split : δ = r + h • ω := by simp [r]
      have hinner_r : inner ℝ r χ = inner ℝ δ χ - h * inner ℝ ω χ := by
        dsimp [r]
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hinner_Ir : inner ℝ (I_H (ι r)) (I_H (ι χ)) =
          inner ℝ (I_H (ι δ)) (I_H (ι χ)) - h * inner ℝ (I_H (ι ω)) (I_H (ι χ)) := by
        dsimp [r]
        rw [map_sub, map_smul, map_sub, map_smul, inner_sub_left, inner_smul_left,
          RCLike.conj_to_real]
      have hb_r1 : b r (v ν_hat₀) χ = b δ (v ν_hat₀) χ - h * b ω (v ν_hat₀) χ := by
        dsimp [r]
        simp
      have hb_r2 : b (v s) δ χ = b (v ν_hat₀) r χ + h * b (v ν_hat₀) ω χ + b δ δ χ := by
        have ha : b (v s) δ χ = b (v ν_hat₀) δ χ + b δ δ χ := by
          calc
            b (v s) δ χ = b (v ν_hat₀ + δ) δ χ := by rw [← hvs]
            _ = b (v ν_hat₀) δ χ + b δ δ χ := by simp
        have hb' : b (v ν_hat₀) δ χ = b (v ν_hat₀) r χ + h * b (v ν_hat₀) ω χ := by
          calc
            b (v ν_hat₀) δ χ = b (v ν_hat₀) (r + h • ω) χ := by rw [← hr_split]
            _ = b (v ν_hat₀) r χ + h * b (v ν_hat₀) ω χ := by simp
        linarith
      have hinner_δv : inner ℝ (v s) χ = inner ℝ (v ν_hat₀) χ + inner ℝ δ χ := by
        calc
          inner ℝ (v s) χ = inner ℝ (v ν_hat₀ + δ) χ := by rw [← hvs]
          _ = inner ℝ (v ν_hat₀) χ + inner ℝ δ χ := inner_add_left _ _ _
      calc
        ν_hat₀ * inner ℝ r χ + b r (v ν_hat₀) χ + b (v ν_hat₀) r χ +
            μ * inner ℝ (I_H (ι r)) (I_H (ι χ))
          = (ν_hat₀ * inner ℝ δ χ + b (v s) δ χ + b δ (v ν_hat₀) χ +
              μ * inner ℝ (I_H (ι δ)) (I_H (ι χ))) -
            h * (ν_hat₀ * inner ℝ ω χ + b ω (v ν_hat₀) χ + b (v ν_hat₀) ω χ +
              μ * inner ℝ (I_H (ι ω)) (I_H (ι χ))) -
            b δ δ χ := by
              rw [hinner_r, hb_r1, hb_r2, hinner_Ir]
              ring
        _ = -h * inner ℝ (v s) χ - h * (-inner ℝ (v ν_hat₀) χ) - b δ δ χ := by
              rw [h1, h2]
        _ = -h * inner ℝ δ χ - b δ δ χ := by
              rw [hinner_δv]
              ring
    have hr_le : ‖r‖ ≤ (4 / ν_hat₀) * (|h| * ‖δ‖ + M * ‖δ‖ ^ 2) := by
      have hcoerc := sensitivity_coercivity_bound (ι := ι) (b := b) (I_H := I_H) (M := M)
        (C_I := C_I) (H_mesh := H_mesh) hν_hat₀ hμ hv₀_bound hthresh r
      have hrr := hr_eq r
      rw [hb.skew_self (v ν_hat₀) r, add_zero, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hrr
      have hrhs : -h * inner ℝ δ r - b δ δ r ≤ (|h| * ‖δ‖ + M * ‖δ‖ ^ 2) * ‖r‖ := by
        have hterm1 : -h * inner ℝ δ r ≤ |h| * ‖δ‖ * ‖r‖ := by
          calc
            -h * inner ℝ δ r ≤ |-h * inner ℝ δ r| := le_abs_self _
            _ = |h| * |inner ℝ δ r| := by rw [abs_mul, abs_neg]
            _ ≤ |h| * (‖δ‖ * ‖r‖) := by
                gcongr
                exact abs_real_inner_le_norm _ _
            _ = |h| * ‖δ‖ * ‖r‖ := by ring
        have hterm2 : -b δ δ r ≤ M * ‖δ‖ ^ 2 * ‖r‖ := by
          calc
            -b δ δ r ≤ |b δ δ r| := neg_le_abs _
            _ ≤ M * ‖δ‖ * ‖δ‖ * ‖r‖ := hb.abs_bound_grad δ δ r
            _ = M * ‖δ‖ ^ 2 * ‖r‖ := by ring
        linarith
      have hquad : (ν_hat₀ / 4) * ‖r‖ ^ 2 ≤ (|h| * ‖δ‖ + M * ‖δ‖ ^ 2) * ‖r‖ := by linarith
      by_cases hr0 : ‖r‖ = 0
      · rw [hr0]
        positivity
      · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr0)
        have hlin_bound : (ν_hat₀ / 4) * ‖r‖ ≤ |h| * ‖δ‖ + M * ‖δ‖ ^ 2 := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hν_hat₀]
        linarith
    change ‖r‖ ≤ K * |h| ^ 2
    calc
      ‖r‖ ≤ (4 / ν_hat₀) * (|h| * ‖δ‖ + M * ‖δ‖ ^ 2) := hr_le
      _ ≤ (4 / ν_hat₀) * (|h| * (L * |h|) + M * (L * |h|) ^ 2) := by
          gcongr
      _ = K * |h| ^ 2 := by
          dsimp [K]
          ring
  have hv_deriv : HasDerivAt v ω ν_hat₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h_ev_slope : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ‖t⁻¹ • (v (ν_hat₀ + t) - v ν_hat₀) - ω‖ ≤ K * |t| := by
      have h_nhds : ∀ᶠ t in nhds (0 : ℝ),
          ‖v (ν_hat₀ + t) - v ν_hat₀ - ((ν_hat₀ + t) - ν_hat₀) • ω‖ ≤
            K * |(ν_hat₀ + t) - ν_hat₀| ^ 2 := by
        have hcont : ContinuousAt (fun t : ℝ ↦ ν_hat₀ + t) 0 :=
          (continuous_const.add continuous_id).continuousAt
        rw [ContinuousAt, add_zero] at hcont
        exact hcont hrem_ev
      filter_upwards [nhdsWithin_le_nhds h_nhds, self_mem_nhdsWithin] with t ht ht0
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
      have hrew : t⁻¹ • (v (ν_hat₀ + t) - v ν_hat₀) - ω =
          t⁻¹ • (v (ν_hat₀ + t) - v ν_hat₀ - t • ω) := by
        rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_sub]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
      have ht' : ‖v (ν_hat₀ + t) - v ν_hat₀ - t • ω‖ ≤ K * |t| ^ 2 := by
        simpa [add_sub_cancel_left] using ht
      calc
        |t|⁻¹ * ‖v (ν_hat₀ + t) - v ν_hat₀ - t • ω‖
          ≤ |t|⁻¹ * (K * |t| ^ 2) := by gcongr
        _ = K * |t| := by
            have habs : |t| ≠ 0 := abs_ne_zero.mpr ht0
            field_simp [habs]
    have h_lim : Filter.Tendsto (fun t : ℝ ↦ K * |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ K * |t|) 0 :=
        (continuous_const.mul continuous_abs).continuousAt
      rw [ContinuousAt, abs_zero, mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' h_ev_slope h_lim)
  refine ⟨hv_deriv, ?_⟩
  let L_op : V →L[ℝ] H := I_H.comp ι
  have hy_deriv : HasDerivAt (fun s ↦ L_op (u - v s)) (L_op (-ω)) ν_hat₀ := by
    have hsub : HasDerivAt (fun s ↦ u - v s) (-ω) ν_hat₀ := by
      simpa using (hasDerivAt_const ν_hat₀ u).fun_sub hv_deriv
    exact L_op.hasFDerivAt.comp_hasDerivAt ν_hat₀ hsub
  have hnorm_deriv : HasDerivAt (fun s ↦ ‖L_op (u - v s)‖ ^ 2)
      (2 * inner ℝ (L_op (u - v ν_hat₀)) (L_op (-ω))) ν_hat₀ :=
    hy_deriv.norm_sq
  have hobj_deriv : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖L_op (u - v s)‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * inner ℝ (L_op (u - v ν_hat₀)) (L_op (-ω)))) ν_hat₀ := by
    simpa using (hasDerivAt_const ν_hat₀ (1 / 2 : ℝ)).fun_mul hnorm_deriv
  have hderiv_eq : (1 / 2 : ℝ) * (2 * inner ℝ (L_op (u - v ν_hat₀)) (L_op (-ω))) =
      inner ℝ (I_H (ι ω)) (I_H (ι (v ν_hat₀ - u))) := by
    have h1 : inner ℝ (L_op (u - v ν_hat₀)) (L_op (-ω)) =
        inner ℝ (I_H (ι ω)) (I_H (ι (v ν_hat₀ - u))) := by
      dsimp [L_op]
      have hneg1 : I_H (ι (-ω)) = -I_H (ι ω) := by simp
      have hneg2 : I_H (ι (v ν_hat₀ - u)) = -I_H (ι (u - v ν_hat₀)) := by
        rw [← neg_sub u (v ν_hat₀), map_neg, map_neg]
      rw [hneg1, hneg2, inner_neg_right, real_inner_comm, inner_neg_right]
    linarith
  rwa [hderiv_eq] at hobj_deriv

/-- Local double-root quadratic expansion of the viscosity recovery objective (`\eqref{E1}`,
`main2.tex:652-666`): if `u` solves weak NSE at viscosity `ν`, `v` solves CDA-NSE at viscosity
`ν_hat`, and `u - v = (ν_hat - ν) • w`, then `cdaObjective ι I_H u v` equals
`((2 * μ)⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - b w u w)) * (ν_hat - ν) ^ 2`. -/
theorem cdaObjective_double_root_expansion
    {ι : V →L[ℝ] H} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {I_H : H →L[ℝ] H} {M : ℝ}
    [hb : IsNavierStokesConvection ι b M]
    {ν ν_hat μ : ℝ} (hμ : 0 < μ) (f : StrongDual ℝ V)
    {u v w : V}
    (hu : IsWeakNavierStokesSolution b ν f u)
    (hv : ∀ χ : V,
      ν_hat * inner ℝ v χ + b v v χ +
        μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) = f χ)
    (hw : u - v = (ν_hat - ν) • w) :
    cdaObjective ι I_H u v =
      ((2 * μ)⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - b w u w)) * (ν_hat - ν) ^ 2 := by
  set e := u - v
  have herr_eq : ∀ χ : V,
      ν_hat * inner ℝ e χ + (ν - ν_hat) * inner ℝ u χ + b v e χ + b e u χ +
        μ * inner ℝ (I_H (ι e)) (I_H (ι χ)) = 0 := by
    intro χ
    have h1 := hu χ
    have h2 := hv χ
    have hu_split : u = e + v := by simp [e]
    have hinner_e : inner ℝ e χ = inner ℝ u χ - inner ℝ v χ := inner_sub_left _ _ _
    have hinner_I : inner ℝ (I_H (ι e)) (I_H (ι χ)) =
        -inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) := by
      have hneg : v - u = -e := by dsimp [e]; abel
      rw [hneg, map_neg, map_neg, inner_neg_left, neg_neg]
    have hb_split : b u u χ - b v v χ = b v e χ + b e u χ := by
      have hfirst : b u u χ = b e u χ + b v u χ := by
        calc
          b u u χ = b (e + v) u χ := by rw [← hu_split]
          _ = b e u χ + b v u χ := by simp
      have hsecond : b v u χ = b v e χ + b v v χ := by
        calc
          b v u χ = b v (e + v) χ := by rw [← hu_split]
          _ = b v e χ + b v v χ := by simp
      linarith
    calc
      ν_hat * inner ℝ e χ + (ν - ν_hat) * inner ℝ u χ + b v e χ + b e u χ +
          μ * inner ℝ (I_H (ι e)) (I_H (ι χ))
        = (ν * inner ℝ u χ - ν_hat * inner ℝ v χ) + (b u u χ - b v v χ) -
            μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ)) := by
            rw [hinner_e, hb_split, hinner_I]
            ring
      _ = (ν * inner ℝ u χ + b u u χ) -
            (ν_hat * inner ℝ v χ + b v v χ +
              μ * inner ℝ (I_H (ι (v - u))) (I_H (ι χ))) := by ring
      _ = f χ - f χ := by rw [h1, h2]
      _ = 0 := sub_self _
  have he_self := herr_eq e
  rw [hb.skew_self, add_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he_self
  have he_w : e = (ν_hat - ν) • w := hw
  have hnorm_e : ‖e‖ ^ 2 = (ν_hat - ν) ^ 2 * ‖w‖ ^ 2 := by
    rw [he_w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_uw : (ν - ν_hat) * inner ℝ u e = -(ν_hat - ν) ^ 2 * inner ℝ u w := by
    rw [he_w, inner_smul_right]
    ring
  have hb_wuw : b e u e = (ν_hat - ν) ^ 2 * b w u w := by
    rw [he_w]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hnorm_e, hinner_uw, hb_wuw] at he_self
  have hmu_eq : μ * ‖I_H (ι e)‖ ^ 2 =
      (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - b w u w) * (ν_hat - ν) ^ 2 := by
    linarith
  unfold cdaObjective
  have h2mu : 2 * μ ≠ 0 := by positivity
  calc
    (1 / 2 : ℝ) * ‖I_H (ι e)‖ ^ 2
      = (2 * μ)⁻¹ * (μ * ‖I_H (ι e)‖ ^ 2) := by
          field_simp [h2mu]
    _ = ((2 * μ)⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - b w u w)) * (ν_hat - ν) ^ 2 := by
          rw [hmu_eq]
          ring

end ObjectiveAndSensitivity

section ModifiedNewtonAlgorithm

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One modified Newton viscosity recovery step (`\eqref{newt1}`, `main2.tex:684, 704`):
`ν_k - ‖I_H (ι (v_k - u))‖ ^ 2 / inner ℝ (I_H (ι ω_k)) (I_H (ι (v_k - u)))`. -/
@[expose] noncomputable def modifiedNewtonViscosityStep
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V) (ν_k : ℝ) (v_k ω_k : V) : ℝ :=
  ν_k - ‖I_H (ι (v_k - u))‖ ^ 2 / inner ℝ (I_H (ι ω_k)) (I_H (ι (v_k - u)))

theorem modifiedNewtonViscosityStep_def
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V) (ν_k : ℝ) (v_k ω_k : V) :
    modifiedNewtonViscosityStep ι I_H u ν_k v_k ω_k =
      ν_k - ‖I_H (ι (v_k - u))‖ ^ 2 / inner ℝ (I_H (ι ω_k)) (I_H (ι (v_k - u))) :=
  rfl

/-- `modifiedNewtonViscosityStep` equals the double-root modified Newton step
`ν_k - 2 * E(ν_k) / E'(ν_k)` (`\eqref{newt1}`, `main2.tex:684`), where
`E(ν_k) = cdaObjective ι I_H u v_k` and `E'(ν_k) = inner ℝ (I_H (ι ω_k)) (I_H (ι (v_k - u)))`. -/
theorem modifiedNewtonViscosityStep_eq_two_mul_div
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V) (ν_k : ℝ) (v_k ω_k : V) :
    modifiedNewtonViscosityStep ι I_H u ν_k v_k ω_k =
      ν_k - 2 * cdaObjective ι I_H u v_k /
        inner ℝ (I_H (ι ω_k)) (I_H (ι (v_k - u))) := by
  unfold modifiedNewtonViscosityStep cdaObjective
  congr 1
  have hnorm : ‖I_H (ι (v_k - u))‖ ^ 2 = ‖I_H (ι (u - v_k))‖ ^ 2 := by
    have hneg : I_H (ι (v_k - u)) = -I_H (ι (u - v_k)) := by
      rw [← neg_sub u v_k, map_neg, map_neg]
    rw [hneg, norm_neg]
  rw [hnorm]
  ring

/-- Recursive modified Newton viscosity recovery iteration (Algorithm `modnewt`,
`main2.tex:691-712`) for up to `maxit` steps with stopping tolerance `tol`. -/
@[expose] noncomputable def modifiedNewtonIterate
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V)
    (cdaSolve : ℝ → V → V) (sensSolve : ℝ → V → V)
    (tol : ℝ) : ℕ → ℝ × V → ℝ × V
  | 0, state => state
  | n + 1, (ν_prev, v_prev) =>
      let v_next := cdaSolve ν_prev v_prev
      let ω_next := sensSolve ν_prev v_next
      let ν_next := modifiedNewtonViscosityStep ι I_H u ν_prev v_next ω_next
      if |ν_next - ν_prev| < tol then
        (ν_next, v_next)
      else
        modifiedNewtonIterate ι I_H u cdaSolve sensSolve tol n (ν_next, v_next)

@[simp]
theorem modifiedNewtonIterate_zero
    (ι : V →L[ℝ] H) (I_H : H →L[ℝ] H) (u : V)
    (cdaSolve : ℝ → V → V) (sensSolve : ℝ → V → V)
    (tol : ℝ) (state : ℝ × V) :
    modifiedNewtonIterate ι I_H u cdaSolve sensSolve tol 0 state = state :=
  rfl

/-- Local quadratic convergence of the modified Newton step `ν_next = ν_k - 2 * E ν_k / deriv E ν_k`
(`\eqref{newt1}`, `main2.tex:682-685`) at a non-degenerate double root `E ν = 0`, `deriv E ν = 0`,
`deriv (deriv E) ν > 0` of a `C^3` objective `E : ℝ → ℝ`. -/
theorem modifiedNewton_quadratic_convergence
    {E : ℝ → ℝ} (hE : ContDiff ℝ 3 E)
    {ν : ℝ} (hE0 : E ν = 0) (hE1 : deriv E ν = 0)
    (hE2 : 0 < deriv (deriv E) ν) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ ν_k : ℝ, |ν_k - ν| < δ →
      |(ν_k - 2 * E ν_k / deriv E ν_k) - ν| ≤ K * |ν_k - ν| ^ 2 := by
  let E₁ := deriv E
  let E₂ := deriv E₁
  let E₃ := deriv E₂
  have hE1_cd : ContDiff ℝ 2 E₁ := hE.deriv'
  have hE2_cd : ContDiff ℝ 1 E₂ := hE1_cd.deriv'
  have hE3_cd : ContDiff ℝ 0 E₃ := hE2_cd.deriv'
  have hE_diff : Differentiable ℝ E := hE.differentiable (by decide)
  have hE1_diff : Differentiable ℝ E₁ := hE1_cd.differentiable (by decide)
  have hE2_diff : Differentiable ℝ E₂ := hE2_cd.differentiable (by decide)
  obtain ⟨C₃, hC₃⟩ :=
    isCompact_Icc (a := ν - 1) (b := ν + 1).exists_bound_of_continuousOn
      hE3_cd.continuous.continuousOn
  set M₃ := max C₃ 0
  have hM₃_nonneg : 0 ≤ M₃ := le_max_right _ _
  have hM₃_bound : ∀ x ∈ Set.Icc (ν - 1) (ν + 1), |E₃ x| ≤ M₃ := fun x hx ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₃ x hx) (le_max_left _ _)
  set c₂ := E₂ ν
  have hc₂_pos : 0 < c₂ := hE2
  set K := 6 * M₃ / c₂
  have hK_nonneg : 0 ≤ K := by positivity
  set δ := min 1 (c₂ / (2 * (M₃ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨K, hK_nonneg, δ, hδ_pos, fun ν_k hν_k ↦ ?_⟩
  have h_le_one : |ν_k - ν| ≤ 1 := le_of_lt (lt_of_lt_of_le hν_k (min_le_left _ _))
  have h_le_half : |ν_k - ν| ≤ c₂ / (2 * (M₃ + 1)) :=
    le_of_lt (lt_of_lt_of_le hν_k (min_le_right _ _))
  have hJ_sub : Set.uIcc ν ν_k ⊆ Set.Icc (ν - 1) (ν + 1) := by
    apply Set.uIcc_subset_Icc
    · constructor <;> linarith
    · constructor <;> linarith [abs_le.mp h_le_one]
  have h_uIcc_dist : ∀ x ∈ Set.uIcc ν ν_k, |x - ν| ≤ |ν_k - ν| := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 ≤ ν_k - ν := by linarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg this]
      linarith
    · have : ν_k - ν ≤ 0 := by linarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos this]
      linarith
  have hE2_est : ∀ x ∈ Set.uIcc ν ν_k, |E₂ x - c₂| ≤ M₃ * |ν_k - ν| := by
    intro x hx
    have hxJ : Set.uIcc ν x ⊆ Set.uIcc ν ν_k := Set.uIcc_subset_uIcc_left hx
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := E₂) (f' := E₃) (s := Set.uIcc ν x) (C := M₃)
      (fun z _ ↦ (hE2_diff z).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hM₃_bound z (hJ_sub (hxJ hz)))
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact le_trans hmvt (mul_le_mul_of_nonneg_left (h_uIcc_dist x hx) hM₃_nonneg)
  let g₁ : ℝ → ℝ := fun x ↦ E₁ x - c₂ * (x - ν)
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (E₂ x - c₂) x := by
    intro x
    have hlin : HasDerivAt (fun z : ℝ ↦ c₂ * (z - ν)) (c₂ * 1) x := by
      simpa using ((hasDerivAt_id x).sub_const ν).const_mul c₂
    simpa [g₁, mul_one] using (hE1_diff x).hasDerivAt.fun_sub hlin
  have hg₁_est : ∀ x ∈ Set.uIcc ν ν_k, |E₁ x - c₂ * (x - ν)| ≤ M₃ * |ν_k - ν| ^ 2 := by
    intro x hx
    have hxJ : Set.uIcc ν x ⊆ Set.uIcc ν ν_k := Set.uIcc_subset_uIcc_left hx
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g₁) (f' := fun z ↦ E₂ z - c₂) (s := Set.uIcc ν x) (C := M₃ * |ν_k - ν|)
      (fun z _ ↦ (hg₁_deriv z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hE2_est z (hxJ hz))
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg₁_ν : g₁ ν = 0 := by simp [g₁, E₁, hE1]
    rw [hg₁_ν, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc
      |E₁ x - c₂ * (x - ν)| ≤ M₃ * |ν_k - ν| * |x - ν| := hmvt
      _ ≤ M₃ * |ν_k - ν| * |ν_k - ν| :=
          mul_le_mul_of_nonneg_left (h_uIcc_dist x hx) (by positivity)
      _ = M₃ * |ν_k - ν| ^ 2 := by ring
  let g₀ : ℝ → ℝ := fun x ↦ E x - (c₂ / 2) * (x - ν) ^ 2
  have hg₀_deriv : ∀ x : ℝ, HasDerivAt g₀ (E₁ x - c₂ * (x - ν)) x := by
    intro x
    have hquad : HasDerivAt (fun z : ℝ ↦ (c₂ / 2) * (z - ν) ^ 2)
        ((c₂ / 2) * (2 * (x - ν) ^ 1 * 1)) x := by
      simpa using (((hasDerivAt_id x).sub_const ν).pow 2).const_mul (c₂ / 2)
    have hquad' : HasDerivAt (fun z : ℝ ↦ (c₂ / 2) * (z - ν) ^ 2) (c₂ * (x - ν)) x := by
      convert hquad using 1
      ring
    simpa [g₀] using (hE_diff x).hasDerivAt.fun_sub hquad'
  have hg₀_est : |E ν_k - (c₂ / 2) * (ν_k - ν) ^ 2| ≤ M₃ * |ν_k - ν| ^ 3 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g₀) (f' := fun z ↦ E₁ z - c₂ * (z - ν)) (s := Set.uIcc ν ν_k)
      (C := M₃ * |ν_k - ν| ^ 2)
      (fun z _ ↦ (hg₀_deriv z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact hg₁_est z hz)
      (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    have hg₀_ν : g₀ ν = 0 := by simp [g₀, hE0]
    rw [hg₀_ν, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc
      |E ν_k - (c₂ / 2) * (ν_k - ν) ^ 2| ≤ M₃ * |ν_k - ν| ^ 2 * |ν_k - ν| := hmvt
      _ = M₃ * |ν_k - ν| ^ 3 := by ring
  set h := ν_k - ν
  by_cases hh0 : h = 0
  · have hν_eq : ν_k = ν := sub_eq_zero.mp hh0
    subst hν_eq
    simp [h, hE0]
  · have hh_abs_pos : 0 < |h| := abs_pos.mpr hh0
    have hE1_k := hg₁_est ν_k Set.right_mem_uIcc
    have hM₃_small : M₃ * |h| ≤ c₂ / 2 := by
      have h1 : |h| * (M₃ + 1) ≤ c₂ / 2 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * (M₃ + 1) by positivity)).mp h_le_half
        linarith
      nlinarith [abs_nonneg h]
    have hdenom_lower : (c₂ / 2) * |h| ≤ |E₁ ν_k| := by
      have htri : |c₂ * h| ≤ |E₁ ν_k| + |E₁ ν_k - c₂ * h| := by
        have : c₂ * h = E₁ ν_k - (E₁ ν_k - c₂ * h) := by ring
        calc
          |c₂ * h| = |E₁ ν_k - (E₁ ν_k - c₂ * h)| := by rw [← this]
          _ ≤ |E₁ ν_k| + |E₁ ν_k - c₂ * h| := abs_sub _ _
      rw [abs_mul, abs_of_pos hc₂_pos] at htri
      have hsub_le : |E₁ ν_k - c₂ * h| ≤ (c₂ / 2) * |h| := by
        calc
          |E₁ ν_k - c₂ * h| ≤ M₃ * |h| ^ 2 := hE1_k
          _ = (M₃ * |h|) * |h| := by ring
          _ ≤ (c₂ / 2) * |h| := by gcongr
      linarith
    have hdenom_pos : 0 < |E₁ ν_k| := lt_of_lt_of_le (by positivity) hdenom_lower
    have hE1_ne : deriv E ν_k ≠ 0 := abs_pos.mp hdenom_pos
    have hnum_upper : |h * E₁ ν_k - 2 * E ν_k| ≤ 3 * M₃ * |h| ^ 3 := by
      have hid : h * E₁ ν_k - 2 * E ν_k =
          h * (E₁ ν_k - c₂ * h) - 2 * (E ν_k - (c₂ / 2) * h ^ 2) := by ring
      rw [hid]
      calc
        |h * (E₁ ν_k - c₂ * h) - 2 * (E ν_k - (c₂ / 2) * h ^ 2)|
          ≤ |h * (E₁ ν_k - c₂ * h)| + |2 * (E ν_k - (c₂ / 2) * h ^ 2)| := abs_sub _ _
        _ = |h| * |E₁ ν_k - c₂ * h| + 2 * |E ν_k - (c₂ / 2) * h ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        _ ≤ |h| * (M₃ * |h| ^ 2) + 2 * (M₃ * |h| ^ 3) := by gcongr
        _ = 3 * M₃ * |h| ^ 3 := by ring
    have hquot : (ν_k - 2 * E ν_k / deriv E ν_k) - ν = (h * E₁ ν_k - 2 * E ν_k) / E₁ ν_k := by
      dsimp [h, E₁]
      field_simp [hE1_ne]
      ring
    rw [hquot, abs_div]
    calc
      |h * E₁ ν_k - 2 * E ν_k| / |E₁ ν_k|
        ≤ (3 * M₃ * |h| ^ 3) / ((c₂ / 2) * |h|) := by
          exact div_le_div₀ (by positivity) hnum_upper (by positivity) hdenom_lower
      _ = K * |h| ^ 2 := by
          dsimp [K]
          field_simp [hc₂_pos.ne', hh_abs_pos.ne']
          ring

end ModifiedNewtonAlgorithm

section ConcreteDomainInstantiation

/-- Concrete 3-dimensional divergence-free velocity space `V₀ = H₀ = EuclideanSpace ℝ (Fin 3)`
used to verify joint satisfiability of all framework, CDA-NSE well-posedness, consistency, and
parameter-recovery hypotheses. -/
abbrev ConcreteVelocity := EuclideanSpace ℝ (Fin 3)

/-- Canonical embedding `ι₀ = id : V₀ →L[ℝ] H₀` on the concrete 3D velocity space. -/
@[expose] noncomputable def concreteEmbedding : ConcreteVelocity →L[ℝ] ConcreteVelocity :=
  ContinuousLinearMap.id ℝ ConcreteVelocity

/-- Concrete CDA interpolant `I_H₀ = id : H₀ →L[ℝ] H₀`. -/
@[expose] noncomputable def concreteInterpolant : ConcreteVelocity →L[ℝ] ConcreteVelocity :=
  ContinuousLinearMap.id ℝ ConcreteVelocity

/-- Explicit skew-symmetric convective trilinear form
`b₀(u, v, w) = u 0 * v 1 * w 2 - u 0 * v 2 * w 1` on `ConcreteVelocity`. -/
@[expose] noncomputable def concreteConvection :
    ConcreteVelocity →ₗ[ℝ] ConcreteVelocity →ₗ[ℝ] ConcreteVelocity →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦ u 0 * v 1 * w 2 - u 0 * v 2 * w 1
          map_add' := fun w₁ w₂ ↦ by simp only [PiLp.add_apply]; ring
          map_smul' := fun r w ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply]
        ring
      map_smul' := fun r v ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply]
    ring
  map_smul' r u := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem concreteConvection_apply (u v w : ConcreteVelocity) :
    concreteConvection u v w = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 :=
  rfl

/-- Non-degeneracy of `concreteConvection` on the standard orthonormal basis vectors
`e₀, e₁, e₂`: `b₀(e₀, e₁, e₂) = 1 ≠ 0`. -/
theorem concreteConvection_nondegenerate :
    concreteConvection (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = 1 := by
  simp [concreteConvection_apply]

/-- Poincaré embedding instance with `C_P = 1` on `ConcreteVelocity`. -/
theorem concrete_hasPoincareEmbedding : HasPoincareEmbedding concreteEmbedding 1 where
  C_P_pos := zero_lt_one
  norm_le φ := by simp [concreteEmbedding]

/-- Elementary trilinear norm bound `|b₀(u, v, w)| ≤ ‖u‖ * ‖v‖ * ‖w‖` via Lagrange's identity. -/
private lemma abs_concreteConvection_le (u v w : ConcreteVelocity) :
    |concreteConvection u v w| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
  have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have hv_sq : v 1 ^ 2 + v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
    have hsum : ∑ i : Fin 3, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsum
    nlinarith [sq_nonneg (v 0)]
  have hw_sq : w 1 ^ 2 + w 2 ^ 2 ≤ ‖w‖ ^ 2 := by
    have hsum : ∑ i : Fin 3, ‖w i‖ ^ 2 = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsum
    nlinarith [sq_nonneg (w 0)]
  have hlagrange : (v 1 * w 2 - v 2 * w 1) ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have hid : (v 1 ^ 2 + v 2 ^ 2) * (w 1 ^ 2 + w 2 ^ 2) =
        (v 1 * w 2 - v 2 * w 1) ^ 2 + (v 1 * w 1 + v 2 * w 2) ^ 2 := by ring
    have hprod : (v 1 ^ 2 + v 2 ^ 2) * (w 1 ^ 2 + w 2 ^ 2) ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by gcongr
    nlinarith [sq_nonneg (v 1 * w 1 + v 2 * w 2)]
  have hvw_abs : |v 1 * w 2 - v 2 * w 1| ≤ ‖v‖ * ‖w‖ := by
    have hsq : |v 1 * w 2 - v 2 * w 1| ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
      rw [sq_abs]
      linarith [show (‖v‖ * ‖w‖) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 by ring]
    nlinarith [abs_nonneg (v 1 * w 2 - v 2 * w 1), mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have hfac : concreteConvection u v w = u 0 * (v 1 * w 2 - v 2 * w 1) := by
    simp only [concreteConvection_apply]
    ring
  rw [hfac, abs_mul]
  calc
    |u 0| * |v 1 * w 2 - v 2 * w 1| ≤ ‖u‖ * (‖v‖ * ‖w‖) := by gcongr
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- `IsNavierStokesConvection` instance with `M = 1` on `ConcreteVelocity`. -/
theorem concrete_isNavierStokesConvection :
    IsNavierStokesConvection concreteEmbedding concreteConvection 1 where
  M_pos := zero_lt_one
  skew_self u v := by
    simp only [concreteConvection_apply]
    ring
  bound_left_half u v w := by
    have hhalf : ‖concreteEmbedding u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) = ‖u‖ := by
      simp only [concreteEmbedding, ContinuousLinearMap.id_apply]
      rw [← Real.rpow_add_of_nonneg (norm_nonneg u) (by norm_num) (by norm_num)]
      norm_num
    rw [one_mul, hhalf]
    exact le_trans (le_abs_self _) (abs_concreteConvection_le u v w)
  bound_grad u v w := by
    rw [one_mul]
    exact le_trans (le_abs_self _) (abs_concreteConvection_le u v w)
  bound_right_half u v w := by
    have hhalf : ‖concreteEmbedding w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) = ‖w‖ := by
      simp only [concreteEmbedding, ContinuousLinearMap.id_apply]
      rw [← Real.rpow_add_of_nonneg (norm_nonneg w) (by norm_num) (by norm_num)]
      norm_num
    rw [one_mul, mul_assoc, hhalf]
    exact le_trans (le_abs_self _) (abs_concreteConvection_le u v w)

/-- `IsCdaInterpolant` instance with `C_I = 1` and any positive mesh scale `H_mesh > 0`. -/
theorem concrete_isCdaInterpolant {H_mesh : ℝ} (hH : 0 < H_mesh) :
    IsCdaInterpolant concreteEmbedding concreteInterpolant 1 H_mesh where
  C_I_pos := zero_lt_one
  H_pos := hH
  norm_interp_le φ := by simp [concreteInterpolant]
  norm_sub_interp_le φ := by
    simp only [concreteInterpolant, ContinuousLinearMap.id_apply, sub_self, norm_zero]
    positivity

/-- Joint satisfiability theorem on the concrete 3-dimensional domain instantiation:
with `M = 1`, `C_P = 1`, `C_I = 1`, `ν = 1`, `ν_hat = 1 / 2`, `μ = 64`, `H_mesh = 1 / 16`,
and nonzero forcing `f₀ = toDual (e₀ / 32)`, there exist explicit nonzero states
`u₀` (exact steady NSE solution), `v₀ ≠ u₀` (exact CDA-NSE solution), and `ω₀ ≠ 0`
(exact sensitivity solution) such that all framework classes, small-data NSE uniqueness,
CDA-NSE a priori stability, CDA-NSE well-posedness, coercivity threshold, consistency error,
and nonlinear solver convergence hypotheses hold simultaneously. -/
theorem concrete_instantiation_jointly_valid :
    let M : ℝ := 1
    let C_P : ℝ := 1
    let C_I : ℝ := 1
    let ν : ℝ := 1
    let ν_hat : ℝ := 1 / 2
    let μ : ℝ := 64
    let H_mesh : ℝ := 1 / 16
    let u₀ : ConcreteVelocity := EuclideanSpace.single 0 (1 / 32 : ℝ)
    let f₀ : StrongDual ℝ ConcreteVelocity := InnerProductSpace.toDual ℝ ConcreteVelocity u₀
    let v₀ : ConcreteVelocity := EuclideanSpace.single 0 (65 / 2064 : ℝ)
    let ω₀ : ConcreteVelocity := EuclideanSpace.single 0 (-65 / 133128 : ℝ)
    let C_v : ℝ :=
      ((ν_hat⁻¹ ^ 2 + μ * C_P ^ 2 * C_I ^ 2 * ν⁻¹ ^ 2 * ν_hat⁻¹) ^ (1 / 2 : ℝ)) * ‖f₀‖
    HasPoincareEmbedding concreteEmbedding C_P ∧
      IsNavierStokesConvection concreteEmbedding concreteConvection M ∧
      IsCdaInterpolant concreteEmbedding concreteInterpolant C_I H_mesh ∧
      concreteConvection (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) ≠ 0 ∧
      (f₀ ≠ 0 ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ v₀ ≠ u₀ ∧ ω₀ ≠ 0 ∧ ν ≠ ν_hat) ∧
      IsWeakNavierStokesSolution concreteConvection ν f₀ u₀ ∧
      nseReynoldsNumber M ν f₀ < 1 ∧
      (∀ χ : ConcreteVelocity,
        ν_hat * inner ℝ v₀ χ + concreteConvection v₀ v₀ χ +
          μ * inner ℝ (concreteInterpolant (concreteEmbedding (v₀ - u₀)))
            (concreteInterpolant (concreteEmbedding χ)) = f₀ χ) ∧
      ‖v₀‖ ≤ C_v ∧
      (ν_hat / (2 * C_I ^ 2 * H_mesh ^ 2) ≤ μ ∧
        H_mesh ≤ Real.sqrt 2 * ν_hat ^ 2 / (Real.sqrt 27 * C_I * M ^ 2 * C_v ^ 2)) ∧
      (27 / 4 : ℝ) * M ^ 4 * C_v ^ 4 * ν_hat⁻¹ ^ 3 ≤
        cdaCoercivityConst ν_hat μ C_I H_mesh ∧
      H_mesh < (46 * C_I * ν ^ (3 / 2 : ℝ) * ν_hat ^ (-3 / 2 : ℝ) *
        (nseReynoldsNumber M ν f₀) ^ 2)⁻¹ ∧
      H_mesh < ν_hat ^ (1 / 2 : ℝ) / (16 * (M * C_v * ν_hat⁻¹) ^ 2 * C_I) ∧
      0 < cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ ∧
      IsCdaSensitivitySolution concreteEmbedding concreteConvection concreteInterpolant
        ν_hat μ v₀ ω₀ := by
  dsimp only
  have hu₀_norm : ‖(EuclideanSpace.single 0 (1 / 32 : ℝ) : ConcreteVelocity)‖ = 1 / 32 := by
    rw [PiLp.norm_single]
    norm_num
  have hf₀_norm : ‖InnerProductSpace.toDual ℝ ConcreteVelocity
      (EuclideanSpace.single 0 (1 / 32 : ℝ))‖ = 1 / 32 := by
    rw [LinearIsometryEquiv.norm_map, hu₀_norm]
  have hv₀_norm : ‖(EuclideanSpace.single 0 (65 / 2064 : ℝ) : ConcreteVelocity)‖ = 65 / 2064 := by
    rw [PiLp.norm_single]
    norm_num
  have hCv_val : (((1 / 2 : ℝ)⁻¹ ^ 2 + 64 * 1 ^ 2 * 1 ^ 2 * 1⁻¹ ^ 2 * (1 / 2 : ℝ)⁻¹) ^
      (1 / 2 : ℝ)) *
      ‖InnerProductSpace.toDual ℝ ConcreteVelocity (EuclideanSpace.single 0 (1 / 32 : ℝ))‖ =
      Real.sqrt 132 * (1 / 32) := by
    rw [hf₀_norm, ← Real.sqrt_eq_rpow]
    norm_num
  have hsqrt132_lo : 11 < Real.sqrt 132 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt132_hi : Real.sqrt 132 < 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hCv_lo : 11 / 32 < Real.sqrt 132 * (1 / 32) := by linarith
  have hCv_hi : Real.sqrt 132 * (1 / 32) < 3 / 8 := by linarith
  refine ⟨concrete_hasPoincareEmbedding, concrete_isNavierStokesConvection,
    concrete_isCdaInterpolant (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [concreteConvection_nondegenerate]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
    · intro h0
      have : ‖InnerProductSpace.toDual ℝ ConcreteVelocity
          (EuclideanSpace.single 0 (1 / 32 : ℝ))‖ = 0 := by rw [h0, norm_zero]
      linarith [hf₀_norm]
    · intro h0
      have : ‖(EuclideanSpace.single 0 (1 / 32 : ℝ) : ConcreteVelocity)‖ = 0 := by
        rw [h0, norm_zero]
      linarith [hu₀_norm]
    · intro h0
      have : ‖(EuclideanSpace.single 0 (65 / 2064 : ℝ) : ConcreteVelocity)‖ = 0 := by
        rw [h0, norm_zero]
      linarith [hv₀_norm]
    · intro h0
      have hcoord := congrArg (fun x : ConcreteVelocity ↦ x 0) h0
      simp at hcoord
      norm_num at hcoord
    · intro h0
      have hcoord := congrArg (fun x : ConcreteVelocity ↦ x 0) h0
      simp at hcoord
  · intro χ
    have hb0 : concreteConvection (EuclideanSpace.single 0 (1 / 32 : ℝ))
        (EuclideanSpace.single 0 (1 / 32 : ℝ)) χ = 0 := by
      simp [concreteConvection_apply]
    rw [hb0, add_zero, one_mul, InnerProductSpace.toDual_apply_apply]
  · rw [nseReynoldsNumber_def]
    rw [hf₀_norm]
    norm_num
  · intro χ
    have hb0 : concreteConvection (EuclideanSpace.single 0 (65 / 2064 : ℝ))
        (EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ = 0 := by
      simp [concreteConvection_apply]
    rw [hb0, add_zero]
    simp only [concreteInterpolant, concreteEmbedding, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, inner_sub_left]
    have hcoeff : (1 / 2 : ℝ) * inner ℝ (EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ +
        64 * (inner ℝ (EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ -
          inner ℝ (EuclideanSpace.single 0 (1 / 32 : ℝ)) χ) =
        inner ℝ (((1 / 2 + 64 : ℝ) • EuclideanSpace.single 0 (65 / 2064 : ℝ)) -
          ((64 : ℝ) • EuclideanSpace.single 0 (1 / 32 : ℝ))) χ := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      ring
    rw [hcoeff]
    congr 1
    ext i
    fin_cases i <;> simp; norm_num
  · rw [hv₀_norm, hCv_val]
    linarith
  · refine ⟨by norm_num, ?_⟩
    rw [hCv_val]
    have hsqrt2_lo : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt27_hi : Real.sqrt 27 < 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hCv_sq_hi : (Real.sqrt 132 * (1 / 32)) ^ 2 < 9 / 64 := by nlinarith
    have hden_pos : 0 < Real.sqrt 27 * 1 * 1 ^ 2 * (Real.sqrt 132 * (1 / 32)) ^ 2 := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have hden_le : Real.sqrt 27 * 1 * 1 ^ 2 * (Real.sqrt 132 * (1 / 32)) ^ 2 < 6 * (9 / 64) := by
      nlinarith [Real.sqrt_nonneg 27]
    nlinarith
  · rw [hCv_val]
    have hlam : cdaCoercivityConst (1 / 2) 64 1 (1 / 16) = 32 := by
      rw [cdaCoercivityConst_def]
      norm_num
    rw [hlam]
    have hCv_pow : (Real.sqrt 132 * (1 / 32)) ^ 4 < (3 / 8 : ℝ) ^ 4 := by gcongr
    nlinarith
  · rw [nseReynoldsNumber_def]
    rw [hf₀_norm]
    have hhalf_pow : ((1 / 2 : ℝ)) ^ (-3 / 2 : ℝ) = Real.sqrt 8 := by
      have h1 : ((1 / 2 : ℝ)) ^ (-3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        norm_num
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1, h2, ← Real.sqrt_eq_rpow]
      norm_num
    rw [hhalf_pow]
    have hsqrt8_hi : Real.sqrt 8 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hbase_pos : 0 < 46 * 1 * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt 8 *
        (1 * 1⁻¹ ^ 2 * (1 / 32 : ℝ)) ^ 2 := by positivity
    rw [lt_inv_comm₀ (by norm_num) hbase_pos]
    simp only [Real.one_rpow]
    nlinarith
  · rw [hCv_val]
    have hhalf_sqrt : ((1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_eq_rpow]
    rw [hhalf_sqrt]
    have hsqrt_half_lo : (33 / 64 : ℝ) < Real.sqrt (1 / 2) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.sqrt_nonneg (1 / 2)]
    have hden_exact : 16 * (1 * (Real.sqrt 132 * (1 / 32)) * (1 / 2 : ℝ)⁻¹) ^ 2 * 1 =
        33 / 4 := by
      have hsq132 : Real.sqrt 132 ^ 2 = 132 := Real.sq_sqrt (by norm_num)
      calc
        16 * (1 * (Real.sqrt 132 * (1 / 32)) * (1 / 2 : ℝ)⁻¹) ^ 2 * 1
          = (1 / 16 : ℝ) * Real.sqrt 132 ^ 2 := by ring
        _ = (1 / 16 : ℝ) * 132 := by rw [hsq132]
        _ = 33 / 4 := by norm_num
    have hden_pos : 0 < 16 * (1 * (Real.sqrt 132 * (1 / 32)) * (1 / 2 : ℝ)⁻¹) ^ 2 * 1 := by
      linarith
    rw [lt_div_iff₀ hden_pos, hden_exact]
    linarith
  · unfold cdaObjective
    simp only [concreteInterpolant, concreteEmbedding, ContinuousLinearMap.id_apply]
    have hdiff_ne : (EuclideanSpace.single 0 (1 / 32 : ℝ) : ConcreteVelocity) -
        EuclideanSpace.single 0 (65 / 2064 : ℝ) ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun x : ConcreteVelocity ↦ x 0) h0
      simp at hcoord
      norm_num at hcoord
    have hnorm_pos : 0 < ‖(EuclideanSpace.single 0 (1 / 32 : ℝ) : ConcreteVelocity) -
        EuclideanSpace.single 0 (65 / 2064 : ℝ)‖ := norm_pos_iff.mpr hdiff_ne
    positivity
  · intro χ
    have hb1 : concreteConvection (EuclideanSpace.single 0 (-65 / 133128 : ℝ))
        (EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ = 0 := by
      simp [concreteConvection_apply]
    have hb2 : concreteConvection (EuclideanSpace.single 0 (65 / 2064 : ℝ))
        (EuclideanSpace.single 0 (-65 / 133128 : ℝ)) χ = 0 := by
      simp [concreteConvection_apply]
    rw [hb1, hb2, add_zero, add_zero]
    simp only [concreteInterpolant, concreteEmbedding, ContinuousLinearMap.id_apply]
    have hcoeff : (1 / 2 : ℝ) * inner ℝ (EuclideanSpace.single 0 (-65 / 133128 : ℝ)) χ +
        64 * inner ℝ (EuclideanSpace.single 0 (-65 / 133128 : ℝ)) χ =
        inner ℝ (((1 / 2 + 64 : ℝ) • EuclideanSpace.single 0 (-65 / 133128 : ℝ))) χ := by
      rw [inner_smul_left]
      simp only [RCLike.conj_to_real]
      ring
    have hrhs : -inner ℝ (EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ =
        inner ℝ ((-1 : ℝ) • EuclideanSpace.single 0 (65 / 2064 : ℝ)) χ := by
      rw [inner_smul_left]
      simp only [RCLike.conj_to_real]
      ring
    rw [hcoeff, hrhs]
    congr 1
    ext i
    fin_cases i <;> simp; norm_num

/-- Counterexample on a genuine 3D steady NSE / CDA-NSE solution witness showing that
`E(ν_hat) = (1 / 2) * ‖I_H (ι (u - v))‖ ^ 2` (`\eqref{E1}`, `main2.tex:656-665`) does not equal
the preprint's `C * (ν_hat - ν) ^ 2` with `C = μ⁻¹ * (ν_hat * ‖w‖ ^ 2 - inner ℝ u w + b w u w)`
(nor the sign-corrected unhalved expression `μ⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - b w u w) *
(ν_hat - ν) ^ 2`), while simultaneously satisfying the repaired identity
`cdaObjective_double_root_expansion` under all standing, PDE, and non-degeneracy hypotheses. -/
theorem cdaObjective_half_factor_counterexample :
    ∃ (u v w : ConcreteVelocity) (f : StrongDual ℝ ConcreteVelocity)
      (ν ν_hat μ C_P C_I H_mesh M : ℝ),
      0 < ν ∧ 0 < ν_hat ∧ 0 < μ ∧ ν ≠ ν_hat ∧
      HasPoincareEmbedding concreteEmbedding C_P ∧
      IsNavierStokesConvection concreteEmbedding concreteConvection M ∧
      IsCdaInterpolant concreteEmbedding concreteInterpolant C_I H_mesh ∧
      f ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ v ≠ u ∧ w ≠ 0 ∧
      IsWeakNavierStokesSolution concreteConvection ν f u ∧
      (∀ χ : ConcreteVelocity,
        ν_hat * inner ℝ v χ + concreteConvection v v χ +
          μ * inner ℝ (concreteInterpolant (concreteEmbedding (v - u)))
            (concreteInterpolant (concreteEmbedding χ)) = f χ) ∧
      u - v = (ν_hat - ν) • w ∧
      cdaObjective concreteEmbedding concreteInterpolant u v =
        ((2 * μ)⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - concreteConvection w u w)) *
          (ν_hat - ν) ^ 2 ∧
      cdaObjective concreteEmbedding concreteInterpolant u v ≠
        μ⁻¹ * (ν_hat * ‖w‖ ^ 2 - inner ℝ u w + concreteConvection w u w) *
          (ν_hat - ν) ^ 2 ∧
      cdaObjective concreteEmbedding concreteInterpolant u v ≠
        μ⁻¹ * (-ν_hat * ‖w‖ ^ 2 + inner ℝ u w - concreteConvection w u w) *
          (ν_hat - ν) ^ 2 := by
  let u₀ : ConcreteVelocity := EuclideanSpace.single 0 (1 / 32 : ℝ)
  let f₀ : StrongDual ℝ ConcreteVelocity := InnerProductSpace.toDual ℝ ConcreteVelocity u₀
  let v₀ : ConcreteVelocity := EuclideanSpace.single 0 (65 / 2064 : ℝ)
  let w₀ : ConcreteVelocity := EuclideanSpace.single 0 (1 / 2064 : ℝ)
  obtain ⟨hP, hb, hI, _, ⟨hf0, hu0, hv0, hvu, _, hν_ne⟩, hu_sol, _, hv_sol,
    _, _, _, _, _, hobj_pos, _⟩ := concrete_instantiation_jointly_valid
  have hw0 : w₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun x : ConcreteVelocity ↦ x 0) h0
    simp [w₀] at hcoord
  have hw_rel : u₀ - v₀ = ((1 / 2 : ℝ) - 1) • w₀ := by
    ext i
    fin_cases i <;> simp [u₀, v₀, w₀]
    norm_num
  have hrepaired : cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ =
      ((2 * (64 : ℝ))⁻¹ *
        (-(1 / 2 : ℝ) * ‖w₀‖ ^ 2 + inner ℝ u₀ w₀ - concreteConvection w₀ u₀ w₀)) *
        ((1 / 2 : ℝ) - 1) ^ 2 :=
    cdaObjective_double_root_expansion (hb := hb) (by norm_num : (0 : ℝ) < 64) f₀
      hu_sol hv_sol hw_rel
  have hpaper_ne : cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ ≠
      (64 : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * ‖w₀‖ ^ 2 - inner ℝ u₀ w₀ + concreteConvection w₀ u₀ w₀) *
        ((1 / 2 : ℝ) - 1) ^ 2 := by
    have hrel : (64 : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * ‖w₀‖ ^ 2 - inner ℝ u₀ w₀ + concreteConvection w₀ u₀ w₀) *
        ((1 / 2 : ℝ) - 1) ^ 2 =
        -2 * cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ := by
      rw [hrepaired]
      ring
    linarith [hobj_pos]
  have hunhalved_ne : cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ ≠
      (64 : ℝ)⁻¹ *
        (-(1 / 2 : ℝ) * ‖w₀‖ ^ 2 + inner ℝ u₀ w₀ - concreteConvection w₀ u₀ w₀) *
        ((1 / 2 : ℝ) - 1) ^ 2 := by
    have hrel : (64 : ℝ)⁻¹ *
        (-(1 / 2 : ℝ) * ‖w₀‖ ^ 2 + inner ℝ u₀ w₀ - concreteConvection w₀ u₀ w₀) *
        ((1 / 2 : ℝ) - 1) ^ 2 =
        2 * cdaObjective concreteEmbedding concreteInterpolant u₀ v₀ := by
      rw [hrepaired]
      ring
    linarith [hobj_pos]
  exact ⟨u₀, v₀, w₀, f₀, 1, 1 / 2, 64, 1, 1, 1 / 16, 1,
    by norm_num, by norm_num, by norm_num, hν_ne, hP, hb, hI,
    hf0, hu0, hv0, hvu, hw0, hu_sol, hv_sol, hw_rel, hrepaired, hpaper_ne, hunhalved_ne⟩

end ConcreteDomainInstantiation

end Papers.arxiv_2609_02862
