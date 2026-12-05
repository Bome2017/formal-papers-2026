module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00112.OmegaConformalDeformation

import PaperLib.Geometry.TorseForming.DiagonalMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Log

/-!
# Concrete Counterexamples and Witnesses for $\omega$-Conformal Deformations

This module provides concrete three-dimensional counterexamples and non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 3)` accompanying Section 2.3 of Beldjilali Gherici, Bayour Benaoumeur, and
Bouzir Habib, *Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_00112.exists_leviCivitaConnection_omegaConformalMetric_self_ne_literal`:
  counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Eq. `\label{430}`
  (`TorseForming_Deformation.tex:478`), where the factor $V(\rho)$ is omitted from
  $f - \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$.
- `exists_properTorseForming_omegaConformalMetric_not_isRecurrent_literal`:
  counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Theorem 2.7 (i)
  (`TorseForming_Deformation.tex:492`), showing that a proper torse-forming field satisfying
  $f = \frac{e^{2\rho}}{1 + e^{2\rho}}$ with $V(\rho) = 2 \neq 1$ fails to become recurrent on
  $(M, \hat{g})$.
- `Papers.arxiv_2602_00112.exists_properTorseForming_omegaConformalMetric_not_isParallel`:
  horospherical hyperbolic counterexample showing that a proper torse-forming field satisfying
  $\omega(V) = e^{2\rho}$, $\mathrm{grad}_g \sigma = -\frac{e^{2\rho}}{1 + e^{2\rho}}
  \mathrm{grad}_g \rho$, and $V(\rho) = 0$ need not become parallel on $(M, \hat{g})$ without
  the concircularity hypothesis of Theorem 2.7 (ii).
- `Papers.arxiv_2602_00112.exists_isParallelVectorField_omegaConformalMetric`: concrete flat
  `ℝ³` non-vacuity witness for `isParallelVectorField_omegaConformalMetric_of_grad_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

section SharedHelpers

private lemma contDiff_coord0 :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
  (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

private def omegaSigma (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 + Real.exp (2 * x 0))

private lemma contMDiff_omegaSigma :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ omegaSigma := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + Real.exp (2 * x 0)) :=
    contMDiff_const.add (contDiff_const.mul contDiff_coord0).exp.contMDiff
  have hlog : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.log (1 + Real.exp (2 * x 0))) :=
    h1.log fun x ↦ (add_pos zero_lt_one (Real.exp_pos (2 * x 0))).ne'
  exact (contMDiff_const (c := -(1 / 2 : ℝ))).mul hlog

private lemma hasDerivAt_omegaSigma_scalar (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + Real.exp (2 * s)))
      (-(Real.exp (2 * t) / (1 + Real.exp (2 * t)))) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := h2t.exp
  have hadd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
    hexp.const_add 1
  have hpos : 1 + Real.exp (2 * t) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (2 * t))).ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (2 * s)))
      ((Real.exp (2 * t) * 2) / (1 + Real.exp (2 * t))) t := hadd.log hpos
  convert hlog.const_mul (-(1 / 2 : ℝ)) using 1
  ring

private lemma mgradient_omegaSigma_eq
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (diagonalRiemannianMetric a ha ha_ne).mgradient omegaSigma y =
      -(Real.exp (2 * y 0) / (1 + Real.exp (2 * y 0))) •
        (diagonalRiemannianMetric a ha ha_ne).mgradient
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) y := by
  rw [mgradient_def, mgradient_diagonalRiemannianMetric,
    mgradient_def, mgradient_diagonalRiemannianMetric, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : DifferentiableAt ℝ
      (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + Real.exp (2 * s))) (y 0) :=
    (hasDerivAt_omegaSigma_scalar (y 0)).differentiableAt
  have hσi : coordPartial i omegaSigma y =
      if i = 0 then -(Real.exp (2 * y 0) / (1 + Real.exp (2 * y 0))) else 0 := by
    change coordPartial i
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ -(1 / 2 : ℝ) * Real.log (1 + Real.exp (2 * z 0))) y = _
    rw [coordPartial_comp_coord_eq hdiff, (hasDerivAt_omegaSigma_scalar (y 0)).deriv]
  rw [hσi, coordPartial_coord, smul_smul]
  fin_cases i <;> simp [div_eq_mul_inv, mul_assoc]

private lemma flat_self_exp_scale_zero
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let g := diagonalRiemannianMetric a ha ha_ne
    let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
      fun x ↦ Real.exp (x 0) • diagonalFrame a 0 x
    g.flat V y (V y) = Real.exp (2 * y 0) := by
  intro g V
  rw [flat_apply]
  dsimp only [g, V]
  simp only [map_smul, smul_apply, smul_eq_mul, diagonalRiemannianMetric_inner_diagonalFrame]
  simp [← Real.exp_add, two_mul]

private lemma mvfderiv_coord0_exp_scale_zero
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha0 : ∀ x : EuclideanSpace ℝ (Fin 3), a 0 x = (1 / 2 : ℝ) * Real.exp (x 0))
    (y : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) y
      (Real.exp (y 0) • diagonalFrame a 0 y) = 2 := by
  rw [map_smul, smul_eq_mul, mvfderiv_diagonalFrame, ha0 y, coordPartial_coord,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have he : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
  field_simp [he]

private lemma leviCivitaConnection_exp_scale_zero
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0)
    (ha0 : a 0 = fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * Real.exp (y 0))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (diagonalRiemannianMetric a ha ha_ne).leviCivitaConnection
        (fun y ↦ Real.exp (y 0) • diagonalFrame a 0 y) x (diagonalFrame a 0 x) =
      (2 : ℝ) • diagonalFrame a 0 x := by
  have hc_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.exp
  have hcp_c : ∀ k : Fin 3,
      coordPartial k (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
        if k = 0 then Real.exp (x 0) else 0 := fun k ↦ by
    rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp]
  have hcp0_other : ∀ {k : Fin 3}, k ≠ 0 → coordPartial k (a 0) x = 0 := by
    intro k hk
    rw [ha0, coordPartial_const_mul, hcp_c k, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), mul_zero]
  rw [leviCivitaConnection_def,
    leviCivitaConnection_smul_diagonalFrame_zero ha ha_ne hc_diff 0,
    hcp0_other (by decide), hcp0_other (by decide)]
  simp only [↓reduceIte, mul_zero, zero_div, zero_smul, sub_zero]
  rw [ha0, hcp_c 0]
  simp only [↓reduceIte]
  have he1 : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
  congr 1
  field_simp [he1]

end SharedHelpers

section LiteralEq430Counterexample

private def litEqScale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * Real.exp (x 0) else Real.exp (2 * x 0)

private lemma contMDiff_litEqScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (litEqScale i) := by
  fin_cases i
  · exact (contDiff_const.mul contDiff_coord0.exp).contMDiff
  · exact (contDiff_const.mul contDiff_coord0).exp.contMDiff
  · exact (contDiff_const.mul contDiff_coord0).exp.contMDiff

private lemma litEqScale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    litEqScale i x ≠ 0 := by
  fin_cases i <;> simp [litEqScale, Real.exp_ne_zero]

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Eq. `\label{430}`
(`TorseForming_Deformation.tex:478`, `arXiv:2602.00112v1`), where the factor $V(\rho)$ is omitted
from $f - \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$. With diagonal metric
$\frac{1}{4} e^{2 x_0} dx_0^2 + e^{4 x_0}(dx_1^2 + dx_2^2)$ and proper torse-forming field
$V = e^{x_0} e_0$ ($f = 4$, $\theta = -dx_0$, $\rho(x) = x_0$,
$\sigma(x) = -\frac{1}{2}\log(1 + e^{2 x_0})$), we have $V(\rho) = 2 \neq 1$, and the literal
formula fails at `x = 0` and `u = diagonalFrame litEqScale 1 0`. -/
theorem exists_leviCivitaConnection_omegaConformalMetric_self_ne_literal :
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ σ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ)
      (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      g.IsProperTorseFormingWith f θ V ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        g.mgradient σ y = -(Real.exp (2 * ρ y) / (1 + Real.exp (2 * ρ y))) • g.mgradient ρ y) ∧
      (omegaConformalMetric g V hV σ hσ).leviCivitaConnection V x u ≠
        (f x - Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • u +
          (mvfderiv (𝓡 3) ρ x u +
            ((mvfderiv (𝓡 3) ρ x (V x) / (1 + Real.exp (2 * ρ x))) -
              f x * Real.exp (-2 * ρ x)) * g.flat V x u) • V x := by
  let g := diagonalRiemannianMetric litEqScale contMDiff_litEqScale litEqScale_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 4
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.exp (y 0)
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ -mvfderiv (𝓡 3) ρ x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ c x • diagonalFrame litEqScale 0 x
  have hc_smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c := contDiff_coord0.exp.contMDiff
  have hc_diff : ∀ x : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ c x := fun x ↦
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.exp
  have hV : CMDiff ∞ (T% V) :=
    hc_smooth.smul_section (contMDiff_diagonalFrame contMDiff_litEqScale litEqScale_ne_zero 0)
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) := by
    refine ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (g.contMDiff_mvfderiv_section contDiff_coord0.contMDiff)).congr fun x ↦ ?_
    dsimp only [TotalSpace.mk', θ, ρ]
    congr 1
    ext u
    simp
  have hθ0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      θ x (diagonalFrame litEqScale 0 x) = -2 * (Real.exp (x 0))⁻¹ := fun x ↦ by
    dsimp only [θ, ρ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hs0 : litEqScale 0 x = (1 / 2 : ℝ) * Real.exp (x 0) := rfl
    rw [hs0]
    ring
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame litEqScale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ, ρ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_litEqScale litEqScale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : litEqScale 0 = fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * Real.exp (y 0) :=
      rfl
    have hs1 : litEqScale 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0) := rfl
    have hs2 : litEqScale 2 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0) := rfl
    have hcp_c : ∀ k : Fin 3,
        coordPartial k (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
          if k = 0 then Real.exp (x 0) else 0 := fun k ↦ by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp]
    have hcp_2 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0)) x =
        2 * Real.exp (2 * x 0) := by
      have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y 0) x :=
        (differentiableAt_const (2 : ℝ)).mul
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
      rw [coordPartial_exp hd, coordPartial_const_mul, coordPartial_coord,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      ring
    have he1 : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
    have he2 : Real.exp (2 * x 0) ≠ 0 := Real.exp_ne_zero _
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h0 : g.leviCivitaConnection V x (diagonalFrame litEqScale 0 x) =
          (2 : ℝ) • diagonalFrame litEqScale 0 x :=
        leviCivitaConnection_exp_scale_zero contMDiff_litEqScale litEqScale_ne_zero hs0 x
      rw [h0, hθ0 x]
      dsimp only [f, V, c]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ he1]
      module
    · have h1 : g.leviCivitaConnection V x (diagonalFrame litEqScale 1 x) =
          (4 : ℝ) • diagonalFrame litEqScale 1 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_litEqScale litEqScale_ne_zero
            (hc_diff x) 1, hs1, hs0, hcp_2]
        dsimp only [c]
        rw [hcp_c 1, hcp_c 0]
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, he2]
        ring
      rw [h1, hθ_other x (by decide)]
      simp [f]
    · have h2 : g.leviCivitaConnection V x (diagonalFrame litEqScale 2 x) =
          (4 : ℝ) • diagonalFrame litEqScale 2 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_litEqScale litEqScale_ne_zero
            (hc_diff x) 2, hs2, hs0, hcp_2]
        dsimp only [c]
        rw [hcp_c 2, hcp_c 0]
        simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, he2]
        ring
      rw [h2, hθ_other x (by decide)]
      simp [f]
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, contMDiff_const, hθ_smooth, htf_eq⟩,
      fun h0 ↦ by have h := congrFun h0 0; norm_num [f] at h,
      Set.univ, isOpen_univ, dense_univ, fun x _ h0 ↦ ?_⟩
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (diagonalFrame litEqScale 0 x)) h0
    rw [hθ0 x, zero_apply] at h1
    exact mul_ne_zero (by norm_num) (inv_ne_zero (Real.exp_ne_zero _)) h1
  have hρ : ∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y) :=
    flat_self_exp_scale_zero contMDiff_litEqScale litEqScale_ne_zero
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 3),
      g.mgradient omegaSigma y =
        -(Real.exp (2 * ρ y) / (1 + Real.exp (2 * ρ y))) • g.mgradient ρ y :=
    mgradient_omegaSigma_eq contMDiff_litEqScale litEqScale_ne_zero
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine ⟨g, f, ρ, omegaSigma, θ, V, hV, contMDiff_omegaSigma,
    0, diagonalFrame litEqScale 1 0, hdim, hp, hρ, hgrad, fun heq ↦ ?_⟩
  rw [leviCivitaConnection_omegaConformalMetric_self_of_grad_eq g hV hp.isTorseFormingWith
    hρ contMDiff_omegaSigma hgrad 0 (diagonalFrame litEqScale 1 0)] at heq
  have hu_ne : diagonalFrame litEqScale 1 (0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro hu0
    have h1 := diagonalRiemannianMetric_inner_diagonalFrame
      litEqScale contMDiff_litEqScale litEqScale_ne_zero (0 : EuclideanSpace ℝ (Fin 3)) 1 1
    rw [hu0, map_zero] at h1
    norm_num at h1
  have hsc := smul_left_injective ℝ hu_ne (add_right_cancel heq)
  have hdρV : mvfderiv (𝓡 3) ρ 0 (V 0) = 2 :=
    mvfderiv_coord0_exp_scale_zero (fun _ ↦ rfl) 0
  have hρ0 : ρ 0 = 0 := rfl
  rw [hdρV, hρ0] at hsc
  norm_num [f] at hsc

end LiteralEq430Counterexample

section LiteralTheorem27iCounterexample

private lemma contDiff_fourthRootOneAddExp :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sqrt (Real.sqrt (1 + Real.exp (2 * t)))) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + Real.exp (2 * t)) :=
    contDiff_const.add (contDiff_const.mul contDiff_id).exp
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sqrt (1 + Real.exp (2 * t))) :=
    h1.sqrt fun t ↦ (add_pos zero_lt_one (Real.exp_pos (2 * t))).ne'
  exact h2.sqrt fun t ↦ Real.sqrt_ne_zero'.mpr (add_pos zero_lt_one (Real.exp_pos (2 * t)))

private lemma hasDerivAt_fourthRootOneAddExp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.sqrt (1 + Real.exp (2 * s))))
      ((Real.exp (2 * t) / (2 * (1 + Real.exp (2 * t)))) *
        Real.sqrt (Real.sqrt (1 + Real.exp (2 * t)))) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
    h2t.exp.const_add 1
  have hpos1 : 0 < 1 + Real.exp (2 * t) := add_pos zero_lt_one (Real.exp_pos (2 * t))
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + Real.exp (2 * s)))
      ((Real.exp (2 * t) * 2) / (2 * Real.sqrt (1 + Real.exp (2 * t)))) t :=
    h1.sqrt hpos1.ne'
  have hpos2 : 0 < Real.sqrt (1 + Real.exp (2 * t)) := Real.sqrt_pos.mpr hpos1
  convert h2.sqrt hpos2.ne' using 1
  set u := 1 + Real.exp (2 * t)
  set v := Real.sqrt u
  set w := Real.sqrt v
  have hv_sq : v ^ 2 = u := Real.sq_sqrt hpos1.le
  have hw_sq : w ^ 2 = v := Real.sq_sqrt hpos2.le
  have hw_ne : w ≠ 0 := (Real.sqrt_pos.mpr hpos2).ne'
  rw [← hv_sq, ← hw_sq]
  field_simp [hw_ne]

private def litRecScale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * Real.exp (x 0)
  else Real.sqrt (Real.sqrt (1 + Real.exp (2 * x 0)))

private lemma contMDiff_litRecScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (litRecScale i) := by
  fin_cases i
  · exact (contDiff_const.mul contDiff_coord0.exp).contMDiff
  · exact (contDiff_fourthRootOneAddExp.comp contDiff_coord0).contMDiff
  · exact (contDiff_fourthRootOneAddExp.comp contDiff_coord0).contMDiff

private lemma litRecScale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    litRecScale i x ≠ 0 := by
  fin_cases i
  · simp [litRecScale, Real.exp_ne_zero]
  · exact Real.sqrt_ne_zero'.mpr
      (Real.sqrt_pos.mpr (add_pos zero_lt_one (Real.exp_pos (2 * x 0))))
  · exact Real.sqrt_ne_zero'.mpr
      (Real.sqrt_pos.mpr (add_pos zero_lt_one (Real.exp_pos (2 * x 0))))

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 3)` refuting the literal Theorem 2.7 (i)
(`TorseForming_Deformation.tex:492`, `arXiv:2602.00112v1`), where the factor $V(\rho)$ is omitted
from the recurrent condition $f = \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$. With diagonal metric
$\frac{1}{4} e^{2 x_0} dx_0^2 + \sqrt{1 + e^{2 x_0}}(dx_1^2 + dx_2^2)$, $V = e^{x_0} e_0$,
$\rho(x) = x_0$, $f(x) = \frac{e^{2 x_0}}{1 + e^{2 x_0}}$,
$\theta_x = \bigl(1 - \frac{e^{2 x_0}}{2(1 + e^{2 x_0})}\bigr) dx_0$, and
$\sigma(x) = -\frac{1}{2}\log(1 + e^{2 x_0})$, `V` is proper torse-forming on `(ℝ³, g)` with
$f = \frac{e^{2\rho}}{1 + e^{2\rho}}$, yet $V(\rho) = 2 \neq 1$ gives
$\hat{f} = -\frac{e^{2\rho}}{1 + e^{2\rho}} \neq 0$, so `V` is not recurrent on `(ℝ³, ĝ)`. -/
theorem exists_properTorseForming_omegaConformalMetric_not_isRecurrent_literal :
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ σ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ σ),
      2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      g.IsProperTorseFormingWith f θ V ∧
      (∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        g.mgradient σ y = -(Real.exp (2 * ρ y) / (1 + Real.exp (2 * ρ y))) • g.mgradient ρ y) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        f y = Real.exp (2 * ρ y) / (1 + Real.exp (2 * ρ y))) ∧
      ¬ (omegaConformalMetric g V hV σ hσ).IsRecurrent V := by
  let g := diagonalRiemannianMetric litRecScale contMDiff_litRecScale litRecScale_ne_zero
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.exp (2 * y 0) / (1 + Real.exp (2 * y 0))
  let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.exp (y 0)
  let cθ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ 1 - Real.exp (2 * y 0) / (2 * (1 + Real.exp (2 * y 0)))
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ cθ x • mvfderiv (𝓡 3) ρ x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ c x • diagonalFrame litRecScale 0 x
  have hexp2_cd : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (2 * y 0)) :=
    (contDiff_const.mul contDiff_coord0).exp
  have hf_smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f :=
    (hexp2_cd.div (contDiff_const.add hexp2_cd)
      fun x ↦ (add_pos zero_lt_one (Real.exp_pos (2 * x 0))).ne').contMDiff
  have hcθ_smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ cθ :=
    (contDiff_const.sub (hexp2_cd.div (contDiff_const.mul (contDiff_const.add hexp2_cd))
      fun x ↦ mul_ne_zero two_ne_zero
        (add_pos zero_lt_one (Real.exp_pos (2 * x 0))).ne')).contMDiff
  have hc_smooth : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c := contDiff_coord0.exp.contMDiff
  have hc_diff : ∀ x : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ c x := fun x ↦
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.exp
  have hV : CMDiff ∞ (T% V) :=
    hc_smooth.smul_section (contMDiff_diagonalFrame contMDiff_litRecScale litRecScale_ne_zero 0)
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) :=
    hcθ_smooth.smul_section (g.contMDiff_mvfderiv_section contDiff_coord0.contMDiff)
  have hθ0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      θ x (diagonalFrame litRecScale 0 x) = cθ x * (2 * (Real.exp (x 0))⁻¹) := fun x ↦ by
    dsimp only [θ, ρ]
    rw [smul_apply, smul_eq_mul, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hs0 : litRecScale 0 x = (1 / 2 : ℝ) * Real.exp (x 0) := rfl
    rw [hs0]
    ring
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame litRecScale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ, ρ]
    rw [smul_apply, smul_eq_mul, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_litRecScale litRecScale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : litRecScale 0 = fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * Real.exp (y 0) :=
      rfl
    have hs1 : litRecScale 1 =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (Real.sqrt (1 + Real.exp (2 * y 0))) := rfl
    have hs2 : litRecScale 2 =
        fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (Real.sqrt (1 + Real.exp (2 * y 0))) := rfl
    have hcp_c : ∀ k : Fin 3,
        coordPartial k (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
          if k = 0 then Real.exp (x 0) else 0 := fun k ↦ by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp]
    have hcp_w : coordPartial 0
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (Real.sqrt (1 + Real.exp (2 * y 0)))) x =
        (Real.exp (2 * x 0) / (2 * (1 + Real.exp (2 * x 0)))) *
          Real.sqrt (Real.sqrt (1 + Real.exp (2 * x 0))) := by
      have hd := (hasDerivAt_fourthRootOneAddExp (x 0)).differentiableAt
      rw [coordPartial_comp_coord_eq hd, (hasDerivAt_fourthRootOneAddExp (x 0)).deriv,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have he1 : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero _
    have h1e2 : 1 + Real.exp (2 * x 0) ≠ 0 :=
      (add_pos zero_lt_one (Real.exp_pos (2 * x 0))).ne'
    have hw : Real.sqrt (Real.sqrt (1 + Real.exp (2 * x 0))) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr (add_pos zero_lt_one (Real.exp_pos (2 * x 0))))
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h0 : g.leviCivitaConnection V x (diagonalFrame litRecScale 0 x) =
          (2 : ℝ) • diagonalFrame litRecScale 0 x :=
        leviCivitaConnection_exp_scale_zero contMDiff_litRecScale litRecScale_ne_zero hs0 x
      rw [h0, hθ0 x]
      dsimp only [f, cθ, V, c]
      rw [smul_smul, ← add_smul]
      congr 1
      field_simp [he1, h1e2]
      ring
    · have h1 : g.leviCivitaConnection V x (diagonalFrame litRecScale 1 x) =
          f x • diagonalFrame litRecScale 1 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_litRecScale litRecScale_ne_zero
            (hc_diff x) 1, hs1, hs0, hcp_w]
        dsimp only [c, f]
        rw [hcp_c 1, hcp_c 0]
        simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, h1e2, hw]
      rw [h1, hθ_other x (by decide)]
      simp
    · have h2 : g.leviCivitaConnection V x (diagonalFrame litRecScale 2 x) =
          f x • diagonalFrame litRecScale 2 x := by
        dsimp only [g, V]
        rw [leviCivitaConnection_def,
          leviCivitaConnection_smul_diagonalFrame_zero contMDiff_litRecScale litRecScale_ne_zero
            (hc_diff x) 2, hs2, hs0, hcp_w]
        dsimp only [c, f]
        rw [hcp_c 2, hcp_c 0]
        simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, zero_div, zero_smul, zero_add]
        congr 1
        field_simp [he1, h1e2, hw]
      rw [h2, hθ_other x (by decide)]
      simp
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, hf_smooth, hθ_smooth, htf_eq⟩,
      fun h0 ↦ by have h := congrFun h0 0; norm_num [f] at h,
      Set.univ, isOpen_univ, dense_univ, fun x _ h0 ↦ ?_⟩
    have h1 := congrArg
      (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (diagonalFrame litRecScale 0 x)) h0
    rw [hθ0 x, zero_apply] at h1
    have hlt : Real.exp (2 * x 0) / (2 * (1 + Real.exp (2 * x 0))) < 1 :=
      (div_lt_one (mul_pos two_pos (add_pos zero_lt_one (Real.exp_pos (2 * x 0))))).mpr
        (by linarith [Real.exp_pos (2 * x 0)])
    exact mul_ne_zero (sub_ne_zero.mpr hlt.ne')
      (mul_ne_zero two_ne_zero (inv_ne_zero (Real.exp_ne_zero _))) h1
  have hρ : ∀ y : EuclideanSpace ℝ (Fin 3), g.flat V y (V y) = Real.exp (2 * ρ y) :=
    flat_self_exp_scale_zero contMDiff_litRecScale litRecScale_ne_zero
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 3),
      g.mgradient omegaSigma y =
        -(Real.exp (2 * ρ y) / (1 + Real.exp (2 * ρ y))) • g.mgradient ρ y :=
    mgradient_omegaSigma_eq contMDiff_litRecScale litRecScale_ne_zero
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine ⟨g, f, ρ, omegaSigma, θ, V, hV, contMDiff_omegaSigma,
    hdim, hp, hρ, hgrad, fun _ ↦ rfl, ?_⟩
  rw [(omegaConformalMetric g V hV omegaSigma contMDiff_omegaSigma).isRecurrent_iff]
  rintro ⟨θ_rec, hrec⟩
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq
    g hV hp.isTorseFormingWith hρ contMDiff_omegaSigma hgrad
  have hVne : ∀ y : EuclideanSpace ℝ (Fin 3), V y ≠ 0 :=
    g.ne_zero_of_flat_self_eq_exp_two_mul hρ
  obtain ⟨hf0, -⟩ := htf.unique hdim hVne hrec.isTorseFormingWith
  have h0 := congrFun hf0 0
  have hdρV : mvfderiv (𝓡 3) ρ 0 (V 0) = 2 :=
    mvfderiv_coord0_exp_scale_zero (fun _ ↦ rfl) 0
  have hρ0 : ρ 0 = 0 := rfl
  rw [hdρV, hρ0] at h0
  norm_num [f] at h0

end LiteralTheorem27iCounterexample

section ParallelSpecializationExamples

private def horosphericalScale (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 0 then 1 else Real.exp (x 0)

private lemma contMDiff_horosphericalScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (horosphericalScale i) := by
  fin_cases i
  · exact contMDiff_const
  · exact contDiff_coord0.exp.contMDiff
  · exact contDiff_coord0.exp.contMDiff

private lemma horosphericalScale_ne_zero (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    horosphericalScale i x ≠ 0 := by
  fin_cases i <;> simp [horosphericalScale, Real.exp_ne_zero]

/-- Concrete counterexample on hyperbolic 3-space in horospherical coordinates
$dx_0^2 + e^{2x_0}(dx_1^2 + dx_2^2)$ showing that a proper torse-forming vector field `V`
satisfying $\omega(V) = e^{2\rho}$,
$\mathrm{grad}_g \sigma = -\frac{e^{2\rho}}{1 + e^{2\rho}} \mathrm{grad}_g \rho$, and
$V(\rho) = 0$ (`ρ = 0`, `σ = 0`) need not become parallel under
$\hat{g} = e^{2\sigma}(g + \omega \otimes \omega)$ when the concircularity hypothesis of
Theorem 2.7 (ii) fails. -/
theorem exists_properTorseForming_omegaConformalMetric_not_isParallel :
    let h0 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := contMDiff_const
    ∃ (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x))
      (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)),
      g.IsProperTorseFormingWith f θ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        g.mgradient 0 x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0) ∧
      ¬ (omegaConformalMetric g V hV 0 h0).IsParallelVectorField V := by
  intro h0
  let g := diagonalRiemannianMetric horosphericalScale
    contMDiff_horosphericalScale horosphericalScale_ne_zero
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
  let θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    fun x ↦ -mvfderiv (𝓡 3) (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ diagonalFrame horosphericalScale 0 x
  have hV : CMDiff ∞ (T% V) :=
    contMDiff_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero 0
  have hθ_smooth : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (θ x)) := by
    refine ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (g.contMDiff_mvfderiv_section contDiff_coord0.contMDiff)).congr fun x ↦ ?_
    dsimp only [TotalSpace.mk', θ]
    congr 1
    ext u
    simp
  have hθV : ∀ x : EuclideanSpace ℝ (Fin 3), θ x (V x) = -1 := fun x ↦ by
    dsimp only [θ, V]
    rw [neg_apply, mvfderiv_diagonalFrame]
    have hs0 : horosphericalScale 0 x = 1 := rfl
    rw [hs0, coordPartial_coord, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hθ_other : ∀ (x : EuclideanSpace ℝ (Fin 3)) {i : Fin 3}, i ≠ 0 →
      θ x (diagonalFrame horosphericalScale i x) = 0 := fun x i hi ↦ by
    dsimp only [θ]
    rw [neg_apply, mvfderiv_diagonalFrame, coordPartial_coord,
      ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    ring
  have htf_eq : ∀ (x : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace (𝓡 3) x),
      g.leviCivitaConnection V x u = f x • u + θ x u • V x := by
    intro x u
    refine DFunLike.congr_fun
      (clm_ext_diagonalFrame contMDiff_horosphericalScale horosphericalScale_ne_zero
        (L₁ := g.leviCivitaConnection V x)
        (L₂ := f x • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) +
          (θ x).smulRight (V x)) fun i ↦ ?_) u
    have hs0 : horosphericalScale 0 = fun _ ↦ 1 := rfl
    have hs1 : horosphericalScale 1 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hs2 : horosphericalScale 2 = fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0) := rfl
    have hexp0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x =
        Real.exp (x 0) := by
      rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    · have h00 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 0 x) = 0 := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_zero, hs0]
        simp
      rw [h00, hθV x]
      simp [f, V]
    · have h01 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 1 x) =
          diagonalFrame horosphericalScale 1 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_one, hs1, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h01, hθ_other x (by decide)]
      simp [f]
    · have h02 : g.leviCivitaConnection V x (diagonalFrame horosphericalScale 2 x) =
          diagonalFrame horosphericalScale 2 x := by
        dsimp only [g]
        rw [leviCivitaConnection_def, leviCivitaConnection_diagonalFrame_zero_two, hs2, hs0, hexp0]
        simp [Real.exp_ne_zero]
      rw [h02, hθ_other x (by decide)]
      simp [f]
  have hp : g.IsProperTorseFormingWith f θ V := by
    rw [g.isProperTorseFormingWith_iff, g.isTorseFormingWith_iff]
    refine ⟨⟨hV, contMDiff_const, hθ_smooth, htf_eq⟩,
      fun h0' ↦ one_ne_zero (congrFun h0' 0), Set.univ, isOpen_univ, dense_univ, fun x _ h0' ↦ ?_⟩
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ ↦ L (V x)) h0'
    rw [hθV x, zero_apply] at h1
    norm_num at h1
  have hρ : ∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x) := by
    intro x
    rw [flat_apply]
    dsimp only [g, V, ρ]
    rw [diagonalRiemannianMetric_inner_diagonalFrame]
    simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      g.mgradient 0 x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x := by
    intro x
    have hz : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [hz]
    simp [ρ]
  have hVρ : ∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0 := by
    intro x
    simp [ρ]
  refine ⟨g, f, ρ, θ, V, hV, hp, hρ, hgrad, hVρ, fun hpar ↦ ?_⟩
  rw [(omegaConformalMetric g V hV 0 h0).isParallelVectorField_def] at hpar
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq
    g hV hp.isTorseFormingWith hρ h0 hgrad
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hVne : ∀ x : EuclideanSpace ℝ (Fin 3), V x ≠ 0 := g.ne_zero_of_flat_self_eq_exp_two_mul hρ
  obtain ⟨hf0, -⟩ := htf.unique hdim hVne hpar
  have hval := congrFun hf0 0
  simp [f, ρ] at hval

/-- Concrete non-vacuity witness for `isParallelVectorField_omegaConformalMetric_of_grad_eq`: on
`EuclideanSpace ℝ (Fin 3)` equipped with the flat Euclidean metric, the constant unit vector field
`V = ∂_{x₀}` (`f = 0`, `θ = 0`, `ρ = 0`, `σ = 0`) satisfies all hypotheses of the parallel
specialization of Theorem 2.7 and is parallel with respect to
$\hat{g} = e^{2\sigma}(g + \omega \otimes \omega)$. -/
theorem exists_isParallelVectorField_omegaConformalMetric :
    let g := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
    let h0 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := contMDiff_const
    ∃ (f ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (θ : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x →L[ℝ] ℝ)
      (V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
      (hV : CMDiff ∞ (T% V)),
      g.IsTorseFormingWith f θ V ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), g.flat V x (V x) = Real.exp (2 * ρ x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        g.mgradient 0 x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        mvfderiv (𝓡 3) ρ x =
          (f x * Real.exp (-2 * ρ x) - (mvfderiv (𝓡 3) ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
            g.flat V x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), mvfderiv (𝓡 3) ρ x (V x) = 0) ∧
      (omegaConformalMetric g V hV 0 h0).IsParallelVectorField V := by
  intro g h0
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ (tangentSpaceCastModel (𝓡 3) x).symm (EuclideanSpace.single (0 : Fin 3) 1)
  have h : g.IsTorseFormingWith 0 0 V := by
    rw [← isParallelVectorField_def]
    exact isParallelVectorField_euclideanConst (F := EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single (0 : Fin 3) 1)
  have hV : CMDiff ∞ (T% V) := h.contMDiff
  have hρ : ∀ x : EuclideanSpace ℝ (Fin 3),
      g.flat V x (V x) = Real.exp (2 * (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) := by
    intro x
    rw [flat_apply, ofLE_inner]
    change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = Real.exp (2 * 0)
    rw [PiLp.inner_apply]
    simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      g.mgradient 0 x =
        -(Real.exp (2 * ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) /
          (1 + Real.exp (2 * ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)))) •
          g.mgradient (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
    intro x
    have hz : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [hz]
    simp
  have hdρ : ∀ x : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x) *
            Real.exp (-2 * ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) -
          (mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (V x) /
            (1 + Real.exp (2 * ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x))))) •
          g.flat V x := by
    intro x
    have hz : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [hz]
    simp
  have hVρ : ∀ x : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x (V x) = 0 := by
    intro x
    have hz : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ 0 := rfl
    rw [hz]
    simp
  exact ⟨0, 0, 0, V, hV, h, hρ, hgrad, hdρ, hVρ,
    isParallelVectorField_omegaConformalMetric_of_grad_eq g hV h hρ h0 hgrad hdρ hVρ⟩

end ParallelSpecializationExamples

end Papers.arxiv_2602_00112
