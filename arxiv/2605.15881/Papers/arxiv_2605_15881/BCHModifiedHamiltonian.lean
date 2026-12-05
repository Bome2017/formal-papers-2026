module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Symplectic.HilbertPhaseSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hilbert Hamiltonian Lie-Derivative Calculus and Formal BCH Modified Hamiltonians

This module develops the Hamiltonian Lie-derivative commutator calculus and formal
Baker–Campbell–Hausdorff (BCH) modified-Hamiltonian construction on strong symplectic real Hilbert
phase spaces, under standard Lean axioms:

1. **Hamiltonian Lie-derivative commutator calculus**: on any real Hilbert space `P` carrying an
   invertible skew-adjoint operator `J : P →L[ℝ] P`, `hilbertLieDeriv J hJ F A = {A, F}_{ω_J}`
   satisfies `[ℒ_F, ℒ_G] = ℒ_{{G, F}}` locally, on open domains, and globally on `C²` observables,
   with sharp `C^n` Fréchet regularity on open sets.
2. **Formal Baker–Campbell–Hausdorff Lie commutator trees and modified Hamiltonians**: inductive
   commutator trees `LieCommExpr`, differential-operator semantics `LieCommExpr.evalOp`, iterated
   Poisson-bracket semantics `LieCommExpr.evalHamiltonian`, inductive closure
   `evalOp = hilbertLieDeriv (evalHamiltonian)`, explicit third-order BCH commutator reduction,
   and construction of modified Hamiltonians `H̃_{ε, m} = H + ∑_{j=1}^m ε^j H_j`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2605_15881`:
* `hilbertLieDeriv`, `abs_hilbertLieDeriv_pert_sub_sum_le`,
  `hamiltonianVectorField_and_fderiv_eq_of_hilbertLieDeriv_eq`, `hilbertLieDeriv_comm_at`,
  `hilbertLieDeriv_comm_on`, `hilbertLieDeriv_comm_smooth`,
  `contDiffOn_poissonBracket_hilbert`, `contDiffOn_hilbertLieDeriv`.
* `LieCommExpr`, `LieCommExpr.evalOp`, `LieCommExpr.evalHamiltonian`,
  `LieCommExpr.contDiffOn_evalHamiltonian`,
  `LieCommExpr.evalOp_eq_hilbertLieDeriv_evalHamiltonian`,
  `bchDegThreeEvalOp_eq_hilbertLieDeriv`, `bchModifiedHamiltonianCoeff`, `bchModifiedHamiltonian`,
  `exists_modifiedHamiltonian_of_bch`, `bch_lieDeriv_remainder_transfer`.

## Source correspondence

* `arXiv:2605.15881v1`, Section 4.5 (`template.tex` lines 864–910) and Appendix A.7
  (`template.tex` lines 1492–1673):
  - `\label{lem1}`: `hilbertLieDeriv_comm_at`, `hilbertLieDeriv_comm_on`,
    `hilbertLieDeriv_comm_smooth`.
  - `\label{lem2}`: `LieCommExpr`, `LieCommExpr.evalOp_eq_hilbertLieDeriv_evalHamiltonian`,
    `bchDegThreeEvalOp_eq_hilbertLieDeriv`, `abs_hilbertLieDeriv_pert_sub_sum_le`,
    `exists_modifiedHamiltonian_of_bch`, `bch_lieDeriv_remainder_transfer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_15881

open TauCeti SymplecticGeometry Filter
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Hilbert Hamiltonian Lie-Derivative Calculus and Commutator Identity -/

section HilbertLieDeriv

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Hilbert Hamiltonian Lie-derivative operator `ℒ_F A = {A, F}_{ω_J}` on `(P, ω_J)`. -/
def hilbertLieDeriv (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (F A : P → ℝ) : P → ℝ :=
  (hilbertSmoothTwoForm J hJ).hamiltonianLieDeriv F A

theorem hilbertLieDeriv_def (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (F A : P → ℝ) :
    hilbertLieDeriv J hJ F A = (hilbertSmoothTwoForm J hJ).hamiltonianLieDeriv F A := rfl

@[simp, grind =]
theorem hilbertLieDeriv_apply (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (F A : P → ℝ) (u : P) :
    hilbertLieDeriv J hJ F A u = (hilbertSmoothTwoForm J hJ).hamiltonianLieDeriv F A u := rfl

theorem hilbertLieDeriv_eq_poissonBracket (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (F A : P → ℝ) (u : P) :
    hilbertLieDeriv J hJ F A u = (hilbertSmoothTwoForm J hJ).poissonBracket A F u := rfl

/-- Directional Fréchet-derivative formula `(ℒ_F A)(u) = DA(u)(X_F(u))` when `J` is invertible. -/
theorem hilbertLieDeriv_eq_fderiv_hamiltonianVectorField (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    (F A : P → ℝ) (u : P) :
    hilbertLieDeriv J hJ F A u =
      fderiv ℝ A u (NormedSpace.fromTangentSpace (𝕜 := ℝ) u
        ((hilbertSmoothTwoForm J hJ).hamiltonianVectorField F u)) := by
  have hstrong := (isStronglyNondegenerate_hilbertSmoothTwoForm_iff J hJ).mpr hJ_inv
  rw [hilbertLieDeriv_apply, hstrong.hamiltonianLieDeriv_eq_mvfderiv, mvfderiv_eq_fderiv_apply]
  rfl

/-- Hilbert-gradient formula `(ℒ_F A)(u) = ⟪∇A(u), J⁻¹ ∇F(u)⟫_ℝ` for differentiable `F, A`. -/
theorem hilbertLieDeriv_eq_inner_gradient (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F A : P → ℝ} {u : P} (hF : DifferentiableAt ℝ F u) (hA : DifferentiableAt ℝ A u) :
    hilbertLieDeriv J hJ F A u = ⟪gradient A u, J.inverse (gradient F u)⟫_ℝ :=
  poissonBracket_hilbertSmoothTwoForm J hJ hJ_inv hA hF

/-- Pointwise norm estimate `|(ℒ_F A)(u)| ≤ ‖∇A(u)‖ * ‖J⁻¹‖ * ‖∇F(u)‖`. -/
theorem abs_hilbertLieDeriv_le (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (hJ_inv : J.IsInvertible) {F A : P → ℝ} {u : P}
    (hF : DifferentiableAt ℝ F u) (hA : DifferentiableAt ℝ A u) :
    |hilbertLieDeriv J hJ F A u| ≤ ‖gradient A u‖ * ‖J.inverse‖ * ‖gradient F u‖ := by
  rw [hilbertLieDeriv_eq_inner_gradient J hJ hJ_inv hF hA]
  exact (abs_real_inner_le_norm _ _).trans <| by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (J.inverse.le_opNorm _) (norm_nonneg _)

theorem hilbertLieDeriv_finset_sum_left {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (s : Finset ι) (F : ι → P → ℝ) (A : P → ℝ)
    {u : P} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) u) :
    hilbertLieDeriv J hJ (fun y ↦ ∑ i ∈ s, F i y) A u =
      ∑ i ∈ s, hilbertLieDeriv J hJ (F i) A u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hilbertLieDeriv_apply]
  | insert a s ha ih =>
    have ha_d := (hF a (Finset.mem_insert_self a s)).mdifferentiableAt
    have hs_d :=
      (DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)).mdifferentiableAt
    have hins : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hins, Finset.sum_insert ha, hilbertLieDeriv_apply,
      SmoothTwoForm.hamiltonianLieDeriv_add_left ha_d hs_d, ← hilbertLieDeriv_apply,
      ← hilbertLieDeriv_apply, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Perturbation expansion estimate for `hilbertLieDeriv` of `K_pert ε` around its truncated
power-series generator `∑ j, ε^(j + 1) * K_coeff j`. -/
theorem abs_hilbertLieDeriv_pert_sub_sum_le {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {K_coeff : Fin m → P → ℝ} {K_pert : ℝ → P → ℝ} {ε B : ℝ} {z : P}
    (hK_coeff_diff : ∀ j : Fin m, DifferentiableAt ℝ (K_coeff j) z)
    (hR_diff : DifferentiableAt ℝ
      (fun w ↦ K_pert ε w - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w) z)
    (hR_fderiv :
      ‖fderiv ℝ (fun w ↦ K_pert ε w - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w) z‖ ≤ B)
    {A : P → ℝ} (hA : DifferentiableAt ℝ A z) :
    |hilbertLieDeriv J hJ (K_pert ε) A z -
        ∑ j : Fin m, ε ^ (j.1 + 1) * hilbertLieDeriv J hJ (K_coeff j) A z| ≤
      B * ‖J.inverse‖ * ‖fderiv ℝ A z‖ := by
  let R_ε : P → ℝ := fun w ↦ K_pert ε w - ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w
  have hterm_d : ∀ j : Fin m, DifferentiableAt ℝ (fun w ↦ ε ^ (j.1 + 1) * K_coeff j w) z :=
    fun j ↦ (hK_coeff_diff j).const_mul _
  have hS_d := DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_d j
  have hsplit : K_pert ε = R_ε + fun w ↦ ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w := by
    ext w; simp [R_ε]
  have hsum_lie : hilbertLieDeriv J hJ (fun w ↦ ∑ j : Fin m, ε ^ (j.1 + 1) * K_coeff j w) A z =
      ∑ j : Fin m, ε ^ (j.1 + 1) * hilbertLieDeriv J hJ (K_coeff j) A z := by
    rw [hilbertLieDeriv_finset_sum_left J hJ Finset.univ _ A (fun j _ ↦ hterm_d j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (hilbertSmoothTwoForm J hJ).hamiltonianLieDeriv ((ε ^ (j.1 + 1)) • K_coeff j) A z = _
    rw [SmoothTwoForm.hamiltonianLieDeriv_const_smul_left, smul_eq_mul, ← hilbertLieDeriv_apply]
  rw [hsplit, hilbertLieDeriv_apply, SmoothTwoForm.hamiltonianLieDeriv_add_left
    hR_diff.mdifferentiableAt hS_d.mdifferentiableAt, ← hilbertLieDeriv_apply,
    ← hilbertLieDeriv_apply, hsum_lie, add_sub_cancel_right]
  refine (abs_hilbertLieDeriv_le J hJ hJ_inv hR_diff hA).trans ?_
  rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
  exact (by ring : ‖fderiv ℝ A z‖ * ‖J.inverse‖ * ‖fderiv ℝ R_ε z‖ =
    ‖fderiv ℝ R_ε z‖ * (‖J.inverse‖ * ‖fderiv ℝ A z‖)).trans_le
    ((mul_le_mul_of_nonneg_right hR_fderiv (by positivity)).trans_eq (by ring))

/-- Pointwise equality of Hamiltonian vector fields and Fréchet derivatives when two
differentiable functionals induce equal `hilbertLieDeriv` values on all linear observables. -/
theorem hamiltonianVectorField_and_fderiv_eq_of_hilbertLieDeriv_eq (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F₁ F₂ : P → ℝ} {u : P} (hF₁ : DifferentiableAt ℝ F₁ u) (hF₂ : DifferentiableAt ℝ F₂ u)
    (hLie : ∀ w : P, hilbertLieDeriv J hJ F₁ (InnerProductSpace.toDual ℝ P w) u =
      hilbertLieDeriv J hJ F₂ (InnerProductSpace.toDual ℝ P w) u) :
    (hilbertSmoothTwoForm J hJ).hamiltonianVectorField F₁ u =
        (hilbertSmoothTwoForm J hJ).hamiltonianVectorField F₂ u ∧
      fderiv ℝ F₁ u = fderiv ℝ F₂ u := by
  have hJinv_eq : J.inverse (gradient F₁ u) = J.inverse (gradient F₂ u) := by
    refine ext_inner_left ℝ fun w ↦ ?_
    have hgw : HasGradientAt (InnerProductSpace.toDual ℝ P w) w u :=
      hasGradientAt_iff_hasFDerivAt.mpr (InnerProductSpace.toDual ℝ P w).hasFDerivAt
    have h1 := hilbertLieDeriv_eq_inner_gradient J hJ hJ_inv hF₁ hgw.differentiableAt
    have h2 := hilbertLieDeriv_eq_inner_gradient J hJ hJ_inv hF₂ hgw.differentiableAt
    rw [hgw.gradient] at h1 h2; exact h1.symm.trans ((hLie w).trans h2)
  have hvf_eq : (hilbertSmoothTwoForm J hJ).hamiltonianVectorField F₁ u =
      (hilbertSmoothTwoForm J hJ).hamiltonianVectorField F₂ u :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).injective <| by
      rw [hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hF₁.hasGradientAt,
        hamiltonianVectorField_hilbertSmoothTwoForm_of_hasGradientAt hJ hJ_inv hF₂.hasGradientAt,
        hJinv_eq]
  have hgrad_eq : gradient F₁ u = gradient F₂ u := by
    rw [← apply_hamiltonianVectorField_hilbertSmoothTwoForm J hJ hJ_inv hF₁, hvf_eq,
      apply_hamiltonianVectorField_hilbertSmoothTwoForm J hJ hJ_inv hF₂]
  refine ⟨hvf_eq, ?_⟩
  rw [(hasGradientAt_iff_hasFDerivAt.mp hF₁.hasGradientAt).fderiv,
    (hasGradientAt_iff_hasFDerivAt.mp hF₂.hasGradientAt).fderiv, hgrad_eq]

/-- Locality of `hilbertLieDeriv` in the observable argument on a neighborhood of `u`. -/
theorem hilbertLieDeriv_congr_nhds_right (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    (F : P → ℝ) {A₁ A₂ : P → ℝ} {u : P} (hA : A₁ =ᶠ[𝓝 u] A₂) :
    hilbertLieDeriv J hJ F A₁ u = hilbertLieDeriv J hJ F A₂ u := by
  rw [hilbertLieDeriv_eq_fderiv_hamiltonianVectorField J hJ hJ_inv,
    hilbertLieDeriv_eq_fderiv_hamiltonianVectorField J hJ hJ_inv, hA.fderiv_eq]

/-- Pointwise Hamiltonian Lie-derivative commutator identity `[ℒ_F, ℒ_G] A (u) = ℒ_{{G, F}} A (u)`
for functionals `F, G, A` that are `C²` at `u`. -/
theorem hilbertLieDeriv_comm_at (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (hJ_inv : J.IsInvertible) {F G A : P → ℝ} {u : P}
    (hF : ContDiffAt ℝ 2 F u) (hG : ContDiffAt ℝ 2 G u) (hA : ContDiffAt ℝ 2 A u) :
    hilbertLieDeriv J hJ F (hilbertLieDeriv J hJ G A) u -
        hilbertLieDeriv J hJ G (hilbertLieDeriv J hJ F A) u =
      hilbertLieDeriv J hJ ((hilbertSmoothTwoForm J hJ).poissonBracket G F) A u :=
  ((isStronglyNondegenerate_hilbertSmoothTwoForm_iff J hJ).mpr hJ_inv).hamiltonianLieDeriv_comm_at
    (isClosed_hilbertSmoothTwoForm J hJ) (contMDiffAt_iff_contDiffAt.mpr hF)
    (contMDiffAt_iff_contDiffAt.mpr hG) (contMDiffAt_iff_contDiffAt.mpr hA)

/-- Open-domain Hamiltonian Lie-derivative commutator identity `[ℒ_F, ℒ_G] A = ℒ_{{G, F}} A`. -/
theorem hilbertLieDeriv_comm_on (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (hJ_inv : J.IsInvertible) {F G A : P → ℝ} {U : Set P} {u : P}
    (hU : IsOpen U) (hu : u ∈ U)
    (hF : ContDiffOn ℝ 2 F U) (hG : ContDiffOn ℝ 2 G U) (hA : ContDiffOn ℝ 2 A U) :
    hilbertLieDeriv J hJ F (hilbertLieDeriv J hJ G A) u -
        hilbertLieDeriv J hJ G (hilbertLieDeriv J hJ F A) u =
      hilbertLieDeriv J hJ ((hilbertSmoothTwoForm J hJ).poissonBracket G F) A u :=
  hilbertLieDeriv_comm_at J hJ hJ_inv (hF.contDiffAt (hU.mem_nhds hu))
    (hG.contDiffAt (hU.mem_nhds hu)) (hA.contDiffAt (hU.mem_nhds hu))

/-- Global operator-level Hamiltonian commutator identity `[ℒ_F, ℒ_G] A = ℒ_{{G, F}} A`. -/
theorem hilbertLieDeriv_comm_smooth (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (hJ_inv : J.IsInvertible) {F G A : P → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hA : ContDiff ℝ 2 A) :
    hilbertLieDeriv J hJ F (hilbertLieDeriv J hJ G A) -
        hilbertLieDeriv J hJ G (hilbertLieDeriv J hJ F A) =
      hilbertLieDeriv J hJ ((hilbertSmoothTwoForm J hJ).poissonBracket G F) A :=
  funext fun _ ↦ hilbertLieDeriv_comm_at J hJ hJ_inv hF.contDiffAt hG.contDiffAt hA.contDiffAt

theorem contDiffAt_gradient_hilbert {n : WithTop ℕ∞} {F : P → ℝ} {u : P}
    (hF : ContDiffAt ℝ (n + 1) F u) : ContDiffAt ℝ n (gradient F) u :=
  hF.gradient_right le_rfl

/-- Local `C^n` regularity of the Hilbert Poisson bracket `{F, G}_{ω_J}` for `C^(n + 1)`
functionals. -/
theorem contDiffAt_poissonBracket_hilbert (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {n : WithTop ℕ∞} {F G : P → ℝ} {u : P}
    (hF : ContDiffAt ℝ (n + 1) F u) (hG : ContDiffAt ℝ (n + 1) G u) :
    ContDiffAt ℝ n ((hilbertSmoothTwoForm J hJ).poissonBracket F G) u := by
  have hF_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ F y :=
    ((hF.of_le (by simp) : ContDiffAt ℝ 1 F u).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hG_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ G y :=
    ((hG.of_le (by simp) : ContDiffAt ℝ 1 G u).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hsm := (contDiff_inner (𝕜 := ℝ) (E := P)).contDiffAt.comp u
    ((contDiffAt_gradient_hilbert hF).prodMk
      (J.inverse.contDiff.contDiffAt.comp u (contDiffAt_gradient_hilbert hG)))
  exact hsm.congr_of_eventuallyEq ((hF_ev.and hG_ev).mono fun _ ⟨hyF, hyG⟩ ↦
    poissonBracket_hilbertSmoothTwoForm J hJ hJ_inv hyF hyG)

/-- Open-domain `C^n` regularity of `{F, G}_{ω_J}` on an open set `U ⊆ P`. -/
theorem contDiffOn_poissonBracket_hilbert (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {n : WithTop ℕ∞} {F G : P → ℝ} {U : Set P} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1) F U) (hG : ContDiffOn ℝ (n + 1) G U) :
    ContDiffOn ℝ n ((hilbertSmoothTwoForm J hJ).poissonBracket F G) U :=
  fun _ hu ↦ (contDiffAt_poissonBracket_hilbert J hJ hJ_inv
    (hF.contDiffAt (hU.mem_nhds hu)) (hG.contDiffAt (hU.mem_nhds hu))).contDiffWithinAt

/-- Open-domain `C^n` regularity of `hilbertLieDeriv J hJ F A` on an open set `U ⊆ P`. -/
theorem contDiffOn_hilbertLieDeriv (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {n : WithTop ℕ∞} {F A : P → ℝ} {U : Set P} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (n + 1) F U) (hA : ContDiffOn ℝ (n + 1) A U) :
    ContDiffOn ℝ n (hilbertLieDeriv J hJ F A) U :=
  contDiffOn_poissonBracket_hilbert J hJ hJ_inv hU hA hF

end HilbertLieDeriv

/-! ### 2. Formal BCH Lie Commutator Trees and Modified Hamiltonian Construction -/

/-- Inductive syntax of formal nested Lie commutator expressions over a generator alphabet `ι`. -/
inductive LieCommExpr (ι : Type*) : Type _
  | gen (i : ι) : LieCommExpr ι
  | comm (e₁ e₂ : LieCommExpr ι) : LieCommExpr ι

namespace LieCommExpr

section Combinatorics

variable {ι : Type*}

/-- Tree depth (maximum nesting height of commutators) of a formal Lie commutator expression. -/
def depth : LieCommExpr ι → ℕ
  | .gen _ => 0
  | .comm e₁ e₂ => max e₁.depth e₂.depth + 1

@[simp, grind =] theorem depth_gen (i : ι) : (LieCommExpr.gen i).depth = 0 := rfl
@[simp, grind =] theorem depth_comm (e₁ e₂ : LieCommExpr ι) :
    (LieCommExpr.comm e₁ e₂).depth = max e₁.depth e₂.depth + 1 := rfl

/-- Commutator weight (total number of nested brackets) of a formal Lie commutator expression. -/
def weight : LieCommExpr ι → ℕ
  | .gen _ => 0
  | .comm e₁ e₂ => e₁.weight + e₂.weight + 1

@[simp, grind =] theorem weight_gen (i : ι) : (LieCommExpr.gen i).weight = 0 := rfl
@[simp, grind =] theorem weight_comm (e₁ e₂ : LieCommExpr ι) :
    (LieCommExpr.comm e₁ e₂).weight = e₁.weight + e₂.weight + 1 := rfl

/-- List of generator indices occurring in a formal Lie commutator expression. -/
def gens : LieCommExpr ι → List ι
  | .gen i => [i]
  | .comm e₁ e₂ => e₁.gens ++ e₂.gens

@[simp, grind =] theorem gens_gen (i : ι) : (LieCommExpr.gen i).gens = [i] := rfl
@[simp, grind =] theorem gens_comm (e₁ e₂ : LieCommExpr ι) :
    (LieCommExpr.comm e₁ e₂).gens = e₁.gens ++ e₂.gens := rfl

theorem depth_le_weight (e : LieCommExpr ι) : e.depth ≤ e.weight := by
  induction e with
  | gen _ => simp
  | comm _ _ ih₁ ih₂ => simp only [depth_comm, weight_comm]; omega

end Combinatorics

section HilbertEval

variable {ι P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Differential-operator semantics of `LieCommExpr` on observables `P → ℝ`. -/
def evalOp (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) : LieCommExpr ι → (P → ℝ) → P → ℝ
  | .gen i => hilbertLieDeriv J hJ (g i)
  | .comm e₁ e₂ => fun A u ↦
      evalOp J hJ g e₁ (evalOp J hJ g e₂ A) u - evalOp J hJ g e₂ (evalOp J hJ g e₁ A) u

@[grind =] theorem evalOp_gen (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) (i : ι) (A : P → ℝ) :
    (LieCommExpr.gen i).evalOp J hJ g A = hilbertLieDeriv J hJ (g i) A := rfl

@[simp, grind =] theorem evalOp_comm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) (e₁ e₂ : LieCommExpr ι) (A : P → ℝ) (u : P) :
    (LieCommExpr.comm e₁ e₂).evalOp J hJ g A u =
      e₁.evalOp J hJ g (e₂.evalOp J hJ g A) u - e₂.evalOp J hJ g (e₁.evalOp J hJ g A) u := rfl

/-- Iterated Poisson-bracket Hamiltonian semantics of `LieCommExpr`, mapping `.comm e₁ e₂` to
`{H₂, H₁}_{ω_J}` so that `[ℒ_{H₁}, ℒ_{H₂}] = ℒ_{{H₂, H₁}}`. -/
def evalHamiltonian (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) : LieCommExpr ι → P → ℝ
  | .gen i => g i
  | .comm e₁ e₂ =>
      (hilbertSmoothTwoForm J hJ).poissonBracket
        (evalHamiltonian J hJ g e₂) (evalHamiltonian J hJ g e₁)

@[grind =] theorem evalHamiltonian_gen (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) (i : ι) : (LieCommExpr.gen i).evalHamiltonian J hJ g = g i := rfl

@[grind =] theorem evalHamiltonian_comm (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) (e₁ e₂ : LieCommExpr ι) :
    (LieCommExpr.comm e₁ e₂).evalHamiltonian J hJ g =
      (hilbertSmoothTwoForm J hJ).poissonBracket
        (e₂.evalHamiltonian J hJ g) (e₁.evalHamiltonian J hJ g) := rfl

theorem evalOp_congr_on (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (hJ_inv : J.IsInvertible) (g : ι → P → ℝ) (e : LieCommExpr ι) {U : Set P} (hU : IsOpen U)
    {A₁ A₂ : P → ℝ} (hA : ∀ y ∈ U, A₁ y = A₂ y) :
    ∀ u ∈ U, e.evalOp J hJ g A₁ u = e.evalOp J hJ g A₂ u := by
  induction e generalizing A₁ A₂ with
  | gen i =>
    exact fun u hu ↦ hilbertLieDeriv_congr_nhds_right J hJ hJ_inv (g i)
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hu) hA)
  | comm e₁ e₂ ih₁ ih₂ =>
    exact fun u hu ↦ by rw [evalOp_comm, evalOp_comm, ih₁ (ih₂ hA) u hu, ih₂ (ih₁ hA) u hu]

/-- Finite-order `C^k` regularity of `e.evalHamiltonian J hJ g` when generators lie in
`C^(e.depth + k)(U)`. -/
theorem contDiffOn_evalHamiltonian_of_depth (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (e : LieCommExpr ι) :
    ∀ {k : ℕ}, (∀ i ∈ e.gens, ContDiffOn ℝ ((e.depth + k : ℕ) : WithTop ℕ∞) (g i) U) →
      ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (e.evalHamiltonian J hJ g) U := by
  induction e with
  | gen i => exact fun hg ↦ by simpa [evalHamiltonian_gen] using hg i (by simp)
  | comm e₁ e₂ ih₁ ih₂ =>
    intro k hg
    rw [evalHamiltonian_comm]
    have hcast : (((k + 1 : ℕ) : WithTop ℕ∞)) = ((k : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
    have h₁ : ContDiffOn ℝ (((k : ℕ) : WithTop ℕ∞) + 1) (e₁.evalHamiltonian J hJ g) U := by
      rw [← hcast]; refine ih₁ fun i hi ↦ (hg i (List.mem_append_left _ hi)).of_le ?_
      exact_mod_cast (by
        simp only [depth_comm]; omega : e₁.depth + (k + 1) ≤ (e₁.comm e₂).depth + k)
    have h₂ : ContDiffOn ℝ (((k : ℕ) : WithTop ℕ∞) + 1) (e₂.evalHamiltonian J hJ g) U := by
      rw [← hcast]; refine ih₂ fun i hi ↦ (hg i (List.mem_append_right _ hi)).of_le ?_
      exact_mod_cast (by
        simp only [depth_comm]; omega : e₂.depth + (k + 1) ≤ (e₁.comm e₂).depth + k)
    exact contDiffOn_poissonBracket_hilbert J hJ hJ_inv hU h₂ h₁

/-- Finite-order `C^k` regularity of `e.evalHamiltonian J hJ g` under bracket-weight
smoothness. -/
theorem contDiffOn_evalHamiltonian (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (e : LieCommExpr ι) {k : ℕ}
    (hg : ∀ i ∈ e.gens, ContDiffOn ℝ ((e.weight + k : ℕ) : WithTop ℕ∞) (g i) U) :
    ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (e.evalHamiltonian J hJ g) U :=
  contDiffOn_evalHamiltonian_of_depth J hJ hJ_inv hU e fun i hi ↦
    (hg i hi).of_le (by exact_mod_cast Nat.add_le_add_right e.depth_le_weight k)

/-- Smooth (`C^∞`) regularity of `e.evalHamiltonian J hJ g` on an open set `U`. -/
theorem contDiffOn_infty_evalHamiltonian (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (e : LieCommExpr ι)
    (hg : ∀ i ∈ e.gens, ContDiffOn ℝ ∞ (g i) U) :
    ContDiffOn ℝ ∞ (e.evalHamiltonian J hJ g) U := by
  induction e with
  | gen i => exact hg i (by simp)
  | comm e₁ e₂ ih₁ ih₂ =>
    rw [evalHamiltonian_comm]
    exact contDiffOn_poissonBracket_hilbert J hJ hJ_inv hU
      (by simpa using ih₂ fun i hi ↦ hg i (List.mem_append_right _ hi))
      (by simpa using ih₁ fun i hi ↦ hg i (List.mem_append_left _ hi))

/-- Inductive Hamiltonian commutator closure: `e.evalOp = hilbertLieDeriv (e.evalHamiltonian)`
on open `U` whenever all generators in `e` and observable `A` lie in `C^(e.weight + 1)(U)`. -/
theorem evalOp_eq_hilbertLieDeriv_evalHamiltonian (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (e : LieCommExpr ι)
    (hg : ∀ i ∈ e.gens, ContDiffOn ℝ ((e.weight + 1 : ℕ) : WithTop ℕ∞) (g i) U) :
    ∀ {A : P → ℝ}, ContDiffOn ℝ ((e.weight + 1 : ℕ) : WithTop ℕ∞) A U →
      ∀ u ∈ U, e.evalOp J hJ g A u = hilbertLieDeriv J hJ (e.evalHamiltonian J hJ g) A u := by
  induction e with
  | gen _ => exact fun _ _ _ ↦ rfl
  | comm e₁ e₂ ih₁ ih₂ =>
    intro A hA u hu
    have hg₁_f : ∀ i ∈ e₁.gens,
        ContDiffOn ℝ ((e₁.weight + (e₂.weight + 2) : ℕ) : WithTop ℕ∞) (g i) U := fun i hi ↦
      (hg i (List.mem_append_left _ hi)).of_le
        (by exact_mod_cast (by simp only [weight_comm]; omega :
          e₁.weight + (e₂.weight + 2) ≤ (e₁.comm e₂).weight + 1))
    have hg₂_f : ∀ i ∈ e₂.gens,
        ContDiffOn ℝ ((e₂.weight + (e₁.weight + 2) : ℕ) : WithTop ℕ∞) (g i) U := fun i hi ↦
      (hg i (List.mem_append_right _ hi)).of_le
        (by exact_mod_cast (by simp only [weight_comm]; omega :
          e₂.weight + (e₁.weight + 2) ≤ (e₁.comm e₂).weight + 1))
    have hg₁ : ∀ i ∈ e₁.gens, ContDiffOn ℝ ((e₁.weight + 1 : ℕ) : WithTop ℕ∞) (g i) U :=
      fun i hi ↦ (hg₁_f i hi).of_le (by exact_mod_cast (by omega : e₁.weight + 1 ≤ _))
    have hg₂ : ∀ i ∈ e₂.gens, ContDiffOn ℝ ((e₂.weight + 1 : ℕ) : WithTop ℕ∞) (g i) U :=
      fun i hi ↦ (hg₂_f i hi).of_le (by exact_mod_cast (by omega : e₂.weight + 1 ≤ _))
    have hH₁ := contDiffOn_evalHamiltonian J hJ hJ_inv hU e₁ hg₁_f
    have hH₂ := contDiffOn_evalHamiltonian J hJ hJ_inv hU e₂ hg₂_f
    have hstep₁ := ih₁ hg₁ (hA.of_le (by exact_mod_cast (by simp only [weight_comm]; omega :
      e₁.weight + 1 ≤ (e₁.comm e₂).weight + 1)))
    have hstep₂ := ih₂ hg₂ (hA.of_le (by exact_mod_cast (by simp only [weight_comm]; omega :
      e₂.weight + 1 ≤ (e₁.comm e₂).weight + 1)))
    have hB₂ : ContDiffOn ℝ ((e₁.weight + 1 : ℕ) : WithTop ℕ∞)
        (hilbertLieDeriv J hJ (e₂.evalHamiltonian J hJ g) A) U := by
      have hc : (((e₁.weight + 2 : ℕ) : WithTop ℕ∞)) =
          ((e₁.weight + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
      exact contDiffOn_hilbertLieDeriv J hJ hJ_inv hU (hc ▸ hH₂)
        (hc ▸ hA.of_le (by exact_mod_cast (by simp only [weight_comm]; omega :
          e₁.weight + 2 ≤ (e₁.comm e₂).weight + 1)))
    have hB₁ : ContDiffOn ℝ ((e₂.weight + 1 : ℕ) : WithTop ℕ∞)
        (hilbertLieDeriv J hJ (e₁.evalHamiltonian J hJ g) A) U := by
      have hc : (((e₂.weight + 2 : ℕ) : WithTop ℕ∞)) =
          ((e₂.weight + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
      exact contDiffOn_hilbertLieDeriv J hJ hJ_inv hU (hc ▸ hH₁)
        (hc ▸ hA.of_le (by exact_mod_cast (by simp only [weight_comm]; omega :
          e₂.weight + 2 ≤ (e₁.comm e₂).weight + 1)))
    rw [evalOp_comm, evalOp_congr_on J hJ hJ_inv g e₁ hU hstep₂ u hu, ih₁ hg₁ hB₂ u hu,
      evalOp_congr_on J hJ hJ_inv g e₂ hU hstep₁ u hu, ih₂ hg₂ hB₁ u hu,
      hilbertLieDeriv_comm_on J hJ hJ_inv hU hu
        (hH₁.of_le (by exact_mod_cast (by omega : 2 ≤ e₂.weight + 2)))
        (hH₂.of_le (by exact_mod_cast (by omega : 2 ≤ e₁.weight + 2)))
        (hA.of_le (by exact_mod_cast (by simp only [weight_comm]; omega :
          2 ≤ (e₁.comm e₂).weight + 1))),
      evalHamiltonian_comm]

end HilbertEval

end LieCommExpr

section ModifiedHamiltonianBCH

/-- Generator valuation mapping `none` to `τ • H` and `some j` to `K_coeff j`. -/
def bchGenEval {P : Type*} {m : ℕ} (τ : ℝ) (H : P → ℝ) (K_coeff : Fin m → P → ℝ) :
    Option (Fin m) → P → ℝ
  | none => τ • H
  | some j => K_coeff j

@[simp, grind =] theorem bchGenEval_none {P : Type*} {m : ℕ} (τ : ℝ) (H : P → ℝ)
    (K_coeff : Fin m → P → ℝ) : bchGenEval τ H K_coeff none = τ • H := rfl

@[simp, grind =] theorem bchGenEval_some {P : Type*} {m : ℕ} (τ : ℝ) (H : P → ℝ)
    (K_coeff : Fin m → P → ℝ) (j : Fin m) : bchGenEval τ H K_coeff (some j) = K_coeff j := rfl

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Differential-operator evaluation of a formal linear combination `List (ℝ × LieCommExpr ι)`. -/
def evalLieLinearComb {ι : Type*} (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (g : ι → P → ℝ) (terms : List (ℝ × LieCommExpr ι)) (A : P → ℝ) (u : P) : ℝ :=
  (terms.map fun p ↦ p.1 * p.2.evalOp J hJ g A u).sum

@[simp, grind =] theorem evalLieLinearComb_nil {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ) (A : P → ℝ) (u : P) :
    evalLieLinearComb J hJ g [] A u = 0 := rfl

@[simp, grind =] theorem evalLieLinearComb_cons {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ)
    (p : ℝ × LieCommExpr ι) (terms : List (ℝ × LieCommExpr ι)) (A : P → ℝ) (u : P) :
    evalLieLinearComb J hJ g (p :: terms) A u =
      p.1 * p.2.evalOp J hJ g A u + evalLieLinearComb J hJ g terms A u := rfl

/-- Scalar Hamiltonian functional evaluated from a formal linear combination of bracket trees. -/
def evalHamiltonianLinearComb {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ)
    (terms : List (ℝ × LieCommExpr ι)) (u : P) : ℝ :=
  (terms.map fun p ↦ p.1 * p.2.evalHamiltonian J hJ g u).sum

@[simp, grind =] theorem evalHamiltonianLinearComb_nil {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ) (u : P) :
    evalHamiltonianLinearComb J hJ g [] u = 0 := rfl

@[simp, grind =] theorem evalHamiltonianLinearComb_cons {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ)
    (p : ℝ × LieCommExpr ι) (terms : List (ℝ × LieCommExpr ι)) (u : P) :
    evalHamiltonianLinearComb J hJ g (p :: terms) u =
      p.1 * p.2.evalHamiltonian J hJ g u + evalHamiltonianLinearComb J hJ g terms u := rfl

theorem contDiffOn_evalHamiltonianLinearComb {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (terms : List (ℝ × LieCommExpr ι)) {k : ℕ}
    (hg : ∀ p ∈ terms, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + k : ℕ) : WithTop ℕ∞) (g i) U) :
    ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (evalHamiltonianLinearComb J hJ g terms) U := by
  induction terms with
  | nil => exact contDiffOn_const
  | cons p ts ih =>
    exact (contDiffOn_const.mul
      (LieCommExpr.contDiffOn_evalHamiltonian J hJ hJ_inv hU p.2 (hg p List.mem_cons_self))).add
      (ih fun q hq ↦ hg q (List.mem_cons_of_mem p hq))

/-- Every formal linear combination of nested Lie commutators equals `hilbertLieDeriv` of the
corresponding linear combination of iterated Poisson brackets. -/
theorem evalLieLinearComb_eq_hilbertLieDeriv {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {g : ι → P → ℝ} {U : Set P} (hU : IsOpen U) (terms : List (ℝ × LieCommExpr ι))
    (hg : ∀ p ∈ terms, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) (g i) U)
    {A : P → ℝ} (hA : ∀ p ∈ terms, ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A U) :
    ∀ u ∈ U, evalLieLinearComb J hJ g terms A u =
      hilbertLieDeriv J hJ (evalHamiltonianLinearComb J hJ g terms) A u := by
  induction terms with
  | nil =>
    intro u _
    change 0 = (hilbertSmoothTwoForm J hJ).hamiltonianLieDeriv (fun _ ↦ 0) A u
    exact (SmoothTwoForm.hamiltonianLieDeriv_const_left _ 0 A u).symm
  | cons p ts ih =>
    intro u hu
    have hp_eq := LieCommExpr.evalOp_eq_hilbertLieDeriv_evalHamiltonian J hJ hJ_inv hU p.2
      (hg p List.mem_cons_self) (hA p List.mem_cons_self) u hu
    have hts_eq := ih (fun q hq ↦ hg q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hA q (List.mem_cons_of_mem p hq)) u hu
    have hp_d : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ) (p.1 • p.2.evalHamiltonian J hJ g) u :=
      (contMDiffAt_iff_contDiffAt.mpr ((contDiffOn_const.smul
        (LieCommExpr.contDiffOn_evalHamiltonian J hJ hJ_inv hU p.2
          (hg p List.mem_cons_self))).contDiffAt (hU.mem_nhds hu))).mdifferentiableAt one_ne_zero
    have hts_d : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ) (evalHamiltonianLinearComb J hJ g ts) u :=
      (contMDiffAt_iff_contDiffAt.mpr ((contDiffOn_evalHamiltonianLinearComb J hJ hJ_inv hU ts
        (fun q hq ↦ hg q (List.mem_cons_of_mem p hq))).contDiffAt
          (hU.mem_nhds hu))).mdifferentiableAt one_ne_zero
    have hcons : evalHamiltonianLinearComb J hJ g (p :: ts) =
        p.1 • p.2.evalHamiltonian J hJ g + evalHamiltonianLinearComb J hJ g ts := rfl
    rw [evalLieLinearComb_cons, hp_eq, hts_eq, hcons]
    simp only [hilbertLieDeriv_apply]
    rw [SmoothTwoForm.hamiltonianLieDeriv_add_left hp_d hts_d,
      SmoothTwoForm.hamiltonianLieDeriv_const_smul_left]
    rfl

/-- Classical Baker–Campbell–Hausdorff formal commutator list through degree 3:
`A + B + (1/2)[B, A] + (1/12)[B, [B, A]] + (1/12)[A, [A, B]]`. -/
def bchDegThreeTerms : List (ℝ × LieCommExpr Bool) :=
  [(1, .gen false), (1, .gen true), (1 / 2, .comm (.gen true) (.gen false)),
   (1 / 12, .comm (.gen true) (.comm (.gen true) (.gen false))),
   (1 / 12, .comm (.gen false) (.comm (.gen false) (.gen true)))]

/-- Scalar Hamiltonian corresponding to the third-order BCH expansion of `F_A, F_B : P → ℝ`. -/
def bchDegThreeHamiltonian (J : P →L[ℝ] P) (hJ : ContinuousLinearMap.adjoint J = -J)
    (F_A F_B : P → ℝ) (u : P) : ℝ :=
  let ωJ := hilbertSmoothTwoForm J hJ
  F_A u + F_B u + (1 / 2) * ωJ.poissonBracket F_A F_B u +
    (1 / 12) * ωJ.poissonBracket (ωJ.poissonBracket F_A F_B) F_B u +
    (1 / 12) * ωJ.poissonBracket (ωJ.poissonBracket F_B F_A) F_A u

theorem evalHamiltonianLinearComb_bchDegThreeTerms (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (F_A F_B : P → ℝ) :
    evalHamiltonianLinearComb J hJ (fun b ↦ if b then F_B else F_A) bchDegThreeTerms =
      bchDegThreeHamiltonian J hJ F_A F_B := by
  ext u
  dsimp [evalHamiltonianLinearComb, bchDegThreeTerms, LieCommExpr.evalHamiltonian,
    bchDegThreeHamiltonian]
  ring

/-- Third-order BCH Lie-operator polynomial collapses to `hilbertLieDeriv` of
`bchDegThreeHamiltonian` on any open set `U` for `C³` functionals. -/
theorem bchDegThreeEvalOp_eq_hilbertLieDeriv (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {F_A F_B A : P → ℝ} {U : Set P} (hU : IsOpen U)
    (hFA : ContDiffOn ℝ 3 F_A U) (hFB : ContDiffOn ℝ 3 F_B U) (hA : ContDiffOn ℝ 3 A U) :
    ∀ u ∈ U, evalLieLinearComb J hJ (fun b ↦ if b then F_B else F_A) bchDegThreeTerms A u =
      hilbertLieDeriv J hJ (bchDegThreeHamiltonian J hJ F_A F_B) A u := by
  have hw : ∀ p ∈ bchDegThreeTerms, p.2.weight + 1 ≤ 3 := by decide
  intro u hu
  rw [← evalHamiltonianLinearComb_bchDegThreeTerms]
  refine evalLieLinearComb_eq_hilbertLieDeriv J hJ hJ_inv hU bchDegThreeTerms ?_ ?_ u hu
  · intro p hp b _
    cases b <;> exact (by assumption : ContDiffOn ℝ 3 _ U).of_le (by exact_mod_cast hw p hp)
  · exact fun p hp ↦ hA.of_le (by exact_mod_cast hw p hp)

/-- Order-`(r + 1)` modified-Hamiltonian coefficient `H_{r+1} : P → ℝ` constructed from a formal
BCH commutator layer `bchTerms r` divided by `τ`. -/
def bchModifiedHamiltonianCoeff {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (τ : ℝ) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m)))) (r : Fin m) (u : P) : ℝ :=
  τ⁻¹ * evalHamiltonianLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) u

@[grind =]
theorem bchModifiedHamiltonianCoeff_apply {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (τ : ℝ) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m)))) (r : Fin m) (u : P) :
    bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms r u =
      τ⁻¹ * evalHamiltonianLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) u := rfl

/-- Truncated modified Hamiltonian `H̃_{ε, m} = H + ∑_{r=0}^{m-1} ε^{r+1} H_{r+1}` generated by
formal BCH Poisson-bracket polynomials. -/
def bchModifiedHamiltonian {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (τ : ℝ) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m)))) (ε : ℝ) (u : P) : ℝ :=
  H u + ∑ r : Fin m, ε ^ (r.1 + 1) * bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms r u

@[grind =]
theorem bchModifiedHamiltonian_apply {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (τ : ℝ) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m)))) (ε : ℝ) (u : P) :
    bchModifiedHamiltonian J hJ τ H K_coeff bchTerms ε u =
      H u + ∑ r : Fin m,
        ε ^ (r.1 + 1) * bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms r u := rfl

theorem contDiffOn_bchModifiedHamiltonianCoeff {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {τ : ℝ} {H : P → ℝ} {K_coeff : Fin m → P → ℝ}
    {bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m)))} {U : Set P} (hU : IsOpen U)
    (r : Fin m) {k : ℕ}
    (hgen : ∀ p ∈ bchTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + k : ℕ) : WithTop ℕ∞) (bchGenEval τ H K_coeff i) U) :
    ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞)
      (bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms r) U :=
  contDiffOn_const.mul (contDiffOn_evalHamiltonianLinearComb J hJ hJ_inv hU (bchTerms r) hgen)

theorem exists_bound_evalHamiltonianLinearComb {ι : Type*} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (g : ι → P → ℝ) {K_reg : Set P}
    (terms : List (ℝ × LieCommExpr ι))
    (hbdd : ∀ p ∈ terms, ∃ M_p ≥ 0, ∀ z ∈ K_reg, |p.2.evalHamiltonian J hJ g z| ≤ M_p) :
    ∃ M ≥ 0, ∀ z ∈ K_reg, |evalHamiltonianLinearComb J hJ g terms z| ≤ M := by
  induction terms with
  | nil => exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | cons p ts ih =>
    obtain ⟨M_p, hMp0, hMp⟩ := hbdd p List.mem_cons_self
    obtain ⟨M_ts, hMts0, hMts⟩ := ih fun q hq ↦ hbdd q (List.mem_cons_of_mem p hq)
    refine ⟨|p.1| * M_p + M_ts, add_nonneg (mul_nonneg (abs_nonneg _) hMp0) hMts0, fun z hz ↦ ?_⟩
    rw [evalHamiltonianLinearComb_cons]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hMp z hz) (abs_nonneg _))) (hMts z hz))

theorem tau_mul_hilbertLieDeriv_bchModifiedHamiltonian {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {τ : ℝ} (hτ : 0 < τ) {U : Set P} (hU : IsOpen U) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m))))
    (hH_diff : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) H U)
    (hgen : ∀ r : Fin m, ∀ p ∈ bchTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) (bchGenEval τ H K_coeff i) U)
    (ε : ℝ) {A : P → ℝ}
    (hA : ∀ r : Fin m, ∀ p ∈ bchTerms r, ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A U)
    {u : P} (hu : u ∈ U) :
    τ * hilbertLieDeriv J hJ (bchModifiedHamiltonian J hJ τ H K_coeff bchTerms ε) A u =
      τ * hilbertLieDeriv J hJ H A u + ∑ r : Fin m, ε ^ (r.1 + 1) *
        evalLieLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) A u := by
  let H_coeff := bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms
  have hHc1 : ∀ r : Fin m, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (H_coeff r) U :=
    fun r ↦ contDiffOn_bchModifiedHamiltonianCoeff J hJ hJ_inv hU r (hgen r)
  have hH_at := (hH_diff.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero
  have hHr_at : ∀ r : Fin m, DifferentiableAt ℝ (fun y ↦ ε ^ (r.1 + 1) * H_coeff r y) u :=
    fun r ↦ (((hHc1 r).contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero).const_mul _
  have hsum_at := DifferentiableAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hHr_at r
  have hsplit : bchModifiedHamiltonian J hJ τ H K_coeff bchTerms ε =
      H + fun y ↦ ∑ r : Fin m, ε ^ (r.1 + 1) * H_coeff r y := rfl
  rw [hsplit, hilbertLieDeriv_apply, SmoothTwoForm.hamiltonianLieDeriv_add_left
      hH_at.mdifferentiableAt hsum_at.mdifferentiableAt, ← hilbertLieDeriv_apply,
    ← hilbertLieDeriv_apply, hilbertLieDeriv_finset_sum_left J hJ Finset.univ _ A
      (fun r _ ↦ hHr_at r), mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsm : (fun y ↦ ε ^ (r.1 + 1) * H_coeff r y) =
      (ε ^ (r.1 + 1)) • (τ⁻¹ • evalHamiltonianLinearComb J hJ (bchGenEval τ H K_coeff)
        (bchTerms r)) := rfl
  rw [hsm, hilbertLieDeriv_apply, SmoothTwoForm.hamiltonianLieDeriv_const_smul_left,
    SmoothTwoForm.hamiltonianLieDeriv_const_smul_left, smul_eq_mul, smul_eq_mul,
    ← hilbertLieDeriv_apply,
    ← evalLieLinearComb_eq_hilbertLieDeriv J hJ hJ_inv hU (bchTerms r) (hgen r) (hA r) u hu]
  field_simp [hτ.ne']

/-- **Modified Hamiltonian generated by BCH Lie polynomials**: constructs `H_1, ..., H_m` via
iterated Poisson brackets and establishes exact Lie-operator matching on `U` and uniform `O(|ε|)`
proximity on `K_reg`. -/
theorem exists_modifiedHamiltonian_of_bch {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {τ : ℝ} (hτ : 0 < τ) {U K_reg : Set P} (hU : IsOpen U) (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m))))
    (hH_diff : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) H U)
    (hgen : ∀ r : Fin m, ∀ p ∈ bchTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) (bchGenEval τ H K_coeff i) U)
    (hbdd : ∀ (r : Fin m) (p : ℝ × LieCommExpr (Option (Fin m))), p ∈ bchTerms r →
      ∃ M_p ≥ 0, ∀ z ∈ K_reg, |p.2.evalHamiltonian J hJ (bchGenEval τ H K_coeff) z| ≤ M_p) :
    ∃ (H_coeff : Fin m → P → ℝ) (C₀ : ℝ),
      H_coeff = bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms ∧ 0 ≤ C₀ ∧
      (∀ r : Fin m, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (H_coeff r) U) ∧
      (∀ ε : ℝ, ∀ A : P → ℝ,
        (∀ r : Fin m, ∀ p ∈ bchTerms r, ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A U) →
        ∀ u ∈ U,
          τ * hilbertLieDeriv J hJ (fun y ↦ H y + ∑ r : Fin m, ε ^ (r.1 + 1) * H_coeff r y) A u =
            τ * hilbertLieDeriv J hJ H A u + ∑ r : Fin m, ε ^ (r.1 + 1) *
              evalLieLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) A u) ∧
      (∀ ε ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ K_reg,
        |(H z + ∑ r : Fin m, ε ^ (r.1 + 1) * H_coeff r z) - H z| ≤ C₀ * |ε|) := by
  classical
  let H_coeff := bchModifiedHamiltonianCoeff J hJ τ H K_coeff bchTerms
  choose L hL_nonneg hL_bound using fun r ↦
    exists_bound_evalHamiltonianLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) (hbdd r)
  let M : Fin m → ℝ := fun r ↦ τ⁻¹ * L r
  have hM_bound : ∀ r : Fin m, ∀ z ∈ K_reg, |H_coeff r z| ≤ M r := fun r z hz ↦ by
    dsimp only [H_coeff, M]; rw [bchModifiedHamiltonianCoeff_apply, abs_mul,
      abs_of_pos (inv_pos.mpr hτ)]
    exact mul_le_mul_of_nonneg_left (hL_bound r z hz) (inv_nonneg.mpr hτ.le)
  refine ⟨H_coeff, ∑ r : Fin m, M r, rfl,
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr hτ.le) (hL_nonneg r),
    fun r ↦ contDiffOn_bchModifiedHamiltonianCoeff J hJ hJ_inv hU r (hgen r),
    fun ε A hA u hu ↦ tau_mul_hilbertLieDeriv_bchModifiedHamiltonian J hJ hJ_inv hτ hU H K_coeff
      bchTerms hH_diff hgen ε hA hu, fun ε hε z hz ↦ ?_⟩
  rw [add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun r ↦ |ε| * M r) fun r _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, mul_comm]))
  rw [abs_mul, abs_pow, pow_succ']
  exact mul_le_mul
    (mul_le_of_le_one_right (abs_nonneg ε) (pow_le_one₀ (abs_nonneg ε) (abs_le.mpr hε)))
    (hM_bound r z hz) (abs_nonneg _) (abs_nonneg ε)

/-- Operator-level `O(ε^{m+1})` remainder transfer from the truncated BCH Lie polynomial to the
modified Hamiltonian `bchModifiedHamiltonian`. -/
theorem bch_lieDeriv_remainder_transfer {m : ℕ} (J : P →L[ℝ] P)
    (hJ : ContinuousLinearMap.adjoint J = -J) (hJ_inv : J.IsInvertible)
    {τ : ℝ} (hτ : 0 < τ) {U K_reg : Set P} (hU : IsOpen U) (hKU : K_reg ⊆ U)
    (H : P → ℝ) (K_coeff : Fin m → P → ℝ)
    (bchTerms : Fin m → List (ℝ × LieCommExpr (Option (Fin m))))
    (hH_diff : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) H U)
    (hgen : ∀ r : Fin m, ∀ p ∈ bchTerms r, ∀ i ∈ p.2.gens,
      ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) (bchGenEval τ H K_coeff i) U)
    (L_target : ℝ → (P → ℝ) → P → ℝ) (A : P → ℝ) (ε₀ C_op : ℝ)
    (hA : ∀ r : Fin m, ∀ p ∈ bchTerms r, ContDiffOn ℝ ((p.2.weight + 1 : ℕ) : WithTop ℕ∞) A U)
    (hap : ∀ ε ∈ Set.Ioc 0 ε₀, ∀ z ∈ K_reg,
      |L_target ε A z - (τ * hilbertLieDeriv J hJ H A z + ∑ r : Fin m, ε ^ (r.1 + 1) *
        evalLieLinearComb J hJ (bchGenEval τ H K_coeff) (bchTerms r) A z)| ≤ C_op * ε ^ (m + 1)) :
    ∀ ε ∈ Set.Ioc 0 ε₀, ∀ z ∈ K_reg,
      |L_target ε A z -
        τ * hilbertLieDeriv J hJ (bchModifiedHamiltonian J hJ τ H K_coeff bchTerms ε) A z| ≤
        C_op * ε ^ (m + 1) := fun ε hε z hz ↦ by
  rw [tau_mul_hilbertLieDeriv_bchModifiedHamiltonian J hJ hJ_inv hτ hU H K_coeff bchTerms
    hH_diff hgen ε hA (hKU hz)]
  exact hap ε hε z hz

end ModifiedHamiltonianBCH

end Papers.arxiv_2605_15881
