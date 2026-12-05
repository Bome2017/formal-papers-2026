module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.NonrelativisticGenerators

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Uniform Magnetic Field, Symmetric Gauge, and Pseudomomentum (Eqs. (28)–(31))

Formalization of the uniform-magnetic-field example at the end of Section 3 of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Symmetric gauge vector potential `symGaugePotential` (`A(r) = (1/2)(B × r)`) and its
  non-invariance under generic translations (Eq. (28)).
* Quasi-invariance compensating function `symGaugeChi` (`χ_a(r) = (1/2)(B × a) · r`), derivative
  compatibility `(a · ∇) A = ∇ χ_a`, and translation quasi-invariance of the symmetric-gauge
  coordinate Lagrangian `symGaugeLagrangian` (Eq. (29)).
* Direct specialization of `noetherNBHCharge` and `linearMomentumNBH` to `symGaugeLagrangian`,
  yielding the conserved magnetic pseudomomentum `pseudomomentum` (`K = m v + q (B × r)`),
  conservation via `noetherNBHCharge_const_of_eulerLagrange` /
  `linearMomentumNBH_const_of_eulerLagrange` as well as Lorentz-force trajectories, and explicit
  helical cyclotron witnesses (Eqs. (30)–(31)).
-/

public section

noncomputable section

open Filter Function Set TauCeti
open scoped InnerProductSpace

namespace Papers.arxiv_2610_38128

private def vec3BasisSym (k : Fin 3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single k 1)

private lemma vec3BasisSym_apply (k i : Fin 3) : vec3BasisSym k i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma const_on_of_hasDerivAt_zeroSym {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hd : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    f t₀ = f t₁ :=
  hJ.is_const_of_deriv_eq_zero hJc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h₀ h₁

private lemma deriv_differentiableAt_of_contDiffAt_twoSym {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ 2 r t) :
    DifferentiableAt ℝ (deriv r) t :=
  ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))

/-- Symmetric gauge vector potential `A(r) = (1/2) (B × r)` for uniform `B` (Eq. (28)). -/
def symGaugePotential (B r : Vec3) : Vec3 := (1 / 2 : ℝ) • cross3 B r

theorem symGaugePotential_def (B r : Vec3) :
    symGaugePotential B r = (1 / 2 : ℝ) • cross3 B r := by rfl

@[simp, grind =]
theorem symGaugePotential_apply (B r : Vec3) (i : Fin 3) :
    symGaugePotential B r i = 2⁻¹ * cross3 B r i := by simp [symGaugePotential_def]

/-- Compensating gauge function `χ_a(r) = (1/2) (B × a) · r` (Eq. (29)). -/
def symGaugeChi (B a r : Vec3) : ℝ := (1 / 2 : ℝ) * ⟪cross3 B a, r⟫_ℝ

theorem symGaugeChi_def (B a r : Vec3) :
    symGaugeChi B a r = (1 / 2 : ℝ) * ⟪cross3 B a, r⟫_ℝ := by rfl

theorem symGaugeChi_apply (B a r : Vec3) :
    symGaugeChi B a r = 2⁻¹ * ⟪cross3 B a, r⟫_ℝ := by simp [symGaugeChi_def]

/-- Directional derivative `(a · ∇) A = (1/2) (B × a)` (Eq. (29)). -/
theorem fderiv_symGaugePotential (B r a : Vec3) :
    fderiv ℝ (symGaugePotential B) r a = (1 / 2 : ℝ) • cross3 B a := by
  let L := ((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap
  have hL : symGaugePotential B = L := funext fun x ↦ by simp [L, symGaugePotential_def]
  rw [hL, L.fderiv]; simp [L]

/-- Gradient `∇ χ_a = (1/2) (B × a)` (Eq. (29)). -/
theorem grad_symGaugeChi (B a r : Vec3) :
    gradient (symGaugeChi B a) r = (1 / 2 : ℝ) • cross3 B a := by
  refine HasGradientAt.gradient
    (((innerSL ℝ ((1 / 2 : ℝ) • cross3 B a)).hasFDerivAt (x := r)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        dsimp; rw [symGaugeChi_def, inner_smul_left, RCLike.conj_to_real]))

/-- Compatibility `(a · ∇) A = ∇ χ_a` (Eq. (29)). -/
theorem fderiv_symGaugePotential_eq_grad_symGaugeChi (B r a : Vec3) :
    fderiv ℝ (symGaugePotential B) r a = gradient (symGaugeChi B a) r := by
  rw [fderiv_symGaugePotential, grad_symGaugeChi]

/-- Non-invariance of the symmetric-gauge representative under translations with `B × a ≠ 0`. -/
theorem symGaugePotential_add_ne (B r a : Vec3) (h : cross3 B a ≠ 0) :
    symGaugePotential B (r + a) ≠ symGaugePotential B r := by
  intro heq; apply h
  have hsub : symGaugePotential B (r + a) - symGaugePotential B r = 0 := sub_eq_zero.mpr heq
  rw [symGaugePotential_def, symGaugePotential_def, map_add, smul_add, add_sub_cancel_left] at hsub
  exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)

/-- Conserved magnetic pseudomomentum `K = m v + q (B × r)` (Eq. (31)). -/
def pseudomomentum (m q : ℝ) (B r v : Vec3) : Vec3 := m • v + q • cross3 B r

theorem pseudomomentum_def (m q : ℝ) (B r v : Vec3) :
    pseudomomentum m q B r v = m • v + q • cross3 B r := by rfl

@[simp, grind =]
theorem pseudomomentum_apply (m q : ℝ) (B r v : Vec3) (i : Fin 3) :
    pseudomomentum m q B r v i = m * v i + q * cross3 B r i := by simp [pseudomomentum_def]

/-- Gauge-invariant translation charge `a · (m v + q A) - q χ_a = a · K` (Eq. (30)). -/
theorem inner_symGauge_sub_chi_eq_pseudomomentum (m q : ℝ) (B r v a : Vec3) :
    ⟪a, m • v + q • symGaugePotential B r⟫_ℝ - q * symGaugeChi B a r =
      ⟪a, pseudomomentum m q B r v⟫_ℝ := by
  have hcross : ⟪cross3 B a, r⟫_ℝ = -⟪a, cross3 B r⟫_ℝ := by
    rw [real_inner_comm, cross3_triple_perm r B a, cross3_triple_swap B a r]
  simp only [symGaugePotential_def, symGaugeChi_def, pseudomomentum_def, inner_add_right,
    inner_smul_right, hcross]; ring

/-- One-particle nonrelativistic Lagrangian in the symmetric gauge:
`L(t, r, v) = (1/2) m ‖v₀‖² + q ⟪v₀, A(r₀)⟫` for uniform magnetic field `B` (Eqs. (28)–(30)). -/
def symGaugeLagrangian (m q : ℝ) (B : Vec3) (_t : ℝ) (r v : Config 1) : ℝ :=
  (1 / 2 : ℝ) * m * ‖v 0‖ ^ 2 + q * ⟪v 0, symGaugePotential B (r 0)⟫_ℝ

theorem symGaugeLagrangian_def (m q : ℝ) (B : Vec3) (t : ℝ) (r v : Config 1) :
    symGaugeLagrangian m q B t r v =
      (1 / 2 : ℝ) * m * ‖v 0‖ ^ 2 + q * ⟪v 0, symGaugePotential B (r 0)⟫_ℝ := by rfl

theorem symGaugeLagrangian_apply (m q : ℝ) (B : Vec3) (t : ℝ) (r v : Config 1) :
    symGaugeLagrangian m q B t r v =
      2⁻¹ * m * ‖v 0‖ ^ 2 + q * ⟪v 0, symGaugePotential B (r 0)⟫_ℝ := by
  simp [symGaugeLagrangian_def]

/-- Joint `(t, r, v)` differentiability of `symGaugeLagrangian`. -/
theorem differentiableAt_symGaugeLagrangian (m q : ℝ) (B : Vec3) (t : ℝ) (r v : Config 1) :
    DifferentiableAt ℝ
      (fun p : ℝ × Config 1 × Config 1 ↦ symGaugeLagrangian m q B p.1 p.2.1 p.2.2) (t, r, v) := by
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Vec3) 0
  let pR := pr0.comp ((ContinuousLinearMap.fst ℝ (Config 1) (Config 1)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Config 1 × Config 1)))
  let pV := pr0.comp ((ContinuousLinearMap.snd ℝ (Config 1) (Config 1)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Config 1 × Config 1)))
  have hR : DifferentiableAt ℝ
      (fun p : ℝ × Config 1 × Config 1 ↦ symGaugePotential B (p.2.1 0)) (t, r, v) := by
    have heq : (fun p : ℝ × Config 1 × Config 1 ↦ symGaugePotential B (p.2.1 0)) =
        ((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap.comp pR := funext fun p ↦ by
      simp [pR, pr0, symGaugePotential_def]
    rw [heq]; exact ContinuousLinearMap.differentiableAt _
  have heq : (fun p : ℝ × Config 1 × Config 1 ↦ symGaugeLagrangian m q B p.1 p.2.1 p.2.2) =
      fun p ↦ ((1 / 2 : ℝ) * m) * ⟪pV p, pV p⟫_ℝ +
        q * ⟪pV p, symGaugePotential B (p.2.1 0)⟫_ℝ := funext fun p ↦ by
    simp [symGaugeLagrangian_def, pV, pr0]
  rw [heq]
  exact ((pV.differentiableAt.inner ℝ pV.differentiableAt).const_mul _).add
    ((pV.differentiableAt.inner ℝ hR).const_mul q)

/-- Velocity gradient `∂L/∂v₀` of `symGaugeLagrangian` equals the canonical momentum
`m v₀ + q A(r₀)`. -/
theorem gradAt_symGaugeLagrangian (m q : ℝ) (B : Vec3) (t : ℝ) (r v : Config 1) :
    gradAt 0 (fun w ↦ symGaugeLagrangian m q B t r w) v =
      m • v 0 + q • symGaugePotential B (r 0) := by
  have heq : (fun u : Vec3 ↦ symGaugeLagrangian m q B t r (Function.update v 0 u)) =
      fun u ↦ (1 / 2 : ℝ) * m * ‖u‖ ^ 2 + q * ⟪u, symGaugePotential B (r 0)⟫_ℝ :=
    funext fun u ↦ by simp [symGaugeLagrangian_def]
  have h1 : HasFDerivAt (fun u : Vec3 ↦ (1 / 2 : ℝ) * m * ‖u‖ ^ 2)
      (innerSL ℝ (m • v 0)) (v 0) := by
    have hg := (TauCeti.hasGradientAt_mul_norm_sq_add m 0 (v 0)).hasFDerivAt
    exact (hg.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
  have h2 : HasFDerivAt (fun u : Vec3 ↦ q * ⟪u, symGaugePotential B (r 0)⟫_ℝ)
      (innerSL ℝ (q • symGaugePotential B (r 0))) (v 0) :=
    ((((innerSL ℝ (symGaugePotential B (r 0))).hasFDerivAt (x := v 0)).const_mul q)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp; rw [real_inner_comm]))
      |>.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
  rw [gradAt_def, heq]
  exact HasGradientAt.gradient
    ((h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply]))

/-- Vector-valued representation of the symmetric-gauge electromagnetic boundary term:
`q χ_a(r₀) = ⟪a, (q/2) (r₀ × B)⟫`. -/
theorem emBoundaryTerm_symGaugeChi_eq_inner (q : ℝ) (B a : Vec3) (t : ℝ) (r : Config 1) :
    emBoundaryTerm (fun _ ↦ q) (fun _ x ↦ symGaugeChi B a x) t r =
      ⟪a, (q / 2 : ℝ) • cross3 (r 0) B⟫_ℝ := by
  have hcyc : ⟪cross3 B a, r 0⟫_ℝ = ⟪a, cross3 (r 0) B⟫_ℝ := by
    rw [real_inner_comm, cross3_triple_perm (r 0) B a, cross3_triple_perm B a (r 0)]
  rw [emBoundaryTerm_def, Fin.sum_univ_one, symGaugeChi_def, hcyc, inner_smul_right]; ring

/-- Direct wiring of `noetherNBHCharge` on `symGaugeLagrangian` to canonical momentum minus the
compensating boundary term `q χ_a` (Eq. (30)). -/
theorem noetherNBHCharge_symGaugeLagrangian_eq_canonical_sub_chi (m q : ℝ) (B a : Vec3)
    (t : ℝ) (r v : Config 1) :
    noetherNBHCharge (symGaugeLagrangian m q B) (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
        (emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')) t r v =
      ⟪a, m • v 0 + q • symGaugePotential B (r 0)⟫_ℝ - q * symGaugeChi B a (r 0) := by
  rw [noetherNBHCharge_def, Fin.sum_univ_one, gradAt_symGaugeLagrangian, emBoundaryTerm_def,
    Fin.sum_univ_one]
  simp only [zero_smul, sub_zero, zero_mul, add_zero, real_inner_comm _ a]

/-- Direct wiring of `noetherNBHCharge` on `symGaugeLagrangian` to `⟪a, pseudomomentum⟫`
(Eq. (30)). -/
theorem noetherNBHCharge_symGaugeLagrangian_eq_pseudomomentum (m q : ℝ) (B a : Vec3)
    (t : ℝ) (r v : Config 1) :
    noetherNBHCharge (symGaugeLagrangian m q B) (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
        (emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')) t r v =
      ⟪a, pseudomomentum m q B (r 0) (v 0)⟫_ℝ := by
  rw [noetherNBHCharge_symGaugeLagrangian_eq_canonical_sub_chi,
    inner_symGauge_sub_chi_eq_pseudomomentum]

/-- Direct wiring of `linearMomentumNBH` on `symGaugeLagrangian` with `b(r) = (q/2) (r₀ × B)` to
`pseudomomentum` (Eqs. (20), (30)–(31)). -/
theorem linearMomentumNBH_symGaugeLagrangian_eq_pseudomomentum (m q : ℝ) (B : Vec3)
    (t : ℝ) (r v : Config 1) :
    linearMomentumNBH (symGaugeLagrangian m q B) (fun _ r' ↦ (q / 2 : ℝ) • cross3 (r' 0) B)
        t r v =
      pseudomomentum m q B (r 0) (v 0) := by
  rw [linearMomentumNBH_def, Fin.sum_univ_one, gradAt_symGaugeLagrangian,
    symGaugePotential_def, pseudomomentum_def, ← cross3_anticomm B (r 0), smul_neg,
    sub_neg_eq_add, add_assoc, smul_smul, ← add_smul]
  congr 2; ring

/-- Translation quasi-invariance of the symmetric-gauge nonrelativistic Lagrangian. -/
theorem isQuasiInvariantCoord_symGauge_translation (m q : ℝ) (B a : Vec3) :
    IsQuasiInvariantCoord (symGaugeLagrangian m q B)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
      (emBoundaryTerm (fun _ ↦ q) (fun _ x ↦ symGaugeChi B a x)) Set.univ := by
  rw [isQuasiInvariantCoord_iff]
  refine ⟨isOpen_univ, ⟨(0, 0, 0), mem_univ _⟩, fun t r v _ ↦ ?_⟩
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Vec3) 0
  have hB : HasFDerivAt
      (fun p : ℝ × Config 1 ↦ emBoundaryTerm (fun _ ↦ q) (fun _ x ↦ symGaugeChi B a x) p.1 p.2)
      (q • (innerSL ℝ ((1 / 2 : ℝ) • cross3 B a)).comp
        (pr0.comp (ContinuousLinearMap.snd ℝ ℝ (Config 1)))) (t, r) := by
    have h2 := ((innerSL ℝ ((1 / 2 : ℝ) • cross3 B a)).hasFDerivAt.comp (t, r)
      (pr0.comp (ContinuousLinearMap.snd ℝ ℝ (Config 1))).hasFDerivAt).const_mul q
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp [pr0]
      rw [emBoundaryTerm_def, Fin.sum_univ_one, symGaugeChi_def,
        inner_smul_left, RCLike.conj_to_real])
  refine ⟨differentiableAt_symGaugeLagrangian m q B t r v,
    differentiableAt_const _, differentiableAt_const _, hB.differentiableAt, ?_⟩
  have hf1 : fderiv ℝ (fun _ : ℝ × Config 1 ↦ (0 : ℝ)) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  have hf2 : fderiv ℝ (fun _ : ℝ × Config 1 ↦ fun _ : Fin 1 ↦ a) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  rw [hf1, hf2, zero_apply, zero_apply, zero_smul, sub_zero, zero_mul, add_zero]
  let pR := pr0.comp ((ContinuousLinearMap.fst ℝ (Config 1) (Config 1)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Config 1 × Config 1)))
  let pV := pr0.comp ((ContinuousLinearMap.snd ℝ (Config 1) (Config 1)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Config 1 × Config 1)))
  have hR : HasFDerivAt (fun p : ℝ × Config 1 × Config 1 ↦ symGaugePotential B (p.2.1 0))
      (((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap.comp pR) (t, r, v) :=
    (((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap.hasFDerivAt.comp _
      pR.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
        dsimp [pR, pr0]; rw [symGaugePotential_def])
  have hL : HasFDerivAt
      (fun p : ℝ × Config 1 × Config 1 ↦ symGaugeLagrangian m q B p.1 p.2.1 p.2.2)
      (((1 / 2 : ℝ) * m) • fderivInnerCLM ℝ (v 0, v 0) ∘L (pV.prod pV) +
        q • fderivInnerCLM ℝ (v 0, symGaugePotential B (r 0)) ∘L
          (pV.prod (((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap.comp pR))) (t, r, v) := by
    have h1 := ((pV.hasFDerivAt.inner ℝ pV.hasFDerivAt).const_mul ((1 / 2 : ℝ) * m)).add
      ((pV.hasFDerivAt.inner ℝ hR).const_mul q)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp [pV, pr0]; rw [symGaugeLagrangian_def, real_inner_self_eq_norm_sq])
  rw [hL.fderiv, hB.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, Pi.zero_apply,
    smul_eq_mul, pR, pV, pr0, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real]
  simp only [inner_zero_left, inner_zero_right, inner_smul_right]
  rw [real_inner_comm]
  ring

/-- Conservation of the symmetric-gauge translation Noether–Bessel-Hagen charge along any
`IsCoordEulerLagrange (symGaugeLagrangian m q B) r J` trajectory (Eq. (30)). -/
theorem noetherNBHCharge_symGauge_const_of_eulerLagrange {m q : ℝ} {B a : Vec3}
    {r : ℝ → Config 1} {J : Set ℝ}
    (hEL : IsCoordEulerLagrange (symGaugeLagrangian m q B) r J) (hJc : IsPreconnected J)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    noetherNBHCharge (symGaugeLagrangian m q B) (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
        (emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')) t₀ (r t₀) (deriv r t₀) =
      noetherNBHCharge (symGaugeLagrangian m q B) (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
        (emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')) t₁ (r t₁) (deriv r t₁) :=
  noetherNBHCharge_const_of_eulerLagrange hEL hJc
    (isQuasiInvariantCoord_symGauge_translation m q B a) (fun _ _ ↦ mem_univ _) h₀ h₁

/-- Conservation of `pseudomomentum` via `linearMomentumNBH_const_of_eulerLagrange`
for any `IsCoordEulerLagrange (symGaugeLagrangian m q B) r J` trajectory (Eqs. (20), (30)–(31)). -/
theorem pseudomomentum_const_of_eulerLagrange {m q : ℝ} {B : Vec3} {r : ℝ → Config 1} {J : Set ℝ}
    (hEL : IsCoordEulerLagrange (symGaugeLagrangian m q B) r J) (hJc : IsPreconnected J)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    pseudomomentum m q B (r t₀ 0) (deriv (fun τ ↦ r τ 0) t₀) =
      pseudomomentum m q B (r t₁ 0) (deriv (fun τ ↦ r τ 0) t₁) := by
  let b : ℝ → Config 1 → Vec3 := fun _ r' ↦ (q / 2 : ℝ) • cross3 (r' 0) B
  have hsym : ∀ a : Vec3, IsQuasiInvariantCoord (symGaugeLagrangian m q B) (fun _ _ ↦ 0)
      (fun _ _ _ ↦ a) (fun t' r' ↦ ⟪a, b t' r'⟫_ℝ) Set.univ := fun a ↦ by
    have heq : (fun t' r' ↦ ⟪a, b t' r'⟫_ℝ) =
        emBoundaryTerm (fun _ ↦ q) (fun _ x ↦ symGaugeChi B a x) :=
      funext fun t' ↦ funext fun r' ↦ (emBoundaryTerm_symGaugeChi_eq_inner q B a t' r').symm
    rw [heq]; exact isQuasiInvariantCoord_symGauge_translation m q B a
  have hcons := linearMomentumNBH_const_of_eulerLagrange hEL hJc
    hsym (fun _ _ ↦ mem_univ _) h₀ h₁
  rw [linearMomentumNBH_symGaugeLagrangian_eq_pseudomomentum,
    linearMomentumNBH_symGaugeLagrangian_eq_pseudomomentum] at hcons
  rcases (isCoordEulerLagrange_def _ _ _).mp hEL with ⟨hJ, hr2, _⟩
  have hder (t : ℝ) (ht : t ∈ J) : deriv (fun τ ↦ r τ 0) t = deriv r t 0 := by
    have hd := (hr2.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by norm_num)
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ :=
      fun _ : Fin 1 ↦ Vec3) 0).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt).deriv)
  rw [hder t₀ h₀, hder t₁ h₁]; exact hcons

/-- Every `C²` Lorentz-force curve `m r'' = q (r' × B)` satisfies the coordinate Euler–Lagrange
equations `IsCoordEulerLagrange (symGaugeLagrangian m q B)` on `J`. -/
theorem isCoordEulerLagrange_symGaugeLagrangian_of_lorentzForce {m q : ℝ} {B : Vec3}
    {r : ℝ → Vec3} {J : Set ℝ} (hJ : IsOpen J) (hr2 : ContDiffOn ℝ 2 r J)
    (hLF : ∀ t ∈ J, m • deriv (deriv r) t = q • cross3 (deriv r t) B) :
    IsCoordEulerLagrange (symGaugeLagrangian m q B) (fun t _ ↦ r t) J := by
  let R : ℝ → Config 1 := fun t _ ↦ r t
  let pr0 : Config 1 →L[ℝ] Vec3 :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Vec3) 0
  let pair0 : Vec3 →L[ℝ] (Config 1 →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (Config 1) Vec3 ℝ).flip pr0).comp
      (InnerProductSpace.toDual ℝ Vec3).toContinuousLinearMap
  have hpair0 (u : Vec3) (δ : Config 1) : pair0 u δ = ⟪u, δ 0⟫_ℝ := rfl
  have hR2 : ContDiffOn ℝ 2 R J := contDiffOn_pi.mpr fun _ ↦ hr2
  have hderivR (t : ℝ) (ht : t ∈ J) : deriv R t = fun _ ↦ deriv r t := by
    have hd := (hr2.contDiffAt (hJ.mem_nhds ht)).differentiableAt (by norm_num)
    have hR' : HasDerivAt R (fun _ ↦ deriv r t) t :=
      (hasFDerivAt_pi.mpr fun _ ↦ hd.hasDerivAt.hasFDerivAt).hasDerivAt.congr_deriv
        (by ext _; simp)
    exact hR'.deriv
  have hfderivV (t : ℝ) (r' v' : Config 1) :
      fderiv ℝ (fun w ↦ symGaugeLagrangian m q B t r' w) v' =
        pair0 (m • v' 0 + q • symGaugePotential B (r' 0)) := by
    have hdiff : DifferentiableAt ℝ (fun w ↦ symGaugeLagrangian m q B t r' w) v' :=
      DifferentiableAt.comp (f := fun w : Config 1 ↦ (t, r', w))
        (g := fun p : ℝ × Config 1 × Config 1 ↦ symGaugeLagrangian m q B p.1 p.2.1 p.2.2) v'
        (differentiableAt_symGaugeLagrangian m q B t r' v')
        ((differentiableAt_const t).prodMk ((differentiableAt_const r').prodMk differentiableAt_id))
    ext δ
    rw [fderiv_config_eq_sum_inner_gradAt hdiff, Fin.sum_univ_one, gradAt_symGaugeLagrangian,
      hpair0]
  have hfderivR (t : ℝ) (r' v' : Config 1) :
      fderiv ℝ (fun y ↦ symGaugeLagrangian m q B t y v') r' =
        pair0 ((q / 2 : ℝ) • cross3 (v' 0) B) := by
    have heq : (fun y : Config 1 ↦ symGaugeLagrangian m q B t y v') =
        fun y ↦ (1 / 2 : ℝ) * m * ‖v' 0‖ ^ 2 + pair0 ((q / 2 : ℝ) • cross3 (v' 0) B) y := by
      funext y
      rw [symGaugeLagrangian_def, symGaugePotential_def, hpair0, inner_smul_right,
        inner_smul_left, RCLike.conj_to_real]
      have hcyc : ⟪v' 0, cross3 B (y 0)⟫_ℝ = ⟪cross3 (v' 0) B, y 0⟫_ℝ := by
        rw [cross3_triple_perm (v' 0) B (y 0), cross3_triple_perm B (y 0) (v' 0), real_inner_comm]
      rw [hcyc]; ring
    rw [heq]
    exact ((pair0 ((q / 2 : ℝ) • cross3 (v' 0) B)).hasFDerivAt.const_add _).fderiv
  refine (isCoordEulerLagrange_def _ _ _).mpr ⟨hJ, hR2, fun t ht ↦ ?_⟩
  have hrc := hr2.contDiffAt (hJ.mem_nhds ht)
  have hr_d := hrc.differentiableAt (by norm_num)
  have hr'_d := deriv_differentiableAt_of_contDiffAt_twoSym hrc
  have hmom : HasDerivAt (fun τ ↦ m • deriv r τ + q • symGaugePotential B (r τ))
      ((q / 2 : ℝ) • cross3 (deriv r t) B) t := by
    have hA : HasDerivAt (fun τ ↦ symGaugePotential B (r τ))
        ((1 / 2 : ℝ) • cross3 B (deriv r t)) t := by
      have heq : (fun τ ↦ symGaugePotential B (r τ)) =
          fun τ ↦ ((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap (r τ) :=
        funext fun τ ↦ by simp [symGaugePotential_def]
      rw [heq]
      exact ((1 / 2 : ℝ) • cross3 B).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hr_d.hasDerivAt
    refine ((hr'_d.hasDerivAt.const_smul m).add (hA.const_smul q)).congr_deriv ?_
    rw [hLF t ht, ← cross3_anticomm (deriv r t) B, smul_neg, smul_neg, smul_smul,
      ← sub_eq_add_neg, ← sub_smul]
    congr 1; ring
  have hcomp := pair0.hasFDerivAt.comp_hasDerivAt t hmom
  rw [hfderivR t (R t) (deriv R t), hderivR t ht]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  rw [hfderivV τ (R τ) (deriv R τ), hderivR τ hτ]; rfl

/-- Conservation (`dK/dt = 0`) along any nonrelativistic Lorentz-force trajectory (Eq. (31)). -/
theorem hasDerivAt_pseudomomentum_eq_zero {m q : ℝ} {B : Vec3} {r : ℝ → Vec3} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hr' : DifferentiableAt ℝ (deriv r) t)
    (hLF : m • deriv (deriv r) t = q • cross3 (deriv r t) B) :
    HasDerivAt (fun τ ↦ pseudomomentum m q B (r τ) (deriv r τ)) 0 t := by
  have heq : (fun τ ↦ pseudomomentum m q B (r τ) (deriv r τ)) =
      fun τ ↦ m • deriv r τ + q • cross3 B (r τ) := funext fun τ ↦ pseudomomentum_def m q B _ _
  rw [heq]
  refine ((hr'.hasDerivAt.const_smul m).add
    (((cross3 B).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hr.hasDerivAt).const_smul q)).congr_deriv ?_
  dsimp only [LinearMap.coe_toContinuousLinearMap']
  rw [hLF, ← cross3_anticomm (deriv r t) B, smul_neg, add_neg_cancel]

/-- Global conservation of `pseudomomentum` along a Lorentz-force trajectory on a preconnected
open set. -/
theorem pseudomomentum_const_of_lorentzForce {m q : ℝ} {B : Vec3} {r : ℝ → Vec3} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hr2 : ContDiffOn ℝ 2 r J)
    (hLF : ∀ t ∈ J, m • deriv (deriv r) t = q • cross3 (deriv r t) B)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    pseudomomentum m q B (r t₀) (deriv r t₀) = pseudomomentum m q B (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zeroSym hJ hJc (fun t ht ↦
    let hrc := hr2.contDiffAt (hJ.mem_nhds ht)
    hasDerivAt_pseudomomentum_eq_zero (hrc.differentiableAt (by norm_num))
      (deriv_differentiableAt_of_contDiffAt_twoSym hrc) (hLF t ht)) h₀ h₁

/-- Explicit helical cyclotron trajectory `r(t) = (R cos(ω t), R sin(ω t), v_z t)`. -/
def cyclotronTrajectory (R ω vz t : ℝ) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![R * Real.cos (ω * t), R * Real.sin (ω * t), vz * t]

theorem cyclotronTrajectory_def (R ω vz t : ℝ) :
    cyclotronTrajectory R ω vz t = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![R * Real.cos (ω * t), R * Real.sin (ω * t), vz * t] := by rfl

private lemma cyclotronTrajectory_eq_sum (R ω vz t : ℝ) :
    cyclotronTrajectory R ω vz t = (R * Real.cos (ω * t)) • vec3BasisSym 0 +
      (R * Real.sin (ω * t)) • vec3BasisSym 1 + (vz * t) • vec3BasisSym 2 := by
  ext i; fin_cases i <;> simp [cyclotronTrajectory_def, vec3BasisSym_apply]

private lemma cyclotron_deriv1 (R ω vz t : ℝ) :
    deriv (cyclotronTrajectory R ω vz) t = (-R * ω * Real.sin (ω * t)) • vec3BasisSym 0 +
      (R * ω * Real.cos (ω * t)) • vec3BasisSym 1 + vz • vec3BasisSym 2 := by
  have heq : cyclotronTrajectory R ω vz = fun τ ↦ (R * Real.cos (ω * τ)) • vec3BasisSym 0 +
      (R * Real.sin (ω * τ)) • vec3BasisSym 1 + (vz * τ) • vec3BasisSym 2 :=
    funext (cyclotronTrajectory_eq_sum R ω vz)
  have hg : HasDerivAt (fun τ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h0 : HasDerivAt (fun τ ↦ R * Real.cos (ω * τ)) (-R * ω * Real.sin (ω * t)) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t hg).const_mul R).congr_deriv (by ring)
  have h1 : HasDerivAt (fun τ ↦ R * Real.sin (ω * τ)) (R * ω * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hg).const_mul R).congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ ↦ vz * τ) vz t := by simpa using (hasDerivAt_id t).const_mul vz
  rw [heq]; exact (((h0.smul_const _).fun_add (h1.smul_const _)).fun_add (h2.smul_const _)).deriv

private lemma cyclotron_deriv2 (R ω vz t : ℝ) :
    deriv (deriv (cyclotronTrajectory R ω vz)) t =
      (-R * ω ^ 2 * Real.cos (ω * t)) • vec3BasisSym 0 +
      (-R * ω ^ 2 * Real.sin (ω * t)) • vec3BasisSym 1 := by
  have heq : deriv (cyclotronTrajectory R ω vz) = fun τ ↦
      (-R * ω * Real.sin (ω * τ)) • vec3BasisSym 0 +
        (R * ω * Real.cos (ω * τ)) • vec3BasisSym 1 + vz • vec3BasisSym 2 :=
    funext (cyclotron_deriv1 R ω vz)
  have hg : HasDerivAt (fun τ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have h0 : HasDerivAt (fun τ ↦ -R * ω * Real.sin (ω * τ)) (-R * ω ^ 2 * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hg).const_mul (-R * ω)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun τ ↦ R * ω * Real.cos (ω * τ)) (-R * ω ^ 2 * Real.sin (ω * t)) t :=
    (((Real.hasDerivAt_cos (ω * t)).comp t hg).const_mul (R * ω)).congr_deriv (by ring)
  rw [heq]
  simpa using (((h0.smul_const _).fun_add (h1.smul_const _)).fun_add
    (hasDerivAt_const t (vz • vec3BasisSym 2))).deriv

/-- Explicit nontrivial helical/cyclotron witness: `m r'' = q (r' × B)`, `pseudomomentum` is
constant, while the symmetric-gauge canonical momentum `m r' + q A(r)` strictly varies in `t`. -/
theorem exists_cyclotron_pseudomomentum_witness :
    ∃ (m q R : ℝ) (B : Vec3) (r : ℝ → Vec3),
      m ≠ 0 ∧ q ≠ 0 ∧ B ≠ 0 ∧ 0 < R ∧ ContDiff ℝ 2 r ∧
      (∀ t : ℝ, m • deriv (deriv r) t = q • cross3 (deriv r t) B) ∧
      (∀ t₀ t₁ : ℝ, pseudomomentum m q B (r t₀) (deriv r t₀) =
        pseudomomentum m q B (r t₁) (deriv r t₁)) ∧
      (∀ t : ℝ, deriv (fun τ ↦ m • deriv r τ + q • symGaugePotential B (r τ)) t ≠ 0) ∧
      (∃ t₀ t₁ : ℝ, m • deriv r t₀ + q • symGaugePotential B (r t₀) ≠
        m • deriv r t₁ + q • symGaugePotential B (r t₁)) := by
  let B : Vec3 := vec3BasisSym 2
  let r : ℝ → Vec3 := cyclotronTrajectory 1 (-1) 1
  have hr_eq : r = fun t ↦ Real.cos (-t) • vec3BasisSym 0 + Real.sin (-t) • vec3BasisSym 1 +
      t • vec3BasisSym 2 :=
    funext fun t ↦ by simpa [r] using cyclotronTrajectory_eq_sum 1 (-1) 1 t
  have hr2 : ContDiff ℝ 2 r := by
    rw [hr_eq]
    exact (((Real.contDiff_cos.comp contDiff_neg).smul contDiff_const).add
      ((Real.contDiff_sin.comp contDiff_neg).smul contDiff_const)).add
        (contDiff_id.smul contDiff_const)
  have hLF : ∀ t : ℝ, (1 : ℝ) • deriv (deriv r) t = (1 : ℝ) • cross3 (deriv r t) B := fun t ↦ by
    simp only [r, cyclotron_deriv2, cyclotron_deriv1]
    ext i; fin_cases i <;> simp [B, cross3_apply, vec3BasisSym_apply]
  have hpcan : (fun τ ↦ (1 : ℝ) • deriv r τ + (1 : ℝ) • symGaugePotential B (r τ)) = fun τ ↦
      (2⁻¹ * Real.sin (-τ)) • vec3BasisSym 0 + (-(2⁻¹ * Real.cos (-τ))) • vec3BasisSym 1 +
        vec3BasisSym 2 := by
    funext τ; simp only [r, cyclotron_deriv1, one_smul]
    ext i; fin_cases i <;>
      simp [B, cyclotronTrajectory_def, symGaugePotential_apply, cross3_apply,
        vec3BasisSym_apply] <;> ring
  refine ⟨1, 1, 1, B, r, one_ne_zero, one_ne_zero, ?_, one_pos, hr2, hLF, ?_, ?_, ?_⟩
  · intro hB; have : B 2 = 0 := by rw [hB]; rfl
    simp [B, vec3BasisSym_apply] at this
  · exact fun t₀ t₁ ↦ pseudomomentum_const_of_lorentzForce isOpen_univ isPreconnected_univ
      hr2.contDiffOn (fun t _ ↦ hLF t) (mem_univ t₀) (mem_univ t₁)
  · intro t hzero; rw [hpcan] at hzero
    have hg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
    have h0 : HasDerivAt (fun τ ↦ 2⁻¹ * Real.sin (-τ)) (-2⁻¹ * Real.cos (-t)) t :=
      (((Real.hasDerivAt_sin (-t)).comp t hg).const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun τ ↦ -(2⁻¹ * Real.cos (-τ))) (-2⁻¹ * Real.sin (-t)) t :=
      ((((Real.hasDerivAt_cos (-t)).comp t hg).const_mul (2⁻¹ : ℝ)).neg).congr_deriv (by ring)
    have hd : deriv (fun τ ↦ (2⁻¹ * Real.sin (-τ)) • vec3BasisSym 0 +
        (-(2⁻¹ * Real.cos (-τ))) • vec3BasisSym 1 + vec3BasisSym 2) t =
        (-2⁻¹ * Real.cos (-t)) • vec3BasisSym 0 + (-2⁻¹ * Real.sin (-t)) • vec3BasisSym 1 := by
      simpa using (((h0.smul_const _).fun_add (h1.smul_const _)).fun_add
        (hasDerivAt_const t (vec3BasisSym 2))).deriv
    rw [hd] at hzero
    have hcos : Real.cos (-t) = 0 := by
      have h := congrArg (fun x : Vec3 ↦ x 0) hzero
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vec3BasisSym_apply,
        ↓reduceIte, mul_one, mul_zero, add_zero, Fin.reduceEq] at h; linarith
    have hsin : Real.sin (-t) = 0 := by
      have h := congrArg (fun x : Vec3 ↦ x 1) hzero
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vec3BasisSym_apply,
        ↓reduceIte, mul_one, mul_zero, zero_add, Fin.reduceEq] at h; linarith
    nlinarith [Real.sin_sq_add_cos_sq (-t)]
  · refine ⟨0, Real.pi, fun heq ↦ ?_⟩
    have h1 := congrArg (fun x : Vec3 ↦ x 1) heq
    have h0eq := congrFun hpcan 0
    have hpieq := congrFun hpcan Real.pi
    simp only [h0eq, hpieq] at h1
    simp [vec3BasisSym_apply] at h1; linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `IsCoordEulerLagrange` and
`IsQuasiInvariantCoord` on `symGaugeLagrangian` with a strictly nonzero boundary term,
deducing conservation of `pseudomomentum` via `pseudomomentum_const_of_eulerLagrange` while the
canonical momentum `m v + q A(r)` strictly varies along the helical cyclotron orbit. -/
theorem exists_cyclotron_eulerLagrange_nbh_witness :
    ∃ (m q : ℝ) (B a : Vec3) (r : ℝ → Config 1),
      m ≠ 0 ∧ q ≠ 0 ∧ B ≠ 0 ∧ a ≠ 0 ∧ cross3 B a ≠ 0 ∧
      IsCoordEulerLagrange (symGaugeLagrangian m q B) r Set.univ ∧
      IsQuasiInvariantCoord (symGaugeLagrangian m q B) (fun _ _ ↦ 0) (fun _ _ _ ↦ a)
        (emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')) Set.univ ∧
      emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')
          (Real.pi / 2) (r (Real.pi / 2)) ≠ 0 ∧
      emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r') 0 (r 0) ≠
        emBoundaryTerm (fun _ ↦ q) (fun _ r' ↦ symGaugeChi B a r')
          (Real.pi / 2) (r (Real.pi / 2)) ∧
      (∀ t₀ t₁ : ℝ,
        pseudomomentum m q B (r t₀ 0) (deriv (fun τ ↦ r τ 0) t₀) =
          pseudomomentum m q B (r t₁ 0) (deriv (fun τ ↦ r τ 0) t₁)) ∧
      (∃ t₀ t₁ : ℝ,
        m • deriv (fun τ ↦ r τ 0) t₀ + q • symGaugePotential B (r t₀ 0) ≠
          m • deriv (fun τ ↦ r τ 0) t₁ + q • symGaugePotential B (r t₁ 0)) := by
  let B : Vec3 := vec3BasisSym 2
  let a : Vec3 := vec3BasisSym 0
  let r0 : ℝ → Vec3 := cyclotronTrajectory 1 (-1) 1
  let r : ℝ → Config 1 := fun t _ ↦ r0 t
  have hr0_eq : r0 = fun t ↦ Real.cos (-t) • vec3BasisSym 0 + Real.sin (-t) • vec3BasisSym 1 +
      t • vec3BasisSym 2 :=
    funext fun t ↦ by simpa [r0] using cyclotronTrajectory_eq_sum 1 (-1) 1 t
  have hr0_c2 : ContDiff ℝ 2 r0 := by
    rw [hr0_eq]
    exact (((Real.contDiff_cos.comp contDiff_neg).smul contDiff_const).add
      ((Real.contDiff_sin.comp contDiff_neg).smul contDiff_const)).add
        (contDiff_id.smul contDiff_const)
  have hLF : ∀ t : ℝ, (1 : ℝ) • deriv (deriv r0) t = (1 : ℝ) • cross3 (deriv r0 t) B := fun t ↦ by
    simp only [r0, cyclotron_deriv2, cyclotron_deriv1]
    ext i; fin_cases i <;> simp [B, cross3_apply, vec3BasisSym_apply]
  have hEL : IsCoordEulerLagrange (symGaugeLagrangian 1 1 B) r Set.univ :=
    isCoordEulerLagrange_symGaugeLagrangian_of_lorentzForce isOpen_univ hr0_c2.contDiffOn
      fun t _ ↦ hLF t
  have hB0 : emBoundaryTerm (fun _ ↦ (1 : ℝ)) (fun _ x ↦ symGaugeChi B a x) 0 (r 0) = 0 := by
    rw [emBoundaryTerm_def, Fin.sum_univ_one, symGaugeChi_def]
    simp [r, r0, cyclotronTrajectory_def, B, a, cross3_apply, vec3BasisSym_apply,
      PiLp.inner_apply, Fin.sum_univ_three]
  have hBpi2 : emBoundaryTerm (fun _ ↦ (1 : ℝ)) (fun _ x ↦ symGaugeChi B a x)
      (Real.pi / 2) (r (Real.pi / 2)) = -(1 / 2 : ℝ) := by
    rw [emBoundaryTerm_def, Fin.sum_univ_one, symGaugeChi_def]
    simp only [one_mul, r, r0, cyclotronTrajectory_def, B, a, cross3_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, vec3BasisSym_apply,
      PiLp.coe_symm_continuousLinearEquiv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, neg_one_mul, one_mul, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hpcan : (fun τ ↦ (1 : ℝ) • deriv r0 τ + (1 : ℝ) • symGaugePotential B (r0 τ)) = fun τ ↦
      (2⁻¹ * Real.sin (-τ)) • vec3BasisSym 0 + (-(2⁻¹ * Real.cos (-τ))) • vec3BasisSym 1 +
        vec3BasisSym 2 := by
    funext τ; simp only [r0, cyclotron_deriv1, one_smul]
    ext i; fin_cases i <;>
      simp [B, cyclotronTrajectory_def, symGaugePotential_apply, cross3_apply,
        vec3BasisSym_apply] <;> ring
  refine ⟨1, 1, B, a, r, one_ne_zero, one_ne_zero, ?_, ?_, ?_, hEL,
    isQuasiInvariantCoord_symGauge_translation 1 1 B a, ?_, ?_, ?_, ?_⟩
  · intro hB; have h2 := congrArg (fun x : Vec3 ↦ x 2) hB; simp [B, vec3BasisSym_apply] at h2
  · intro ha; have h0 := congrArg (fun x : Vec3 ↦ x 0) ha; simp [a, vec3BasisSym_apply] at h0
  · intro hcr; have h1 := congrArg (fun x : Vec3 ↦ x 1) hcr
    simp [B, a, cross3_apply, vec3BasisSym_apply] at h1
  · rw [hBpi2]; norm_num
  · rw [hB0, hBpi2]; norm_num
  · exact fun t₀ t₁ ↦ pseudomomentum_const_of_eulerLagrange hEL isPreconnected_univ
      (mem_univ t₀) (mem_univ t₁)
  · refine ⟨0, Real.pi, fun heq ↦ ?_⟩
    have h1 := congrArg (fun x : Vec3 ↦ x 1) heq
    have h0eq := congrFun hpcan 0
    have hpieq := congrFun hpcan Real.pi
    simp only [r, h0eq, hpieq] at h1
    simp [vec3BasisSym_apply] at h1; linarith

end Papers.arxiv_2610_38128

end
