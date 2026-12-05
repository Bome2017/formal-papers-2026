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

public import Papers.arxiv_2610_38128.NonrelativisticNBH
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonrelativistic Generators, Strict Invariance, and Energy Expansions (Eqs. (20)–(27))

Formalization of Section 3 (middle part) of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Generator charges `linearMomentumNBH`, `angularMomentumNBH`, `energyNBH` and their conservation
  laws along Euler–Lagrange trajectories (Eqs. (20)–(22)).
* Strict-invariance specializations `strictMomentum`, `strictAngularMomentum`, `strictEnergy`,
  bridged to `TauCeti.legendreHamiltonian` and `TauCeti.energy_eq_of_eulerLagrange`
  (Eqs. (23)–(25)).
* Exact relativistic energy `exactRelEnergy` with `O(c⁻²)` expansion and Euler's theorem for
  homogeneous velocity-dependent potentials `E = T + U₀ - U₂` (Eqs. (26)–(27)).
-/

public section

noncomputable section

open Filter Function Manifold Set TauCeti
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38128

/-! ### Private Calculus Helpers -/

private def vec3Basis' (k : Fin 3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single k 1)

private lemma vec3Basis'_apply (k i : Fin 3) : vec3Basis' k i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma hasDerivAt_zero_vec3_of_basis' {f : ℝ → Vec3} {t : ℝ}
    (h : ∀ k : Fin 3, HasDerivAt (fun τ ↦ ⟪vec3Basis' k, f τ⟫_ℝ) 0 t) : HasDerivAt f 0 t := by
  have hsum : ∀ x : Vec3, (∑ k : Fin 3, ⟪vec3Basis' k, x⟫_ℝ • vec3Basis' k) = x := fun x ↦ by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [PiLp.inner_apply, vec3Basis'_apply]
  have hs : HasDerivAt (fun τ ↦ ∑ k : Fin 3, ⟪vec3Basis' k, f τ⟫_ℝ • vec3Basis' k) 0 t := by
    simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (h k).smul_const (vec3Basis' k)
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (hsum (f τ)).symm)

private lemma const_on_of_hasDerivAt_zero' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hd : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    f t₀ = f t₁ :=
  hJ.is_const_of_deriv_eq_zero hJc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h₀ h₁

private lemma deriv_differentiableAt_of_contDiffAt_two' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ 2 r t) :
    DifferentiableAt ℝ (deriv r) t :=
  ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma differentiableAt_update_comp' {N : ℕ} {f : Config N → ℝ} {v : Config N}
    (i : Fin N) (hf : DifferentiableAt ℝ f v) :
    DifferentiableAt ℝ (fun u : Vec3 ↦ f (Function.update v i u)) (v i) := by
  let singleCLM : Vec3 →L[ℝ] Config N :=
    ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.id ℝ Vec3 else 0
  have hsingle (j : Fin N) (u : Vec3) : singleCLM u j = if j = i then u else 0 := by
    simp only [singleCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl
  have heq : (Function.update v i : Vec3 → Config N) =
      fun u ↦ (v - singleCLM (v i)) + singleCLM u := by
    funext u; ext j; simp only [Function.update_apply, Pi.add_apply, Pi.sub_apply, hsingle]
    split_ifs with h
    · subst h; abel
    · abel
  have hdu : DifferentiableAt ℝ (Function.update v i) (v i) := by
    rw [heq]; exact (differentiableAt_const _).add singleCLM.differentiableAt
  exact (by simpa only [Function.update_eq_self] using hf :
    DifferentiableAt ℝ f (Function.update v i (v i))).comp (v i) hdu

private lemma gradAt_sub' {N : ℕ} (i : Fin N) {f g : Config N → ℝ} {v : Config N}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    gradAt i (fun w ↦ f w - g w) v = gradAt i f v - gradAt i g v := by
  rw [gradAt_def, gradAt_def, gradAt_def]
  exact TauCeti.gradient_sub (differentiableAt_update_comp' i hf)
    (differentiableAt_update_comp' i hg)

private lemma gradAt_add' {N : ℕ} (i : Fin N) {f g : Config N → ℝ} {v : Config N}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    gradAt i (fun w ↦ f w + g w) v = gradAt i f v + gradAt i g v := by
  rw [gradAt_def, gradAt_def, gradAt_def]
  exact TauCeti.gradient_add (differentiableAt_update_comp' i hf)
    (differentiableAt_update_comp' i hg)

/-! ### 1. Generators `P_NBH`, `J_NBH`, `E_NBH` & Strict Invariance (Eqs. (20)–(25)) -/

/-- Generalized Noether–Bessel-Hagen linear momentum `P_{NBH}` (Eq. (20)). -/
def linearMomentumNBH {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (b : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) : Vec3 :=
  (∑ i : Fin N, gradAt i (fun w ↦ L t r w) v) - b t r

theorem linearMomentumNBH_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (b : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) :
    linearMomentumNBH L b t r v = (∑ i : Fin N, gradAt i (fun w ↦ L t r w) v) - b t r := by rfl

@[simp, grind =]
theorem linearMomentumNBH_apply {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (b : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) (k : Fin 3) :
    linearMomentumNBH L b t r v k = (∑ i : Fin N, gradAt i (fun w ↦ L t r w) v k) - b t r k := by
  simp [linearMomentumNBH_def]

/-- Generalized Noether–Bessel-Hagen angular momentum `J_{NBH}` (Eq. (21)). -/
def angularMomentumNBH {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (bJ : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) : Vec3 :=
  (∑ i : Fin N, cross3 (r i) (gradAt i (fun w ↦ L t r w) v)) - bJ t r

theorem angularMomentumNBH_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (bJ : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) :
    angularMomentumNBH L bJ t r v =
      (∑ i : Fin N, cross3 (r i) (gradAt i (fun w ↦ L t r w) v)) - bJ t r := by rfl

@[simp, grind =]
theorem angularMomentumNBH_apply {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (bJ : ℝ → Config N → Vec3) (t : ℝ) (r v : Config N) (k : Fin 3) :
    angularMomentumNBH L bJ t r v k =
      (∑ i : Fin N, cross3 (r i) (gradAt i (fun w ↦ L t r w) v) k) - bJ t r k := by
  simp [angularMomentumNBH_def]

/-- Generalized Noether–Bessel-Hagen energy `E_{NBH}` (Eq. (22)). -/
def energyNBH {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (Bt : ℝ → Config N → ℝ) (t : ℝ) (r v : Config N) : ℝ :=
  (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ L t r w) v⟫_ℝ) - L t r v + Bt t r

theorem energyNBH_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (Bt : ℝ → Config N → ℝ) (t : ℝ) (r v : Config N) :
    energyNBH L Bt t r v =
      (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ L t r w) v⟫_ℝ) - L t r v + Bt t r := by rfl

/-- Spatial translation charge equals `⟪a, P_{NBH}⟫` (Eq. (20)). -/
theorem noetherNBHCharge_translation_eq {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (b : ℝ → Config N → Vec3) (a : Vec3) (t : ℝ) (r v : Config N) :
    noetherNBHCharge L (fun _ _ ↦ 0) (fun _ _ _ ↦ a) (fun t' r' ↦ ⟪a, b t' r'⟫_ℝ) t r v =
      ⟪a, linearMomentumNBH L b t r v⟫_ℝ := by
  rw [noetherNBHCharge_def, linearMomentumNBH_def, inner_sub_right, inner_sum]
  simp only [zero_smul, sub_zero, zero_mul, add_zero]
  exact congrArg (· - ⟪a, b t r⟫_ℝ)
    (Finset.sum_congr rfl fun i _ ↦ (real_inner_comm (gradAt i (fun w ↦ L t r w) v) a).symm)

/-- Infinitesimal rotation charge equals `⟪ω, J_{NBH}⟫` (Eq. (21)). -/
theorem noetherNBHCharge_rotation_eq {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (bJ : ℝ → Config N → Vec3) (ω : Vec3) (t : ℝ) (r v : Config N) :
    noetherNBHCharge L (fun _ _ ↦ 0) (fun _ r' i ↦ cross3 ω (r' i))
        (fun t' r' ↦ ⟪ω, bJ t' r'⟫_ℝ) t r v =
      ⟪ω, angularMomentumNBH L bJ t r v⟫_ℝ := by
  rw [noetherNBHCharge_def, angularMomentumNBH_def, inner_sub_right, inner_sum]
  simp only [zero_smul, sub_zero, zero_mul, add_zero]
  exact congrArg (· - ⟪ω, bJ t r⟫_ℝ)
    (Finset.sum_congr rfl fun i _ ↦ cross3_triple_perm (gradAt i (fun w ↦ L t r w) v) ω (r i))

/-- Time-translation charge equals `-E_{NBH}` (Eq. (22)). -/
theorem noetherNBHCharge_timeTrans_eq_neg_energyNBH {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (Bt : ℝ → Config N → ℝ) (t : ℝ) (r v : Config N) :
    noetherNBHCharge L (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) Bt t r v = -energyNBH L Bt t r v := by
  rw [noetherNBHCharge_def, energyNBH_def]
  simp only [one_smul, zero_sub, inner_neg_right, Finset.sum_neg_distrib, one_mul]
  simp_rw [real_inner_comm]; ring

/-- Time-translation quasi-invariance simplifies to `∂L/∂t = dB_t/dt` (Eq. (22)). -/
theorem isQuasiInvariantCoord_timeTrans_iff {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (Bt : ℝ → Config N → ℝ) (Ω : Set (ℝ × Config N × Config N)) :
    IsQuasiInvariantCoord L (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) Bt Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧
        ∀ t : ℝ, ∀ r v : Config N, (t, r, v) ∈ Ω →
          DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ Bt p.1 p.2) (t, r) ∧
          fderiv ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v) (1, 0, 0) =
            fderiv ℝ (fun p : ℝ × Config N ↦ Bt p.1 p.2) (t, r) (1, v) := by
  rw [isQuasiInvariantCoord_iff]
  have h0 : ∀ t r, fderiv ℝ (fun _ : ℝ × Config N ↦ (1 : ℝ)) (t, r) = 0 :=
    fun _ _ ↦ (hasFDerivAt_const _ _).fderiv
  have h1 : ∀ t r, fderiv ℝ (fun _ : ℝ × Config N ↦ fun _ : Fin N ↦ (0 : Vec3)) (t, r) = 0 :=
    fun _ _ ↦ (hasFDerivAt_const _ _).fderiv
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun t r v ↦ imp_congr_right fun _ ↦ ?_
  rw [h0, h1, zero_apply, zero_apply]
  have hz : (0 : Config N) = (fun _ : Fin N ↦ (0 : Vec3)) := rfl
  simp only [zero_smul, sub_zero, zero_mul, add_zero, ← hz, differentiableAt_const, true_and]

/-- Conservation (`d/dt P_{NBH} = 0`) along any Euler–Lagrange trajectory (Eq. (20)). -/
theorem hasDerivAt_linearMomentumNBH_eq_zero {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {b : ℝ → Config N → Vec3} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)} {t : ℝ}
    (hEL : IsCoordEulerLagrange L r J) (ht : t ∈ J)
    (hsym : ∀ a : Vec3,
      IsQuasiInvariantCoord L (fun _ _ ↦ 0) (fun _ _ _ ↦ a) (fun t' r' ↦ ⟪a, b t' r'⟫_ℝ) Ω)
    (hmem : (t, r t, deriv r t) ∈ Ω) :
    HasDerivAt (fun τ ↦ linearMomentumNBH L b τ (r τ) (deriv r τ)) 0 t :=
  hasDerivAt_zero_vec3_of_basis' fun k ↦
    (hasDerivAt_noetherNBHCharge_eq_zero hEL ht (hsym (vec3Basis' k)) hmem).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦
        (noetherNBHCharge_translation_eq L b (vec3Basis' k) τ (r τ) (deriv r τ)).symm)

/-- Global conservation of `linearMomentumNBH` on a preconnected Euler–Lagrange domain. -/
theorem linearMomentumNBH_const_of_eulerLagrange {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {b : ℝ → Config N → Vec3} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)}
    (hEL : IsCoordEulerLagrange L r J) (hJc : IsPreconnected J)
    (hsym : ∀ a : Vec3,
      IsQuasiInvariantCoord L (fun _ _ ↦ 0) (fun _ _ _ ↦ a) (fun t' r' ↦ ⟪a, b t' r'⟫_ℝ) Ω)
    (hmem : ∀ τ ∈ J, (τ, r τ, deriv r τ) ∈ Ω) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    linearMomentumNBH L b t₀ (r t₀) (deriv r t₀) = linearMomentumNBH L b t₁ (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zero' ((isCoordEulerLagrange_def L r J).mp hEL).1 hJc
    (fun t ht ↦ hasDerivAt_linearMomentumNBH_eq_zero hEL ht hsym (hmem t ht)) h₀ h₁

/-- Conservation (`d/dt J_{NBH} = 0`) along any Euler–Lagrange trajectory (Eq. (21)). -/
theorem hasDerivAt_angularMomentumNBH_eq_zero {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {bJ : ℝ → Config N → Vec3} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)} {t : ℝ}
    (hEL : IsCoordEulerLagrange L r J) (ht : t ∈ J)
    (hsym : ∀ ω : Vec3,
      IsQuasiInvariantCoord L (fun _ _ ↦ 0) (fun _ r' i ↦ cross3 ω (r' i))
        (fun t' r' ↦ ⟪ω, bJ t' r'⟫_ℝ) Ω)
    (hmem : (t, r t, deriv r t) ∈ Ω) :
    HasDerivAt (fun τ ↦ angularMomentumNBH L bJ τ (r τ) (deriv r τ)) 0 t :=
  hasDerivAt_zero_vec3_of_basis' fun k ↦
    (hasDerivAt_noetherNBHCharge_eq_zero hEL ht (hsym (vec3Basis' k)) hmem).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦
        (noetherNBHCharge_rotation_eq L bJ (vec3Basis' k) τ (r τ) (deriv r τ)).symm)

/-- Global conservation of `angularMomentumNBH` on a preconnected Euler–Lagrange domain. -/
theorem angularMomentumNBH_const_of_eulerLagrange {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {bJ : ℝ → Config N → Vec3} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)}
    (hEL : IsCoordEulerLagrange L r J) (hJc : IsPreconnected J)
    (hsym : ∀ ω : Vec3,
      IsQuasiInvariantCoord L (fun _ _ ↦ 0) (fun _ r' i ↦ cross3 ω (r' i))
        (fun t' r' ↦ ⟪ω, bJ t' r'⟫_ℝ) Ω)
    (hmem : ∀ τ ∈ J, (τ, r τ, deriv r τ) ∈ Ω) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    angularMomentumNBH L bJ t₀ (r t₀) (deriv r t₀) =
      angularMomentumNBH L bJ t₁ (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zero' ((isCoordEulerLagrange_def L r J).mp hEL).1 hJc
    (fun t ht ↦ hasDerivAt_angularMomentumNBH_eq_zero hEL ht hsym (hmem t ht)) h₀ h₁

/-- Conservation (`d/dt E_{NBH} = 0`) along any Euler–Lagrange trajectory (Eq. (22)). -/
theorem hasDerivAt_energyNBH_eq_zero {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {Bt : ℝ → Config N → ℝ} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)} {t : ℝ}
    (hEL : IsCoordEulerLagrange L r J) (ht : t ∈ J)
    (hsym : IsQuasiInvariantCoord L (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) Bt Ω)
    (hmem : (t, r t, deriv r t) ∈ Ω) :
    HasDerivAt (fun τ ↦ energyNBH L Bt τ (r τ) (deriv r τ)) 0 t := by
  have h := (hasDerivAt_noetherNBHCharge_eq_zero hEL ht hsym hmem).neg
  rw [neg_zero] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  change energyNBH L Bt τ (r τ) (deriv r τ) =
    -(noetherNBHCharge L (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) Bt τ (r τ) (deriv r τ))
  rw [noetherNBHCharge_timeTrans_eq_neg_energyNBH, neg_neg]

/-- Global conservation of `energyNBH` on a preconnected Euler–Lagrange domain. -/
theorem energyNBH_const_of_eulerLagrange {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {Bt : ℝ → Config N → ℝ} {r : ℝ → Config N} {J : Set ℝ}
    {Ω : Set (ℝ × Config N × Config N)}
    (hEL : IsCoordEulerLagrange L r J) (hJc : IsPreconnected J)
    (hsym : IsQuasiInvariantCoord L (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) Bt Ω)
    (hmem : ∀ τ ∈ J, (τ, r τ, deriv r τ) ∈ Ω) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    energyNBH L Bt t₀ (r t₀) (deriv r t₀) = energyNBH L Bt t₁ (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zero' ((isCoordEulerLagrange_def L r J).mp hEL).1 hJc
    (fun t ht ↦ hasDerivAt_energyNBH_eq_zero hEL ht hsym (hmem t ht)) h₀ h₁

/-- Nonrelativistic `N`-particle kinetic energy `T = ∑ (1/2) m_i ‖v_i‖²`. -/
def nrKinetic {N : ℕ} (m : Fin N → ℝ) (v : Config N) : ℝ :=
  ∑ i : Fin N, (1 / 2 : ℝ) * m i * ‖v i‖ ^ 2

theorem nrKinetic_def {N : ℕ} (m : Fin N → ℝ) (v : Config N) :
    nrKinetic m v = ∑ i : Fin N, (1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 := by rfl

theorem nrKinetic_apply {N : ℕ} (m : Fin N → ℝ) (v : Config N) :
    nrKinetic m v = ∑ i : Fin N, 2⁻¹ * m i * ‖v i‖ ^ 2 := by simp [nrKinetic_def]

/-- Nonrelativistic Lagrangian `L = T - U(t, r, v)`. -/
def nrLagrangian {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) : ℝ :=
  nrKinetic m v - U t r v

theorem nrLagrangian_def {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) : nrLagrangian m U t r v = nrKinetic m v - U t r v := by rfl

/-- Strict-invariance linear momentum `P = ∑ (m_i v_i - ∂U/∂v_i)` (Eq. (23)). -/
def strictMomentum {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) : Vec3 :=
  ∑ i : Fin N, (m i • v i - gradAt i (fun w ↦ U t r w) v)

theorem strictMomentum_def {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) :
    strictMomentum m U t r v = ∑ i : Fin N, (m i • v i - gradAt i (fun w ↦ U t r w) v) := by rfl

@[simp, grind =]
theorem strictMomentum_apply {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) (k : Fin 3) :
    strictMomentum m U t r v k =
      ∑ i : Fin N, (m i * v i k - gradAt i (fun w ↦ U t r w) v k) := by simp [strictMomentum_def]

/-- Strict-invariance angular momentum `J = ∑ r_i × (m_i v_i - ∂U/∂v_i)` (Eq. (24)). -/
def strictAngularMomentum {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) : Vec3 :=
  ∑ i : Fin N, cross3 (r i) (m i • v i - gradAt i (fun w ↦ U t r w) v)

theorem strictAngularMomentum_def {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) :
    strictAngularMomentum m U t r v =
      ∑ i : Fin N, cross3 (r i) (m i • v i - gradAt i (fun w ↦ U t r w) v) := by rfl

@[simp, grind =]
theorem strictAngularMomentum_apply {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) (k : Fin 3) :
    strictAngularMomentum m U t r v k =
      ∑ i : Fin N, cross3 (r i) (m i • v i - gradAt i (fun w ↦ U t r w) v) k := by
  simp [strictAngularMomentum_def]

/-- Strict-invariance energy `E = T + U - ∑ v_i · ∂U/∂v_i` (Eq. (25)). -/
def strictEnergy {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) : ℝ :=
  nrKinetic m v + U t r v - ∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U t r w) v⟫_ℝ

theorem strictEnergy_def {N : ℕ} (m : Fin N → ℝ) (U : ℝ → Config N → Config N → ℝ)
    (t : ℝ) (r v : Config N) :
    strictEnergy m U t r v =
      nrKinetic m v + U t r v - ∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U t r w) v⟫_ℝ := by rfl

private lemma differentiableAt_nrKinetic {N : ℕ} (m : Fin N → ℝ) (v : Config N) :
    DifferentiableAt ℝ (nrKinetic m) v := by
  have heq : nrKinetic m = fun w ↦ ∑ i : Fin N, (1 / 2 : ℝ) * m i * ⟪w i, w i⟫_ℝ := by
    funext w; rw [nrKinetic_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    (((differentiableAt_pi.mp differentiableAt_id) i).inner ℝ
      ((differentiableAt_pi.mp differentiableAt_id) i)).const_mul ((1 / 2 : ℝ) * m i)

private lemma gradAt_nrKinetic {N : ℕ} (i : Fin N) (m : Fin N → ℝ) (v : Config N) :
    gradAt i (nrKinetic m) v = m i • v i := by
  have hsplit : (fun u : Vec3 ↦ nrKinetic m (Function.update v i u)) =
      fun u ↦ m i / 2 * ‖u‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, (1 / 2 : ℝ) * m j * ‖v j‖ ^ 2 := by
    funext u; rw [nrKinetic_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [gradAt_def, hsplit]; exact TauCeti.gradient_mul_norm_sq_add (m i) _ (v i)

private lemma gradAt_nrLagrangian {N : ℕ} (i : Fin N) (m : Fin N → ℝ)
    (U : ℝ → Config N → Config N → ℝ) (t : ℝ) (r v : Config N)
    (hU : DifferentiableAt ℝ (fun w ↦ U t r w) v) :
    gradAt i (fun w ↦ nrLagrangian m U t r w) v =
      m i • v i - gradAt i (fun w ↦ U t r w) v := by
  have heq : (fun w ↦ nrLagrangian m U t r w) = fun w ↦ nrKinetic m w - U t r w :=
    funext fun w ↦ nrLagrangian_def m U t r w
  rw [heq, gradAt_sub' i (differentiableAt_nrKinetic m v) hU, gradAt_nrKinetic]

/-- Strict-invariance linear momentum specialization `P_{NBH}(b = 0) = P` (Eq. (23)). -/
theorem linearMomentumNBH_nrLagrangian_zero {N : ℕ} (m : Fin N → ℝ)
    (U : ℝ → Config N → Config N → ℝ) (t : ℝ) (r v : Config N)
    (hU : DifferentiableAt ℝ (fun w ↦ U t r w) v) :
    linearMomentumNBH (nrLagrangian m U) 0 t r v = strictMomentum m U t r v := by
  rw [linearMomentumNBH_def, strictMomentum_def]; simp only [Pi.zero_apply, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ gradAt_nrLagrangian i m U t r v hU

/-- Strict-invariance angular momentum specialization `J_{NBH}(b_J = 0) = J` (Eq. (24)). -/
theorem angularMomentumNBH_nrLagrangian_zero {N : ℕ} (m : Fin N → ℝ)
    (U : ℝ → Config N → Config N → ℝ) (t : ℝ) (r v : Config N)
    (hU : DifferentiableAt ℝ (fun w ↦ U t r w) v) :
    angularMomentumNBH (nrLagrangian m U) 0 t r v = strictAngularMomentum m U t r v := by
  rw [angularMomentumNBH_def, strictAngularMomentum_def]; simp only [Pi.zero_apply, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [gradAt_nrLagrangian i m U t r v hU]

/-- Strict-invariance energy specialization `E_{NBH}(B_t = 0) = E` (Eq. (25)). -/
theorem energyNBH_nrLagrangian_zero {N : ℕ} (m : Fin N → ℝ)
    (U : ℝ → Config N → Config N → ℝ) (t : ℝ) (r v : Config N)
    (hU : DifferentiableAt ℝ (fun w ↦ U t r w) v) :
    energyNBH (nrLagrangian m U) 0 t r v = strictEnergy m U t r v := by
  rw [energyNBH_def, strictEnergy_def, nrLagrangian_def, nrKinetic_def]
  simp only [Pi.zero_apply, add_zero]
  have hsum : (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ nrLagrangian m U t r w) v⟫_ℝ) =
      (∑ i : Fin N, m i * ‖v i‖ ^ 2) - ∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U t r w) v⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gradAt_nrLagrangian i m U t r v hU, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
  have h2T : (∑ i : Fin N, m i * ‖v i‖ ^ 2) - ∑ i : Fin N, (1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 =
      ∑ i : Fin N, (1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Bridge between `strictEnergy` of an autonomous Lagrangian and `TauCeti.legendreHamiltonian`. -/
theorem strictEnergy_eq_tauCeti_legendreHamiltonian {N : ℕ} (m : Fin N → ℝ)
    (U : Config N → Config N → ℝ) (w : Config N × StrongDual ℝ (Config N) → Config N)
    (t : ℝ) (r v : Config N)
    (hw : w (TauCeti.linearLegendreMap (fun p ↦ nrLagrangian m (fun _ ↦ U) 0 p.1 p.2) (r, v)) = v)
    (hU : DifferentiableAt ℝ (fun u ↦ U r u) v) :
    strictEnergy m (fun _ ↦ U) t r v =
      TauCeti.legendreHamiltonian (fun p ↦ nrLagrangian m (fun _ ↦ U) 0 p.1 p.2) w
        (TauCeti.linearLegendreMap (fun p ↦ nrLagrangian m (fun _ ↦ U) 0 p.1 p.2) (r, v)) := by
  have hL : DifferentiableAt ℝ (fun u ↦ nrLagrangian m (fun _ ↦ U) 0 r u) v := by
    have heq : (fun u ↦ nrLagrangian m (fun _ ↦ U) 0 r u) = fun u ↦ nrKinetic m u - U r u :=
      funext fun u ↦ nrLagrangian_def m (fun _ ↦ U) 0 r u
    rw [heq]; exact (differentiableAt_nrKinetic m v).sub hU
  have ht0 : strictEnergy m (fun _ ↦ U) t r v = strictEnergy m (fun _ ↦ U) 0 r v := rfl
  rw [ht0, TauCeti.legendreHamiltonian_linearLegendreMap hw, fderiv_config_eq_sum_inner_gradAt hL,
    ← energyNBH_nrLagrangian_zero m (fun _ ↦ U) 0 r v hU, energyNBH_def]
  simp only [Pi.zero_apply, add_zero]; simp_rw [real_inner_comm]

/-- Bridge between `strictEnergy` conservation and `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem strictEnergy_const_of_tauCeti_eulerLagrange {N : ℕ} (m : Fin N → ℝ)
    (U : Config N → Config N → ℝ) (r : ℝ → Config N)
    (hEL : IsCoordEulerLagrange (fun _ q u ↦ nrLagrangian m (fun _ ↦ U) 0 q u) r Set.univ)
    (hU : ∀ t : ℝ, DifferentiableAt ℝ (fun p : Config N × Config N ↦ U p.1 p.2) (r t, deriv r t))
    (t₀ t₁ : ℝ) :
    strictEnergy m (fun _ ↦ U) t₀ (r t₀) (deriv r t₀) =
      strictEnergy m (fun _ ↦ U) t₁ (r t₁) (deriv r t₁) := by
  rcases (isCoordEulerLagrange_def _ _ _).mp hEL with ⟨_, hr2, hELt⟩
  let L₀ : Config N × Config N → ℝ := fun p ↦ nrLagrangian m (fun _ ↦ U) 0 p.1 p.2
  have hL_diff : ∀ t, DifferentiableAt ℝ L₀ (r t, deriv r t) := fun t ↦ by
    have heq : L₀ = fun p : Config N × Config N ↦ nrKinetic m p.2 - U p.1 p.2 :=
      funext fun p ↦ nrLagrangian_def m (fun _ ↦ U) 0 p.1 p.2
    rw [heq]
    exact ((differentiableAt_nrKinetic m (deriv r t)).comp (r t, deriv r t)
      (differentiableAt_snd : DifferentiableAt ℝ Prod.snd (r t, deriv r t))).sub (hU t)
  have hcons := TauCeti.energy_eq_of_eulerLagrange (L := L₀)
    (fun t ↦ ((hr2.contDiffAt (isOpen_univ.mem_nhds (mem_univ t))).differentiableAt
      (by norm_num)).hasDerivAt)
    (fun t ↦ hELt t (mem_univ t)) hL_diff
    (fun t ↦ deriv_differentiableAt_of_contDiffAt_two'
      (hr2.contDiffAt (isOpen_univ.mem_nhds (mem_univ t)))) t₀ t₁
  have hid : ∀ t, strictEnergy m (fun _ ↦ U) t (r t) (deriv r t) =
      fderiv ℝ (fun u ↦ L₀ (r t, u)) (deriv r t) (deriv r t) - L₀ (r t, deriv r t) := fun t ↦ by
    have hLvt : DifferentiableAt ℝ (fun u ↦ L₀ (r t, u)) (deriv r t) :=
      (hL_diff t).comp (deriv r t) ((differentiableAt_const (r t)).prodMk differentiableAt_id)
    have hUv : DifferentiableAt ℝ (fun u ↦ U (r t) u) (deriv r t) :=
      (hU t).comp (deriv r t) ((differentiableAt_const (r t)).prodMk differentiableAt_id)
    rw [fderiv_config_eq_sum_inner_gradAt hLvt,
      ← energyNBH_nrLagrangian_zero m (fun _ ↦ U) t (r t) (deriv r t) hUv, energyNBH_def]
    simp only [Pi.zero_apply, add_zero, L₀]; simp_rw [real_inner_comm]; rfl
  rw [hid t₀, hid t₁]; exact hcons

/-! ### 2. Exact Relativistic Energy and Euler Homogeneous Potential (Eqs. (26)–(27)) -/

/-- Exact relativistic energy `E = γ m c² + q φ(t, r)` (Eq. (26)). -/
def exactRelEnergy (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (t : ℝ) (r _v : Vec3) : ℝ :=
  lorentzGamma c _v * m * c ^ 2 + q * φ t r

theorem exactRelEnergy_def (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (t : ℝ) (r v : Vec3) :
    exactRelEnergy m c q φ t r v = lorentzGamma c v * m * c ^ 2 + q * φ t r := by rfl

/-- Exact relativistic energy identity `⟪v, Π⟫ - L = γ m c² + q φ` (Eq. (26)). -/
theorem inner_relCanonicalMom3_sub_relLagrangian (m c q : ℝ) (φ : ℝ → Vec3 → ℝ)
    (Avec : ℝ → Vec3 → Vec3) (t : ℝ) (r v : Vec3) (hc : 0 < c) (hv : ‖v‖ < c) :
    ⟪v, relCanonicalMom3 m c q φ Avec t r v⟫_ℝ - relLagrangian m c q φ Avec t r v =
      exactRelEnergy m c q φ t r v := by
  have h := worldlineCharge_eq_coordNBHCharge m c q (-1) 0 φ Avec t r v 0 hc hv
  simp only [neg_one_smul, zero_sub, inner_neg_right, inner_zero_right, mul_zero, mul_neg,
    mul_one, sub_zero, neg_one_mul] at h
  rw [exactRelEnergy_def, real_inner_comm]; linarith

/-- Specialization of `energyNBH` to the 1-particle relativistic Lagrangian (Eq. (26)). -/
theorem energyNBH_relLagrangian_zero (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Config 1) (hc : 0 < c) (hv : ‖v 0‖ < c) :
    energyNBH (fun t' r' v' ↦ relLagrangian m c q φ Avec t' (r' 0) (v' 0)) 0 t r v =
      exactRelEnergy m c q φ t (r 0) (v 0) := by
  rw [energyNBH_def, Fin.sum_univ_one]; simp only [Pi.zero_apply, add_zero]
  have hgrad : gradAt 0 (fun w : Config 1 ↦ relLagrangian m c q φ Avec t (r 0) (w 0)) v =
      relCanonicalMom3 m c q φ Avec t (r 0) (v 0) := by
    have heq : (fun u : Vec3 ↦ relLagrangian m c q φ Avec t (r 0) (Function.update v 0 u 0)) =
        fun u ↦ relLagrangian m c q φ Avec t (r 0) u := funext fun u ↦ by simp
    rw [gradAt_def, heq]; exact grad_vel_relLagrangian m c q φ Avec t (r 0) (v 0) hc hv
  rw [hgrad]; exact inner_relCanonicalMom3_sub_relLagrangian m c q φ Avec t (r 0) (v 0) hc hv

/-- Asymptotic expansion `E - m c² = (1/2) m ‖v‖² + q φ + O(c⁻²)` (Eq. (26)). -/
theorem exactRelEnergy_sub_rest_isBigO (m q : ℝ) (φ : ℝ → Vec3 → ℝ) (t : ℝ) (r v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ exactRelEnergy m c q φ t r v - m * c ^ 2 -
        ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + q * φ t r))
      (fun c : ℝ ↦ c ^ (-2 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|m| * ‖v‖ ^ 4, eventually_atTop.mpr ⟨max 1 (2 * ‖v‖), fun c hc ↦ ?_⟩⟩
  have hc1 : 1 ≤ c := (le_max_left 1 (2 * ‖v‖)).trans hc
  have hcv : 2 * ‖v‖ ≤ c := (le_max_right 1 (2 * ‖v‖)).trans hc
  have hc2_ge : 2 * ‖v‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg v]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (by linarith)
  set x := ‖v‖ ^ 2 / c ^ 2
  have hx0 : 0 ≤ x := div_nonneg (sq_nonneg _) hc2.le
  have hxhalf : x ≤ 1 / 2 := (div_le_iff₀ hc2).mpr (by linarith)
  set s := Real.sqrt (1 - x)
  have hs2 : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hshalf : 1 / 2 < s := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hvc : ‖v‖ ^ 2 = c ^ 2 * (1 - s ^ 2) := by
    rw [show 1 - s ^ 2 = x by linarith [hs2]]; dsimp [x]; exact (mul_div_cancel₀ _ hc2.ne').symm
  have hdiff : exactRelEnergy m c q φ t r v - m * c ^ 2 -
      ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + q * φ t r) =
      m * (‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s))) := by
    rw [exactRelEnergy_def, lorentzGamma_def]
    change s⁻¹ * m * c ^ 2 + q * φ t r - m * c ^ 2 - ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 + q * φ t r) = _
    have hsne := hs0.ne'; have h1s : 1 + s ≠ 0 := by linarith
    have h1 : s⁻¹ * m * c ^ 2 - m * c ^ 2 = m * (‖v‖ ^ 2 / (s * (1 + s))) := by
      rw [hvc]; field_simp [hsne, h1s]; ring
    have h2 : 2 - s * (1 + s) = 1 - s + x := by linarith [hs2]
    calc s⁻¹ * m * c ^ 2 + q * φ t r - m * c ^ 2 - (1 / 2 * m * ‖v‖ ^ 2 + q * φ t r)
        = m * (‖v‖ ^ 2 / (s * (1 + s))) - 1 / 2 * m * ‖v‖ ^ 2 := by rw [← h1]; ring
      _ = m * (‖v‖ ^ 2 * (2 - s * (1 + s)) / (2 * s * (1 + s))) := by field_simp [hsne, h1s]
      _ = m * (‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s))) := by rw [h2]
  have h1sx : 0 ≤ 1 - s + x := by linarith
  have hterm0 : 0 ≤ ‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) h1sx) (by positivity)
  have hle : ‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s)) ≤ ‖v‖ ^ 4 / c ^ 2 := by
    have h1s_le : 1 - s ≤ x := by nlinarith [hs2]
    have hnum : ‖v‖ ^ 2 * (1 - s + x) ≤ 2 * (‖v‖ ^ 4 / c ^ 2) := by
      have : ‖v‖ ^ 2 * (2 * x) = 2 * (‖v‖ ^ 4 / c ^ 2) := by dsimp [x]; ring
      nlinarith [sq_nonneg ‖v‖]
    have h2 : 1 ≤ s * (1 + s) := by nlinarith
    calc ‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s))
        ≤ ‖v‖ ^ 2 * (1 - s + x) / 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) h1sx) (by norm_num) (by linarith)
      _ ≤ 2 * (‖v‖ ^ 4 / c ^ 2) / 2 := div_le_div_of_nonneg_right hnum (by norm_num)
      _ = ‖v‖ ^ 4 / c ^ 2 := by ring
  have hnorm : ‖c ^ (-2 : ℤ)‖ = (c ^ 2)⁻¹ := by
    rw [zpow_neg, Real.norm_eq_abs, abs_inv]; simp [abs_of_pos hc2]
  rw [hdiff, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hterm0, hnorm, ← div_eq_mul_inv]
  calc |m| * (‖v‖ ^ 2 * (1 - s + x) / (2 * s * (1 + s)))
      ≤ |m| * (‖v‖ ^ 4 / c ^ 2) := mul_le_mul_of_nonneg_left hle (abs_nonneg m)
    _ = |m| * ‖v‖ ^ 4 / c ^ 2 := by ring

/-- Euler's homogeneous function identity `∑ ⟪v_i, ∂f/∂v_i⟫ = n f(v)` (Eq. (27)). -/
theorem euler_homogeneous_sum_inner_gradAt {N : ℕ} (n : ℕ) (f : Config N → ℝ) (v : Config N)
    (hf : DifferentiableAt ℝ f v) (hhom : ∀ c : ℝ, 0 < c → f (c • v) = c ^ n * f v) :
    (∑ i : Fin N, ⟪v i, gradAt i f v⟫_ℝ) = (n : ℝ) * f v := by
  have hc : HasDerivAt (fun c : ℝ ↦ c • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun c : ℝ ↦ f (c • v)) (fderiv ℝ f v v) 1 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 1 hc (one_smul ℝ v).symm
  have h2 : HasDerivAt (fun c : ℝ ↦ c ^ n * f v) ((n : ℝ) * f v) 1 := by
    simpa using (hasDerivAt_pow n (1 : ℝ)).mul_const (f v)
  have hev : (fun c : ℝ ↦ f (c • v)) =ᶠ[𝓝 (1 : ℝ)] fun c : ℝ ↦ c ^ n * f v :=
    eventually_of_mem (isOpen_Ioi.mem_nhds one_pos) fun c hc0 ↦ hhom c hc0
  have heq : fderiv ℝ f v v = (n : ℝ) * f v := (h1.congr_of_eventuallyEq hev.symm).unique h2
  rw [fderiv_config_eq_sum_inner_gradAt hf v] at heq
  simpa only [real_inner_comm] using heq

/-- Cancellation of velocity-linear interaction `U₁` in `strictEnergy` for `U = U₀ + U₁ + U₂`
(Eq. (27)). -/
theorem strictEnergy_homogeneous_decomp {N : ℕ} (m : Fin N → ℝ)
    (U₀ U₁ U₂ : ℝ → Config N → Config N → ℝ) (t : ℝ) (r v : Config N)
    (h0d : DifferentiableAt ℝ (fun w ↦ U₀ t r w) v)
    (h1d : DifferentiableAt ℝ (fun w ↦ U₁ t r w) v)
    (h2d : DifferentiableAt ℝ (fun w ↦ U₂ t r w) v)
    (h0 : ∀ c : ℝ, 0 < c → U₀ t r (c • v) = c ^ 0 * U₀ t r v)
    (h1 : ∀ c : ℝ, 0 < c → U₁ t r (c • v) = c ^ 1 * U₁ t r v)
    (h2 : ∀ c : ℝ, 0 < c → U₂ t r (c • v) = c ^ 2 * U₂ t r v) :
    strictEnergy m (fun t' r' v' ↦ U₀ t' r' v' + U₁ t' r' v' + U₂ t' r' v') t r v =
      nrKinetic m v + U₀ t r v - U₂ t r v := by
  rw [strictEnergy_def]
  have hadd (i : Fin N) : gradAt i (fun w ↦ U₀ t r w + U₁ t r w + U₂ t r w) v =
      gradAt i (fun w ↦ U₀ t r w) v + gradAt i (fun w ↦ U₁ t r w) v +
        gradAt i (fun w ↦ U₂ t r w) v := by
    have ha := @gradAt_add' N i (fun w ↦ U₀ t r w + U₁ t r w) (fun w ↦ U₂ t r w) v
      (h0d.add h1d) h2d
    rw [ha, gradAt_add' i h0d h1d]
  have hsum :
      (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U₀ t r w + U₁ t r w + U₂ t r w) v⟫_ℝ) =
        U₁ t r v + 2 * U₂ t r v := by
    have heq : (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U₀ t r w + U₁ t r w + U₂ t r w) v⟫_ℝ) =
        (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U₀ t r w) v⟫_ℝ) +
        (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U₁ t r w) v⟫_ℝ) +
        (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ U₂ t r w) v⟫_ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hadd i, inner_add_right, inner_add_right]
    rw [heq, euler_homogeneous_sum_inner_gradAt 0 _ v h0d h0,
      euler_homogeneous_sum_inner_gradAt 1 _ v h1d h1,
      euler_homogeneous_sum_inner_gradAt 2 _ v h2d h2]; norm_num
  rw [hsum]; ring

end Papers.arxiv_2610_38128

end
