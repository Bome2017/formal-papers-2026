module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Trivial (Low-Resolution) Port-Hamiltonian Reformulation

This module formalizes Section 2 of Kaja Krhac and Frederic P. Schuller, *High-resolution
decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`):

1. **Canonical Hamiltonian systems**: on `T*M = TauCeti.CotangentBundle I M` with tautological
   Liouville form `canonicalLiouvilleForm I M` (`\Pi^*`) and canonical symplectic form
   `canonicalSymplecticForm I M` (`\Omega`), a trajectory `x : ℝ → T*M` satisfies the Hamiltonian
   equation of motion `IsHamiltonianTrajectory` (`\Omega_\flat(\dot x(t)) = dH_{x(t)}`). Note that
   `TauCeti` uses `\Omega = -d\lambda` with `\Omega_\flat(B)(A) = \Omega(A, B) = -\Omega(B, A)`
   whereas the paper sets `\Omega = d\Pi^*` with `\Omega_\flat(B)(A) = \Omega(A, B)`; the two
   signs cancel identically so `canonicalFlat` coincides with the paper's `\Omega_\flat`.
2. **Energy storage and rate-of-change chain rule**: `EnergyStorage` `(H, x)` and
   `deriv_comp_eq_hamiltonianDiff_apply_curveVelocity` (`(H \circ x)'(t) = dH_{x(t)}(\dot x(t))`).
3. **Low-resolution port space and Dirac structure**: Whitney sum bundle `LowResPortSpace I M`
   (`T^*T^*M \oplus TT^*M`), Dirac subbundle `lowResDiracFiber` / `lowResDiracSet` (`\mathscr{D}`),
   equivalence `mem_lowResDirac_iff_isHamiltonianTrajectory` with the Hamiltonian equation of
   motion, half-rank equivalence `lowResDiracEffortEquiv` (`finrank_lowResDiracFiber_mul_two`),
   isotropy `lowResDirac_isotropic` (`e(f) = 0`), and energy conservation
   `deriv_energy_eq_zero_of_mem_lowResDirac`.

## Main declarations

- `Papers.«arxiv-2607.20740».canonicalLiouvilleForm`,
  `Papers.«arxiv-2607.20740».canonicalSymplecticForm`,
  `Papers.«arxiv-2607.20740».canonicalFlat`.
- `Papers.«arxiv-2607.20740».curveVelocity`, `Papers.«arxiv-2607.20740».hamiltonianDiff`,
  `Papers.«arxiv-2607.20740».IsHamiltonianTrajectory`.
- `Papers.«arxiv-2607.20740».EnergyStorage`,
  `Papers.«arxiv-2607.20740».deriv_comp_eq_hamiltonianDiff_apply_curveVelocity`.
- `Papers.«arxiv-2607.20740».LowResPortFiber`, `Papers.«arxiv-2607.20740».LowResPortSpace`,
  `Papers.«arxiv-2607.20740».lowResDiracFiber`, `Papers.«arxiv-2607.20740».lowResDiracSet`.
- `Papers.«arxiv-2607.20740».mem_lowResDirac_iff_isHamiltonianTrajectory`,
  `Papers.«arxiv-2607.20740».lowResDiracEffortEquiv`,
  `Papers.«arxiv-2607.20740».finrank_lowResDiracFiber_mul_two`,
  `Papers.«arxiv-2607.20740».lowResDirac_isotropic`,
  `Papers.«arxiv-2607.20740».deriv_energy_eq_zero_of_mem_lowResDirac`.

## Source correspondence

- `main.tex`: Section 2.1 (`\label{subsec:canham}`,
  `\label{hamiltonianeom}`), Section 2.2 (`\label{lowresstorage}`, `\label{rateofchange}`,
  `\label{lowresportspace}`), Section 2.3 (`\label{Diraceom}`, `\label{lowresD}`, `\label{Dprops}`).
-/

public section

noncomputable section

open Bundle Manifold TauCeti
open scoped Manifold ContDiff

namespace Papers.arxiv_2607_20740

section CanonicalHamiltonian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The model with corners on the cotangent bundle `T*M = TauCeti.CotangentBundle I M`. -/
abbrev cotangentModel :=
  I.prod 𝓘(ℝ, E →L[ℝ] ℝ)

/-- The tautological Liouville one-form `\Pi^*` on `T*M`. -/
@[expose] def canonicalLiouvilleForm :
    SmoothForm (cotangentModel I) (CotangentBundle I M) ℝ 1 :=
  CotangentBundle.liouvilleForm I M

theorem canonicalLiouvilleForm_def :
    canonicalLiouvilleForm I M = CotangentBundle.liouvilleForm I M :=
  rfl

/-- The canonical symplectic two-form `\Omega` on `T*M`. -/
@[expose] def canonicalSymplecticForm :
    SmoothTwoForm (cotangentModel I) (CotangentBundle I M) :=
  CotangentBundle.symplecticForm I M

theorem canonicalSymplecticForm_def :
    canonicalSymplecticForm I M = CotangentBundle.symplecticForm I M :=
  rfl

/-- The canonical flat isomorphism `\Omega_\flat : T_z(T^*M) \to T^*_z(T^*M)` sending `B` to
`A \mapsto \Omega_z(B, A)`. -/
@[expose] def canonicalFlat (z : CotangentBundle I M) :
    TangentSpace (cotangentModel I) z →L[ℝ] (TangentSpace (cotangentModel I) z →L[ℝ] ℝ) :=
  (canonicalSymplecticForm I M).flat z

theorem canonicalFlat_def (z : CotangentBundle I M) :
    canonicalFlat I M z = (canonicalSymplecticForm I M).flat z :=
  rfl

/-- Velocity vector `\dot x(t) \in T_{x(t)}(T^*M)` of a curve `x : ℝ → T*M` at time `t`. -/
@[expose] def curveVelocity (x : ℝ → CotangentBundle I M) (t : ℝ) :
    TangentSpace (cotangentModel I) (x t) :=
  mfderiv 𝓘(ℝ) (cotangentModel I) x t (1 : ℝ)

theorem curveVelocity_def (x : ℝ → CotangentBundle I M) (t : ℝ) :
    curveVelocity I M x t = mfderiv 𝓘(ℝ) (cotangentModel I) x t (1 : ℝ) :=
  rfl

/-- Differential `dH_z \in T^*_z(T^*M)` of a Hamiltonian function `H : T*M → ℝ` at `z`. -/
@[expose] def hamiltonianDiff (Ham : CotangentBundle I M → ℝ) (z : CotangentBundle I M) :
    TangentSpace (cotangentModel I) z →L[ℝ] ℝ :=
  mvfderiv (cotangentModel I) Ham z

/-- The canonical Hamiltonian equation of motion `\Omega_\flat(\dot x(t)) = dH_{x(t)}` for all
`t : ℝ`. -/
def IsHamiltonianTrajectory
    (Ham : CotangentBundle I M → ℝ) (x : ℝ → CotangentBundle I M) : Prop :=
  ∀ t : ℝ, canonicalFlat I M (x t) (curveVelocity I M x t) = hamiltonianDiff I M Ham (x t)

/-- Unfolding characterization of `IsHamiltonianTrajectory`. -/
@[simp, grind =]
theorem isHamiltonianTrajectory_iff
    (Ham : CotangentBundle I M → ℝ) (x : ℝ → CotangentBundle I M) :
    IsHamiltonianTrajectory I M Ham x ↔
      ∀ t : ℝ, canonicalFlat I M (x t) (curveVelocity I M x t) = hamiltonianDiff I M Ham (x t) :=
  Iff.rfl

/-! ### Energy storage and rate-of-change chain rule -/

/-- A low-resolution energy storage on `T*M`, pairing a Hamiltonian function `H : T*M → ℝ` with a
phase-space trajectory `x : ℝ → T*M`. -/
@[ext]
structure EnergyStorage where
  /-- The Hamiltonian energy function on `T*M`. -/
  hamiltonian : CotangentBundle I M → ℝ
  /-- The phase-space trajectory in `T*M`. -/
  trajectory : ℝ → CotangentBundle I M

/-- **Chain rule for the energy rate of change**:
`\frac{d}{dt}(H \circ x)(t) = dH_{x(t)}(\dot x(t))` at any time `t` where `x` and `H` are
manifold-differentiable. -/
theorem deriv_comp_eq_hamiltonianDiff_apply_curveVelocity
    {Ham : CotangentBundle I M → ℝ} {x : ℝ → CotangentBundle I M} {t : ℝ}
    (hH : MDifferentiableAt (cotangentModel I) 𝓘(ℝ) Ham (x t))
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel I) x t) :
    deriv (Ham ∘ x) t = hamiltonianDiff I M Ham (x t) (curveVelocity I M x t) := by
  have h1 := (TauCeti.Manifold.hasDerivAt_comp_curve hH
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hx)).deriv
  rw [TauCeti.Manifold.curveVelocity_apply] at h1
  exact h1

/-! ### Low-resolution port space and Dirac structure -/

/-- Fiber of the low-resolution port space `T^*T^*M \oplus TT^*M` over `z \in T^*M`, consisting of
dual effort-flow pairs `(e, f) \in T^*_z(T^*M) \times T_z(T^*M)`. -/
abbrev LowResPortFiber (z : CotangentBundle I M) : Type _ :=
  (TangentSpace (cotangentModel I) z →L[ℝ] ℝ) × TangentSpace (cotangentModel I) z

/-- Total space of the low-resolution port space `T^*T^*M \oplus TT^*M \to T^*M`. -/
abbrev LowResPortSpace : Type _ :=
  Bundle.TotalSpace (((E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ) × (E × (E →L[ℝ] ℝ)))
    (LowResPortFiber I M)

/-- Fiber of the low-resolution Dirac structure
`\mathscr{D}_z = \{(e, f) \mid \Omega_\flat(f) = e\}` over `z \in T^*M`. -/
@[expose] def lowResDiracFiber (z : CotangentBundle I M) :
    Submodule ℝ (LowResPortFiber I M z) where
  carrier := { p | canonicalFlat I M z p.2 = p.1 }
  zero_mem' := map_zero (canonicalFlat I M z)
  add_mem' {p q} hp hq := by
    change canonicalFlat I M z (p.2 + q.2) = p.1 + q.1
    rw [map_add, hp, hq]
  smul_mem' c {p} hp := by
    change canonicalFlat I M z (c • p.2) = c • p.1
    rw [map_smul, hp]

/-- Membership criterion for `lowResDiracFiber`. -/
@[simp, grind =]
theorem mem_lowResDiracFiber_iff (z : CotangentBundle I M)
    (p : LowResPortFiber I M z) :
    p ∈ lowResDiracFiber I M z ↔ canonicalFlat I M z p.2 = p.1 :=
  Iff.rfl

/-- The low-resolution Dirac subbundle `\mathscr{D} \subseteq T^*T^*M \oplus TT^*M`. -/
def lowResDiracSet : Set (LowResPortSpace I M) :=
  { w | w.2 ∈ lowResDiracFiber I M w.1 }

/-- **Equivalence of the Dirac port-Hamiltonian condition and Hamilton's equations**:
`(dH_{x(t)}, \dot x(t)) \in \mathscr{D}_{x(t)}` for all `t` if and only if `x` is a canonical
Hamiltonian trajectory of `H`. -/
theorem mem_lowResDirac_iff_isHamiltonianTrajectory
    (Ham : CotangentBundle I M → ℝ) (x : ℝ → CotangentBundle I M) :
    (∀ t : ℝ, (⟨x t, (hamiltonianDiff I M Ham (x t), curveVelocity I M x t)⟩ :
        LowResPortSpace I M) ∈ lowResDiracSet I M) ↔
      IsHamiltonianTrajectory I M Ham x :=
  Iff.rfl

/-- **Half-rank isomorphism for the low-resolution Dirac fiber**: in finite dimensions, the first
projection `(e, f) \mapsto e` identifies `\mathscr{D}_z` linearly with `T^*_z(T^*M)` via
`e \mapsto (e, \Omega_\flat^{-1}(e))`. -/
def lowResDiracEffortEquiv [FiniteDimensional ℝ E]
    (z : CotangentBundle I M) :
    lowResDiracFiber I M z ≃ₗ[ℝ] (TangentSpace (cotangentModel I) z →L[ℝ] ℝ) :=
  have hinv :=
    (CotangentBundle.isSymplectic_symplecticForm
      (I := I) (M := M)).isNondegenerate.isInvertible_flat z
  { toFun := fun p ↦ p.1.1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun e ↦ ⟨(e, (canonicalFlat I M z).inverse e), hinv.self_apply_inverse e⟩
    left_inv := fun ⟨⟨e, f⟩, hf⟩ ↦ by
      apply Subtype.ext
      ext
      · rfl
      · dsimp only
        change canonicalFlat I M z f = e at hf
        rw [← hf]
        exact hinv.inverse_apply_self f
    right_inv := fun _ ↦ rfl }

/-- **Half-rank dimension formula**: `\dim \mathscr{D}_z = \frac{1}{2} \dim(T^*_z T^*M \oplus
T_z T^*M)`. -/
theorem finrank_lowResDiracFiber_mul_two [FiniteDimensional ℝ E]
    (z : CotangentBundle I M) :
    Module.finrank ℝ (lowResDiracFiber I M z) * 2 =
      Module.finrank ℝ (LowResPortFiber I M z) := by
  rw [(lowResDiracEffortEquiv I M z).finrank_eq, Module.finrank_prod]
  have hdual : Module.finrank ℝ (TangentSpace (cotangentModel I) z →L[ℝ] ℝ) =
      Module.finrank ℝ (TangentSpace (cotangentModel I) z) := by
    rw [LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := TangentSpace (cotangentModel I) z) (F' := ℝ)).symm, Subspace.dual_finrank_eq]
  omega

/-- **Isotropy (power balance) of `\mathscr{D}`**: every `(e, f) \in \mathscr{D}_z` satisfies
`e(f) = 0`. -/
theorem lowResDirac_isotropic (z : CotangentBundle I M)
    {p : LowResPortFiber I M z} (hp : p ∈ lowResDiracFiber I M z) :
    p.1 p.2 = 0 := by
  rw [mem_lowResDiracFiber_iff] at hp
  rw [← hp, canonicalFlat, SmoothTwoForm.flat_apply, ← SmoothForm.bilinFormAt_apply]
  exact SmoothForm.isAlt_bilinFormAt (canonicalSymplecticForm I M) z p.2

/-- **Temporal energy conservation**: along any trajectory satisfying the low-resolution
port-Hamiltonian condition `(dH_{x(t)}, \dot x(t)) \in \mathscr{D}_{x(t)}`, the Hamiltonian energy
is stationary (`\frac{d}{dt}(H \circ x)(t) = 0`). -/
theorem deriv_energy_eq_zero_of_mem_lowResDirac
    {Ham : CotangentBundle I M → ℝ} {x : ℝ → CotangentBundle I M} {t : ℝ}
    (hH : MDifferentiableAt (cotangentModel I) 𝓘(ℝ) Ham (x t))
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel I) x t)
    (hD : (hamiltonianDiff I M Ham (x t), curveVelocity I M x t) ∈
      lowResDiracFiber I M (x t)) :
    deriv (Ham ∘ x) t = 0 := by
  rw [deriv_comp_eq_hamiltonianDiff_apply_curveVelocity I M hH hx]
  exact lowResDirac_isotropic I M (x t) hD

/-- Predicate stating that a low-resolution `EnergyStorage` evolves as a canonical Hamiltonian
trajectory. -/
def EnergyStorage.IsHamiltonian (S : EnergyStorage I M) : Prop :=
  IsHamiltonianTrajectory I M S.hamiltonian S.trajectory

/-- Rate of change of stored energy for an `EnergyStorage`. -/
theorem EnergyStorage.deriv_energy_eq (S : EnergyStorage I M) {t : ℝ}
    (hH : MDifferentiableAt (cotangentModel I) 𝓘(ℝ) S.hamiltonian (S.trajectory t))
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel I) S.trajectory t) :
    deriv (S.hamiltonian ∘ S.trajectory) t =
      hamiltonianDiff I M S.hamiltonian (S.trajectory t)
        (curveVelocity I M S.trajectory t) :=
  deriv_comp_eq_hamiltonianDiff_apply_curveVelocity I M hH hx

/-- Port-Hamiltonian characterization of `EnergyStorage.IsHamiltonian` via `lowResDiracSet`. -/
theorem EnergyStorage.isHamiltonian_iff_mem_lowResDirac (S : EnergyStorage I M) :
    S.IsHamiltonian ↔
      ∀ t : ℝ, (⟨S.trajectory t,
          (hamiltonianDiff I M S.hamiltonian (S.trajectory t),
            curveVelocity I M S.trajectory t)⟩ :
        LowResPortSpace I M) ∈ lowResDiracSet I M :=
  (mem_lowResDirac_iff_isHamiltonianTrajectory I M S.hamiltonian S.trajectory).symm

/-- Energy conservation along a Hamiltonian `EnergyStorage`. -/
theorem EnergyStorage.deriv_energy_eq_zero {S : EnergyStorage I M}
    (hHam : S.IsHamiltonian) {t : ℝ}
    (hH : MDifferentiableAt (cotangentModel I) 𝓘(ℝ) S.hamiltonian (S.trajectory t))
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel I) S.trajectory t) :
    deriv (S.hamiltonian ∘ S.trajectory) t = 0 :=
  deriv_energy_eq_zero_of_mem_lowResDirac I M hH hx (hHam t)

end CanonicalHamiltonian

end Papers.arxiv_2607_20740
