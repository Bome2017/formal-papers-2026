module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania M. Demaria, Fernando D. Mazzone,
   "Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality",
   arXiv:2608.19289, https://arxiv.org/abs/2608.19289. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnisotropicOrlicz.WeakStarCompactness
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Definitions for Periodic Hamiltonian Inclusions via Clarke Duality (`arXiv:2608.19289`)

Paper-level definitions, Hamiltonian growth and coercivity hypotheses, conjugate Hamiltonian
$\mathcal{H}^\star$ (both extended-real `hamiltonianConjEReal` and finite representative
`hamiltonianConj`) with its two-sided anisotropic $G$-function bounds and convexity, Clarke dual
action functional $\chi$ (`dualActionEReal` and `dualAction`), perturbed Hamiltonian
$\mathcal{H}_\epsilon$ and dual action $\chi_\epsilon$, Orlicz finite subspace $E^\phi$ and open
hull $\Pi(E^\phi, \lambda)$, and periodic Hamiltonian inclusion solutions for `arXiv:2608.19289`.

## Main declarations

* `Papers.arxiv_2608_19289.PhaseSpace`, `symplecticJ`, `symplecticJ_apply`,
  `IsSymplecticGFunction`, `isSymplecticGFunction_iff`, `IsSemiSymplecticGFunction`,
  `isSemiSymplecticGFunction_iff`, `IsSymplecticBanachSpace`, `isSymplecticBanachSpace_iff`,
  `IsSymplecticTransformation`, `isSymplecticTransformation_iff`.
* `Papers.arxiv_2608_19289.orliczFiniteSubspace`, `mem_orliczFiniteSubspace_iff`,
  `orliczFiniteSubspace_eq_anisoOrliczFiniteSubmodule`, `orliczOpenHull`,
  `mem_orliczOpenHull_iff`, `isOpen_orliczOpenHull`, `orliczOpenHull_eq_univ_of_eq_top`.
* `Papers.arxiv_2608_19289.CaratheodoryConvexHamiltonian`, `HamiltonianLowerBound`,
  `HamiltonianUpperBound`, `HamiltonianCoercive`, `hamiltonianConjEReal`,
  `hamiltonianConjEReal_apply`, `hamiltonianConj`, `hamiltonianConj_apply`,
  `hamiltonianConj_two_sided_bound`, `dualAction`, `dualAction_apply`, `dualActionEReal`,
  `dualActionEReal_eq_coe_of_integrable`, `perturbedHamiltonian`, `perturbedHamiltonian_apply`,
  `perturbedDualAction`, `perturbedDualAction_apply`, `IsPeriodicHamiltonianSolution`.

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`):
* Section 1: `PhaseSpace`, `symplecticJ`,
  `IsSymplecticGFunction`, `IsSemiSymplecticGFunction`, `HamiltonianLowerBound`,
  `HamiltonianUpperBound`, `HamiltonianCoercive`, `dualAction`, `dualActionEReal`,
  `IsPeriodicHamiltonianSolution`.
* Section 2:
  `IsSymplecticBanachSpace`, `IsSymplecticTransformation`.
* Section 3: `orliczFiniteSubspace`,
  `orliczOpenHull`, `CaratheodoryConvexHamiltonian`, `hamiltonianConjEReal`, `hamiltonianConj`,
  `hamiltonianConj_two_sided_bound`.
* Section 4: `perturbedHamiltonian`,
  `perturbedDualAction`.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

section CanonicalPhaseSpaceAndSymplectic

/-- Canonical phase space $\mathbb{R}^{2n} \cong \mathbb{R}^n \times \mathbb{R}^n$ modeled as
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
abbrev PhaseSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Canonical symplectic linear isometry $J(q, p) = (p, -q)$ on `PhaseSpace n`. -/
noncomputable def symplecticJ (n : ℕ) : PhaseSpace n ≃ₗᵢ[ℝ] PhaseSpace n :=
  MeasureTheory.symplecticJ n

theorem symplecticJ_def (n : ℕ) : symplecticJ n = MeasureTheory.symplecticJ n := by rfl

@[simp] theorem symplecticJ_apply (n : ℕ) (x : PhaseSpace n) :
    symplecticJ n x = MeasureTheory.symplecticJ n x := by rfl

/-- A finite-valued Trudinger $G$-function `G : PhaseSpace n → ℝ` is symplectic when
`G⋆(J u) = G u` in `EReal` for all `u`. -/
def IsSymplecticGFunction {n : ℕ} (G : PhaseSpace n → ℝ) : Prop :=
  MeasureTheory.IsSymplecticGFunction G

theorem isSymplecticGFunction_def {n : ℕ} (G : PhaseSpace n → ℝ) :
    IsSymplecticGFunction G = MeasureTheory.IsSymplecticGFunction G := by rfl

@[simp] theorem isSymplecticGFunction_iff {n : ℕ} {G : PhaseSpace n → ℝ} :
    IsSymplecticGFunction G ↔ MeasureTheory.IsSymplecticGFunction G := by rfl

/-- A finite-valued Trudinger $G$-function `G : PhaseSpace n → ℝ` is semi-symplectic when
`G⋆(J u) ≤ G (K • u) + C` for some `K > 0` and `C ≥ 0`. -/
def IsSemiSymplecticGFunction {n : ℕ} (G : PhaseSpace n → ℝ) : Prop :=
  MeasureTheory.IsSemiSymplecticGFunction G

theorem isSemiSymplecticGFunction_def {n : ℕ} (G : PhaseSpace n → ℝ) :
    IsSemiSymplecticGFunction G = MeasureTheory.IsSemiSymplecticGFunction G := by rfl

@[simp] theorem isSemiSymplecticGFunction_iff {n : ℕ} {G : PhaseSpace n → ℝ} :
    IsSemiSymplecticGFunction G ↔ MeasureTheory.IsSemiSymplecticGFunction G := by rfl

/-- A normed space `X` with bilinear form `ω` is a symplectic Banach space when `ω` is
alternating and weakly nondegenerate. -/
def IsSymplecticBanachSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : Prop :=
  MeasureTheory.IsSymplecticBanachSpace X ω

theorem isSymplecticBanachSpace_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) :
    IsSymplecticBanachSpace X ω = MeasureTheory.IsSymplecticBanachSpace X ω := by rfl

@[simp] theorem isSymplecticBanachSpace_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} :
    IsSymplecticBanachSpace X ω ↔ MeasureTheory.IsSymplecticBanachSpace X ω := by rfl

/-- A differentiable map `T` on an open set `Ω ⊆ PhaseSpace n` is a symplectic transformation
when its Jacobian matrix belongs to `Matrix.symplecticGroup (Fin n) ℝ` at each `x ∈ Ω`. -/
def IsSymplecticTransformation {n : ℕ} (Ω : Set (PhaseSpace n))
    (T : PhaseSpace n → PhaseSpace n) : Prop :=
  MeasureTheory.IsSymplecticTransformation Ω T

theorem isSymplecticTransformation_def {n : ℕ} (Ω : Set (PhaseSpace n))
    (T : PhaseSpace n → PhaseSpace n) :
    IsSymplecticTransformation Ω T = MeasureTheory.IsSymplecticTransformation Ω T := by rfl

@[simp] theorem isSymplecticTransformation_iff {n : ℕ} {Ω : Set (PhaseSpace n)}
    {T : PhaseSpace n → PhaseSpace n} :
    IsSymplecticTransformation Ω T ↔ MeasureTheory.IsSymplecticTransformation Ω T := by rfl

end CanonicalPhaseSpaceAndSymplectic

section OrliczFiniteSubspaceAndHull

/-- The closed subspace $E^\phi$ generated by bounded measurable functions (`MemLp · ∞`) inside
`AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Set.Ioo 0 T))`. -/
noncomputable def orliczFiniteSubspace {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    Submodule ℝ
      (MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
        (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :=
  (Submodule.span ℝ
    {f : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)) |
      MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
        (MeasureTheory.volume.restrict (Set.Ioo 0 T))}).topologicalClosure

theorem orliczFiniteSubspace_def {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    orliczFiniteSubspace φ T =
      (Submodule.span ℝ
        {f : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
            (MeasureTheory.volume.restrict (Set.Ioo 0 T)) |
          MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
            (MeasureTheory.volume.restrict (Set.Ioo 0 T))}).topologicalClosure := by
  rfl

private noncomputable def orliczBoundedSubmodule {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    Submodule ℝ
      (MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
        (MeasureTheory.volume.restrict (Set.Ioo 0 T))) where
  carrier := {f | MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
    (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
  zero_mem' :=
    (MeasureTheory.MemLp.zero :
      MeasureTheory.MemLp (0 : ℝ → PhaseSpace n) ∞
        (MeasureTheory.volume.restrict (Set.Ioo 0 T))).ae_eq
      AnisoOrliczSpace.coeFn_zero.symm
  add_mem' {f g} hf hg := (hf.add hg).ae_eq (AnisoOrliczSpace.coeFn_add f g).symm
  smul_mem' c {f} hf := (hf.const_smul c).ae_eq (AnisoOrliczSpace.coeFn_smul c f).symm

private lemma span_memLp_top_eq_orliczBoundedSubmodule {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    Submodule.span ℝ
      {f : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
          (MeasureTheory.volume.restrict (Set.Ioo 0 T)) |
        MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
          (MeasureTheory.volume.restrict (Set.Ioo 0 T))} =
      orliczBoundedSubmodule φ T :=
  le_antisymm (Submodule.span_le.2 fun _ hf ↦ hf) Submodule.subset_span

/-- Membership in `orliczFiniteSubspace φ T` is equivalent to norm approximability by bounded
elements `MemLp · ∞` in `AnisoOrliczSpace (PhaseSpace n) φ (volume.restrict (Set.Ioo 0 T))`. -/
theorem mem_orliczFiniteSubspace_iff {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction φ)] {T : ℝ}
    {u : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))} :
    u ∈ orliczFiniteSubspace φ T ↔
      ∀ ε > (0 : ℝ), ∃ f : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
          (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧ ‖u - f‖ < ε := by
  rw [orliczFiniteSubspace_def, span_memLp_top_eq_orliczBoundedSubmodule, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  simp only [SetLike.mem_coe, dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨f, hf, hdist⟩ := h ε hε
    exact ⟨f, hf, by simpa [norm_sub_rev] using hdist⟩
  · intro h ε hε
    obtain ⟨f, hf, hdist⟩ := h ε hε
    exact ⟨f, hf, by simpa [norm_sub_rev] using hdist⟩

/-- Every bounded measurable element of `AnisoOrliczSpace` belongs to `orliczFiniteSubspace φ T`. -/
theorem mem_orliczFiniteSubspace_of_memLp_top {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction φ)] {T : ℝ}
    {f : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hf : MeasureTheory.MemLp (f : ℝ → PhaseSpace n) ∞
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    f ∈ orliczFiniteSubspace φ T := by
  rw [orliczFiniteSubspace_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hf)

/-- The open $\lambda$-hull $\Pi(E^\phi, \lambda)$ around `orliczFiniteSubspace φ T`. -/
def orliczOpenHull {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T lam : ℝ) :
    Set (MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :=
  {w | ∃ g ∈ orliczFiniteSubspace φ T, ‖w - g‖ < lam}

theorem orliczOpenHull_def {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T lam : ℝ) :
    orliczOpenHull φ T lam = {w | ∃ g ∈ orliczFiniteSubspace φ T, ‖w - g‖ < lam} := by rfl

@[simp] theorem mem_orliczOpenHull_iff {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction φ)] {T lam : ℝ}
    {w : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))} :
    w ∈ orliczOpenHull φ T lam ↔ ∃ g ∈ orliczFiniteSubspace φ T, ‖w - g‖ < lam := by rfl

/-- The open hull `orliczOpenHull φ T lam` is open in `AnisoOrliczSpace`. -/
theorem isOpen_orliczOpenHull {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T lam : ℝ) :
    IsOpen (orliczOpenHull φ T lam) := by
  have heq : orliczOpenHull φ T lam =
      ⋃ g ∈ (orliczFiniteSubspace φ T : Set _), Metric.ball g lam := by
    ext w
    simp only [mem_orliczOpenHull_iff, Set.mem_iUnion, SetLike.mem_coe, Metric.mem_ball,
      dist_eq_norm, exists_prop]
  rw [heq]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- When `orliczFiniteSubspace φ T = ⊤` and `0 < lam`, the open hull `orliczOpenHull φ T lam` is
the entire Orlicz space. -/
theorem orliczOpenHull_eq_univ_of_eq_top {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction φ)] {T lam : ℝ}
    (htop : orliczFiniteSubspace φ T = ⊤) (hlam : 0 < lam) :
    orliczOpenHull φ T lam = Set.univ := by
  ext w
  simp only [mem_orliczOpenHull_iff, Set.mem_univ, iff_true]
  refine ⟨w, ?_, ?_⟩
  · rw [htop]; trivial
  · simpa [sub_self] using hlam

/-- `orliczFiniteSubspace` agrees definitionally with `MeasureTheory.anisoOrliczFiniteSubmodule`
on `(0, T)`. -/
theorem orliczFiniteSubspace_eq_anisoOrliczFiniteSubmodule {n : ℕ} (φ : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction φ)] (T : ℝ) :
    orliczFiniteSubspace φ T =
      MeasureTheory.anisoOrliczFiniteSubmodule (PhaseSpace n) φ
        (MeasureTheory.volume.restrict (Set.Ioo 0 T)) := by
  rw [orliczFiniteSubspace_def,
    MeasureTheory.anisoOrliczFiniteSubmodule_def (E := PhaseSpace n) φ
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))]

end OrliczFiniteSubspaceAndHull

section HamiltonianAndDualAction

/-- Carathéodory convex Hamiltonian predicate: `H · y` is measurable for every `y`, and `H t ·` is
convex on `Set.univ` for almost every `t ∈ (0, T)`. -/
def CaratheodoryConvexHamiltonian (T : ℝ) (n : ℕ) (H : ℝ → PhaseSpace n → ℝ) : Prop :=
  (∀ y : PhaseSpace n, Measurable (fun t ↦ H t y)) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ConvexOn ℝ Set.univ (H t))

theorem caratheodoryConvexHamiltonian_def (T : ℝ) (n : ℕ) (H : ℝ → PhaseSpace n → ℝ) :
    CaratheodoryConvexHamiltonian T n H =
      ((∀ y : PhaseSpace n, Measurable (fun t ↦ H t y)) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ConvexOn ℝ Set.univ (H t))) := by
  rfl

@[simp] theorem caratheodoryConvexHamiltonian_iff {T : ℝ} {n : ℕ} {H : ℝ → PhaseSpace n → ℝ} :
    CaratheodoryConvexHamiltonian T n H ↔
      (∀ y : PhaseSpace n, Measurable (fun t ↦ H t y)) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ConvexOn ℝ Set.univ (H t)) := by
  rfl

/-- Lower affine bound `H t y ≥ ⟪ξ t, y⟫_ℝ` for a.e. `t ∈ (0, T)` with `ξ ∈ L^{G⋆}((0, T))`. -/
def HamiltonianLowerBound {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) : Prop :=
  ∀ y : PhaseSpace n,
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ⟪ξ t, y⟫_ℝ ≤ H t y

theorem hamiltonianLowerBound_def {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    HamiltonianLowerBound G T H ξ =
      (∀ y : PhaseSpace n,
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ⟪ξ t, y⟫_ℝ ≤ H t y) := by rfl

@[simp] theorem hamiltonianLowerBound_iff {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] {T : ℝ}
    {H : ℝ → PhaseSpace n → ℝ}
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))} :
    HamiltonianLowerBound G T H ξ ↔
      ∀ y : PhaseSpace n,
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), ⟪ξ t, y⟫_ℝ ≤ H t y := by rfl

/-- Upper growth bound `H t y ≤ G (Lam • y) + α t` for a.e. `t ∈ (0, T)` with
`α ∈ L¹((0, T))`. -/
def HamiltonianUpperBound {n : ℕ} (G : PhaseSpace n → ℝ) (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (Lam : ℝ) (α : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn α (Set.Ioo 0 T) ∧
    ∀ y : PhaseSpace n,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), H t y ≤ G (Lam • y) + α t

theorem hamiltonianUpperBound_def {n : ℕ} (G : PhaseSpace n → ℝ) (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (Lam : ℝ) (α : ℝ → ℝ) :
    HamiltonianUpperBound G T H Lam α =
      (MeasureTheory.IntegrableOn α (Set.Ioo 0 T) ∧
        ∀ y : PhaseSpace n,
          ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), H t y ≤ G (Lam • y) + α t) := by
  rfl

@[simp] theorem hamiltonianUpperBound_iff {n : ℕ} {G : PhaseSpace n → ℝ} {T : ℝ}
    {H : ℝ → PhaseSpace n → ℝ} {Lam : ℝ} {α : ℝ → ℝ} :
    HamiltonianUpperBound G T H Lam α ↔
      MeasureTheory.IntegrableOn α (Set.Ioo 0 T) ∧
        ∀ y : PhaseSpace n,
          ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)), H t y ≤ G (Lam • y) + α t := by
  rfl

/-- Coercivity of the averaged Hamiltonian: `∫ t in 0..T, H t y → +∞` as `‖y‖ → ∞`. -/
def HamiltonianCoercive (T : ℝ) (n : ℕ) (H : ℝ → PhaseSpace n → ℝ) : Prop :=
  Filter.Tendsto (fun y : PhaseSpace n ↦ ∫ t in (0 : ℝ)..T, H t y)
    (Bornology.cobounded (PhaseSpace n)) Filter.atTop

theorem hamiltonianCoercive_def (T : ℝ) (n : ℕ) (H : ℝ → PhaseSpace n → ℝ) :
    HamiltonianCoercive T n H =
      Filter.Tendsto (fun y : PhaseSpace n ↦ ∫ t in (0 : ℝ)..T, H t y)
        (Bornology.cobounded (PhaseSpace n)) Filter.atTop := by rfl

@[simp] theorem hamiltonianCoercive_iff {T : ℝ} {n : ℕ} {H : ℝ → PhaseSpace n → ℝ} :
    HamiltonianCoercive T n H ↔
      Filter.Tendsto (fun y : PhaseSpace n ↦ ∫ t in (0 : ℝ)..T, H t y)
        (Bornology.cobounded (PhaseSpace n)) Filter.atTop := by rfl

/-- The extended-real Fenchel conjugate $\mathcal{H}^\star(t, y) \in \mathbb{R} \cup \{+\infty\}$
of `H t ·`. -/
noncomputable def hamiltonianConjEReal {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) (t : ℝ)
    (y : PhaseSpace n) : EReal :=
  MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y

theorem hamiltonianConjEReal_def {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) :
    hamiltonianConjEReal H =
      fun t y ↦ MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y := by rfl

@[simp] theorem hamiltonianConjEReal_apply {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) (t : ℝ)
    (y : PhaseSpace n) :
    hamiltonianConjEReal H t y = MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y := by rfl

/-- The real-valued representative of the Fenchel conjugate $\mathcal{H}^\star(t, y)$ of
`H t ·`. -/
noncomputable def hamiltonianConj {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) (t : ℝ)
    (y : PhaseSpace n) : ℝ :=
  (hamiltonianConjEReal H t y).toReal

theorem hamiltonianConj_def {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) :
    hamiltonianConj H = fun t y ↦ (hamiltonianConjEReal H t y).toReal := by rfl

@[simp] theorem hamiltonianConj_apply {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) (t : ℝ)
    (y : PhaseSpace n) :
    hamiltonianConj H t y = (hamiltonianConjEReal H t y).toReal := by rfl

/-- The extended-real conjugate `hamiltonianConjEReal H t y` never takes the value `⊥`. -/
theorem hamiltonianConjEReal_ne_bot {n : ℕ} (H : ℝ → PhaseSpace n → ℝ) (t : ℝ)
    (y : PhaseSpace n) :
    hamiltonianConjEReal H t y ≠ ⊥ := by
  rw [hamiltonianConjEReal_apply, MeasureTheory.gConj_apply]
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ (PhaseSpace n)) (x := 0) (EReal.coe_ne_top _) y

/-- When `hamiltonianConjEReal H t y ≠ ⊤`, coercing `hamiltonianConj H t y` recovers
`hamiltonianConjEReal H t y`. -/
theorem coe_hamiltonianConj_of_ne_top {n : ℕ} {H : ℝ → PhaseSpace n → ℝ} {t : ℝ}
    {y : PhaseSpace n} (hne : hamiltonianConjEReal H t y ≠ ⊤) :
    (hamiltonianConj H t y : EReal) = hamiltonianConjEReal H t y :=
  EReal.coe_toReal hne (hamiltonianConjEReal_ne_bot H t y)

/-- Pointwise inequality `H₁ t ≤ H₂ t` reverses `hamiltonianConjEReal`. -/
theorem hamiltonianConjEReal_antitone {n : ℕ} {H₁ H₂ : ℝ → PhaseSpace n → ℝ} {t : ℝ}
    (hle : ∀ x, H₁ t x ≤ H₂ t x) (y : PhaseSpace n) :
    hamiltonianConjEReal H₂ t y ≤ hamiltonianConjEReal H₁ t y := by
  rw [hamiltonianConjEReal_apply, hamiltonianConjEReal_apply,
    MeasureTheory.gConj_apply, MeasureTheory.gConj_apply]
  exact TauCeti.fenchelConjugate_antitone (innerₗ (PhaseSpace n))
    (fun x ↦ EReal.coe_le_coe_iff.2 (hle x)) y

/-- If `H₁ t ≤ H₂ t` and `hamiltonianConjEReal H₁ t y ≠ ⊤`, then `hamiltonianConjEReal H₂ t y ≠ ⊤`
and `hamiltonianConj H₂ t y ≤ hamiltonianConj H₁ t y`. -/
theorem hamiltonianConj_le_of_le_of_ne_top {n : ℕ} {H₁ H₂ : ℝ → PhaseSpace n → ℝ} {t : ℝ}
    {y : PhaseSpace n} (hle : ∀ x, H₁ t x ≤ H₂ t x)
    (hne : hamiltonianConjEReal H₁ t y ≠ ⊤) :
    hamiltonianConjEReal H₂ t y ≠ ⊤ ∧ hamiltonianConj H₂ t y ≤ hamiltonianConj H₁ t y := by
  have hle_er := hamiltonianConjEReal_antitone hle y
  have hne₂ : hamiltonianConjEReal H₂ t y ≠ ⊤ := ne_top_of_le_ne_top hne hle_er
  refine ⟨hne₂, ?_⟩
  rw [← EReal.coe_le_coe_iff, coe_hamiltonianConj_of_ne_top hne₂, coe_hamiltonianConj_of_ne_top hne]
  exact hle_er

private lemma gConj_comp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) {c : ℝ} (hc : 0 < c) (y : E) :
    MeasureTheory.gConj (fun x ↦ (φ (c • x) : EReal)) y =
      MeasureTheory.gConj (fun x ↦ (φ x : EReal)) (c⁻¹ • y) := by
  simp only [MeasureTheory.gConj_apply, TauCeti.fenchelConjugate_apply, innerₗ_apply_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    have hinner : ⟪x, y⟫_ℝ = ⟪c • x, c⁻¹ • y⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]; field_simp [hc.ne']
    rw [hinner]
    exact le_iSup (fun z ↦ (⟪z, c⁻¹ • y⟫_ℝ : EReal) - (φ z : EReal)) (c • x)
  · refine iSup_le fun z ↦ ?_
    have hz : c • (c⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hinner : ⟪z, c⁻¹ • y⟫_ℝ = ⟪c⁻¹ • z, y⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, mul_comm]
    rw [hinner]
    have hle := le_iSup (fun x ↦ (⟪x, y⟫_ℝ : EReal) - (φ (c • x) : EReal)) (c⁻¹ • z)
    simpa only [hz] using hle

private lemma gConj_comp_smul_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) (y : E) :
    MeasureTheory.gConj (fun x ↦ ((φ (c • x) - r : ℝ) : EReal)) y =
      MeasureTheory.gConj (fun x ↦ (φ x : EReal)) (c⁻¹ • y) + (r : EReal) := by
  have hfn : (fun x ↦ ((φ (c • x) - r : ℝ) : EReal)) =
      (fun x ↦ (φ (c • x) : EReal) + ((-r : ℝ) : EReal)) := by
    ext x; rw [← EReal.coe_add, sub_eq_add_neg]
  rw [hfn, gConj_def, TauCeti.fenchelConjugate_add_const, ← gConj_def, gConj_comp_smul φ hc y]
  rw [sub_eq_add_neg, EReal.coe_neg, neg_neg]

private lemma gConj_comp_smul_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) (y : E) :
    MeasureTheory.gConj (fun x ↦ ((φ (c • x) + r : ℝ) : EReal)) y =
      MeasureTheory.gConj (fun x ↦ (φ x : EReal)) (c⁻¹ • y) - (r : EReal) := by
  have hfn : (fun x ↦ ((φ (c • x) + r : ℝ) : EReal)) =
      (fun x ↦ (φ (c • x) : EReal) + (r : EReal)) := by
    ext x; rw [← EReal.coe_add]
  rw [hfn, gConj_def, TauCeti.fenchelConjugate_add_const, ← gConj_def, gConj_comp_smul φ hc y]

private lemma gConj_le_gConj_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f₁ f₂ : E → EReal} (h : ∀ x, f₁ x ≤ f₂ x) (y : E) :
    MeasureTheory.gConj f₂ y ≤ MeasureTheory.gConj f₁ y := by
  rw [MeasureTheory.gConj_apply, MeasureTheory.gConj_apply]
  exact TauCeti.fenchelConjugate_antitone (innerₗ E) h y

/-- Under a lower bound `G (lam • x) - beta t ≤ H t x` with `lam > 0` and both `G` and
`realGConj G` finite-valued $G$-functions, `hamiltonianConjEReal H t y ≠ ⊤` everywhere. -/
theorem hamiltonianConjEReal_ne_top_of_lower_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : MeasureTheory.IsRealGFunction G)
    (hG_conj : MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))
    {H : ℝ → PhaseSpace n → ℝ} {t lam : ℝ} {beta : ℝ → ℝ} (hlam : 0 < lam)
    (hlow : ∀ x, G (lam • x) - beta t ≤ H t x) (y : PhaseSpace n) :
    hamiltonianConjEReal H t y ≠ ⊤ := by
  have hG_fin : ∀ z, MeasureTheory.gConj (fun x ↦ (G x : EReal)) z ≠ ⊤ :=
    MeasureTheory.gConj_ne_top_of_isRealGFunction_realGConj hG hG_conj
  have hH_up_ereal :
      MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y ≤
        MeasureTheory.gConj (fun x ↦ (G x : EReal)) (lam⁻¹ • y) + (beta t : EReal) := by
    calc
      MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y
          ≤ MeasureTheory.gConj (fun x ↦ ((G (lam • x) - beta t : ℝ) : EReal)) y :=
            gConj_le_gConj_of_le (fun x ↦ EReal.coe_le_coe_iff.2 (hlow x)) y
      _ = MeasureTheory.gConj (fun x ↦ (G x : EReal)) (lam⁻¹ • y) + (beta t : EReal) :=
            gConj_comp_smul_sub G hlam (beta t) y
  rw [hamiltonianConjEReal_apply]
  exact ne_top_of_le_ne_top (EReal.add_ne_top (hG_fin _) (EReal.coe_ne_top _)) hH_up_ereal

/-- Two-sided conjugate bound and convexity of `hamiltonianConj H t`: if
`G (lam • x) - beta t ≤ H t x` and `H t x ≤ G (Lam • x) + gamma t` with `0 < lam, Lam` and both
`G` and `realGConj G` finite-valued $G$-functions, then
`realGConj G (Lam⁻¹ • y) - gamma t ≤ hamiltonianConj H t y ≤ realGConj G (lam⁻¹ • y) + beta t`
and `ConvexOn ℝ Set.univ (hamiltonianConj H t)`. -/
theorem hamiltonianConj_two_sided_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : MeasureTheory.IsRealGFunction G)
    (hG_conj : MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))
    {H : ℝ → PhaseSpace n → ℝ} {t lam Lam : ℝ} {beta gamma : ℝ → ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlow : ∀ x, G (lam • x) - beta t ≤ H t x)
    (hup : ∀ x, H t x ≤ G (Lam • x) + gamma t) :
    (∀ y, MeasureTheory.realGConj G (Lam⁻¹ • y) - gamma t ≤ hamiltonianConj H t y ∧
      hamiltonianConj H t y ≤ MeasureTheory.realGConj G (lam⁻¹ • y) + beta t) ∧
      ConvexOn ℝ Set.univ (hamiltonianConj H t) := by
  have hG_fin : ∀ y, MeasureTheory.gConj (fun x ↦ (G x : EReal)) y ≠ ⊤ :=
    MeasureTheory.gConj_ne_top_of_isRealGFunction_realGConj hG hG_conj
  have hG_coe : ∀ z : PhaseSpace n,
      (MeasureTheory.realGConj G z : EReal) = MeasureTheory.gConj (fun x ↦ (G x : EReal)) z :=
    fun z ↦ EReal.coe_toReal (hG_fin z) (hG.isGFunction.gConj.ne_bot z)
  have hH_bot : ∀ y, hamiltonianConjEReal H t y ≠ ⊥ := hamiltonianConjEReal_ne_bot H t
  have hH_up_ereal : ∀ y,
      MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y ≤
        MeasureTheory.gConj (fun x ↦ (G x : EReal)) (lam⁻¹ • y) + (beta t : EReal) := by
    intro y
    calc
      MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y
          ≤ MeasureTheory.gConj (fun x ↦ ((G (lam • x) - beta t : ℝ) : EReal)) y :=
            gConj_le_gConj_of_le (fun x ↦ EReal.coe_le_coe_iff.2 (hlow x)) y
      _ = MeasureTheory.gConj (fun x ↦ (G x : EReal)) (lam⁻¹ • y) + (beta t : EReal) :=
            gConj_comp_smul_sub G hlam (beta t) y
  have hH_low_ereal : ∀ y,
      MeasureTheory.gConj (fun x ↦ (G x : EReal)) (Lam⁻¹ • y) - (gamma t : EReal) ≤
        MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y := by
    intro y
    calc
      MeasureTheory.gConj (fun x ↦ (G x : EReal)) (Lam⁻¹ • y) - (gamma t : EReal)
          = MeasureTheory.gConj (fun x ↦ ((G (Lam • x) + gamma t : ℝ) : EReal)) y :=
            (gConj_comp_smul_add G hLam (gamma t) y).symm
      _ ≤ MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y :=
            gConj_le_gConj_of_le (fun x ↦ EReal.coe_le_coe_iff.2 (hup x)) y
  have hH_fin : ∀ y, hamiltonianConjEReal H t y ≠ ⊤ :=
    hamiltonianConjEReal_ne_top_of_lower_bound hG hG_conj hlam hlow
  have hH_coe : ∀ y,
      (hamiltonianConj H t y : EReal) = MeasureTheory.gConj (fun x ↦ (H t x : EReal)) y :=
    fun y ↦ coe_hamiltonianConj_of_ne_top (hH_fin y)
  refine ⟨fun y ↦ ⟨?_, ?_⟩, ?_⟩
  · have hle := hH_low_ereal y
    rw [← hG_coe, ← hH_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    exact hle
  · have hle := hH_up_ereal y
    rw [← hG_coe, ← hH_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  · have hdom :
        {y : PhaseSpace n |
          TauCeti.fenchelConjugate (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) y ≠ ⊤} =
          Set.univ :=
      Set.eq_univ_iff_forall.2 fun y ↦ by
        rw [Set.mem_ofPred_eq, ← gConj_def]
        exact hH_fin y
    have hconv := TauCeti.convexOn_toReal
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)))
      fun y ↦ by simpa only [← gConj_def, ← hamiltonianConjEReal_apply] using hH_bot y
    rw [hdom] at hconv
    simpa only [← gConj_def, hamiltonianConj_def, hamiltonianConjEReal_def] using hconv

/-- Clarke dual action functional
$\chi(v) = \int_0^T (\frac{1}{2}\langle J v'(t), v(t)\rangle + \mathcal{H}^\star(t, v'(t)))\,dt$
(real-valued representative when $\mathcal{H}^\star(t, v'(t))$ is finite and integrable). -/
noncomputable def dualAction {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ)
    (v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T) :
    ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((1 / 2 : ℝ) * ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ +
      hamiltonianConj H t (v.1.derivOrlicz t))

theorem dualAction_def {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) :
    dualAction G T H =
      fun v ↦ ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ +
          hamiltonianConj H t (v.1.derivOrlicz t)) := by rfl

@[simp] theorem dualAction_apply {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ)
    (v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T) :
    dualAction G T H v =
      ∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ +
          hamiltonianConj H t (v.1.derivOrlicz t)) := by rfl

/-- Extended-real Clarke dual action functional $\chi(v) \in \mathbb{R} \cup \{+\infty\}$:
equals `(dualAction G T H v : EReal)` when `hamiltonianConjEReal H t (v'(t)) ≠ ⊤` a.e. on
`(0, T)` and `hamiltonianConj H · (v'(·))` is integrable on `(0, T)`, and `⊤` otherwise. -/
noncomputable def dualActionEReal {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ)
    (v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T) :
    EReal :=
  @ite EReal
    ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        hamiltonianConjEReal H t (v.1.derivOrlicz t) ≠ ⊤) ∧
      MeasureTheory.IntegrableOn (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t))
        (Set.Ioo 0 T))
    (Classical.propDecidable _)
    ((dualAction G T H v : ℝ) : EReal)
    ⊤

theorem dualActionEReal_def {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) :
    dualActionEReal G T H =
      fun v ↦
        @ite EReal
          ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
              hamiltonianConjEReal H t (v.1.derivOrlicz t) ≠ ⊤) ∧
            MeasureTheory.IntegrableOn (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t))
              (Set.Ioo 0 T))
          (Classical.propDecidable _)
          ((dualAction G T H v : ℝ) : EReal)
          ⊤ := by rfl

/-- When `hamiltonianConjEReal H t (v'(t))` is finite a.e. on `(0, T)` and integrable on
`(0, T)`, `dualActionEReal G T H v` equals `(dualAction G T H v : EReal)`. -/
theorem dualActionEReal_eq_coe_of_integrable {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] {T : ℝ}
    {H : ℝ → PhaseSpace n → ℝ}
    {v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T}
    (hfin : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
      hamiltonianConjEReal H t (v.1.derivOrlicz t) ≠ ⊤)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t))
      (Set.Ioo 0 T)) :
    dualActionEReal G T H v = (dualAction G T H v : EReal) := by
  rw [dualActionEReal_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hfin, hint⟩)

/-- When finiteness a.e. or integrability of `hamiltonianConj H · (v'(·))` fails on `(0, T)`,
`dualActionEReal G T H v = ⊤`. -/
theorem dualActionEReal_eq_top_of_not {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] {T : ℝ}
    {H : ℝ → PhaseSpace n → ℝ}
    {v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T}
    (hnot : ¬ ((∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        hamiltonianConjEReal H t (v.1.derivOrlicz t) ≠ ⊤) ∧
      MeasureTheory.IntegrableOn (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t))
        (Set.Ioo 0 T))) :
    dualActionEReal G T H v = ⊤ := by
  rw [dualActionEReal_def]
  dsimp only
  split_ifs with h
  · exact False.elim (hnot h)
  · rfl

/-- The $\epsilon$-perturbed Hamiltonian
$\mathcal{H}_\epsilon(t, y) = \mathcal{H}(t, y) + G(\epsilon y)$. -/
noncomputable def perturbedHamiltonian {n : ℕ} (G : PhaseSpace n → ℝ) (eps : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (t : ℝ) (y : PhaseSpace n) : ℝ :=
  H t y + G (eps • y)

theorem perturbedHamiltonian_def {n : ℕ} (G : PhaseSpace n → ℝ) (eps : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) :
    perturbedHamiltonian G eps H = fun t y ↦ H t y + G (eps • y) := by rfl

@[simp] theorem perturbedHamiltonian_apply {n : ℕ} (G : PhaseSpace n → ℝ) (eps : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (t : ℝ) (y : PhaseSpace n) :
    perturbedHamiltonian G eps H t y = H t y + G (eps • y) := by rfl

/-- The dual action $\chi_\epsilon$ associated with the perturbed Hamiltonian
$\mathcal{H}_\epsilon$. -/
noncomputable def perturbedDualAction {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (eps : ℝ)
    (v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T) :
    ℝ :=
  dualAction G T (perturbedHamiltonian G eps H) v

theorem perturbedDualAction_def {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (eps : ℝ) :
    perturbedDualAction G T H eps = dualAction G T (perturbedHamiltonian G eps H) := by rfl

@[simp] theorem perturbedDualAction_apply {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))] (T : ℝ)
    (H : ℝ → PhaseSpace n → ℝ) (eps : ℝ)
    (v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) (MeasureTheory.realGConj G) T) :
    perturbedDualAction G T H eps v =
      dualAction G T (perturbedHamiltonian G eps H) v := by rfl

/-- A periodic Orlicz–Sobolev path `u ∈ W^{1,G}_T` solves the Hamiltonian differential inclusion if
`u'(t) ∈ J ∂H(t, u(t))` for almost every `t ∈ (0, T)`. -/
def IsPeriodicHamiltonianSolution {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction G)] (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T) : Prop :=
  ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
    u.1.derivOrlicz t ∈
      (symplecticJ n) ''
        (TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t))

theorem isPeriodicHamiltonianSolution_def {n : ℕ} (G : PhaseSpace n → ℝ)
    [Fact (MeasureTheory.IsRealGFunction G)] (T : ℝ) (H : ℝ → PhaseSpace n → ℝ)
    (u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T) :
    IsPeriodicHamiltonianSolution G T H u =
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        u.1.derivOrlicz t ∈
          (symplecticJ n) ''
            (TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal))
              (u.1 t))) := by
  rfl

@[simp] theorem isPeriodicHamiltonianSolution_iff {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (MeasureTheory.IsRealGFunction G)] {T : ℝ} {H : ℝ → PhaseSpace n → ℝ}
    {u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T} :
    IsPeriodicHamiltonianSolution G T H u ↔
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
        u.1.derivOrlicz t ∈
          (symplecticJ n) ''
            (TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal))
              (u.1 t)) := by
  rfl

end HamiltonianAndDualAction

end

end Papers.arxiv_2608_19289
