module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Tâm Quang Trinh, "Free Immersions in
   Critical Dimension from Lie Groups", arXiv:2609.24777, https://arxiv.org/abs/2609.24777.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Manifold.Immersion.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Osculating Freeness in Critical Dimension

This module formalizes the notion of osculating freeness for `C^2` maps from an `m`-dimensional
smooth manifold `M` into Euclidean space `ℝ^q` (Gromov's free immersions), together with its
basic dimensional consequences and invariance properties:

- The critical dimension `criticalDim m = m + Nat.choose (m + 1) 2 = m * (m + 3) / 2` and the
  indexing type `OscIndex m = Fin m ⊕ SymPair m` of first- and second-order partial derivatives.
- Euclidean osculating freeness `IsFreeAtEuclidean f x` (regularity `C^2` at `x` and linear
  independence of the `criticalDim m` first and upper-triangular second partial derivatives),
  implying `criticalDim m ≤ q`, `m ≤ q`, and injectivity of `fderiv ℝ f x`.
- Affine invariance under `Matrix.GeneralLinearGroup (Fin q) ℝ ⋉ (Fin q → ℝ)`, coordinate/chart
  invariance under `C^2` diffeomorphisms via the second-order chain rule, and the implication from
  osculating freeness to `Manifold.IsImmersion`.

All results are proven under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_24777

open Set Function Topology Manifold
open scoped ContDiff Manifold Matrix

section CriticalDim

/-- The critical target dimension `q_m = m + C(m + 1, 2)` for free immersions of
`m`-dimensional manifolds. -/
def criticalDim (m : ℕ) : ℕ :=
  m + Nat.choose (m + 1) 2

/-- Closed-form identity `criticalDim m = m * (m + 3) / 2`. -/
theorem criticalDim_eq (m : ℕ) : criticalDim m = m * (m + 3) / 2 := by
  unfold criticalDim
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  have h1 : (m + 1) * m = m * m + m := by ring
  have h2 : m * (m + 3) = 2 * m + (m * m + m) := by ring
  omega

/-- For `m = 2`, the critical dimension is `5`. -/
theorem criticalDim_two : criticalDim 2 = 5 := by decide

/-- For `m = 3`, the critical dimension is `9`. -/
theorem criticalDim_three : criticalDim 3 = 9 := by decide

/-- For `m = 4`, the critical dimension is `14`. -/
theorem criticalDim_four : criticalDim 4 = 14 := by decide

/-- The source dimension is bounded above by the critical dimension. -/
theorem le_criticalDim (m : ℕ) : m ≤ criticalDim m :=
  Nat.le_add_right m _

/-- Upper-triangular pairs `(α, β)` with `α ≤ β` indexing independent second partial
derivatives in dimension `m`. -/
abbrev SymPair (m : ℕ) :=
  {p : Fin m × Fin m // p.1 ≤ p.2}

private def symPairSuccEquiv (m : ℕ) : SymPair (m + 1) ≃ Fin (m + 1) ⊕ SymPair m where
  toFun
    | ⟨(⟨0, _⟩, j), _⟩ => Sum.inl j
    | ⟨(⟨i + 1, _⟩, ⟨0, _⟩), hij⟩ => absurd hij (Nat.not_succ_le_zero i)
    | ⟨(⟨i + 1, hi⟩, ⟨j + 1, hj⟩), hij⟩ =>
      Sum.inr ⟨(⟨i, Nat.lt_of_succ_lt_succ hi⟩, ⟨j, Nat.lt_of_succ_lt_succ hj⟩),
        Nat.le_of_succ_le_succ hij⟩
  invFun
    | Sum.inl j => ⟨(0, j), Fin.zero_le j⟩
    | Sum.inr q => ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_le_succ_iff.mpr q.2⟩
  left_inv := by
    rintro ⟨⟨⟨_ | i, hi⟩, ⟨_ | j, hj⟩⟩, hij⟩
    · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · exact absurd hij (Nat.not_succ_le_zero _)
    · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  right_inv := by
    rintro (j | ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩) <;> rfl

/-- The cardinality of `SymPair m` equals `Nat.choose (m + 1) 2`. -/
theorem card_symPair (m : ℕ) : Fintype.card (SymPair m) = Nat.choose (m + 1) 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Fintype.card_congr (symPairSuccEquiv m), Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]

/-- Index set `Fin m ⊕ SymPair m` for the first and upper-triangular second partial
derivatives of a map from an `m`-dimensional domain. -/
abbrev OscIndex (m : ℕ) :=
  Fin m ⊕ SymPair m

/-- The total number of first- and second-order osculating vectors equals `criticalDim m`. -/
theorem card_oscIndex (m : ℕ) : Fintype.card (OscIndex m) = criticalDim m := by
  rw [Fintype.card_sum, Fintype.card_fin, card_symPair, criticalDim]

end CriticalDim

section Euclidean

/-- First partial derivative `∂_α f(x)` along the `α`-th standard basis vector. -/
noncomputable def partialDeriv1 {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) (α : Fin m) : Fin q → ℝ :=
  fderiv ℝ f x (Pi.single α 1)

/-- Second partial derivative `∂_α ∂_β f(x)` along the `α`-th and `β`-th standard basis
vectors. -/
noncomputable def partialDeriv2 {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) (α β : Fin m) : Fin q → ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y (Pi.single β 1)) x (Pi.single α 1)

/-- For a map `C^2` at `x`, `partialDeriv2 f x α β` agrees with the second Fréchet derivative
evaluated on `(e_α, e_β)`. -/
theorem partialDeriv2_eq_snd_fderiv {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (α β : Fin m) :
    partialDeriv2 f x α β = fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hclm := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single β 1) x)
  simpa [partialDeriv2] using DFunLike.congr_fun hclm.fderiv (Pi.single α 1)

/-- Symmetry of mixed second partial derivatives (Schwarz's theorem) for `C^2` maps. -/
theorem partialDeriv2_comm {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (α β : Fin m) :
    partialDeriv2 f x α β = partialDeriv2 f x β α := by
  rw [partialDeriv2_eq_snd_fderiv hf α β, partialDeriv2_eq_snd_fderiv hf β α]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single α 1) (Pi.single β 1)

/-- The family of first and upper-triangular second partial derivatives of `f` at `x`. -/
noncomputable def osculatingFamily {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) : OscIndex m → (Fin q → ℝ)
  | Sum.inl α => partialDeriv1 f x α
  | Sum.inr p => partialDeriv2 f x p.1.1 p.1.2

@[simp]
theorem osculatingFamily_inl {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) (α : Fin m) :
    osculatingFamily f x (Sum.inl α) = partialDeriv1 f x α :=
  rfl

@[simp]
theorem osculatingFamily_inr {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) (p : SymPair m) :
    osculatingFamily f x (Sum.inr p) = partialDeriv2 f x p.1.1 p.1.2 :=
  rfl

/-- Osculating freeness of a Euclidean map `f : ℝ^m → ℝ^q` at `x`: `f` is `C^2` at `x` and
its `criticalDim m` first and upper-triangular second partial derivatives are linearly
independent. -/
def IsFreeAtEuclidean {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ)) (x : Fin m → ℝ) : Prop :=
  ContDiffAt ℝ 2 f x ∧ LinearIndependent ℝ (osculatingFamily f x)

/-- Osculating freeness at a point forces `criticalDim m ≤ q`. -/
theorem IsFreeAtEuclidean.criticalDim_le {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {x : Fin m → ℝ} (hf : IsFreeAtEuclidean f x) : criticalDim m ≤ q := by
  have hcard := hf.2.fintype_card_le_finrank
  rwa [card_oscIndex, Module.finrank_fin_fun] at hcard

/-- Osculating freeness at a point forces `m ≤ q`. -/
theorem IsFreeAtEuclidean.le_dim {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {x : Fin m → ℝ} (hf : IsFreeAtEuclidean f x) : m ≤ q :=
  (le_criticalDim m).trans hf.criticalDim_le

/-- The first partial derivatives of an osculatingly free map are linearly independent. -/
theorem IsFreeAtEuclidean.linearIndependent_partialDeriv1 {m q : ℕ}
    {f : (Fin m → ℝ) → (Fin q → ℝ)} {x : Fin m → ℝ} (hf : IsFreeAtEuclidean f x) :
    LinearIndependent ℝ (partialDeriv1 f x) :=
  hf.2.comp Sum.inl Sum.inl_injective

/-- An osculatingly free map has injective Fréchet derivative. -/
theorem IsFreeAtEuclidean.injective_fderiv {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {x : Fin m → ℝ} (hf : IsFreeAtEuclidean f x) :
    Function.Injective (fderiv ℝ f x) := by
  change Function.Injective (fderiv ℝ f x).toLinearMap
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_sum : v = ∑ α : Fin m, v α • Pi.single α (1 : ℝ) := pi_eq_sum_univ' v
  have hlin : ∑ α : Fin m, v α • partialDeriv1 f x α = 0 := by
    calc
      ∑ α : Fin m, v α • partialDeriv1 f x α
          = ∑ α : Fin m, v α • fderiv ℝ f x (Pi.single α 1) := rfl
      _ = fderiv ℝ f x (∑ α : Fin m, v α • Pi.single α 1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_smul]
      _ = fderiv ℝ f x v := by rw [← hv_sum]
      _ = 0 := hv
  have hcoeff := Fintype.linearIndependent_iff.mp hf.linearIndependent_partialDeriv1 v hlin
  ext α
  exact hcoeff α

/-- Osculating freeness at `x` depends only on the germ of `f` in `𝓝 x`. -/
theorem IsFreeAtEuclidean.congr_nhds {m q : ℕ} {f g : (Fin m → ℝ) → (Fin q → ℝ)}
    {x : Fin m → ℝ} (hf : IsFreeAtEuclidean f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsFreeAtEuclidean g x := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, ?_⟩
  have hfd : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := hfg.fderiv
  have h1 : ∀ α, partialDeriv1 f x α = partialDeriv1 g x α := fun α => by
    simp [partialDeriv1, hfd.eq_of_nhds]
  have h2 : ∀ α β, partialDeriv2 f x α β = partialDeriv2 g x α β := fun α β => by
    have hfdβ : (fun y => fderiv ℝ f y (Pi.single β 1)) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ g y (Pi.single β 1)) := by
      filter_upwards [hfd] with y hy
      rw [hy]
    simp [partialDeriv2, hfdβ.fderiv_eq]
  have hosc : osculatingFamily f x = osculatingFamily g x :=
    funext fun k => match k with
      | Sum.inl α => h1 α
      | Sum.inr p => h2 p.1.1 p.1.2
  rw [← hosc]
  exact hf.2

end Euclidean

section AffineAndChainRule

private noncomputable def glContinuousLinearEquiv {q : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin q) ℝ) : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ v
      invFun := fun v => ((A⁻¹ : Matrix.GeneralLinearGroup (Fin q) ℝ) :
        Matrix (Fin q) (Fin q) ℝ) *ᵥ v
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r v => Matrix.mulVec_smul _ r v
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        simp
      right_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        simp }

private theorem osculatingFamily_affine {m q : ℕ} {f : (Fin m → ℝ) → (Fin q → ℝ)}
    {x : Fin m → ℝ} (hf2 : ContDiffAt ℝ 2 f x)
    (A : Matrix.GeneralLinearGroup (Fin q) ℝ) (b : Fin q → ℝ) :
    osculatingFamily (fun y => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f y + b) x =
      (glContinuousLinearEquiv A) ∘ osculatingFamily f x := by
  let L := glContinuousLinearEquiv A
  have haff : (fun y => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f y + b) = fun y => L (f y) + b := rfl
  rw [haff]
  have hfd : ∀ y, DifferentiableAt ℝ f y →
      fderiv ℝ (fun z => L (f z) + b) y = L.toContinuousLinearMap.comp (fderiv ℝ f y) := by
    intro y hy
    exact ((L.hasFDerivAt.comp y hy.hasFDerivAt).add_const b).fderiv
  ext (α | p)
  · simp only [osculatingFamily_inl, Function.comp_apply, partialDeriv1]
    rw [hfd x (hf2.differentiableAt two_ne_zero), ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  · simp only [osculatingFamily_inr, Function.comp_apply, partialDeriv2]
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf2.eventually (by simp)
    have heq : (fun y => fderiv ℝ (fun z => L (f z) + b) y (Pi.single p.1.2 1)) =ᶠ[𝓝 x]
        (fun y => L (fderiv ℝ f y (Pi.single p.1.2 1))) := by
      filter_upwards [hev] with y hy
      rw [hfd y (hy.differentiableAt two_ne_zero), ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single p.1.2 1)) x :=
      ((hf2.fderiv_right le_rfl).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have hcomp : HasFDerivAt (fun y => L (fderiv ℝ f y (Pi.single p.1.2 1)))
        (L.toContinuousLinearMap.comp
          (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single p.1.2 1)) x)) x :=
      L.hasFDerivAt.comp x hd.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Osculating freeness in Euclidean space is invariant under invertible affine
transformations `y ↦ A *ᵥ y + b`. -/
theorem IsFreeAtEuclidean_affine_iff {m q : ℕ} (f : (Fin m → ℝ) → (Fin q → ℝ))
    (x : Fin m → ℝ) (A : Matrix.GeneralLinearGroup (Fin q) ℝ) (b : Fin q → ℝ) :
    IsFreeAtEuclidean (fun y => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f y + b) x ↔
      IsFreeAtEuclidean f x := by
  let L := glContinuousLinearEquiv A
  have h_inv_eq :
      (fun y => L.symm ((fun z => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f z + b) y - b)) = f := by
    ext y
    simp [L, glContinuousLinearEquiv]
  have hcd : ContDiffAt ℝ 2 (fun y => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f y + b) x ↔
      ContDiffAt ℝ 2 f x := by
    refine ⟨fun h => ?_, fun h => (L.contDiff.contDiffAt.comp x h).add contDiffAt_const⟩
    rw [← h_inv_eq]
    exact L.symm.contDiff.contDiffAt.comp x (h.sub contDiffAt_const)
  constructor
  · rintro ⟨h1, h2⟩
    have hf2 := hcd.mp h1
    refine ⟨hf2, ?_⟩
    rw [osculatingFamily_affine hf2 A b] at h2
    exact (LinearMap.linearIndependent_iff L.toLinearMap (LinearEquiv.ker L.toLinearEquiv)).mp h2
  · rintro ⟨hf2, h2⟩
    refine ⟨hcd.mpr hf2, ?_⟩
    rw [osculatingFamily_affine hf2 A b]
    exact (LinearMap.linearIndependent_iff L.toLinearMap (LinearEquiv.ker L.toLinearEquiv)).mpr h2

/-- First-order chain rule for `partialDeriv1 (g ∘ φ) u α`. -/
theorem partialDeriv1_comp {m q : ℕ} {g : (Fin m → ℝ) → (Fin q → ℝ)}
    {φ : (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g (φ u)) (hφ : DifferentiableAt ℝ φ u) (α : Fin m) :
    partialDeriv1 (g ∘ φ) u α =
      ∑ c : Fin m, (partialDeriv1 φ u α c) • partialDeriv1 g (φ u) c := by
  simp only [partialDeriv1]
  rw [fderiv_comp u hg hφ, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ φ u (Pi.single α 1) =
      ∑ c : Fin m, (fderiv ℝ φ u (Pi.single α 1) c) • Pi.single c (1 : ℝ) :=
    pi_eq_sum_univ' (fderiv ℝ φ u (Pi.single α 1))
  conv_lhs => rw [hvec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]

/-- Second-order chain rule for `partialDeriv2 (g ∘ φ) u α β`. -/
theorem partialDeriv2_comp {m q : ℕ} {g : (Fin m → ℝ) → (Fin q → ℝ)}
    {φ : (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    (hg : ContDiffAt ℝ 2 g (φ u)) (hφ : ContDiffAt ℝ 2 φ u) (α β : Fin m) :
    partialDeriv2 (g ∘ φ) u α β =
      ∑ d : Fin m, ((partialDeriv2 φ u α β d) • partialDeriv1 g (φ u) d +
        (partialDeriv1 φ u β d) •
          ∑ c : Fin m, (partialDeriv1 φ u α c) • partialDeriv2 g (φ u) c d) := by
  have hev_φ : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hev_g : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 2 g (φ y) :=
    hφ.continuousAt.eventually (hg.eventually (by simp))
  have heq : (fun y => fderiv ℝ (g ∘ φ) y (Pi.single β 1)) =ᶠ[𝓝 u]
      (fun y => ∑ d : Fin m, (partialDeriv1 φ y β d) • partialDeriv1 g (φ y) d) := by
    filter_upwards [hev_φ, hev_g] with y hyφ hyg
    exact partialDeriv1_comp (hyg.differentiableAt two_ne_zero)
      (hyφ.differentiableAt two_ne_zero) β
  simp only [partialDeriv2]
  rw [heq.fderiv_eq]
  have hDφ : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (Pi.single β 1)) u :=
    ((hφ.fderiv_right le_rfl).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hDg : ∀ d : Fin m, DifferentiableAt ℝ (fun z => partialDeriv1 g z d) (φ u) := fun d =>
    ((hg.fderiv_right le_rfl).differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  let projD : Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun d =>
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ => ℝ) d
  have ha : ∀ d : Fin m, HasFDerivAt
      ((projD d) ∘ fun y => fderiv ℝ φ y (Pi.single β 1))
      ((projD d).comp (fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single β 1)) u)) u := fun d =>
    (projD d).hasFDerivAt.comp u hDφ.hasFDerivAt
  have hv : ∀ d : Fin m, HasFDerivAt (fun y => partialDeriv1 g (φ y) d)
      ((fderiv ℝ (fun z => partialDeriv1 g z d) (φ u)).comp (fderiv ℝ φ u)) u := fun d =>
    (hDg d).hasFDerivAt.comp u (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun d _ => (ha d).smul (hv d)
  have hfn : (∑ d ∈ Finset.univ,
      (((projD d) ∘ fun y => fderiv ℝ φ y (Pi.single β 1)) •
        fun y => partialDeriv1 g (φ y) d)) =
      fun y => ∑ d : Fin m, (partialDeriv1 φ y β d) • partialDeriv1 g (φ y) d := by
    ext y
    simp [projD, partialDeriv1]
  rw [hfn] at hsum
  rw [hsum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_comm]
  congr 2
  have hvec : fderiv ℝ φ u (Pi.single α 1) =
      ∑ c : Fin m, (fderiv ℝ φ u (Pi.single α 1) c) • Pi.single c (1 : ℝ) :=
    pi_eq_sum_univ' (fderiv ℝ φ u (Pi.single α 1))
  calc
    (fderiv ℝ (fun z => fderiv ℝ g z (Pi.single d 1)) (φ u)) (fderiv ℝ φ u (Pi.single α 1))
        = (fderiv ℝ (fun z => fderiv ℝ g z (Pi.single d 1)) (φ u))
            (∑ c : Fin m, (fderiv ℝ φ u (Pi.single α 1) c) • Pi.single c (1 : ℝ)) :=
          congrArg _ hvec
    _ = ∑ c : Fin m, (fderiv ℝ φ u (Pi.single α 1) c) •
          (fderiv ℝ (fun z => fderiv ℝ g z (Pi.single d 1)) (φ u)) (Pi.single c (1 : ℝ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul]

private def symPairCanon {m : ℕ} (p : Fin m × Fin m) : SymPair m :=
  if h : p.1 ≤ p.2 then ⟨(p.1, p.2), h⟩ else ⟨(p.2, p.1), le_of_not_ge h⟩

private theorem sum_symm_eq_sum_symPair {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Fin m → Fin m → ℝ) (S : Fin m → Fin m → V) (hS : ∀ c d, S d c = S c d) :
    ∑ c : Fin m, ∑ d : Fin m, A c d • S c d =
      ∑ p : SymPair m,
        (if p.1.1 = p.1.2 then A p.1.1 p.1.2 else A p.1.1 p.1.2 + A p.1.2 p.1.1) •
          S p.1.1 p.1.2 := by
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_fiberwise_of_maps_to (g := symPairCanon) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨⟨a, b⟩, hab⟩
  by_cases heq : a = b
  · subst heq
    have hfib : (Finset.univ.filter fun q : Fin m × Fin m =>
        symPairCanon q = ⟨(a, a), le_rfl⟩) = {(a, a)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      dsimp only [symPairCanon]
      split_ifs with hcd
      · simp
      · constructor
        · intro h
          have h1 := congrArg (fun x : SymPair m => x.1.1) h
          have h2 := congrArg (fun x : SymPair m => x.1.2) h
          exact ⟨h2, h1⟩
        · rintro ⟨rfl, rfl⟩
          exact absurd le_rfl hcd
    rw [hfib, Finset.sum_singleton]
    simp
  · have hfib : (Finset.univ.filter fun q : Fin m × Fin m =>
        symPairCanon q = ⟨(a, b), hab⟩) = {(a, b), (b, a)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      dsimp only [symPairCanon]
      split_ifs with hcd
      · constructor
        · intro h
          have h1 := congrArg (fun x : SymPair m => x.1.1) h
          have h2 := congrArg (fun x : SymPair m => x.1.2) h
          exact Or.inl ⟨h1, h2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact absurd (le_antisymm hab hcd) heq
      · constructor
        · intro h
          have h1 := congrArg (fun x : SymPair m => x.1.1) h
          have h2 := congrArg (fun x : SymPair m => x.1.2) h
          exact Or.inr ⟨h2, h1⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd hab hcd
          · rfl
    rw [hfib, Finset.sum_pair (by intro h; exact heq (Prod.mk.inj h).1)]
    simp [heq, hS b a, add_smul]

private theorem matrix_isUnit_of_mulVec_injective {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (hinj : Function.Injective (fun v : Fin m → ℝ => J *ᵥ v))
    (hsurj : Function.Surjective (fun v : Fin m → ℝ => J *ᵥ v)) :
    IsUnit J ∧ IsUnit Jᵀ := by
  choose k hk using fun j : Fin m => hsurj (Pi.single j 1)
  let K : Matrix (Fin m) (Fin m) ℝ := fun i j => k j i
  have hJK : J * K = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, K, Matrix.one_apply, Pi.single_apply] using congrFun (hk j) i
  have hKJ : K * J = 1 := by
    ext i j
    have hcol : J *ᵥ (fun r => (K * J) r j) = J *ᵥ Pi.single j 1 := by
      have h1 : (fun r => (K * J) r j) = K *ᵥ (J *ᵥ Pi.single j 1) := by
        ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec]
    simpa [Matrix.one_apply, Pi.single_apply] using congrFun (hinj hcol) i
  refine ⟨⟨⟨J, K, hJK, hKJ⟩, rfl⟩, ?_⟩
  refine ⟨⟨Jᵀ, Kᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, hKJ, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one]

/-- Pulling back a `C^2` map along a `C^2` map with injective differential preserves
osculating freeness. -/
theorem IsFreeAtEuclidean.comp {m q : ℕ} {g : (Fin m → ℝ) → (Fin q → ℝ)}
    {φ : (Fin m → ℝ) → (Fin m → ℝ)} {u : Fin m → ℝ}
    (hg : IsFreeAtEuclidean g (φ u)) (hφ : ContDiffAt ℝ 2 φ u)
    (hinj : Function.Injective (fderiv ℝ φ u)) :
    IsFreeAtEuclidean (g ∘ φ) u := by
  refine ⟨hg.1.comp u hφ, ?_⟩
  let J : Matrix (Fin m) (Fin m) ℝ := fun c α => partialDeriv1 φ u α c
  let H : Fin m → Fin m → Fin m → ℝ := fun c α β => partialDeriv2 φ u α β c
  have hJ_mulVec : ∀ v : Fin m → ℝ, J *ᵥ v = fderiv ℝ φ u v := by
    intro v
    ext i
    have hv : v = ∑ α : Fin m, v α • Pi.single α (1 : ℝ) := pi_eq_sum_univ' v
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, J, partialDeriv1]
    exact Finset.sum_congr rfl fun α _ => by ring
  obtain ⟨hJ_unit, hJt_unit⟩ := matrix_isUnit_of_mulVec_injective J
    (fun v₁ v₂ h => hinj (by dsimp only at h; rw [← hJ_mulVec v₁, ← hJ_mulVec v₂, h]))
    (fun w => let ⟨v, hv⟩ := (LinearMap.surjective_of_injective
      (f := (fderiv ℝ φ u).toLinearMap) hinj) w; ⟨v, (hJ_mulVec v).trans hv⟩)
  rw [Fintype.linearIndependent_iff]
  intro w hw
  let w₁ : Fin m → ℝ := fun α => w (Sum.inl α)
  let w₂ : SymPair m → ℝ := fun p => w (Sum.inr p)
  have hsplit : ∑ α : Fin m, w₁ α • partialDeriv1 (g ∘ φ) u α +
      ∑ p : SymPair m, w₂ p • partialDeriv2 (g ∘ φ) u p.1.1 p.1.2 = 0 := by
    simpa [Fintype.sum_sum_type, w₁, w₂] using hw
  let coeff2 : Fin m → Fin m → SymPair m → ℝ := fun α β q =>
    if q.1.1 = q.1.2 then J q.1.1 α * J q.1.2 β
    else J q.1.1 α * J q.1.2 β + J q.1.2 α * J q.1.1 β
  have h2_rewrite : ∀ α β : Fin m,
      partialDeriv2 (g ∘ φ) u α β =
        ∑ c : Fin m, H c α β • partialDeriv1 g (φ u) c +
          ∑ q : SymPair m, coeff2 α β q • partialDeriv2 g (φ u) q.1.1 q.1.2 := by
    intro α β
    rw [partialDeriv2_comp hg.1 hφ α β, Finset.sum_add_distrib]
    congr 1
    calc
      ∑ d : Fin m, (partialDeriv1 φ u β d) •
          ∑ c : Fin m, (partialDeriv1 φ u α c) • partialDeriv2 g (φ u) c d
          = ∑ d : Fin m, ∑ c : Fin m, (J c α * J d β) • partialDeriv2 g (φ u) c d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [smul_smul, mul_comm (J d β)]
      _ = ∑ c : Fin m, ∑ d : Fin m, (J c α * J d β) • partialDeriv2 g (φ u) c d :=
            Finset.sum_comm
      _ = ∑ q : SymPair m, coeff2 α β q • partialDeriv2 g (φ u) q.1.1 q.1.2 :=
            sum_symm_eq_sum_symPair (fun c d => J c α * J d β) (partialDeriv2 g (φ u))
              (fun c d => partialDeriv2_comm hg.1 d c)
  have hcomb :
      ∑ c : Fin m, (∑ α : Fin m, J c α * w₁ α +
        ∑ p : SymPair m, H c p.1.1 p.1.2 * w₂ p) • partialDeriv1 g (φ u) c +
      ∑ q : SymPair m, (∑ p : SymPair m, w₂ p * coeff2 p.1.1 p.1.2 q) •
        partialDeriv2 g (φ u) q.1.1 q.1.2 = 0 := by
    rw [← hsplit]
    simp_rw [partialDeriv1_comp (hg.1.differentiableAt two_ne_zero)
      (hφ.differentiableAt two_ne_zero), h2_rewrite]
    simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_comm]
    · symm
      calc
        ∑ p : SymPair m, w₂ p •
            (∑ c : Fin m, H c p.1.1 p.1.2 • partialDeriv1 g (φ u) c +
             ∑ q : SymPair m, coeff2 p.1.1 p.1.2 q • partialDeriv2 g (φ u) q.1.1 q.1.2)
          = ∑ p : SymPair m,
              (∑ c : Fin m, (H c p.1.1 p.1.2 * w₂ p) • partialDeriv1 g (φ u) c +
               ∑ q : SymPair m, (w₂ p * coeff2 p.1.1 p.1.2 q) •
                 partialDeriv2 g (φ u) q.1.1 q.1.2) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [smul_add, Finset.smul_sum, Finset.smul_sum]
              simp only [smul_smul, mul_comm (w₂ p)]
        _ = ∑ c : Fin m, (∑ p : SymPair m, H c p.1.1 p.1.2 * w₂ p) • partialDeriv1 g (φ u) c +
              ∑ q : SymPair m, (∑ p : SymPair m, w₂ p * coeff2 p.1.1 p.1.2 q) •
                partialDeriv2 g (φ u) q.1.1 q.1.2 := by
              rw [Finset.sum_add_distrib]
              congr 1 <;> rw [Finset.sum_comm] <;>
                refine Finset.sum_congr rfl fun _ _ => (Finset.sum_smul).symm
  let w_pull : OscIndex m → ℝ
    | Sum.inl c => ∑ α : Fin m, J c α * w₁ α + ∑ p : SymPair m, H c p.1.1 p.1.2 * w₂ p
    | Sum.inr q => ∑ p : SymPair m, w₂ p * coeff2 p.1.1 p.1.2 q
  have hpull_sum : ∑ k : OscIndex m, w_pull k • osculatingFamily g (φ u) k = 0 := by
    simpa [Fintype.sum_sum_type, w_pull] using hcomb
  have hpull_zero := Fintype.linearIndependent_iff.mp hg.2 w_pull hpull_sum
  let W₂ : Matrix (Fin m) (Fin m) ℝ := fun α β =>
    if h : α = β then w₂ ⟨(α, α), le_rfl⟩
    else if hlt : α ≤ β then (1 / 2 : ℝ) * w₂ ⟨(α, β), hlt⟩
    else (1 / 2 : ℝ) * w₂ ⟨(β, α), le_of_not_ge hlt⟩
  have hW₂_symm : ∀ α β, W₂ β α = W₂ α β := by
    intro α β
    by_cases h1 : α = β
    · subst h1; rfl
    · have h1' : β ≠ α := fun h => h1 h.symm
      by_cases h2 : α ≤ β
      · have h2' : ¬ β ≤ α := fun h => h1 (le_antisymm h2 h)
        simp [W₂, h1, h1', h2, h2']
      · have h2' : β ≤ α := le_of_not_ge h2
        simp [W₂, h1, h1', h2, h2']
  have hquad : ∀ c d : Fin m,
      (J * W₂ * Jᵀ) c d =
        ∑ p : SymPair m,
          w₂ p * (if p.1.1 = p.1.2 then J c p.1.1 * J d p.1.2
            else (1 / 2 : ℝ) * (J c p.1.1 * J d p.1.2 + J c p.1.2 * J d p.1.1)) := by
    intro c d
    have hmul : (J * W₂ * Jᵀ) c d =
        ∑ α : Fin m, ∑ β : Fin m, (W₂ α β * (J c α * J d β)) • (1 : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul, mul_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hmul, sum_symm_eq_sum_symPair (fun α β => W₂ α β * (J c α * J d β))
      (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨⟨α, β⟩, hαβ⟩
    simp only [smul_eq_mul, mul_one]
    split_ifs with heq
    · subst heq; simp [W₂]
    · have h1 : W₂ α β = (1 / 2 : ℝ) * w₂ ⟨(α, β), hαβ⟩ := by simp [W₂, heq, hαβ]
      have h2 : W₂ β α = (1 / 2 : ℝ) * w₂ ⟨(α, β), hαβ⟩ := by rw [hW₂_symm, h1]
      rw [h1, h2]; ring
  have hJWJ_le : ∀ {c d : Fin m}, c ≤ d → (J * W₂ * Jᵀ) c d = 0 := by
    intro c d hle
    have hq := hpull_zero (Sum.inr ⟨(c, d), hle⟩)
    by_cases hcd : c = d
    · subst hcd
      simp only [w_pull, coeff2, ↓reduceIte] at hq
      rw [hquad c c]
      convert hq using 2 with p
      split_ifs with hp
      · rfl
      · ring
    · simp only [w_pull, coeff2, hcd, ↓reduceIte] at hq
      have h2q : 2 * (J * W₂ * Jᵀ) c d = 0 := by
        rw [hquad c d, Finset.mul_sum]
        convert hq using 2 with p
        split_ifs with hp
        · rw [hp]; ring
        · ring
      linarith
  have hJWJ_zero : J * W₂ * Jᵀ = 0 := by
    ext c d
    simp only [Matrix.zero_apply]
    by_cases hle : c ≤ d
    · exact hJWJ_le hle
    · have hsym : (J * W₂ * Jᵀ) c d = (J * W₂ * Jᵀ) d c := by
        rw [hquad c d, hquad d c]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rw [hp]; ring
        · ring
      rw [hsym]
      exact hJWJ_le (le_of_not_ge hle)
  have hW₂_zero : W₂ = 0 := by
    have h1 : W₂ * Jᵀ = 0 :=
      hJ_unit.mul_left_cancel (by rw [← Matrix.mul_assoc, hJWJ_zero, mul_zero])
    exact hJt_unit.mul_right_cancel (by rw [h1, zero_mul])
  have hw₂_zero : ∀ p : SymPair m, w₂ p = 0 := by
    rintro ⟨⟨α, β⟩, hαβ⟩
    have h := congrFun (congrFun hW₂_zero α) β
    simp only [Matrix.zero_apply, W₂] at h
    split_ifs at h with heq
    · subst heq
      exact h
    · linarith
  have hJw₁ : J *ᵥ w₁ = 0 := by
    ext c
    have hc := hpull_zero (Sum.inl c)
    simp only [w_pull, hw₂_zero, mul_zero, Finset.sum_const_zero, add_zero] at hc
    simpa [Matrix.mulVec, dotProduct] using hc
  have hw₁_zero : w₁ = 0 := by
    apply hinj
    rw [← hJ_mulVec w₁, hJw₁, map_zero]
  rintro (α | p)
  · exact congrFun hw₁_zero α
  · exact hw₂_zero p

end AffineAndChainRule

section Manifold

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Osculating freeness of a map `f : M → ℝ^q` at a point `p : M`, expressed in the preferred
extended chart at `p`. -/
def IsFreeAt {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → (Fin q → ℝ)) (p : M) : Prop :=
  IsFreeAtEuclidean (writtenInExtChartAt I 𝓘(ℝ, Fin q → ℝ) p f) (extChartAt I p p)

/-- Global osculating freeness of a `C^2` map `f : M → ℝ^q`. -/
def IsFreeMap {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → (Fin q → ℝ)) : Prop :=
  ContMDiff I 𝓘(ℝ, Fin q → ℝ) 2 f ∧ ∀ p : M, IsFreeAt I f p

/-- Pointwise osculating freeness for maps into `EuclideanSpace ℝ (Fin q)`. -/
def IsFreeAtEuclideanSpace {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → EuclideanSpace ℝ (Fin q)) (p : M) : Prop :=
  IsFreeAt I ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f) p

/-- Global osculating freeness for `C^2` maps into `EuclideanSpace ℝ (Fin q)`. -/
def IsFreeMapEuclideanSpace {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → EuclideanSpace ℝ (Fin q)) : Prop :=
  IsFreeMap I ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f)

/-- Pointwise osculating freeness on a manifold is invariant under invertible affine
transformations of the target `ℝ^q`. -/
theorem IsFreeAt_affine_iff {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → (Fin q → ℝ)) (p : M)
    (A : Matrix.GeneralLinearGroup (Fin q) ℝ) (b : Fin q → ℝ) :
    IsFreeAt I (fun x => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f x + b) p ↔
      IsFreeAt I f p := by
  have hchart : writtenInExtChartAt I 𝓘(ℝ, Fin q → ℝ) p
      (fun x => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f x + b) =
      fun y => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ
        writtenInExtChartAt I 𝓘(ℝ, Fin q → ℝ) p f y + b := by
    ext y
    simp [writtenInExtChartAt]
  simp only [IsFreeAt, hchart]
  exact IsFreeAtEuclidean_affine_iff _ _ A b

/-- Global osculating freeness on a manifold is invariant under invertible affine
transformations of the target `ℝ^q`. -/
theorem IsFreeMap_affine_iff {m q : ℕ} (I : ModelWithCorners ℝ (Fin m → ℝ) H)
    (f : M → (Fin q → ℝ))
    (A : Matrix.GeneralLinearGroup (Fin q) ℝ) (b : Fin q → ℝ) :
    IsFreeMap I (fun x => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f x + b) ↔
      IsFreeMap I f := by
  let L := glContinuousLinearEquiv A
  have h_inv_eq :
      (fun x => L.symm ((fun z => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f z + b) x - b)) = f := by
    ext x
    simp [L, glContinuousLinearEquiv]
  have hL_mdiff : ContMDiff 𝓘(ℝ, Fin q → ℝ) 𝓘(ℝ, Fin q → ℝ) 2 (fun v => L v + b) :=
    contMDiff_iff_contDiff.mpr (L.contDiff.add contDiff_const)
  have hLinv_mdiff : ContMDiff 𝓘(ℝ, Fin q → ℝ) 𝓘(ℝ, Fin q → ℝ) 2 (fun v => L.symm (v - b)) :=
    contMDiff_iff_contDiff.mpr (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hcmd : ContMDiff I 𝓘(ℝ, Fin q → ℝ) 2
      (fun x => (A : Matrix (Fin q) (Fin q) ℝ) *ᵥ f x + b) ↔
      ContMDiff I 𝓘(ℝ, Fin q → ℝ) 2 f := by
    refine ⟨fun h => ?_, fun h => hL_mdiff.comp h⟩
    rw [← h_inv_eq]
    exact hLinv_mdiff.comp h
  exact and_congr hcmd (forall_congr' fun p => IsFreeAt_affine_iff I f p A b)

/-- Pointwise osculating freeness is invariant under precomposition with a `C^2`
diffeomorphism. -/
theorem IsFreeAt.comp_diffeomorph {m q : ℕ}
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (Fin m → ℝ) H'} [I'.Boundaryless]
    {I : ModelWithCorners ℝ (Fin m → ℝ) H}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (Φ : M' ≃ₘ^2⟮I', I⟯ M) {f : M → (Fin q → ℝ)} {p' : M'}
    (hf : IsFreeAt I f (Φ p')) :
    IsFreeAt I' (f ∘ Φ) p' := by
  let u' := extChartAt I' p' p'
  let φ := writtenInExtChartAt I' I p' Φ
  let g := writtenInExtChartAt I 𝓘(ℝ, Fin q → ℝ) (Φ p') f
  have hφ_u' : φ u' = extChartAt I (Φ p') (Φ p') := by
    simp [φ, u', writtenInExtChartAt]
  have hgerm : (g ∘ φ) =ᶠ[𝓝 u'] writtenInExtChartAt I' 𝓘(ℝ, Fin q → ℝ) p' (f ∘ Φ) := by
    have hcont : ContinuousAt (fun y => Φ ((extChartAt I' p').symm y)) u' :=
      Φ.continuous.continuousAt.comp (continuousAt_extChartAt_symm p')
    have hmem : Φ ((extChartAt I' p').symm u') ∈ (extChartAt I (Φ p')).source := by
      simp [u']
    filter_upwards [hcont.eventually ((isOpen_extChartAt_source (Φ p')).mem_nhds hmem)] with y hy
    simp only [g, φ, writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id]
    exact congrArg f ((extChartAt I (Φ p')).left_inv hy)
  have hφ_cd : ContDiffAt ℝ 2 φ u' := by
    have h := (contMDiffAt_iff.mp (Φ.contMDiff.contMDiffAt (x := p'))).2
    simpa [φ, u', I'.range_eq_univ, contDiffWithinAt_univ] using h
  have hφ_inj : Function.Injective (fderiv ℝ φ u') := by
    have hmd : MDifferentiableAt I' I Φ p' := Φ.mdifferentiable (by decide) p'
    have hfd : fderiv ℝ φ u' = mfderiv I' I Φ p' := by
      rw [hmd.mfderiv_abuse, I'.range_eq_univ, fderivWithin_univ]
    rw [hfd]
    have hcoe := Φ.mfderivToContinuousLinearEquiv_coe (by decide) (x := p')
    rw [← hcoe]
    exact (Φ.mfderivToContinuousLinearEquiv (by decide) p').injective
  have hg' : IsFreeAtEuclidean g (φ u') := by
    simpa [IsFreeAt, g, hφ_u'] using hf
  exact (hg'.comp hφ_cd hφ_inj).congr_nhds hgerm

/-- Global osculating freeness is invariant under precomposition with a `C^2`
diffeomorphism between boundaryless manifolds. -/
theorem IsFreeMap_comp_diffeomorph_iff {m q : ℕ}
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (Fin m → ℝ) H'} [I'.Boundaryless]
    {I : ModelWithCorners ℝ (Fin m → ℝ) H} [I.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (Φ : M' ≃ₘ^2⟮I', I⟯ M) (f : M → (Fin q → ℝ)) :
    IsFreeMap I' (f ∘ Φ) ↔ IsFreeMap I f := by
  constructor
  · rintro ⟨hcmd, hfree⟩
    have heq : (f ∘ Φ) ∘ Φ.symm = f := by
      ext p
      simp
    rw [← heq]
    refine ⟨hcmd.comp Φ.symm.contMDiff, fun p => ?_⟩
    exact (hfree (Φ.symm p)).comp_diffeomorph Φ.symm
  · rintro ⟨hcmd, hfree⟩
    exact ⟨hcmd.comp Φ.contMDiff, fun p' => (hfree (Φ p')).comp_diffeomorph Φ⟩

/-- Every osculatingly free map on a boundaryless `C^2` manifold is a `C^2` immersion. -/
theorem IsFreeMap.isImmersion {m q : ℕ}
    {I : ModelWithCorners ℝ (Fin m → ℝ) H} [I.Boundaryless] [IsManifold I 2 M]
    {f : M → (Fin q → ℝ)} (hf : IsFreeMap I f) :
    Manifold.IsImmersion I 𝓘(ℝ, Fin q → ℝ) 2 f := by
  refine hf.1.isImmersion_of_injective_mfderiv (by decide) fun p => ?_
  have hmd : MDifferentiableAt I 𝓘(ℝ, Fin q → ℝ) f p :=
    hf.1.mdifferentiableAt (by decide)
  rw [hmd.mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
  exact (hf.2 p).injective_fderiv

/-- Every osculatingly free map into `EuclideanSpace ℝ (Fin q)` on a boundaryless `C^2`
manifold is a `C^2` immersion. -/
theorem IsFreeMapEuclideanSpace.isImmersion {m q : ℕ}
    {I : ModelWithCorners ℝ (Fin m → ℝ) H} [I.Boundaryless] [IsManifold I 2 M]
    {f : M → EuclideanSpace ℝ (Fin q)} (hf : IsFreeMapEuclideanSpace I f) :
    Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) 2 f := by
  let e : EuclideanSpace ℝ (Fin q) ≃L[ℝ] (Fin q → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toContinuousLinearEquiv
  have hcmd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) 2 f := by
    have heq : e.symm ∘ ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f) = f := by
      ext x i
      rfl
    rw [← heq]
    exact (contMDiff_iff_contDiff.mpr e.symm.contDiff).comp hf.1
  refine hcmd.isImmersion_of_injective_mfderiv (by decide) fun p => ?_
  have himm : Manifold.IsImmersion I 𝓘(ℝ, Fin q → ℝ) 2 ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f) :=
    IsFreeMap.isImmersion hf
  have hinj_comp := himm.mfderiv_injective (by decide) p
  have heval : ∀ v : TangentSpace I p,
      mfderiv I 𝓘(ℝ, Fin q → ℝ) ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f) p v =
      e (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) f p v) := by
    intro v
    have hfn : ((WithLp.equiv 2 (Fin q → ℝ)) ∘ f) = e.toContinuousLinearMap ∘ f := rfl
    rw [hfn, mfderiv_comp p e.toContinuousLinearMap.differentiableAt.mdifferentiableAt
      (hcmd.mdifferentiableAt (by decide)), e.toContinuousLinearMap.mfderiv_eq]
    rfl
  intro u v huv
  apply hinj_comp
  exact (heval u).trans ((congrArg e huv).trans (heval v).symm)

end Manifold

end Papers.arxiv_2609_24777
