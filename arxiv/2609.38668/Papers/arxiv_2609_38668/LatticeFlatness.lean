module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Form
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Exact Lattice Preservation Forces Flatness (`arXiv:2609.38668v1`)

Formalizes Appendix D.3, Proposition D.2 (`\label{prop:flat}`) of Andrea Rondelli, *"Z-Sigil: A
Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`): if a smooth real vector bundle carries a smoothly locally framed full-rank
lattice in every fibre and a smooth connection's parallel transport along every sufficiently short
smooth path preserves these lattices, then the connection has zero curvature.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* `frameLattice`, `frameLattice_def`, `mem_frameLattice_frame`, `mem_frameLattice_iff`,
  `HasLocalLatticeFrame`, `hasLocalLatticeFrame_def`, `hasLocalLatticeFrame_iff`:
  fibrewise lattice spanned by a local frame, integer-coordinate characterization, and smooth
  local lattice-frame covering predicate.
* `frameTransportGen`, `frameTransportGen_def`, `frameTransportGen_apply`,
  `frameTransportGen_apply_connectionForm`, `continuous_frameTransportGen`,
  `frameParallelTransport`, `frameParallelTransport_def`, `frameParallelTransport_apply`,
  `coeff_frameParallelTransport`, `frameParallelTransport_self`, `frameParallelTransport_comp`,
  `frameParallelTransportEquiv`, `hasDerivAt_coeff_frameParallelTransport`,
  `IsParallelAlongFrame`, `eq_frameParallelTransport_of_isParallelAlongFrame`,
  `eq_frameParallelTransport_of_cov_eq_zero`, `frameParallelTransport_congr_frame`:
  linear-ODE parallel transport in a local frame, cocycle/invertibility, uniqueness, agreement
  with ambient parallel sections, and frame-independence.
* `frameParallelTransport_frame_eq_of_lattice_preserving`,
  `cov_frame_eq_zero_of_lattice_preserving`, `connectionForm_eq_zero_of_lattice_preserving`,
  `curvatureOperator_eq_zero_of_lattice_preserving`,
  `curvatureTensor_eq_zero_of_local_lattice_preserving`, `PreservesFibreLattice`,
  `curvatureTensor_eq_zero_of_lattice_preserving`, `curvatureForm_eq_zero_of_lattice_preserving`:
  local and global flatness theorems (`\label{prop:flat}`).
* `stdPlaneFrame`, `stdPlaneFrame_def`, `stdPlaneFrame_apply`, `stdPlaneLattice`,
  `stdPlaneLattice_def`, `hasLocalLatticeFrame_trivial_fin2`,
  `preservesFibreLattice_trivial_fin2`, `curvatureForm_trivial_fin2_eq_zero`:
  non-vacuity witness on the trivial rank-2 bundle over `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Appendix D.3, Proposition D.2 (`\label{prop:flat}`, lines 1435–1440):
  `HasLocalLatticeFrame`, `PreservesFibreLattice`,
  `frameParallelTransport_frame_eq_of_lattice_preserving`,
  `cov_frame_eq_zero_of_lattice_preserving`, `connectionForm_eq_zero_of_lattice_preserving`,
  `curvatureOperator_eq_zero_of_lattice_preserving`,
  `curvatureTensor_eq_zero_of_lattice_preserving`, `curvatureForm_eq_zero_of_lattice_preserving`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38668

open Bundle CovariantDerivative FiberBundle Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

private lemma hasDerivAt_pi_iff {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun τ ↦ f τ i) (f' i) t := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext r; simp
  rw [hpi, hasFDerivAt_pi]
  simp only [← hasDerivAt_iff_hasFDerivAt]

/-! ### 1. Fibrewise lattices and local lattice frames -/

section FrameLatticeBasic

variable {M : Type*} {V : M → Type*} [∀ x, AddCommGroup (V x)]

/-- The `ℤ`-lattice in the fibre `V x` generated by the values of a local frame `s` at `x`. -/
def frameLattice {ι : Type*} (s : ι → Π x : M, V x) (x : M) : Submodule ℤ (V x) :=
  Submodule.span ℤ (Set.range (fun j ↦ s j x))

/-- Definitional unfolding of `frameLattice`. -/
theorem frameLattice_def {ι : Type*} (s : ι → Π x : M, V x) (x : M) :
    frameLattice s x = Submodule.span ℤ (Set.range (fun j ↦ s j x)) := (rfl)

/-- Each frame vector `s j x` lies in the fibre lattice `frameLattice s x`. -/
theorem mem_frameLattice_frame {ι : Type*} (s : ι → Π x : M, V x) (x : M) (j : ι) :
    s j x ∈ frameLattice s x :=
  Submodule.subset_span ⟨j, rfl⟩

end FrameLatticeBasic

section FibreLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

private lemma coeff_apply_frame {n : ℕ∞ω} {ι : Type*} [DecidableEq ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u)
    {x : M} (hx : x ∈ u) (j l : ι) :
    hs.coeff l x (s j x) = if j = l then 1 else 0 := by
  rw [IsLocalFrameOn.coeff, dite_eq_left hx, Module.Basis.coord_apply, ← hs.toBasisAt_coe hx j,
    Module.Basis.repr_self_apply]

private lemma eq_sum_coeff_smul_vec {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u) {x : M} (hx : x ∈ u)
    (v : V x) : v = ∑ l : ι, hs.coeff l x v • s l x := by
  simpa only [IsLocalFrameOn.coeff, dite_eq_left hx, Module.Basis.coord_apply,
    hs.toBasisAt_coe hx] using ((hs.toBasisAt hx).sum_repr v).symm

/-- Over the frame domain `u`, a fibre vector belongs to `frameLattice s x` if and only if all of
its frame coordinates are integers. -/
theorem mem_frameLattice_iff {n : ℕ∞ω} {ι : Type*} [Finite ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u)
    {x : M} (hx : x ∈ u) (v : V x) :
    v ∈ frameLattice s x ↔ ∀ l : ι, ∃ k : ℤ, hs.coeff l x v = k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hv l
    rw [frameLattice_def, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c l, ?_⟩
    simp only [map_sum, ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul,
      coeff_apply_frame hs hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · intro hcoord
    choose k hk using hcoord
    rw [eq_sum_coeff_smul_vec hs hx v]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [hk l, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ (k l) (mem_frameLattice_frame s x l)

variable (I F V) in
/-- A fibrewise family of `ℤ`-submodules `Λ` is smoothly locally framed when every point `x : M`
admits an open neighborhood `u` and a smooth local frame `s` on `u` whose `ℤ`-span equals `Λ` on
`u`. -/
def HasLocalLatticeFrame (Λ : ∀ x : M, Submodule ℤ (V x)) : Prop :=
  ∀ x : M, ∃ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y),
    IsOpen u ∧ x ∈ u ∧ IsLocalFrameOn I F ∞ s u ∧ ∀ y ∈ u, Λ y = frameLattice s y

/-- Definitional unfolding of `HasLocalLatticeFrame`. -/
theorem hasLocalLatticeFrame_def (Λ : ∀ x : M, Submodule ℤ (V x)) :
    HasLocalLatticeFrame I F V Λ =
      (∀ x : M, ∃ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y),
        IsOpen u ∧ x ∈ u ∧ IsLocalFrameOn I F ∞ s u ∧ ∀ y ∈ u, Λ y = frameLattice s y) := (rfl)

@[simp]
theorem hasLocalLatticeFrame_iff {Λ : ∀ x : M, Submodule ℤ (V x)} :
    HasLocalLatticeFrame I F V Λ ↔
      ∀ x : M, ∃ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y),
        IsOpen u ∧ x ∈ u ∧ IsLocalFrameOn I F ∞ s u ∧ ∀ y ∈ u, Λ y = frameLattice s y :=
  Iff.rfl

end FibreLattice

/-! ### 2. Parallel transport along `C^1` curves in a local frame -/

section FrameParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

section FrameTransportCore

variable {n : ℕ∞ω} {ι : Type*} [Fintype ι] {s : ι → Π x : M, V x} {u : Set M}
  (hs : IsLocalFrameOn I F n s u) (cov : CovariantDerivative I F V)

/-- The linear ODE generator `A(t)` for parallel transport in a local frame `s` along `γ`,
acting on coordinate vectors by `(A(t) c)_l = - ∑ m, c_m * (∇_{γ'(t)} s_m)^l`. -/
def frameTransportGen (γ : ℝ → M) (t : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c l ↦
        - ∑ m : ι, c m * hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))
      map_add' := fun c₁ c₂ ↦ by
        ext l; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]
      map_smul' := fun r c ↦ by
        ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum, mul_neg] }

/-- Definitional unfolding of `frameTransportGen`. -/
theorem frameTransportGen_def (γ : ℝ → M) (t : ℝ) (c : ι → ℝ) :
    frameTransportGen hs cov γ t c =
      fun l ↦ - ∑ m : ι, c m * hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t)) := (rfl)

@[simp]
theorem frameTransportGen_apply (γ : ℝ → M) (t : ℝ) (c : ι → ℝ) (l : ι) :
    frameTransportGen hs cov γ t c l =
      - ∑ m : ι, c m * hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t)) := (rfl)

/-- Parallel transport from `γ s₀` to `γ t` along `γ` in a local frame `s`, defined by evolving
the frame coordinates via `Dynamics.linearODEEvol`. -/
def frameParallelTransport (γ : ℝ → M) (t s₀ : ℝ) : V (γ s₀) →ₗ[ℝ] V (γ t) where
  toFun v :=
    ∑ l : ι,
      (Dynamics.linearODEEvol (frameTransportGen hs cov γ) t s₀
        (fun m ↦ hs.coeff m (γ s₀) v) l) • s l (γ t)
  map_add' v₁ v₂ := by
    have hpi : (fun m ↦ hs.coeff m (γ s₀) (v₁ + v₂)) =
        (fun m ↦ hs.coeff m (γ s₀) v₁) + (fun m ↦ hs.coeff m (γ s₀) v₂) :=
      funext fun m ↦ map_add (hs.coeff m (γ s₀)) v₁ v₂
    rw [hpi, map_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    have hpi : (fun m ↦ hs.coeff m (γ s₀) (r • v)) = r • (fun m ↦ hs.coeff m (γ s₀) v) :=
      funext fun m ↦ map_smul (hs.coeff m (γ s₀)) r v
    rw [hpi, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

/-- Definitional unfolding of `frameParallelTransport`. -/
theorem frameParallelTransport_def (γ : ℝ → M) (t s₀ : ℝ) :
    (frameParallelTransport hs cov γ t s₀ : V (γ s₀) → V (γ t)) = fun v ↦
      ∑ l : ι,
        (Dynamics.linearODEEvol (frameTransportGen hs cov γ) t s₀
          (fun m ↦ hs.coeff m (γ s₀) v) l) • s l (γ t) := (rfl)

@[simp]
theorem frameParallelTransport_apply (γ : ℝ → M) (t s₀ : ℝ) (v : V (γ s₀)) :
    frameParallelTransport hs cov γ t s₀ v =
      ∑ l : ι,
        (Dynamics.linearODEEvol (frameTransportGen hs cov γ) t s₀
          (fun m ↦ hs.coeff m (γ s₀) v) l) • s l (γ t) := (rfl)

/-- Frame coordinates of `frameParallelTransport hs cov γ t s₀ v` are given by applying
`Dynamics.linearODEEvol` to the initial frame coordinates of `v`. -/
theorem coeff_frameParallelTransport {γ : ℝ → M} {t : ℝ} (hγt : γ t ∈ u)
    (s₀ : ℝ) (v : V (γ s₀)) (l : ι) :
    hs.coeff l (γ t) (frameParallelTransport hs cov γ t s₀ v) =
      Dynamics.linearODEEvol (frameTransportGen hs cov γ) t s₀
        (fun m ↦ hs.coeff m (γ s₀) v) l := by
  classical
  simp only [frameParallelTransport_apply, map_sum, map_smul, smul_eq_mul,
    coeff_apply_frame hs hγt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Parallel transport from `s₀` to `s₀` is the identity linear map. -/
theorem frameParallelTransport_self {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) {s₀ : ℝ} (hγs : γ s₀ ∈ u) :
    frameParallelTransport hs cov γ s₀ s₀ = LinearMap.id := by
  ext v
  simp only [frameParallelTransport_apply, (Dynamics.isLinearODEEvol_linearODEEvol hA).diag s₀,
    ContinuousLinearMap.id_apply, LinearMap.id_apply]
  exact (eq_sum_coeff_smul_vec hs hγs v).symm

/-- Cocycle law for parallel transport along `γ`. -/
theorem frameParallelTransport_comp {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u) (t r s₀ : ℝ) :
    (frameParallelTransport hs cov γ t r).comp (frameParallelTransport hs cov γ r s₀) =
      frameParallelTransport hs cov γ t s₀ := by
  ext v
  rw [LinearMap.comp_apply]
  set w := frameParallelTransport hs cov γ r s₀ v
  rw [frameParallelTransport_apply, frameParallelTransport_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hc : (fun m ↦ hs.coeff m (γ r) w) =
      Dynamics.linearODEEvol (frameTransportGen hs cov γ) r s₀
        (fun m ↦ hs.coeff m (γ s₀) v) :=
    funext fun m ↦ coeff_frameParallelTransport hs cov (hγu r) s₀ v m
  rw [hc, (Dynamics.isLinearODEEvol_linearODEEvol hA).comp_apply hA t r s₀]

/-- Parallel transport from `γ s₀` to `γ t` as an invertible linear equivalence with inverse given
by transport from `t` back to `s₀`. -/
def frameParallelTransportEquiv {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u) (t s₀ : ℝ) :
    V (γ s₀) ≃ₗ[ℝ] V (γ t) :=
  LinearEquiv.ofLinearMap (frameParallelTransport hs cov γ t s₀)
    (frameParallelTransport hs cov γ s₀ t)
    ((frameParallelTransport_comp hs cov hA hγu t s₀ t).trans
      (frameParallelTransport_self hs cov hA (hγu t)))
    ((frameParallelTransport_comp hs cov hA hγu s₀ t s₀).trans
      (frameParallelTransport_self hs cov hA (hγu s₀)))

@[simp]
theorem frameParallelTransportEquiv_apply {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u)
    (t s₀ : ℝ) (v : V (γ s₀)) :
    frameParallelTransportEquiv hs cov hA hγu t s₀ v =
      frameParallelTransport hs cov γ t s₀ v := (rfl)

@[simp]
theorem frameParallelTransportEquiv_symm_apply {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u)
    (t s₀ : ℝ) (w : V (γ t)) :
    (frameParallelTransportEquiv hs cov hA hγu t s₀).symm w =
      frameParallelTransport hs cov γ s₀ t w := (rfl)

/-- The frame coordinates of `t ↦ frameParallelTransport hs cov γ t s₀ v` satisfy the exact
parallel-transport ODE `c'_l(t) = - ∑ m, c_m(t) * (∇_{γ'(t)} s_m)^l`. -/
theorem hasDerivAt_coeff_frameParallelTransport {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u)
    (s₀ : ℝ) (v : V (γ s₀)) (t : ℝ) (l : ι) :
    HasDerivAt (fun τ ↦ hs.coeff l (γ τ) (frameParallelTransport hs cov γ τ s₀ v))
      (- ∑ m : ι, hs.coeff m (γ t) (frameParallelTransport hs cov γ t s₀ v) *
        hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) t := by
  set c₀ : ι → ℝ := fun m ↦ hs.coeff m (γ s₀) v
  rw [show (fun τ ↦ hs.coeff l (γ τ) (frameParallelTransport hs cov γ τ s₀ v)) =
    fun τ ↦ Dynamics.linearODEEvol (frameTransportGen hs cov γ) τ s₀ c₀ l from
    funext fun τ ↦ coeff_frameParallelTransport hs cov (hγu τ) s₀ v l]
  have hd : HasDerivAt (fun τ ↦ Dynamics.linearODEEvol (frameTransportGen hs cov γ) τ s₀ c₀)
      (frameTransportGen hs cov γ t
        (Dynamics.linearODEEvol (frameTransportGen hs cov γ) t s₀ c₀)) t := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst t s₀).clm_apply
        (hasDerivAt_const t c₀)
  refine (hasDerivAt_pi_iff.mp hd l).congr_deriv ?_
  rw [frameTransportGen_apply]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [coeff_frameParallelTransport hs cov (hγu t) s₀ v m]

/-- A section `w` along `γ` is parallel in the local frame `s` when its frame coordinates solve
the parallel-transport ODE `c'_l(t) = - ∑ m, c_m(t) * (∇_{γ'(t)} s_m)^l`. -/
def IsParallelAlongFrame (γ : ℝ → M) (w : ∀ t : ℝ, V (γ t)) : Prop :=
  ∀ t : ℝ, ∀ l : ι,
    HasDerivAt (fun τ ↦ hs.coeff l (γ τ) (w τ))
      (- ∑ m : ι, hs.coeff m (γ t) (w t) *
        hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) t

/-- Definitional unfolding of `IsParallelAlongFrame`. -/
theorem isParallelAlongFrame_def (γ : ℝ → M) (w : ∀ t : ℝ, V (γ t)) :
    IsParallelAlongFrame hs cov γ w =
      (∀ t : ℝ, ∀ l : ι,
        HasDerivAt (fun τ ↦ hs.coeff l (γ τ) (w τ))
          (- ∑ m : ι, hs.coeff m (γ t) (w t) *
            hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) t) := (rfl)

@[simp]
theorem isParallelAlongFrame_iff {γ : ℝ → M} {w : ∀ t : ℝ, V (γ t)} :
    IsParallelAlongFrame hs cov γ w ↔
      ∀ t : ℝ, ∀ l : ι,
        HasDerivAt (fun τ ↦ hs.coeff l (γ τ) (w τ))
          (- ∑ m : ι, hs.coeff m (γ t) (w t) *
            hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) t := Iff.rfl

/-- Uniqueness of parallel transport: any section `w` along `γ` satisfying `IsParallelAlongFrame`
agrees everywhere with `frameParallelTransport hs cov γ t s₀ (w s₀)`. -/
theorem eq_frameParallelTransport_of_isParallelAlongFrame {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u)
    {w : ∀ t : ℝ, V (γ t)} (hw : IsParallelAlongFrame hs cov γ w) (s₀ t : ℝ) :
    w t = frameParallelTransport hs cov γ t s₀ (w s₀) := by
  let c₁ : ℝ → ι → ℝ := fun τ l ↦ hs.coeff l (γ τ) (w τ)
  let c₂ : ℝ → ι → ℝ := fun τ l ↦
    hs.coeff l (γ τ) (frameParallelTransport hs cov γ τ s₀ (w s₀))
  have hc₁ : ∀ τ, HasDerivAt c₁ (frameTransportGen hs cov γ τ (c₁ τ)) τ := fun τ ↦
    hasDerivAt_pi_iff.mpr fun l ↦ hw τ l
  have hc₂ : ∀ τ, HasDerivAt c₂ (frameTransportGen hs cov γ τ (c₂ τ)) τ := fun τ ↦
    hasDerivAt_pi_iff.mpr fun l ↦
      hasDerivAt_coeff_frameParallelTransport hs cov hA hγu s₀ (w s₀) τ l
  have hinit : c₁ s₀ = c₂ s₀ := by
    ext l; simp only [c₁, c₂, frameParallelTransport_self hs cov hA (hγu s₀), LinearMap.id_apply]
  have heq : c₁ = c₂ := hA.eq_of_hasDerivAt_clm_apply hc₁ hc₂ hinit
  rw [eq_sum_coeff_smul_vec hs (hγu t) (w t),
    eq_sum_coeff_smul_vec hs (hγu t) (frameParallelTransport hs cov γ t s₀ (w s₀))]
  exact Finset.sum_congr rfl fun l _ ↦ by
    have hlt := congrFun (congrFun heq t) l
    simp only [c₁, c₂] at hlt
    rw [hlt]

end FrameTransportCore

/-- For a `C^2` local frame, `frameTransportGen` is given directly by the negative connection
one-form `hs.connectionForm cov` evaluated on `curveVelocity I γ t`. -/
theorem frameTransportGen_apply_connectionForm [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {s : ι → Π x : M, V x} {u : Set M}
    (hs : IsLocalFrameOn I F 2 s u) (cov : CovariantDerivative I F V)
    (γ : ℝ → M) (t : ℝ) (c : ι → ℝ) (l : ι) :
    frameTransportGen hs cov γ t c l =
      - ∑ m : ι, c m * hs.connectionForm cov m l (γ t) ![curveVelocity I γ t] := by
  simp only [frameTransportGen_apply, IsLocalFrameOn.connectionForm_apply, Matrix.cons_val_zero]

/-- Along a `C^1` curve staying in the open frame domain `u`, the parallel-transport generator
`frameTransportGen hs cov γ` is continuous in `t`. -/
theorem continuous_frameTransportGen [IsManifold I 1 M] [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] {k n : ℕ∞ω} (hk : k + 1 ≤ n)
    {ι : Type*} [Fintype ι] {s : ι → Π x : M, V x} {u : Set M}
    (hs : IsLocalFrameOn I F n s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivativeOn F k cov.toFun u]
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hγu : ∀ t, γ t ∈ u) :
    Continuous (frameTransportGen hs cov γ) := by
  classical
  have hvel : Continuous (fun t : ℝ ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) := by
    simpa only [← curveVelocityLift_apply] using hγ.continuous_curveVelocityLift
  have hcoeff_cont (m l : ι) :
      Continuous (fun t ↦ hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) := by
    have hcov_γ : Continuous
        (fun t : ℝ ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun x ↦ TangentSpace I x →L[ℝ] V x)
          (γ t) (cov (s m) (γ t))) :=
      (ContMDiffCovariantDerivativeOn.contMDiff ((hs.contMDiffOn m).of_le hk)).continuousOn
        |>.comp_continuous hγ.continuous hγu
    exact (hs.continuousOn_coeff_totalSpace hu l).comp_continuous
      (hcov_γ.clm_bundle_apply hvel) fun t ↦ hγu t
  have hexp : frameTransportGen hs cov γ =
      fun t ↦ - ∑ m : ι, ∑ l : ι,
        (hs.coeff l (γ t) (cov (s m) (γ t) (curveVelocity I γ t))) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) m).smulRight
            (Pi.single l (1 : ℝ))) := by
    funext t; ext c l
    simp only [frameTransportGen_apply, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [hexp]
  fun_prop

/-- Any `C^1` section `σ` on `u` that is covariant-constant along a `C^1` curve `γ` agrees along
`γ` with `frameParallelTransport`. -/
theorem eq_frameParallelTransport_of_cov_eq_zero [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hA : Continuous (frameTransportGen hs cov γ))
    (hγu : ∀ r, γ r ∈ u) {σ : Π x : M, V x} (hσ : CMDiff[u] 1 (T% σ))
    (hpar : ∀ t : ℝ, cov σ (γ t) (curveVelocity I γ t) = 0) (s₀ t : ℝ) :
    σ (γ t) = frameParallelTransport hs cov γ t s₀ (σ (γ s₀)) := by
  classical
  refine eq_frameParallelTransport_of_isParallelAlongFrame hs cov hA hγu
    (w := fun r ↦ σ (γ r)) ?_ s₀ t
  intro r l
  have hcm (k : ι) : MDiffAt (fun y ↦ hs.coeff k y (σ y)) (γ r) :=
    ((hs.contMDiffOn_coeff hu hn hσ k).contMDiffAt
      (hu.mem_nhds (hγu r))).mdifferentiableAt one_ne_zero
  have hd := hasDerivAt_comp_curve (hcm l)
    (hasMFDerivAt_curveVelocity (hγ.mdifferentiable one_ne_zero r))
  have h0 : hs.coeff l (γ r) (cov σ (γ r) (curveVelocity I γ r)) = 0 := by rw [hpar r, map_zero]
  rw [hs.covariantDerivative_eq_sum hn (hu.mem_nhds (hγu r))
    (cov.isCovariantDerivativeOn (s := u)) hcm] at h0
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum,
    map_add, map_smul, smul_eq_mul, coeff_apply_frame hs (hγu r), mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  exact hd.congr_deriv (eq_neg_of_add_eq_zero_right h0)

/-- Frame-independence of parallel transport: any two `C^1` local frames `s` and `s'` on `u`
induce the exact same parallel-transport linear map along any `C^1` curve `γ` staying in `u`. -/
theorem frameParallelTransport_congr_frame [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I] {n n' : ℕ∞ω} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {s : ι → Π x : M, V x} {s' : ι' → Π x : M, V x} {u : Set M}
    (hs : IsLocalFrameOn I F n s u) (hs' : IsLocalFrameOn I F n' s' u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hA : Continuous (frameTransportGen hs cov γ))
    (hA' : Continuous (frameTransportGen hs' cov γ))
    (hγu : ∀ r, γ r ∈ u) (t s₀ : ℝ) :
    frameParallelTransport hs cov γ t s₀ = frameParallelTransport hs' cov γ t s₀ := by
  classical
  ext v; symm
  let w : ∀ r : ℝ, V (γ r) := fun r ↦ frameParallelTransport hs' cov γ r s₀ v
  have hws : w s₀ = v := by
    simp only [w, frameParallelTransport_self hs' cov hA' (hγu s₀), LinearMap.id_apply]
  change w t = frameParallelTransport hs cov γ t s₀ v
  rw [← hws]
  refine eq_frameParallelTransport_of_isParallelAlongFrame hs cov hA hγu (w := w) ?_ s₀ t
  intro r l
  let P : ι' → ι → M → ℝ := fun j k y ↦ hs.coeff k y (s' j y)
  have hP (j : ι') (k : ι) : MDiffAt (P j k) (γ r) :=
    ((hs.contMDiffOn_coeff hu hn ((hs'.contMDiffOn j).of_le hn') k).contMDiffAt
      (hu.mem_nhds (hγu r))).mdifferentiableAt one_ne_zero
  have hcw (τ : ℝ) (k : ι) :
      hs.coeff k (γ τ) (w τ) = ∑ j : ι', hs'.coeff j (γ τ) (w τ) * P j k (γ τ) := by
    conv_lhs => rw [eq_sum_coeff_smul_vec hs' (hγu τ) (w τ)]
    simp only [map_sum, map_smul, smul_eq_mul, P]
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι')) fun j _ ↦
    (hasDerivAt_coeff_frameParallelTransport hs' cov hA' hγu s₀ v r j).mul
      (hasDerivAt_comp_curve (hP j l)
        (hasMFDerivAt_curveVelocity (hγ.mdifferentiable one_ne_zero r)))
  rw [show (fun τ ↦ hs.coeff l (γ τ) (w τ)) =
    fun τ ↦ ∑ j : ι', hs'.coeff j (γ τ) (w τ) * P j l (γ τ) from funext fun τ ↦ hcw τ l]
  refine hd.congr_deriv ?_
  have htr (m : ι') :
      ∑ j : ι', hs'.coeff j (γ r) (cov (s' m) (γ r) (curveVelocity I γ r)) * P j l (γ r) =
        ∑ k : ι, P m k (γ r) * hs.coeff l (γ r) (cov (s k) (γ r) (curveVelocity I γ r)) +
          mvfderiv I (P m l) (γ r) (curveVelocity I γ r) := by
    have h1 : hs.coeff l (γ r) (cov (s' m) (γ r) (curveVelocity I γ r)) =
        ∑ j : ι', hs'.coeff j (γ r) (cov (s' m) (γ r) (curveVelocity I γ r)) * P j l (γ r) := by
      conv_lhs => rw [eq_sum_coeff_smul_vec hs' (hγu r) (cov (s' m) (γ r) (curveVelocity I γ r))]
      simp only [map_sum, map_smul, smul_eq_mul, P]
    rw [← h1, hs.covariantDerivative_eq_sum hn (hu.mem_nhds (hγu r))
      (cov.isCovariantDerivativeOn (s := u)) (hP m)]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_sum,
      map_add, map_smul, smul_eq_mul, coeff_apply_frame hs (hγu r), mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, P]
  have hswap : ∑ j : ι',
      ((- ∑ m : ι', hs'.coeff m (γ r) (w r) *
          hs'.coeff j (γ r) (cov (s' m) (γ r) (curveVelocity I γ r))) * P j l (γ r)) =
      - ∑ m : ι', hs'.coeff m (γ r) (w r) *
          (∑ j : ι',
            hs'.coeff j (γ r) (cov (s' m) (γ r) (curveVelocity I γ r)) * P j l (γ r)) := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib]
  simp only [Function.comp_apply]
  change ∑ j : ι', ((- ∑ m : ι', hs'.coeff m (γ r) (w r) *
        hs'.coeff j (γ r) (cov (s' m) (γ r) (curveVelocity I γ r))) * P j l (γ r)) +
      ∑ j : ι', hs'.coeff j (γ r) (w r) * mvfderiv I (P j l) (γ r) (curveVelocity I γ r) = _
  rw [hswap]
  simp_rw [htr, mul_add, Finset.sum_add_distrib, neg_add, add_assoc]
  rw [neg_add_cancel, add_zero]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcw r k, Finset.sum_mul]

end FrameParallelTransport

/-! ### 3. Exact lattice preservation forces flatness (`\label{prop:flat}`) -/

section Flatness

private lemma eq_at_zero_of_continuousOn_int_range {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn f (Set.Ioo (-ε) ε))
    (hint : ∀ t ∈ Set.Ioo (-ε) ε, ∃ k : ℤ, f t = k) {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) :
    f t = f 0 := by
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := hint 0 ⟨neg_lt_zero.mpr hε, hε⟩
  obtain ⟨k₁, hk₁⟩ := hint t ht
  have hsub : Set.uIcc 0 t ⊆ Set.Ioo (-ε) ε := fun r hr ↦ by
    rcases le_total 0 t with h0t | ht0
    · rw [Set.uIcc_of_le h0t] at hr
      exact ⟨(neg_lt_zero.mpr hε).trans_le hr.1, hr.2.trans_lt ht.2⟩
    · rw [Set.uIcc_of_ge ht0] at hr
      exact ⟨ht.1.trans_le hr.1, hr.2.trans_lt hε⟩
  have hnot (k : ℤ) : (k : ℝ) + 1 / 2 ∉ f '' Set.uIcc 0 t := by
    rintro ⟨r, hr, hfr⟩
    obtain ⟨m, hm⟩ := hint r (hsub hr)
    have : 2 * m = 2 * k + 1 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith [hfr, hm])
    omega
  rcases lt_or_gt_of_ne (show k₀ ≠ k₁ from fun h ↦ hne (by rw [hk₁, hk₀, h])) with hlt | hgt
  · have hle : (k₀ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Int.add_one_le_of_lt hlt
    exact hnot k₀ (intermediate_value_uIcc (hcont.mono hsub)
      (by rw [hk₀, hk₁, Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩))
  · have hle : (k₁ : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_of_lt hgt
    exact hnot k₁ (intermediate_value_uIcc (hcont.mono hsub)
      (by rw [hk₀, hk₁, Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩))

private lemma exists_contMDiff_curve_in_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {u : Set M} (hu : IsOpen u) {x : M} (hx : x ∈ u) (v : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ (∀ t : ℝ, γ t ∈ u) ∧
      γ 0 = x ∧ curveVelocity I γ 0 = v := by
  let c := extChartAt I x
  let v' : E := v
  have hc_at : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (c x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (extChartAt_target_mem_nhds x)
      (hc_at.continuousAt.preimage_mem_nhds
        (by simpa only [c, extChartAt_to_inv] using hu.mem_nhds hx))
  let a : ℝ := r / (2 * (‖v'‖ + 1))
  have ha_pos : 0 < a := by positivity
  let l : ℝ → E := fun t ↦ c x + (a * Real.sin (t / a)) • v'
  have hl_mem (t : ℝ) : l t ∈ c.target ∧ c.symm (l t) ∈ u := by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm]
    simp only [l, c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
    have h1 : a * |Real.sin (t / a)| * ‖v'‖ ≤ a * ‖v'‖ := by
      have hm := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (t / a)) ha_pos.le
      rw [mul_one] at hm; exact mul_le_mul_of_nonneg_right hm (norm_nonneg v')
    have hden : 0 < 2 * (‖v'‖ + 1) := by positivity
    refine h1.trans_lt ?_
    rw [show a * ‖v'‖ = r * ‖v'‖ / (2 * (‖v'‖ + 1)) by ring, div_lt_iff₀ hden]
    nlinarith [norm_nonneg v']
  have hl_diff : ContDiff ℝ 1 l := contDiff_const.add
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const a))).smul contDiff_const)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 (c.symm ∘ l) := fun t ↦
    ((contMDiffOn_extChartAt_symm x (l t) (hl_mem t).1).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hl_mem t).1)).comp t hl_diff.contMDiff.contMDiffAt
  have hγ0 : (c.symm ∘ l) 0 = x := by
    change c.symm (c x + (a * Real.sin (0 / a)) • v') = x
    simp only [zero_div, Real.sin_zero, mul_zero, zero_smul, add_zero]
    exact c.left_inv (mem_extChartAt_source x)
  refine ⟨c.symm ∘ l, hγ, fun t ↦ (hl_mem t).2, hγ0, ?_⟩
  have hsin : HasDerivAt (fun t ↦ a * Real.sin (t / a)) 1 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const a).sin.const_mul a).congr_deriv ?_
    simp only [id_eq, zero_div, Real.cos_zero, one_mul]; field_simp [ha_pos.ne']
  have hl_d : HasDerivAt l v' 0 := by
    simpa only [l, one_smul] using (hsin.smul_const v').const_add (c x)
  have hchart := hasDerivAt_extChartAt_comp_curve
    (hasMFDerivAt_curveVelocity (hγ.mdifferentiable one_ne_zero 0))
  rw [hγ0] at hchart
  exact hchart.unique (hl_d.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ c.right_inv (hl_mem t).1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

/-- **Discrete constancy in `GL_N(ℤ)`** (first step of `\label{prop:flat}`): if parallel transport
along `γ` in a local frame `s` preserves `frameLattice s` on `(-ε, ε)`, then it maps every frame
vector `s j (γ 0)` identically to `s j (γ t)` throughout `(-ε, ε)`. -/
theorem frameParallelTransport_frame_eq_of_lattice_preserving {n : ℕ∞ω} {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u)
    (cov : CovariantDerivative I F V) {γ : ℝ → M}
    (hA : Continuous (frameTransportGen hs cov γ)) (hγu : ∀ r, γ r ∈ u)
    {ε : ℝ} (hε : 0 < ε)
    (hpres : ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ frameLattice s (γ 0),
      frameParallelTransport hs cov γ t 0 v ∈ frameLattice s (γ t))
    {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (j : ι) :
    frameParallelTransport hs cov γ t 0 (s j (γ 0)) = s j (γ t) := by
  classical
  have hcoord (l : ι) :
      hs.coeff l (γ t) (frameParallelTransport hs cov γ t 0 (s j (γ 0))) =
        hs.coeff l (γ t) (s j (γ t)) := by
    have hcont : Continuous
        (fun τ ↦ hs.coeff l (γ τ) (frameParallelTransport hs cov γ τ 0 (s j (γ 0)))) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_coeff_frameParallelTransport hs cov hA hγu 0 (s j (γ 0)) τ l).continuousAt
    have hint : ∀ r ∈ Set.Ioo (-ε) ε,
        ∃ k : ℤ, hs.coeff l (γ r) (frameParallelTransport hs cov γ r 0 (s j (γ 0))) = k :=
      fun r hr ↦ (mem_frameLattice_iff hs (hγu r) _).mp
        (hpres r hr (s j (γ 0)) (mem_frameLattice_frame s (γ 0) j)) l
    rw [eq_at_zero_of_continuousOn_int_range hε hcont.continuousOn hint ht,
      frameParallelTransport_self hs cov hA (hγu 0), LinearMap.id_apply,
      coeff_apply_frame hs (hγu 0) j l, coeff_apply_frame hs (hγu t) j l]
  rw [eq_sum_coeff_smul_vec hs (hγu t) (frameParallelTransport hs cov γ t 0 (s j (γ 0))),
    eq_sum_coeff_smul_vec hs (hγu t) (s j (γ t))]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hcoord l]

/-- **Vanishing of covariant derivatives of a lattice frame** (local step of `\label{prop:flat}`):
if parallel transport along every sufficiently short `C^1` curve in `u` preserves
`frameLattice s`, then every frame section `s j` is parallel everywhere on `u`. -/
theorem cov_frame_eq_zero_of_lattice_preserving [I.Boundaryless] [IsManifold I 1 M]
    [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    {k n : ℕ∞ω} (hk : k + 1 ≤ n) {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivativeOn F k cov.toFun u]
    (hpres : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t, γ t ∈ u) →
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ frameLattice s (γ 0),
        frameParallelTransport hs cov γ t 0 v ∈ frameLattice s (γ t))
    {x : M} (hx : x ∈ u) (j : ι) :
    cov (s j) x = 0 := by
  classical
  ext v; simp only [zero_apply]
  obtain ⟨γ, hγ, hγu, hγ0, hvel0⟩ := exists_contMDiff_curve_in_open hu hx v
  have hA := continuous_frameTransportGen hk hs hu cov hγ hγu
  obtain ⟨ε, hε, hγpres⟩ := hpres γ hγ hγu
  have hcoeff0 (l : ι) : hs.coeff l x (cov (s j) x v) = 0 := by
    have hd := hasDerivAt_coeff_frameParallelTransport hs cov hA hγu 0 (s j (γ 0)) 0 l
    have hev :
        (fun τ ↦ hs.coeff l (γ τ) (frameParallelTransport hs cov γ τ 0 (s j (γ 0)))) =ᶠ[𝓝 0]
          fun _ ↦ if j = l then (1 : ℝ) else 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with τ hτ
      rw [frameParallelTransport_frame_eq_of_lattice_preserving hs cov hA hγu hε hγpres hτ j,
        coeff_apply_frame hs (hγu τ) j l]
    have hd0 :=
      (hasDerivAt_const (0 : ℝ) (if j = l then (1 : ℝ) else 0)).congr_of_eventuallyEq hev
    have hdeq := hd.unique hd0
    simp only [frameParallelTransport_self hs cov hA (hγu 0), LinearMap.id_apply,
      coeff_apply_frame hs (hγu 0) j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, neg_eq_zero] at hdeq
    have hfin : hs.coeff l x (cov (s j) x v) =
        hs.coeff l (γ 0) (cov (s j) (γ 0) (curveVelocity I γ 0)) := by subst hγ0; rw [hvel0]
    rw [hfin, hdeq]
  rw [eq_sum_coeff_smul_vec hs hx (cov (s j) x v)]
  simp only [hcoeff0, zero_smul, Finset.sum_const_zero]

/-- Vanishing of the connection one-forms `hs.connectionForm cov j l` on `u` under local lattice
preservation (`C^2` local frame and `C^1` connection). -/
theorem connectionForm_eq_zero_of_lattice_preserving [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    {ι : Type*} [Fintype ι] {s : ι → Π x : M, V x} {u : Set M}
    (hs : IsLocalFrameOn I F 2 s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivativeOn F 1 cov.toFun u]
    (hpres : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t, γ t ∈ u) →
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ frameLattice s (γ 0),
        frameParallelTransport hs cov γ t 0 v ∈ frameLattice s (γ t))
    {x : M} (hx : x ∈ u) (j l : ι) :
    hs.connectionForm cov j l x = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hcov := cov_frame_eq_zero_of_lattice_preserving (k := 1) le_rfl hs hu cov hpres hx j
  ext w
  simp only [IsLocalFrameOn.connectionForm_apply, hcov, zero_apply, map_zero]
  rfl

/-- Vanishing of the curvature operator on every frame section over an open domain `u` where short
parallel transport preserves `frameLattice s`. -/
theorem curvatureOperator_eq_zero_of_lattice_preserving [I.Boundaryless] [IsManifold I 1 M]
    [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    {k n : ℕ∞ω} (hk : k + 1 ≤ n) {ι : Type*} [Fintype ι]
    {s : ι → Π x : M, V x} {u : Set M} (hs : IsLocalFrameOn I F n s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivativeOn F k cov.toFun u]
    (hpres : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t, γ t ∈ u) →
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ frameLattice s (γ 0),
        frameParallelTransport hs cov γ t 0 v ∈ frameLattice s (γ t))
    (X Y : Π y : M, TangentSpace I y) {x : M} (hx : x ∈ u) (j : ι) :
    cov.curvatureOperator X Y (s j) x = 0 := by
  have hcov : ∀ y ∈ u, cov (s j) y = 0 := fun y hy ↦
    cov_frame_eq_zero_of_lattice_preserving hk hs hu cov hpres hy j
  have hzero (Z : Π y : M, TangentSpace I y) : cov (fun y ↦ cov (s j) y (Z y)) x = 0 := by
    have heq : ∀ᶠ y in 𝓝 x, cov (s j) y (Z y) = (0 : Π y : M, V y) y := by
      filter_upwards [hu.mem_nhds hx] with y hy
      simp only [hcov y hy, zero_apply, Pi.zero_apply]
    have hdiff : MDiffAt (T% (fun y ↦ cov (s j) y (Z y))) x :=
      (mdifferentiableAt_zeroSection ℝ V (IB := I) (F := F) (x := x)).congr_of_eventuallyEq
        (heq.mono fun y hy ↦ by simp only [hy]; rfl)
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdiff
      (mdifferentiableAt_zeroSection ℝ V (IB := I) (F := F) (x := x)) Filter.univ_mem heq]
    exact cov.isCovariantDerivativeOnUniv.zero (Set.mem_univ x)
  rw [CovariantDerivative.curvatureOperator_apply, hzero Y, hzero X, hcov x hx]
  simp only [zero_apply, sub_self]

/-- Local vanishing of the pointwise curvature tensor `cov.curvatureTensor` over an open smooth
lattice-frame domain `u`. -/
theorem curvatureTensor_eq_zero_of_local_lattice_preserving [I.Boundaryless]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {ι : Type*} [Fintype ι] {s : ι → Π x : M, V x} {u : Set M}
    (hs : IsLocalFrameOn I F ∞ s u) (hu : IsOpen u)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hpres : ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t, γ t ∈ u) →
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ frameLattice s (γ 0),
        frameParallelTransport hs cov γ t 0 v ∈ frameLattice s (γ t))
    {x : M} (hx : x ∈ u) :
    cov.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivativeOn F ∞ cov.toFun u :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hu
  ext v₁ v₂ w
  simp only [LinearMap.zero_apply]
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₂
  rw [eq_sum_coeff_smul_vec hs hx w, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, cov.curvatureTensor_apply_of_contMDiffOn x hu hx
    hX.contMDiffOn hY.contMDiffOn (hs.contMDiffOn j),
    curvatureOperator_eq_zero_of_lattice_preserving (k := ∞) (by simp) hs hu cov hpres X Y hx j,
    smul_zero]

variable (I F V) in
/-- A connection `cov` preserves a fibrewise lattice family `Λ` along sufficiently short paths if
for every open smooth local frame neighborhood and every `C^1` curve staying in it, parallel
transport along a sufficiently small interval around `0` maps `Λ (γ 0)` into `Λ (γ t)`. -/
def PreservesFibreLattice (cov : CovariantDerivative I F V)
    (Λ : ∀ x : M, Submodule ℤ (V x)) : Prop :=
  ∀ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y)
    (hs : IsLocalFrameOn I F ∞ s u), IsOpen u →
    ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t : ℝ, γ t ∈ u) →
      ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ Λ (γ 0),
        frameParallelTransport hs cov γ t 0 v ∈ Λ (γ t)

/-- Definitional unfolding of `PreservesFibreLattice`. -/
theorem preservesFibreLattice_def (cov : CovariantDerivative I F V)
    (Λ : ∀ x : M, Submodule ℤ (V x)) :
    PreservesFibreLattice I F V cov Λ =
      (∀ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y)
        (hs : IsLocalFrameOn I F ∞ s u), IsOpen u →
        ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t : ℝ, γ t ∈ u) →
          ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ Λ (γ 0),
            frameParallelTransport hs cov γ t 0 v ∈ Λ (γ t)) := (rfl)

@[simp]
theorem preservesFibreLattice_iff {cov : CovariantDerivative I F V}
    {Λ : ∀ x : M, Submodule ℤ (V x)} :
    PreservesFibreLattice I F V cov Λ ↔
      ∀ (u : Set M) (s : Fin (Module.finrank ℝ F) → Π y : M, V y)
        (hs : IsLocalFrameOn I F ∞ s u), IsOpen u →
        ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ → (∀ t : ℝ, γ t ∈ u) →
          ∃ ε > 0, ∀ t ∈ Set.Ioo (-ε) ε, ∀ v ∈ Λ (γ 0),
            frameParallelTransport hs cov γ t 0 v ∈ Λ (γ t) := Iff.rfl

/-- **Exact lattice preservation forces vanishing curvature tensor** (`\label{prop:flat}`,
pointwise tensor form): if `V → M` carries a smoothly locally framed fibre lattice `Λ` preserved
by parallel transport of a smooth connection `cov` along every sufficiently short path, then
`cov.curvatureTensor x = 0` for every `x : M`. -/
theorem curvatureTensor_eq_zero_of_lattice_preserving [I.Boundaryless]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    {Λ : ∀ x : M, Submodule ℤ (V x)}
    (hΛ : HasLocalLatticeFrame I F V Λ)
    (hpres : PreservesFibreLattice I F V cov Λ) (x : M) :
    cov.curvatureTensor x = 0 := by
  obtain ⟨u, s, hu, hxu, hs, hframe⟩ := hΛ x
  refine curvatureTensor_eq_zero_of_local_lattice_preserving hs hu cov ?_ hxu
  intro γ hγ hγu
  obtain ⟨ε, hε, hγpres⟩ := hpres u s hs hu γ hγ hγu
  exact ⟨ε, hε, fun t ht v hv ↦ by
    rw [← hframe (γ t) (hγu t)]
    exact hγpres t ht v (by rwa [hframe (γ 0) (hγu 0)])⟩

end Flatness

section CurvatureFormFlatness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Exact lattice preservation forces flatness** (`\label{prop:flat}` of `arXiv:2609.38668v1`):
if a smooth real vector bundle carries a smoothly locally framed full-rank fibre lattice `Λ`
preserved by parallel transport of a smooth connection `cov` along every sufficiently short path,
then its curvature two-form `cov.curvatureForm` is identically zero. -/
theorem curvatureForm_eq_zero_of_lattice_preserving
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    {Λ : ∀ x : M, Submodule ℤ (V x)}
    (hΛ : HasLocalLatticeFrame I F V Λ)
    (hpres : PreservesFibreLattice I F V cov Λ) :
    cov.curvatureForm = 0 :=
  cov.curvatureForm_eq_zero_iff.mpr
    (curvatureTensor_eq_zero_of_lattice_preserving cov hΛ hpres)

end CurvatureFormFlatness

/-! ### 4. Non-vacuity witness on the trivial rank-2 bundle over `ℝ²` -/

section Witness

/-- The constant standard frame of the trivial rank-2 bundle over `EuclideanSpace ℝ (Fin 2)`. -/
def stdPlaneFrame :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) →
      Π x : EuclideanSpace ℝ (Fin 2),
        Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x :=
  fun i _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ (finCongr finrank_euclideanSpace_fin i)

/-- Definitional unfolding of `stdPlaneFrame`. -/
theorem stdPlaneFrame_def :
    stdPlaneFrame = fun i _ ↦
      EuclideanSpace.basisFun (Fin 2) ℝ (finCongr finrank_euclideanSpace_fin i) := (rfl)

@[simp]
theorem stdPlaneFrame_apply (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneFrame i x =
      EuclideanSpace.basisFun (Fin 2) ℝ (finCongr finrank_euclideanSpace_fin i) := (rfl)

/-- The standard `ℤ²` fibrewise lattice on the trivial rank-2 bundle over
`EuclideanSpace ℝ (Fin 2)`. -/
def stdPlaneLattice (x : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℤ (Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x) :=
  frameLattice stdPlaneFrame x

/-- Definitional unfolding of `stdPlaneLattice`. -/
theorem stdPlaneLattice_def (x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneLattice x = frameLattice stdPlaneFrame x := (rfl)

private lemma isLocalFrameOn_stdPlaneFrame :
    IsLocalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞
      stdPlaneFrame Set.univ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))).symm
  have hb (x : EuclideanSpace ℝ (Fin 2)) : (fun i ↦ stdPlaneFrame i x) = ⇑b := by
    funext i
    simp [stdPlaneFrame, b]
  refine ⟨fun {x} _ ↦ hb x ▸ b.linearIndependent, fun {x} _ ↦ hb x ▸ b.span_eq.ge, fun i ↦ ?_⟩
  intro x _
  rw [contMDiffWithinAt_section_iff]
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
    stdPlaneFrame] using
    contMDiffWithinAt_const (𝕜 := ℝ) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))

/-- The standard `ℤ²` lattice in every fibre of the trivial rank-2 bundle over `ℝ²` is smoothly
locally framed. -/
theorem hasLocalLatticeFrame_trivial_fin2 :
    HasLocalLatticeFrame 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) stdPlaneLattice :=
  fun x ↦ ⟨Set.univ, stdPlaneFrame, isOpen_univ, Set.mem_univ x,
    isLocalFrameOn_stdPlaneFrame, fun _ _ ↦ rfl⟩

/-- The canonical flat connection `CovariantDerivative.trivial` on the trivial rank-2 bundle over
`ℝ²` preserves the standard `ℤ²` fibre lattice along every smooth curve in every smooth local
frame. -/
theorem preservesFibreLattice_trivial_fin2 :
    PreservesFibreLattice 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (CovariantDerivative.trivial (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace ℝ (Fin 2))) stdPlaneLattice := by
  intro u s hs hu γ hγ hγu
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let cov := CovariantDerivative.trivial (I := 𝓘(ℝ, E₂)) (M := E₂) E₂
  let _ : ContMDiffCovariantDerivativeOn E₂ ∞ cov.toFun u :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hu
  let hstd : IsLocalFrameOn 𝓘(ℝ, E₂) E₂ ∞ stdPlaneFrame u :=
    isLocalFrameOn_stdPlaneFrame.mono (Set.subset_univ u)
  have hA := continuous_frameTransportGen (k := ∞) (by simp) hs hu cov hγ hγu
  have hAstd := continuous_frameTransportGen (k := ∞) (by simp) hstd hu cov hγ hγu
  have hcov0 (m : Fin (Module.finrank ℝ E₂)) (t : ℝ) : cov (stdPlaneFrame m) (γ t) = 0 := by
    rw [show cov = CovariantDerivative.trivial (I := 𝓘(ℝ, E₂)) (M := E₂) E₂ from rfl,
      CovariantDerivative.trivial_apply]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change (mvfderiv 𝓘(ℝ, E₂) (fun _ : E₂ ↦
      EuclideanSpace.basisFun (Fin 2) ℝ (finCongr finrank_euclideanSpace_fin m)) (γ t) w : E₂) =
      (0 : TangentSpace 𝓘(ℝ, E₂) (γ t) →L[ℝ] E₂) w
    simp [mvfderiv, mfderiv_const]
  have hgen0 : frameTransportGen hstd cov γ = 0 := by
    funext t; ext c l
    simp only [frameTransportGen_apply, Pi.zero_apply, zero_apply, hcov0, map_zero, mul_zero,
      Finset.sum_const_zero, neg_zero]
  have hcoeff_eq (m : Fin (Module.finrank ℝ E₂)) (t : ℝ) (v : E₂) :
      hstd.coeff m (γ 0) v = hstd.coeff m (γ t) v := by
    simp only [IsLocalFrameOn.coeff, dite_eq_left (hγu 0), dite_eq_left (hγu t),
      Module.Basis.coord_apply]
    rfl
  have htriv (t : ℝ) : frameParallelTransport hstd cov γ t 0 = LinearMap.id := by
    have hevol : Dynamics.IsLinearODEEvol (frameTransportGen hstd cov γ)
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (Fin (Module.finrank ℝ E₂) → ℝ)) :=
      ⟨fun _ ↦ rfl, fun τ _ ↦ by
        rw [hgen0]
        simpa only [Pi.zero_apply, ContinuousLinearMap.zero_comp] using
          hasDerivAt_const τ (ContinuousLinearMap.id ℝ (Fin (Module.finrank ℝ E₂) → ℝ))⟩
    have hlin := congrFun (congrFun (hevol.eq_linearODEEvol hAstd).symm t) 0
    refine LinearMap.ext fun v ↦ ?_
    rw [frameParallelTransport_apply, LinearMap.id_apply, hlin]
    change ∑ l, hstd.coeff l (γ 0) v • stdPlaneFrame l (γ t) = v
    simpa only [hcoeff_eq _ t v] using (eq_sum_coeff_smul_vec hstd (hγu t) v).symm
  refine ⟨1, zero_lt_one, fun t _ v hv ↦ ?_⟩
  rw [frameParallelTransport_congr_frame (by simp) (by simp) hs hstd hu cov hγ hA hAstd hγu t 0,
    htriv t, LinearMap.id_apply]
  exact hv

/-- Non-vacuity witness: applying `curvatureForm_eq_zero_of_lattice_preserving` to the trivial
rank-2 bundle over `ℝ²` (a 2-dimensional base manifold with rank-2 fibre lattice `ℤ²`) yields
vanishing curvature form. -/
theorem curvatureForm_trivial_fin2_eq_zero :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (M := EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).curvatureForm = 0 :=
  curvatureForm_eq_zero_of_lattice_preserving _
    hasLocalLatticeFrame_trivial_fin2 preservesFibreLattice_trivial_fin2

end Witness

end Papers.arxiv_2609_38668
