module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Continuous logarithms and open annulus sectors

This module formalizes Section 5 of Jürgen Leiterer, *"On continuous unitriangular matrices
on R^2"* (`arXiv:2611.22213v1`), together with the geometric openness and simple-connectedness
API for open annulus sectors needed in Section 9.

## Main declarations

* `Complex.exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components`: continuous logarithm
  on an open subset of a locally path-connected space whose connected components are simply
  connected.
* `Complex.exists_continuousOn_exp_eq_of_isOpen_rn`: specialization to open subsets of
  `EuclideanSpace ℝ (Fin n)`.
* `Complex.exists_continuousOn_exp_eq_of_isClosed_real` and
  `Complex.exists_continuousMap_exp_eq_of_isClosed_real`: continuous logarithm on a closed subset
  of `ℝ`.
* `Complex.exists_continuous_add_mul_eq_exp_of_isClosed`: normal-space extension of a logarithm
  from a closed set `Γ` containing `{p = 0}` to `q + g * p = exp h` on the ambient space.
* `Complex.annulusSector`, `Complex.isOpen_annulusSector`, `Complex.annulusSectorHomeomorph`,
  and `Complex.isSimplyConnected_annulusSector`: open annulus sectors in `ℂ`, their product
  homeomorphism from `(r₁, r₂) × (θ₁, θ₂)`, openness, and simple connectedness.

## Source correspondence

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`):

* Proposition `prop:18.7.26-`: `Complex.exists_continuousOn_exp_eq_of_isOpen_rn` (and the general
  `Complex.exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components`), generalized by
  dropping the unnecessary `0 < n` and `X.Nonempty` assumptions.
* Corollary `cor:7.3.26`: `Complex.exists_continuousOn_exp_eq_of_isClosed_real` and
  `Complex.exists_continuousMap_exp_eq_of_isClosed_real`, generalized by dropping `Γ.Nonempty`.
* Proposition `prop:28.5.26`: `Complex.exists_continuous_add_mul_eq_exp_of_isClosed`, generalized
  by dropping `Γ.Nonempty`.
* Section 9 (Case 3, `eq:13.11.269''`): `Complex.annulusSector`, `Complex.isOpen_annulusSector`,
  `Complex.annulusSectorHomeomorph`, `Complex.isSimplyConnected_annulusSector`.

## Formalization Notes

None.
-/

public section

open Set Topology

namespace Complex

/-! ### Continuous logarithms on open and closed sets -/

/-- If `X` is an open subset of a locally path-connected space `E` such that every connected
component `connectedComponentIn X x` (for `x ∈ X`) is simply connected, and `g : E → ℂ` is
continuous and nonvanishing on `X`, then there exists `u : E → ℂ` continuous on `X` such that
`Complex.exp (u x) = g x` for all `x ∈ X`. -/
theorem exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components
    {E : Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E]
    {X : Set E} (hX : IsOpen X)
    (hcomp : ∀ x ∈ X, IsSimplyConnected (connectedComponentIn X x))
    {g : E → ℂ} (hgc : ContinuousOn g X) (hg₀ : ∀ x ∈ X, g x ≠ 0) :
    ∃ u : E → ℂ, ContinuousOn u X ∧ ∀ x ∈ X, exp (u x) = g x := by
  classical
  have hpiece : ∀ C : Set E, (∃ x ∈ X, C = connectedComponentIn X x) →
      ∃ f : E → ℂ, ContinuousOn f C ∧ EqOn (exp ∘ f) g C := by
    rintro C ⟨x, hx, rfl⟩
    refine exists_continuousOn_eqOn_exp_comp (hcomp x hx) hX.connectedComponentIn
      (hgc.mono (connectedComponentIn_subset X x)) ?_
    rintro ⟨y, hy, hy0⟩
    exact hg₀ y (connectedComponentIn_subset X x hy) hy0
  let F : Set E → E → ℂ := fun C ↦
    if hC : ∃ x ∈ X, C = connectedComponentIn X x then Classical.choose (hpiece C hC) else 0
  let u : E → ℂ := fun x ↦ F (connectedComponentIn X x) x
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · intro x₀ hx₀
    let C₀ := connectedComponentIn X x₀
    have hC₀_mem : ∃ x ∈ X, C₀ = connectedComponentIn X x := ⟨x₀, hx₀, rfl⟩
    have hFC₀ : ContinuousOn (F C₀) C₀ := by
      simpa [F, hC₀_mem] using (Classical.choose_spec (hpiece C₀ hC₀_mem)).1
    have hC₀_open : IsOpen C₀ := hX.connectedComponentIn
    have hx₀C₀ : x₀ ∈ C₀ := mem_connectedComponentIn hx₀
    have hcont : ContinuousAt (F C₀) x₀ :=
      (hFC₀.continuousWithinAt hx₀C₀).continuousAt (hC₀_open.mem_nhds hx₀C₀)
    have heq : u =ᶠ[𝓝 x₀] F C₀ := by
      filter_upwards [hC₀_open.mem_nhds hx₀C₀] with y hy
      simp [u, C₀, connectedComponentIn_eq hy]
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt
  · have hx_mem : ∃ y ∈ X, connectedComponentIn X x = connectedComponentIn X y := ⟨x, hx, rfl⟩
    have hspec := (Classical.choose_spec (hpiece _ hx_mem)).2 (mem_connectedComponentIn hx)
    simpa [u, F, hx_mem] using hspec

/-- If `X` is an open subset of `EuclideanSpace ℝ (Fin n)` whose connected components are simply
connected, and `g : EuclideanSpace ℝ (Fin n) → ℂ` is continuous and nonvanishing on `X`, then
there exists `u` continuous on `X` such that `Complex.exp (u x) = g x` for all `x ∈ X`.
This generalizes `prop:18.7.26-` by omitting the unnecessary `0 < n` and `X.Nonempty`
hypotheses. -/
theorem exists_continuousOn_exp_eq_of_isOpen_rn {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X)
    (hcomp : ∀ x ∈ X, IsSimplyConnected (connectedComponentIn X x))
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hgc : ContinuousOn g X) (hg₀ : ∀ x ∈ X, g x ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ, ContinuousOn u X ∧ ∀ x ∈ X, exp (u x) = g x :=
  exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components hX hcomp hgc hg₀

/-- Every nonvanishing continuous function `u : ℝ → ℂ` on a closed subset `Γ ⊆ ℝ` admits a
continuous logarithm on `Γ`: there exists `g : ℝ → ℂ` continuous on `Γ` such that
`u x = Complex.exp (g x)` for all `x ∈ Γ`. This generalizes `cor:7.3.26` by omitting
`Γ.Nonempty`. -/
theorem exists_continuousOn_exp_eq_of_isClosed_real {Γ : Set ℝ} (hΓ : IsClosed Γ)
    {u : ℝ → ℂ} (huc : ContinuousOn u Γ) (hu₀ : ∀ x ∈ Γ, u x ≠ 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g Γ ∧ ∀ x ∈ Γ, u x = exp (g x) := by
  let uMap : C(Γ, ℂ) := ⟨Γ.domRestrict u, continuousOn_iff_continuous_domRestrict.mp huc⟩
  obtain ⟨uExt, huExt⟩ := uMap.exists_restrict_eq hΓ
  let U : Set ℝ := {x : ℝ | uExt x ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun uExt.continuous continuous_const
  have hΓU : Γ ⊆ U := by
    intro x hx
    have hval : uExt x = u x := congrArg (fun f : C(Γ, ℂ) ↦ f ⟨x, hx⟩) huExt
    dsimp [U]
    rw [hval]
    exact hu₀ x hx
  have hcomp : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x) := by
    intro x hx
    have hconv : Convex ℝ (connectedComponentIn U x) :=
      (isPreconnected_connectedComponentIn (x := x) (F := U)).ordConnected.convex
    have hne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    have hcs : ContractibleSpace (connectedComponentIn U x) := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨g, hg_cont, hg_exp⟩ :=
    exists_continuousOn_exp_eq_of_isOpen_simplyConnected_components
      hU_open hcomp uExt.continuous.continuousOn (fun _ hx ↦ hx)
  refine ⟨g, hg_cont.mono hΓU, fun x hx ↦ ?_⟩
  have hval : uExt x = u x := congrArg (fun f : C(Γ, ℂ) ↦ f ⟨x, hx⟩) huExt
  rw [← hval, hg_exp x (hΓU hx)]

/-- Bundled `C(Γ, ℂ)` version of `Complex.exists_continuousOn_exp_eq_of_isClosed_real`: every
nonvanishing continuous function `u : C(Γ, ℂ)` on a closed subset `Γ ⊆ ℝ` admits a continuous
logarithm `g : C(Γ, ℂ)` with `u z = Complex.exp (g z)` for all `z : Γ`. -/
theorem exists_continuousMap_exp_eq_of_isClosed_real {Γ : Set ℝ} (hΓ : IsClosed Γ)
    (u : C(Γ, ℂ)) (hu₀ : ∀ z : Γ, u z ≠ 0) :
    ∃ g : C(Γ, ℂ), ∀ z : Γ, u z = exp (g z) := by
  classical
  let uFun : ℝ → ℂ := fun x ↦ if hx : x ∈ Γ then u ⟨x, hx⟩ else 0
  have huFun_cont : ContinuousOn uFun Γ := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert u.continuous using 1
    ext ⟨x, hx⟩
    simp [uFun, hx]
  have huFun₀ : ∀ x ∈ Γ, uFun x ≠ 0 := fun x hx ↦ by
    simpa [uFun, hx] using hu₀ ⟨x, hx⟩
  obtain ⟨gFun, hgFun_cont, hgFun_exp⟩ :=
    exists_continuousOn_exp_eq_of_isClosed_real hΓ huFun_cont huFun₀
  refine ⟨⟨Γ.domRestrict gFun, continuousOn_iff_continuous_domRestrict.mp hgFun_cont⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  dsimp
  simpa [uFun, hx] using hgFun_exp x hx

/-- On a normal topological space `M`, given `p q : C(M, ℂ)`, a closed set `Γ ⊆ M` containing
`{z | p z = 0}`, and `u : C(Γ, ℂ)` with `q z = Complex.exp (u z)` on `Γ`, there exist
`h g : C(M, ℂ)` extending `u` on `Γ`, vanishing on `Γ`, and satisfying
`q z + g z * p z = Complex.exp (h z)` for all `z : M`. This generalizes `prop:28.5.26` by
omitting `Γ.Nonempty`. -/
theorem exists_continuous_add_mul_eq_exp_of_isClosed
    {M : Type*} [TopologicalSpace M] [NormalSpace M]
    (p q : C(M, ℂ)) {Γ : Set M} (hΓ : IsClosed Γ)
    (hp₀ : {z : M | p z = 0} ⊆ Γ) (u : C(Γ, ℂ)) (hu : ∀ z : Γ, q z = exp (u z)) :
    ∃ h g : C(M, ℂ), (∀ z : Γ, h z = u z) ∧ (∀ z ∈ Γ, g z = 0) ∧
      (∀ z : M, q z + g z * p z = exp (h z)) := by
  obtain ⟨uExt, huExt⟩ := u.exists_restrict_eq hΓ
  have huExt_spec : ∀ z (hz : z ∈ Γ), uExt z = u ⟨z, hz⟩ :=
    fun z hz ↦ congrArg (fun f : C(Γ, ℂ) ↦ f ⟨z, hz⟩) huExt
  let W : Set M := {z : M | ‖q z * exp (-uExt z) - 1‖ < 1}
  have hW_open : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hΓW : Γ ⊆ W := by
    intro z hz
    have hqz : q z = exp (uExt z) := by rw [huExt_spec z hz]; exact hu ⟨z, hz⟩
    simp [W, hqz, ← exp_add]
  obtain ⟨V, hV_open, hΓV, hclVW⟩ := normal_exists_closure_subset hΓ hW_open hΓW
  have hclV_slit : ∀ z ∈ closure V, q z * exp (-uExt z) ∈ slitPlane := fun z hz ↦ by
    simpa using mem_slitPlane_of_norm_lt_one (hclVW hz)
  let vFun : M → ℂ := fun z ↦ uExt z + log (q z * exp (-uExt z))
  have hv_cont : ContinuousOn vFun (closure V) := by
    refine uExt.continuous.continuousOn.add ?_
    exact ContinuousOn.clog (by fun_prop) (fun z hz ↦ hclV_slit z hz)
  let vMap : C(closure V, ℂ) :=
    ⟨(closure V).domRestrict vFun, continuousOn_iff_continuous_domRestrict.mp hv_cont⟩
  obtain ⟨h, hh⟩ := vMap.exists_restrict_eq isClosed_closure
  have hh_spec : ∀ z ∈ closure V, h z = vFun z :=
    fun z hz ↦ congrArg (fun f : C(closure V, ℂ) ↦ f ⟨z, hz⟩) hh
  have hexp_clV : ∀ z ∈ closure V, exp (h z) = q z := by
    intro z hz
    rw [hh_spec z hz]
    simp only [vFun, exp_add, exp_log (slitPlane_ne_zero (hclV_slit z hz))]
    rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  let gFun : M → ℂ := fun z ↦ (exp (h z) - q z) / p z
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hpz : p z = 0
    · have hzV : z ∈ V := hΓV (hp₀ hpz)
      have hcon : ContinuousOn gFun V := by
        refine continuousOn_const (c := (0 : ℂ)) |>.congr fun w hw ↦ ?_
        have hhq : exp (h w) = q w := hexp_clV w (subset_closure hw)
        simp [gFun, hhq]
      exact (hcon.continuousWithinAt hzV).continuousAt (hV_open.mem_nhds hzV)
    · have hp_cont : ContinuousAt p z := p.continuous.continuousAt
      exact ((Complex.continuous_exp.continuousAt.comp h.continuous.continuousAt).sub
        q.continuous.continuousAt).div hp_cont hpz
  refine ⟨h, ⟨gFun, hg_cont⟩, fun ⟨z, hz⟩ ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_⟩
  · rw [hh_spec z (subset_closure (hΓV hz))]
    have hqz : q z = exp (uExt z) := by rw [huExt_spec z hz]; exact hu ⟨z, hz⟩
    simp [vFun, hqz, ← exp_add, huExt_spec z hz]
  · simp [gFun, hexp_clV z (subset_closure (hΓV hz))]
  · by_cases hpz : p z = 0
    · have hhq : exp (h z) = q z := hexp_clV z (subset_closure (hΓV (hp₀ hpz)))
      simp [hpz, hhq]
    · simp [gFun, div_mul_cancel₀ _ hpz]

/-! ### Open annulus sectors -/

/-- The open annulus sector in `ℂ` with radial bounds `(r₁, r₂)` and angular bounds
`(θ₁, θ₂)`. -/
def annulusSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ∃ θ ∈ Set.Ioo θ₁ θ₂, z = ‖z‖ * exp (θ * I)}

theorem annulusSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    annulusSector r₁ r₂ θ₁ θ₂ =
      {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ∃ θ ∈ Set.Ioo θ₁ θ₂, z = ‖z‖ * exp (θ * I)} := by
  rfl

@[simp, grind =]
theorem mem_annulusSector {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ annulusSector r₁ r₂ θ₁ θ₂ ↔
      r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ ∃ θ ∈ Set.Ioo θ₁ θ₂, z = ‖z‖ * exp (θ * I) := by
  rfl

private theorem mem_annulusSector_iff_arg {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) {z : ℂ} :
    z ∈ annulusSector r₁ r₂ θ₁ θ₂ ↔
      r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧
        z * exp (-((θ₁ + θ₂) / 2 : ℝ) * I) ∈ slitPlane ∧
        (θ₁ + θ₂) / 2 + arg (z * exp (-((θ₁ + θ₂) / 2 : ℝ) * I)) ∈ Set.Ioo θ₁ θ₂ := by
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  constructor
  · rintro ⟨hr₁z, hr₂z, θ, hθ_mem, hz⟩
    have hzpos : 0 < ‖z‖ := hr₁.trans hr₁z
    have hα₁ : -Real.pi < θ - θ₀ := by dsimp [θ₀]; linarith [hθ_mem.1, hθ]
    have hα₂ : θ - θ₀ < Real.pi := by dsimp [θ₀]; linarith [hθ_mem.2, hθ]
    have hrot : z * exp (-(θ₀ : ℂ) * I) = (‖z‖ : ℂ) * exp ((θ - θ₀ : ℝ) * I) := by
      conv_lhs => rw [hz]
      rw [mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    have harg_rot : arg (z * exp (-(θ₀ : ℂ) * I)) = θ - θ₀ := by
      rw [hrot, arg_real_mul _ hzpos, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hα₁, by linarith⟩]
    have hslit : z * exp (-(θ₀ : ℂ) * I) ∈ slitPlane := by
      refine mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩
      · rw [harg_rot]
        exact hα₂.ne
      · rw [hrot]
        exact mul_ne_zero (ofReal_ne_zero.mpr hzpos.ne') (exp_ne_zero _)
    refine ⟨hr₁z, hr₂z, hslit, ?_⟩
    change θ₀ + arg (z * exp (-(θ₀ : ℂ) * I)) ∈ Set.Ioo θ₁ θ₂
    rw [harg_rot, add_sub_cancel]
    exact hθ_mem
  · rintro ⟨hr₁z, hr₂z, _, harg⟩
    refine ⟨hr₁z, hr₂z, θ₀ + arg (z * exp (-(θ₀ : ℂ) * I)), harg, ?_⟩
    have hnorm : ‖z * exp (-(θ₀ : ℂ) * I)‖ = ‖z‖ := by
      rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    have hrepr := norm_mul_exp_arg_mul_I (z * exp (-(θ₀ : ℂ) * I))
    rw [hnorm] at hrepr
    calc
      z = (z * exp (-(θ₀ : ℂ) * I)) * exp ((θ₀ : ℂ) * I) := by
        rw [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
      _ = (‖z‖ * exp (arg (z * exp (-(θ₀ : ℂ) * I)) * I)) * exp ((θ₀ : ℂ) * I) := by
        rw [hrepr]
      _ = ‖z‖ * exp (((θ₀ + arg (z * exp (-(θ₀ : ℂ) * I)) : ℝ) : ℂ) * I) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring

/-- Every open annulus sector `annulusSector r₁ r₂ θ₁ θ₂` with `0 < r₁` and
`θ₂ - θ₁ ≤ 2 * π` is open in `ℂ`. -/
theorem isOpen_annulusSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) :
    IsOpen (annulusSector r₁ r₂ θ₁ θ₂) := by
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  let rot : ℂ → ℂ := fun z ↦ z * exp (-(θ₀ : ℂ) * I)
  have hrot_cont : Continuous rot := by fun_prop
  have hS1 : IsOpen {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hS2 : IsOpen (rot ⁻¹' slitPlane) := isOpen_slitPlane.preimage hrot_cont
  have hS3 : IsOpen {z ∈ rot ⁻¹' slitPlane | θ₀ + arg (rot z) ∈ Set.Ioo θ₁ θ₂} := by
    have hcont : ContinuousOn (fun z ↦ θ₀ + arg (rot z)) (rot ⁻¹' slitPlane) :=
      continuousOn_const.add (continuousOn_arg.comp hrot_cont.continuousOn (fun _ hx ↦ hx))
    exact hcont.isOpen_inter_preimage hS2 isOpen_Ioo
  convert hS1.inter hS3 using 1
  ext z
  rw [mem_annulusSector_iff_arg hr₁ hθ]
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, rot, θ₀]
  tauto

/-- Homeomorphism between `Set.Ioo r₁ r₂ × Set.Ioo θ₁ θ₂` and `annulusSector r₁ r₂ θ₁ θ₂`
given by polar coordinates `(r, θ) ↦ r * exp (θ * I)`, for `0 < r₁` and `θ₂ - θ₁ ≤ 2 * π`. -/
noncomputable def annulusSectorHomeomorph {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) :
    Set.Ioo r₁ r₂ × Set.Ioo θ₁ θ₂ ≃ₜ annulusSector r₁ r₂ θ₁ θ₂ :=
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  { toFun := fun ⟨r, θ⟩ ↦ ⟨(r.1 : ℂ) * exp ((θ.1 : ℂ) * I), by
      have hrpos : 0 < r.1 := hr₁.trans r.2.1
      have hnorm : ‖(r.1 : ℂ) * exp ((θ.1 : ℂ) * I)‖ = r.1 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hrpos.le, norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_, θ.1, θ.2, ?_⟩
      · rw [hnorm]; exact r.2.1
      · rw [hnorm]; exact r.2.2
      · rw [hnorm]⟩
    invFun := fun z ↦
      have hz := (mem_annulusSector_iff_arg hr₁ hθ).mp z.2
      ⟨⟨‖z.1‖, hz.1, hz.2.1⟩, ⟨θ₀ + arg (z.1 * exp (-(θ₀ : ℂ) * I)), hz.2.2.2⟩⟩
    left_inv := fun ⟨⟨r, hr⟩, ⟨θ, hθm⟩⟩ ↦ by
      have hrpos : 0 < r := hr₁.trans hr.1
      have hnorm : ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hrpos.le, norm_exp_ofReal_mul_I, mul_one]
      have hα₁ : -Real.pi < θ - θ₀ := by dsimp [θ₀]; linarith [hθm.1, hθ]
      have hα₂ : θ - θ₀ < Real.pi := by dsimp [θ₀]; linarith [hθm.2, hθ]
      have hrot : ((r : ℂ) * exp ((θ : ℂ) * I)) * exp (-(θ₀ : ℂ) * I) =
          (r : ℂ) * exp ((θ - θ₀ : ℝ) * I) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring
      ext <;> dsimp
      · exact hnorm
      · rw [hrot, arg_real_mul _ hrpos, arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hα₁, by linarith⟩]
        ring
    right_inv := fun ⟨z, hz⟩ ↦ by
      ext1
      dsimp
      have hnorm : ‖z * exp (-(θ₀ : ℂ) * I)‖ = ‖z‖ := by
        rw [norm_mul, show -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one]
      have hrepr := norm_mul_exp_arg_mul_I (z * exp (-(θ₀ : ℂ) * I))
      rw [hnorm] at hrepr
      calc
        (‖z‖ : ℂ) * exp (((θ₀ + arg (z * exp (-(θ₀ : ℂ) * I)) : ℝ) : ℂ) * I)
          = ((‖z‖ : ℂ) * exp (arg (z * exp (-(θ₀ : ℂ) * I)) * I)) * exp ((θ₀ : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]
            congr 2
            push_cast
            ring
        _ = (z * exp (-(θ₀ : ℂ) * I)) * exp ((θ₀ : ℂ) * I) := by rw [hrepr]
        _ = z := by rw [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    continuous_invFun := by
      refine Continuous.prodMk
        (Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _)
        (Continuous.subtype_mk ?_ _)
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro z
      have hslit : z.1 * exp (-(θ₀ : ℂ) * I) ∈ slitPlane :=
        ((mem_annulusSector_iff_arg hr₁ hθ).mp z.2).2.2.1
      have hrot_cont : ContinuousAt
          (fun w : annulusSector r₁ r₂ θ₁ θ₂ ↦ (w : ℂ) * exp (-(θ₀ : ℂ) * I)) z :=
        continuous_subtype_val.continuousAt.mul continuousAt_const
      exact ContinuousAt.comp
        (f := fun w : annulusSector r₁ r₂ θ₁ θ₂ ↦ (w : ℂ) * exp (-(θ₀ : ℂ) * I))
        (continuousAt_arg hslit) hrot_cont }

@[simp]
theorem annulusSectorHomeomorph_apply {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) (x : Set.Ioo r₁ r₂ × Set.Ioo θ₁ θ₂) :
    ((annulusSectorHomeomorph hr₁ hθ x : annulusSector r₁ r₂ θ₁ θ₂) : ℂ) =
      (x.1.1 : ℂ) * exp ((x.2.1 : ℂ) * I) := by
  simp [annulusSectorHomeomorph]

@[simp]
theorem annulusSectorHomeomorph_symm_apply_fst {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) (z : annulusSector r₁ r₂ θ₁ θ₂) :
    (((annulusSectorHomeomorph hr₁ hθ).symm z).1 : ℝ) = ‖(z : ℂ)‖ := by
  simp [annulusSectorHomeomorph]

@[simp]
theorem annulusSectorHomeomorph_symm_apply_snd {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) (z : annulusSector r₁ r₂ θ₁ θ₂) :
    (((annulusSectorHomeomorph hr₁ hθ).symm z).2 : ℝ) =
      (θ₁ + θ₂) / 2 + arg ((z : ℂ) * exp (-((θ₁ + θ₂) / 2 : ℝ) * I)) := by
  simp [annulusSectorHomeomorph]

/-- Every nonempty open annulus sector `annulusSector r₁ r₂ θ₁ θ₂` (with `0 < r₁ < r₂` and
`θ₁ < θ₂` satisfying `θ₂ - θ₁ ≤ 2 * π`) is simply connected. -/
theorem isSimplyConnected_annulusSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁₂ : θ₁ < θ₂) (hθ : θ₂ - θ₁ ≤ 2 * Real.pi) :
    IsSimplyConnected (annulusSector r₁ r₂ θ₁ θ₂) := by
  have hprod_conv : Convex ℝ (Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂) :=
    (convex_Ioo r₁ r₂).prod (convex_Ioo θ₁ θ₂)
  have hprod_ne : (Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂).Nonempty :=
    ⟨((r₁ + r₂) / 2, (θ₁ + θ₂) / 2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hcs : ContractibleSpace (Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂) :=
    hprod_conv.contractibleSpace hprod_ne
  have hsc : SimplyConnectedSpace (Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂) :=
    SimplyConnectedSpace.ofContractible _
  have he : (Set.Ioo r₁ r₂ × Set.Ioo θ₁ θ₂) ≃ₜ (Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂) :=
    (Homeomorph.Set.prod (Set.Ioo r₁ r₂) (Set.Ioo θ₁ θ₂)).symm
  exact ((annulusSectorHomeomorph hr₁ hθ).symm.trans he).toHomotopyEquiv.simplyConnectedSpace

end Complex

end
