module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import Papers.arxiv_2602_12455.Properties

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sufficient KKT Optimality Conditions for $e$-Quasiconvex Programming

Formalization of Section 5 of Alizadeh–Lara (`arXiv:2602.12455`):

## Main declarations

* `Papers.arxiv_2602_12455.feasibleSetEqIneq`, `feasibleSetIneq`, `activeIndices`,
  `HasDirDerivAt`: feasible sets for equality/inequality and inequality-constrained optimization
  problems, active constraint index sets, and one-sided directional derivatives.
* `Papers.arxiv_2602_12455.IsConeEQuasiconvexAt`: $\widehat{C}$-$e$-quasiconvexity of a vector
  mapping at a point (Definition 15).
* `Papers.arxiv_2602_12455.nonposAddLineCone`, `relaxedFeasibleSet`, `jointDescentCone`,
  `isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt`: exact characterization of
  global optimality on the relaxed feasible set $\widetilde{C}$ (Theorem 16).
* `Papers.arxiv_2602_12455.isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt`:
  sufficient optimality condition on $C'$ (Corollary 17).
* `Papers.arxiv_2602_12455.IsGeneralizedKKTPoint`,
  `isRealGlobalMinOn_of_isGeneralizedKKTPoint`, `isRealGlobalMinOn_of_kkt_quasiconvex`:
  generalized KKT points and sufficiency of KKT conditions under $e$-quasiconvex constraints
  (Theorem 18 and Corollary 19).
* `Papers.arxiv_2602_12455.isRealGlobalMinOn_example20`, `realArgminOn_example20_eq`: worked
  non-quasiconvex sine-constrained minimization example on $(-\pi, \pi)$ (Example 20).

## Source correspondence

Read against `AL-2026.tex`, Section 5 (`\label{sec:05}`,
lines 682–913):
* Feasible sets, active indices, directional derivatives (lines 695–713): `feasibleSetEqIneq`,
  `feasibleSetIneq`, `activeIndices`, `HasDirDerivAt`.
* Definition 15 (`\label{strong:functional}`, lines 714–721): `IsConeEQuasiconvexAt`.
* Theorem 16 (`\label{main:theo2}`, lines 725–805):
  `isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt`,
  `isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt_gateaux`.
* Corollary 17 (`\label{jahn}`, lines 810–819):
  `isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt`,
  `isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt_gateaux`.
* Theorem 18 (`\label{theo:suff}`, lines 835–891): `IsGeneralizedKKTPoint`,
  `isRealGlobalMinOn_of_isGeneralizedKKTPoint`.
* Corollary 19 (`\label{coro:suff}`, lines 895–898): `isRealGlobalMinOn_of_kkt_quasiconvex`.
* Example 20 (`\label{KKT1ex}`, lines 902–913): `feasibleSetIneq_example20`,
  `not_quasiconvexOn_sin_Ioo`, `isRealEQuasiconvexOn_sin_Ioo`,
  `isGeneralizedKKTPoint_example20`, `isRealGlobalMinOn_example20`, `realArgminOn_example20_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12455

open Set Finset

/-! ### Feasible Sets, Active Indices, and Directional Derivatives -/

section Preliminaries

variable {E : Type*}

/-- The feasible set `C' = {x ∈ K | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}` of a mathematical
programming problem with inequality and equality constraints
(`AL-2026.tex`, `\eqref{extended:problem}`). -/
def feasibleSetEqIneq (K : Set E) {ι κ : Type*} (g : ι → E → ℝ) (h : κ → E → ℝ) : Set E :=
  {x ∈ K | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}

/-- Definitional unfolding of `feasibleSetEqIneq`. -/
theorem feasibleSetEqIneq_def (K : Set E) {ι κ : Type*} (g : ι → E → ℝ) (h : κ → E → ℝ) :
    feasibleSetEqIneq K g h = {x ∈ K | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)} := (rfl)

@[simp, grind =] theorem mem_feasibleSetEqIneq_iff {K : Set E} {ι κ : Type*} {g : ι → E → ℝ}
    {h : κ → E → ℝ} {x : E} :
    x ∈ feasibleSetEqIneq K g h ↔ x ∈ K ∧ (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0) := (Iff.rfl)

/-- The feasible set `C = {x ∈ K | ∀ i, g i x ≤ 0}` of an inequality-constrained mathematical
programming problem (`AL-2026.tex`, line 831). -/
def feasibleSetIneq (K : Set E) {ι : Type*} (g : ι → E → ℝ) : Set E :=
  {x ∈ K | ∀ i, g i x ≤ 0}

/-- Definitional unfolding of `feasibleSetIneq`. -/
theorem feasibleSetIneq_def (K : Set E) {ι : Type*} (g : ι → E → ℝ) :
    feasibleSetIneq K g = {x ∈ K | ∀ i, g i x ≤ 0} := (rfl)

@[simp, grind =] theorem mem_feasibleSetIneq_iff {K : Set E} {ι : Type*} {g : ι → E → ℝ} {x : E} :
    x ∈ feasibleSetIneq K g ↔ x ∈ K ∧ ∀ i, g i x ≤ 0 := (Iff.rfl)

/-- Every point satisfying both inequality and equality constraints satisfies the inequality
constraints. -/
theorem feasibleSetEqIneq_subset_feasibleSetIneq (K : Set E) {ι κ : Type*}
    (g : ι → E → ℝ) (h : κ → E → ℝ) :
    feasibleSetEqIneq K g h ⊆ feasibleSetIneq K g :=
  fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- The active constraint index set `I(x₀) = {i | g i x₀ = 0}` at `x₀`
(`AL-2026.tex`, `\eqref{active: set}`). -/
def activeIndices {ι : Type*} (g : ι → E → ℝ) (x₀ : E) : Set ι :=
  {i | g i x₀ = 0}

/-- Definitional unfolding of `activeIndices`. -/
theorem activeIndices_def {ι : Type*} (g : ι → E → ℝ) (x₀ : E) :
    activeIndices g x₀ = {i | g i x₀ = 0} := (rfl)

@[simp, grind =] theorem mem_activeIndices_iff {ι : Type*} {g : ι → E → ℝ} {x₀ : E} {i : ι} :
    i ∈ activeIndices g x₀ ↔ g i x₀ = 0 := (Iff.rfl)

/-- `HasDirDerivAt φ x₀ w d` means `d` is the right-hand directional derivative
`lim_{t → 0⁺} t⁻¹ • (φ (x₀ + t • w) - φ x₀)` of `φ` at `x₀` in direction `w`
(`AL-2026.tex`, `\eqref{dirdev:vector}`). -/
def HasDirDerivAt {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (φ : E → F) (x₀ w : E) (d : F) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (x₀ + t • w) - φ x₀)) (nhdsWithin 0 (Set.Ioi 0)) (nhds d)

/-- Definitional unfolding of `HasDirDerivAt`. -/
theorem hasDirDerivAt_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] (φ : E → F) (x₀ w : E) (d : F) :
    HasDirDerivAt φ x₀ w d =
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (x₀ + t • w) - φ x₀))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := (rfl)

@[simp, grind =] theorem hasDirDerivAt_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {φ : E → F} {x₀ w : E} {d : F} :
    HasDirDerivAt φ x₀ w d ↔
      Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (x₀ + t • w) - φ x₀))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := (Iff.rfl)

/-- A Fréchet differentiable map `φ` has directional derivative `fderiv ℝ φ x₀ w` at `x₀` in
every direction `w`. -/
theorem DifferentiableAt.hasDirDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {x₀ : E}
    (hφ : DifferentiableAt ℝ φ x₀) (w : E) :
    HasDirDerivAt φ x₀ w (fderiv ℝ φ x₀ w) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
  have hfx : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • w) := by
    simpa using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • w)) (fderiv ℝ φ x₀ w) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hcomp.tendsto_slope_zero
  refine (hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp

private theorem hasDirDerivAt_prodMk {E F₁ F₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    {φ₁ : E → F₁} {φ₂ : E → F₂} {x₀ w : E} {d₁ : F₁} {d₂ : F₂}
    (h₁ : HasDirDerivAt φ₁ x₀ w d₁) (h₂ : HasDirDerivAt φ₂ x₀ w d₂) :
    HasDirDerivAt (fun x ↦ (φ₁ x, φ₂ x)) x₀ w (d₁, d₂) := by
  rw [hasDirDerivAt_iff] at h₁ h₂ ⊢
  simpa [Prod.smul_mk] using h₁.prodMk_nhds h₂

private theorem hasDirDerivAt_pi {E ι : Type*} {F : ι → Type*} [AddCommGroup E] [Module ℝ E]
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] [∀ i, TopologicalSpace (F i)]
    {φ : ∀ i, E → F i} {x₀ w : E} {d : ∀ i, F i}
    (hφ : ∀ i, HasDirDerivAt (φ i) x₀ w (d i)) :
    HasDirDerivAt (fun x i ↦ φ i x) x₀ w d := by
  simp only [hasDirDerivAt_iff] at hφ ⊢
  rw [tendsto_pi_nhds]
  intro i
  simpa using hφ i

end Preliminaries

/-! ### Cone-$e$-Quasiconvexity and Relaxed Optimality (Definition 15, Theorem 16, Corollary 17) -/

section ConeEQuasiconvexity

/-- Definition 15 (`\label{strong:functional}`, `AL-2026.tex:714-721`): a mapping `φ : E → F`
is `C_hat`-`e`-quasiconvex at `x₀` on `S` if `φ` admits a right-hand directional derivative at `x₀`
in every direction `x - x₀` (`x ∈ S`), and every such directional derivative `d` satisfies
`φ x - φ x₀ ∈ C_hat → d - e x x₀ ∈ C_hat`. -/
def IsConeEQuasiconvexAt {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (C_hat : Set F) (e : E → E → F) (S : Set E) (φ : E → F) (x₀ : E) : Prop :=
  (∀ x ∈ S, ∃ d : F, HasDirDerivAt φ x₀ (x - x₀) d) ∧
    ∀ x ∈ S, ∀ d : F, HasDirDerivAt φ x₀ (x - x₀) d →
      φ x - φ x₀ ∈ C_hat → d - e x x₀ ∈ C_hat

/-- Definitional unfolding of `IsConeEQuasiconvexAt`. -/
theorem isConeEQuasiconvexAt_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (C_hat : Set F) (e : E → E → F) (S : Set E) (φ : E → F) (x₀ : E) :
    IsConeEQuasiconvexAt C_hat e S φ x₀ =
      ((∀ x ∈ S, ∃ d : F, HasDirDerivAt φ x₀ (x - x₀) d) ∧
        ∀ x ∈ S, ∀ d : F, HasDirDerivAt φ x₀ (x - x₀) d →
          φ x - φ x₀ ∈ C_hat → d - e x x₀ ∈ C_hat) := (rfl)

@[simp, grind =] theorem isConeEQuasiconvexAt_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {C_hat : Set F} {e : E → E → F} {S : Set E} {φ : E → F} {x₀ : E} :
    IsConeEQuasiconvexAt C_hat e S φ x₀ ↔
      (∀ x ∈ S, ∃ d : F, HasDirDerivAt φ x₀ (x - x₀) d) ∧
        ∀ x ∈ S, ∀ d : F, HasDirDerivAt φ x₀ (x - x₀) d →
          φ x - φ x₀ ∈ C_hat → d - e x x₀ ∈ C_hat := (Iff.rfl)

/-- When `φ'` gives the directional derivative of `φ` at `x₀` in every direction `x - x₀` (`x ∈ S`)
in a Hausdorff topological vector space `F`, `IsConeEQuasiconvexAt` reduces directly to
`φ x - φ x₀ ∈ C_hat → φ' (x - x₀) - e x x₀ ∈ C_hat` (`\eqref{eq:strongfunctional}`). -/
theorem isConeEQuasiconvexAt_iff_of_hasDirDerivAt {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    {C_hat : Set F} {e : E → E → F} {S : Set E} {φ : E → F} {φ' : E → F} {x₀ : E}
    (hderiv : ∀ x ∈ S, HasDirDerivAt φ x₀ (x - x₀) (φ' (x - x₀))) :
    IsConeEQuasiconvexAt C_hat e S φ x₀ ↔
      ∀ x ∈ S, φ x - φ x₀ ∈ C_hat → φ' (x - x₀) - e x x₀ ∈ C_hat := by
  constructor
  · intro hq x hx hmem
    exact hq.2 x hx (φ' (x - x₀)) (hderiv x hx) hmem
  · intro himp
    refine ⟨fun x hx ↦ ⟨φ' (x - x₀), hderiv x hx⟩, fun x hx d hd hmem ↦ ?_⟩
    have hd_eq : d = φ' (x - x₀) := tendsto_nhds_unique hd (hderiv x hx)
    rw [hd_eq]
    exact himp x hx hmem

/-- The sum `-ℝ^ι_+ + ℒ(y₀)` of the nonpositive orthant and the linear span of `y₀ : ι → ℝ`
(`AL-2026.tex`, line 735). -/
def nonposAddLineCone {ι : Type*} (y₀ : ι → ℝ) : Set (ι → ℝ) :=
  {z : ι → ℝ | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ a : ℝ, ∀ i, z i = -w i + a * y₀ i}

/-- Definitional unfolding of `nonposAddLineCone`. -/
theorem nonposAddLineCone_def {ι : Type*} (y₀ : ι → ℝ) :
    nonposAddLineCone y₀ =
      {z : ι → ℝ | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ a : ℝ, ∀ i, z i = -w i + a * y₀ i} := (rfl)

@[simp, grind =] theorem mem_nonposAddLineCone_iff {ι : Type*} {y₀ z : ι → ℝ} :
    z ∈ nonposAddLineCone y₀ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ a : ℝ, ∀ i, z i = -w i + a * y₀ i := (Iff.rfl)

/-- Any coordinatewise nonpositive vector belongs to `nonposAddLineCone y₀`. -/
theorem nonpos_mem_nonposAddLineCone {ι : Type*} (y₀ : ι → ℝ) {z : ι → ℝ} (hz : ∀ i, z i ≤ 0) :
    z ∈ nonposAddLineCone y₀ :=
  ⟨fun i ↦ -z i, fun i ↦ neg_nonneg.2 (hz i), 0, fun i ↦ by ring⟩

/-- Subtracting `y₀` preserves membership in `-ℝ^ι_+ + ℒ(y₀)` since `ℒ(y₀)` is a linear
subspace (`AL-2026.tex`, lines 784 and 795). -/
theorem sub_self_mem_nonposAddLineCone_iff {ι : Type*} (y₀ z : ι → ℝ) :
    z - y₀ ∈ nonposAddLineCone y₀ ↔ z ∈ nonposAddLineCone y₀ := by
  constructor
  · rintro ⟨w, hw, a, hza⟩
    refine ⟨w, hw, a + 1, fun i ↦ ?_⟩
    have hi := hza i
    simp only [Pi.sub_apply] at hi
    linarith
  · rintro ⟨w, hw, a, hza⟩
    refine ⟨w, hw, a - 1, fun i ↦ ?_⟩
    simp only [Pi.sub_apply]
    have hi := hza i
    linarith

/-- The relaxed feasible set `\widetilde{C}` around `x₀` (`AL-2026.tex`, line 735). -/
def relaxedFeasibleSet {E ι κ : Type*} (K : Set E) (g : ι → E → ℝ) (h : κ → E → ℝ)
    (x₀ : E) : Set E :=
  {x ∈ K | (fun i ↦ g i x) ∈ nonposAddLineCone (fun i ↦ g i x₀) ∧ ∀ j, h j x = 0}

/-- Definitional unfolding of `relaxedFeasibleSet`. -/
theorem relaxedFeasibleSet_def {E ι κ : Type*} (K : Set E) (g : ι → E → ℝ) (h : κ → E → ℝ)
    (x₀ : E) :
    relaxedFeasibleSet K g h x₀ =
      {x ∈ K | (fun i ↦ g i x) ∈ nonposAddLineCone (fun i ↦ g i x₀) ∧ ∀ j, h j x = 0} := (rfl)

@[simp, grind =] theorem mem_relaxedFeasibleSet_iff {E ι κ : Type*} {K : Set E} {g : ι → E → ℝ}
    {h : κ → E → ℝ} {x₀ x : E} :
    x ∈ relaxedFeasibleSet K g h x₀ ↔
      x ∈ K ∧ (fun i ↦ g i x) ∈ nonposAddLineCone (fun i ↦ g i x₀) ∧ ∀ j, h j x = 0 := (Iff.rfl)

/-- Every feasible point in `C'` belongs to the relaxed feasible set `\widetilde{C}`. -/
theorem feasibleSetEqIneq_subset_relaxedFeasibleSet {E ι κ : Type*} (K : Set E)
    (g : ι → E → ℝ) (h : κ → E → ℝ) (x₀ : E) :
    feasibleSetEqIneq K g h ⊆ relaxedFeasibleSet K g h x₀ :=
  fun _ hx ↦ ⟨hx.1, nonpos_mem_nonposAddLineCone _ hx.2.1, hx.2.2⟩

/-- The joint descent cone `\widehat{C} = (ℝ_- \ {0}) × (-ℝ^ι_+ + ℒ(y₀)) × {0}`
(`AL-2026.tex`, `\eqref{C:hat}`). -/
def jointDescentCone {ι κ : Type*} (y₀ : ι → ℝ) : Set (ℝ × (ι → ℝ) × (κ → ℝ)) :=
  {p | p.1 < 0 ∧ p.2.1 ∈ nonposAddLineCone y₀ ∧ p.2.2 = 0}

/-- Definitional unfolding of `jointDescentCone`. -/
theorem jointDescentCone_def {ι κ : Type*} (y₀ : ι → ℝ) :
    jointDescentCone (κ := κ) y₀ =
      {p | p.1 < 0 ∧ p.2.1 ∈ nonposAddLineCone y₀ ∧ p.2.2 = 0} := (rfl)

@[simp, grind =] theorem mem_jointDescentCone_iff {ι κ : Type*} {y₀ : ι → ℝ}
    {p : ℝ × (ι → ℝ) × (κ → ℝ)} :
    p ∈ jointDescentCone y₀ ↔ p.1 < 0 ∧ p.2.1 ∈ nonposAddLineCone y₀ ∧ p.2.2 = 0 := (Iff.rfl)

private theorem jointDescentCone_not_mem_deriv {E ι κ : Type*} [Sub E]
    [Fintype ι] [Fintype κ] {K : Set E} {g : ι → E → ℝ}
    {e : ι → E → E → ℝ} {x₀ : E} {f' : E → ℝ} {g' : ι → E → ℝ} {h' : κ → E → ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀))
    (hu_comp : ∑ i, u i * g i x₀ = 0) {x : E} (hx : x ∈ K) :
    (f' (x - x₀), (fun i ↦ g' i (x - x₀)), (fun j ↦ h' j (x - x₀))) -
      ((0 : ℝ), (fun i ↦ e i x x₀), (0 : κ → ℝ)) ∉
      jointDescentCone (fun i ↦ g i x₀) := by
  rintro ⟨hf_neg, hg_cone, hh_zero⟩
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at hf_neg hg_cone hh_zero
  obtain ⟨w, hw, a, hga⟩ := hg_cone
  have hsum_g : ∑ i, u i * (g' i (x - x₀) - e i x x₀) ≤ 0 := by
    have hrew : ∑ i, u i * (g' i (x - x₀) - e i x x₀) =
        -(∑ i, u i * w i) + a * (∑ i, u i * g i x₀) := by
      calc
        ∑ i, u i * (g' i (x - x₀) - e i x x₀)
          = ∑ i, u i * (-w i + a * g i x₀) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi := hga i
              simp only [Pi.sub_apply] at hi
              rw [hi]
        _ = ∑ i, (-(u i * w i) + a * (u i * g i x₀)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -(∑ i, u i * w i) + a * (∑ i, u i * g i x₀) := by
              rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hrew, hu_comp, mul_zero, add_zero, Left.neg_nonpos_iff]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nonneg i) (hw i)
  have hsum_h : ∑ j, v j * h' j (x - x₀) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : h' j (x - x₀) = 0 := congr_fun hh_zero j
    rw [hj, mul_zero]
  have hstat_x := h_stat x hx
  have hsplit : ∑ i, u i * (g' i (x - x₀) - e i x x₀) =
      (∑ i, u i * g' i (x - x₀)) - ∑ i, u i * e i x x₀ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  linarith

private theorem jointDescentCone_mem_diff_iff {E ι κ : Type*} {g : ι → E → ℝ}
    {h : κ → E → ℝ} {x₀ : E} (hh₀ : ∀ j, h j x₀ = 0) {f : E → ℝ} {x : E} :
    ((f x, (fun i ↦ g i x), (fun j ↦ h j x)) -
        (f x₀, (fun i ↦ g i x₀), (fun j ↦ h j x₀)) ∈
      jointDescentCone (fun i ↦ g i x₀)) ↔
      f x < f x₀ ∧ (fun i ↦ g i x) ∈ nonposAddLineCone (fun i ↦ g i x₀) ∧ ∀ j, h j x = 0 := by
  simp only [mem_jointDescentCone_iff, Prod.fst_sub, Prod.snd_sub, sub_lt_zero,
    sub_self_mem_nonposAddLineCone_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hdiff j
    have hj := congr_fun hdiff j
    simp only [Pi.sub_apply, Pi.zero_apply, hh₀ j, sub_zero] at hj
    exact hj
  · intro hx
    ext j
    simp [hx j, hh₀ j]

/-- Theorem 16 (`\label{main:theo2}`, `AL-2026.tex:725-805`): under the generalized Fritz-John /
KKT multiplier conditions at `x₀ ∈ C'`, `x₀` is a global minimizer of `f` on the relaxed
feasible set `\widetilde{C}` if and only if `(f, g, h)` is `\widehat{C}`-`(0, e, 0)`-quasiconvex
at `x₀` on `K`. (Note: nonnegativity/symmetry of `e` and nontriviality `(u, v) ≠ (0, 0)` from the
paper's hypotheses are not algebraically required for this equivalence.) -/
theorem isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K : Set E} {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {e : ι → E → E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ feasibleSetEqIneq K g h)
    {f' : E → ℝ} {g' : ι → E → ℝ} {h' : κ → E → ℝ}
    (hf_deriv : ∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀)))
    (hg_deriv : ∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀)))
    (hh_deriv : ∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀)))
    {u : ι → ℝ} {v : κ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀))
    (hu_comp : ∑ i, u i * g i x₀ = 0) :
    IsRealGlobalMinOn f (relaxedFeasibleSet K g h x₀) x₀ ↔
      IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
        (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : κ → ℝ))) K
        (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀ := by
  have hprod_deriv : ∀ x ∈ K,
      HasDirDerivAt (fun z ↦ (f z, (fun i ↦ g i z), (fun j ↦ h j z))) x₀ (x - x₀)
        (f' (x - x₀), (fun i ↦ g' i (x - x₀)), (fun j ↦ h' j (x - x₀))) :=
    fun x hx ↦ hasDirDerivAt_prodMk (hf_deriv x hx)
      (hasDirDerivAt_prodMk (hasDirDerivAt_pi fun i ↦ hg_deriv i x hx)
        (hasDirDerivAt_pi fun j ↦ hh_deriv j x hx))
  rw [isConeEQuasiconvexAt_iff_of_hasDirDerivAt
    (φ' := fun w ↦ (f' w, (fun i ↦ g' i w), (fun j ↦ h' j w))) hprod_deriv]
  have hx₀_rel : x₀ ∈ relaxedFeasibleSet K g h x₀ :=
    feasibleSetEqIneq_subset_relaxedFeasibleSet K g h x₀ hx₀
  constructor
  · rintro hmin x hxK hmem
    rw [isRealGlobalMinOn_iff] at hmin
    rw [jointDescentCone_mem_diff_iff hx₀.2.2] at hmem
    have hlt := hmin.2 x ⟨hxK, hmem.2.1, hmem.2.2⟩
    exact absurd hmem.1 (not_lt_of_ge hlt)
  · intro hqcx
    refine isRealGlobalMinOn_iff.2 ⟨hx₀_rel, fun x hxC ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : (f x, (fun i ↦ g i x), (fun j ↦ h j x)) -
        (f x₀, (fun i ↦ g i x₀), (fun j ↦ h j x₀)) ∈
        jointDescentCone (fun i ↦ g i x₀) :=
      (jointDescentCone_mem_diff_iff hx₀.2.2).2 ⟨hlt, hxC.2.1, hxC.2.2⟩
    exact jointDescentCone_not_mem_deriv hu_nonneg h_stat hu_comp hxC.1 (hqcx x hxC.1 hmem)

/-- Gâteaux-differentiable specialization of **Theorem 16** (`\label{main:theo2}`,
`AL-2026.tex:725-805`) with continuous linear derivatives `f'`, `g' i`, `h' j : StrongDual ℝ E`. -/
theorem isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt_gateaux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K : Set E} {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {e : ι → E → E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ feasibleSetEqIneq K g h)
    {f' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E}
    (hf_deriv : ∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀)))
    (hg_deriv : ∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀)))
    (hh_deriv : ∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀)))
    {u : ι → ℝ} {v : κ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤
        (f' + ∑ i, u i • g' i + ∑ j, v j • h' j) (x - x₀))
    (hu_comp : ∑ i, u i * g i x₀ = 0) :
    IsRealGlobalMinOn f (relaxedFeasibleSet K g h x₀) x₀ ↔
      IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
        (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : κ → ℝ))) K
        (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀ := by
  have h_stat' : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀) := by
    intro x hx
    simpa [add_apply, sum_apply, smul_apply, smul_eq_mul] using h_stat x hx
  exact isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt
    hx₀ hf_deriv hg_deriv hh_deriv hu_nonneg h_stat' hu_comp

/-- Corollary 17 (`\label{jahn}`, `AL-2026.tex:810-819`): if `(f, g, h)` is
`\widehat{C}`-`(0, e, 0)`-quasiconvex at `x₀ ∈ C'` under the multiplier conditions of Theorem 16,
then `x₀` is a global minimizer of `f` on the constrained feasible set `C'`. -/
theorem isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K : Set E} {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {e : ι → E → E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ feasibleSetEqIneq K g h)
    {f' : E → ℝ} {g' : ι → E → ℝ} {h' : κ → E → ℝ}
    (hf_deriv : ∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀)))
    (hg_deriv : ∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀)))
    (hh_deriv : ∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀)))
    {u : ι → ℝ} {v : κ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀))
    (hu_comp : ∑ i, u i * g i x₀ = 0)
    (hqcx : IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
      (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : κ → ℝ))) K
      (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀) :
    IsRealGlobalMinOn f (feasibleSetEqIneq K g h) x₀ := by
  have hrel := isRealGlobalMinOn_iff.1
    ((isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt
      hx₀ hf_deriv hg_deriv hh_deriv hu_nonneg h_stat hu_comp).2 hqcx)
  exact isRealGlobalMinOn_iff.2
    ⟨hx₀, fun x hx ↦ hrel.2 x (feasibleSetEqIneq_subset_relaxedFeasibleSet K g h x₀ hx)⟩

/-- Gâteaux-differentiable specialization of **Corollary 17** (`\label{jahn}`,
`AL-2026.tex:810-819`). -/
theorem isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt_gateaux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {K : Set E} {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {e : ι → E → E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ feasibleSetEqIneq K g h)
    {f' : StrongDual ℝ E} {g' : ι → StrongDual ℝ E} {h' : κ → StrongDual ℝ E}
    (hf_deriv : ∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀)))
    (hg_deriv : ∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀)))
    (hh_deriv : ∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀)))
    {u : ι → ℝ} {v : κ → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i)
    (h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤
        (f' + ∑ i, u i • g' i + ∑ j, v j • h' j) (x - x₀))
    (hu_comp : ∑ i, u i * g i x₀ = 0)
    (hqcx : IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
      (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : κ → ℝ))) K
      (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀) :
    IsRealGlobalMinOn f (feasibleSetEqIneq K g h) x₀ := by
  have hrel := isRealGlobalMinOn_iff.1
    ((isRealGlobalMinOn_relaxedFeasibleSet_iff_isConeEQuasiconvexAt_gateaux
      hx₀ hf_deriv hg_deriv hh_deriv hu_nonneg h_stat hu_comp).2 hqcx)
  exact isRealGlobalMinOn_iff.2
    ⟨hx₀, fun x hx ↦ hrel.2 x (feasibleSetEqIneq_subset_relaxedFeasibleSet K g h x₀ hx)⟩

/-- Non-degenerate two-dimensional witness (`E = ℝ × ℝ`) verifying jointly that the hypotheses
of **Theorem 16** and **Corollary 17** are satisfiable on a problem with non-quasiconvex
inequality constraint `g(x, y) = -x - y^2 ≤ 0`, equality constraint `h(x, y) = y = 0`, and
nonzero error bifunction `e((x₁, y₁), (x₂, y₂)) = (y₁ - y₂)^2`. -/
theorem exists_joint_witness_theorem16 :
    ∃ (K : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (g : Unit → (ℝ × ℝ) → ℝ) (h : Unit → (ℝ × ℝ) → ℝ)
      (e : Unit → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (x₀ : ℝ × ℝ)
      (f' : (ℝ × ℝ) → ℝ) (g' : Unit → (ℝ × ℝ) → ℝ) (h' : Unit → (ℝ × ℝ) → ℝ)
      (u : Unit → ℝ) (v : Unit → ℝ),
      x₀ ∈ feasibleSetEqIneq K g h ∧
      (∀ i, IsRealErrorBifunction (e i)) ∧
      (∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀))) ∧
      (∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀))) ∧
      (∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀))) ∧
      (∀ i, 0 ≤ u i) ∧
      ((∃ i, u i ≠ 0) ∨ (∃ j, v j ≠ 0)) ∧
      (∀ x ∈ K,
        ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀)) ∧
      (∑ i, u i * g i x₀ = 0) ∧
      IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
        (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : Unit → ℝ))) K
        (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀ ∧
      IsRealGlobalMinOn f (feasibleSetEqIneq K g h) x₀ := by
  let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  let f : (ℝ × ℝ) → ℝ := fun p ↦ p.1 + p.2
  let g : Unit → (ℝ × ℝ) → ℝ := fun _ p ↦ -p.1 - p.2 ^ 2
  let h : Unit → (ℝ × ℝ) → ℝ := fun _ p ↦ p.2
  let e : Unit → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ p q ↦ |p.1 - q.1|
  let x₀ : ℝ × ℝ := (0, 0)
  let f' : (ℝ × ℝ) → ℝ := fun w ↦ w.1 + w.2
  let g' : Unit → (ℝ × ℝ) → ℝ := fun _ w ↦ -w.1
  let h' : Unit → (ℝ × ℝ) → ℝ := fun _ w ↦ w.2
  let u : Unit → ℝ := fun _ ↦ 1 / 2
  let v : Unit → ℝ := fun _ ↦ -1
  have hx₀ : x₀ ∈ feasibleSetEqIneq K g h := by
    simp [K, x₀, g, h]
  have he : ∀ i, IsRealErrorBifunction (e i) := fun _ ↦
    isRealErrorBifunction_iff.2 ⟨fun p q ↦ abs_nonneg _, fun p q ↦ abs_sub_comm p.1 q.1⟩
  have hf_deriv : ∀ x ∈ K, HasDirDerivAt f x₀ (x - x₀) (f' (x - x₀)) := by
    intro x _
    rw [hasDirDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, f, f', x₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, zero_add, add_zero, sub_zero]
    field_simp [ht.ne']
  have hg_deriv : ∀ i, ∀ x ∈ K, HasDirDerivAt (g i) x₀ (x - x₀) (g' i (x - x₀)) := by
    intro _ x _
    rw [hasDirDerivAt_iff]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ -x.1 - t * x.2 ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (g' () (x - x₀))) := by
      have hsub : g' () (x - x₀) = -x.1 := by simp [g', x₀]
      rw [hsub]
      have hcont : Continuous (fun t : ℝ ↦ -x.1 - t * x.2 ^ 2) :=
        continuous_const.sub (continuous_id.mul continuous_const)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, g, x₀, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, zero_add, sub_zero, neg_zero]
    field_simp [ht.ne']
    ring
  have hh_deriv : ∀ j, ∀ x ∈ K, HasDirDerivAt (h j) x₀ (x - x₀) (h' j (x - x₀)) := by
    intro _ x _
    rw [hasDirDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [smul_eq_mul, h, h', x₀, Prod.snd_add, Prod.snd_sub,
      Prod.smul_snd, zero_add, sub_zero]
    field_simp [ht.ne']
  have hu_nonneg : ∀ i, 0 ≤ u i := fun _ ↦ by norm_num [u]
  have huv : (∃ i, u i ≠ 0) ∨ (∃ j, v j ≠ 0) := Or.inl ⟨(), by norm_num [u]⟩
  have h_stat : ∀ x ∈ K,
      ∑ i, u i * e i x x₀ ≤ f' (x - x₀) + ∑ i, u i * g' i (x - x₀) + ∑ j, v j * h' j (x - x₀) := by
    intro x hx
    have hx1 : 0 ≤ x.1 := hx.1
    simp only [Finset.univ_unique, Finset.sum_singleton, e, f', g', h', u, v, x₀,
      Prod.fst_sub, Prod.snd_sub, sub_zero, abs_of_nonneg hx1]
    linarith
  have hu_comp : ∑ i, u i * g i x₀ = 0 := by simp [u, g, x₀]
  have hqcx : IsConeEQuasiconvexAt (jointDescentCone (fun i ↦ g i x₀))
      (fun x y ↦ ((0 : ℝ), (fun i ↦ e i x y), (0 : Unit → ℝ))) K
      (fun x ↦ (f x, (fun i ↦ g i x), (fun j ↦ h j x))) x₀ := by
    have hprod : ∀ x ∈ K,
        HasDirDerivAt (fun z ↦ (f z, (fun i ↦ g i z), (fun j ↦ h j z))) x₀ (x - x₀)
          (f' (x - x₀), (fun i ↦ g' i (x - x₀)), (fun j ↦ h' j (x - x₀))) :=
      fun x hx ↦ hasDirDerivAt_prodMk (hf_deriv x hx)
        (hasDirDerivAt_prodMk (hasDirDerivAt_pi fun i ↦ hg_deriv i x hx)
          (hasDirDerivAt_pi fun j ↦ hh_deriv j x hx))
    rw [isConeEQuasiconvexAt_iff_of_hasDirDerivAt
      (φ' := fun w ↦ (f' w, (fun i ↦ g' i w), (fun j ↦ h' j w))) hprod]
    intro x _ hmem
    rw [jointDescentCone_mem_diff_iff (fun _ ↦ by simp [h, x₀])] at hmem
    obtain ⟨hf_lt, hg_cone, hh_zero⟩ := hmem
    obtain ⟨w, hw, a, hga⟩ := hg_cone
    have hx2 : x.2 = 0 := hh_zero ()
    have hw0 := hw ()
    have hga0 := hga ()
    simp only [g, x₀, neg_zero] at hga0
    rw [hx2] at hga0
    dsimp [f, x₀] at hf_lt
    linarith
  have hmin := isRealGlobalMinOn_feasibleSetEqIneq_of_isConeEQuasiconvexAt
    hx₀ hf_deriv hg_deriv hh_deriv hu_nonneg h_stat hu_comp hqcx
  exact ⟨K, f, g, h, e, x₀, f', g', h', u, v,
    hx₀, he, hf_deriv, hg_deriv, hh_deriv, hu_nonneg, huv, h_stat, hu_comp, hqcx, hmin⟩

end ConeEQuasiconvexity

/-! ### Generalized KKT Points and Sufficient Optimality (Theorem 18 and Corollary 19) -/

section SufficientKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `x₀` together with multipliers `u : ι → ℝ` is a *generalized KKT point*
(`AL-2026.tex`, `\eqref{KKT:point}`) for minimizing `f` over `feasibleSetIneq K g` with error
bifunctions `e : ι → E → E → ℝ` if `∀ i, 0 ≤ u i`, `∀ i, g i x₀ ≤ 0`, `∑ i, u i * g i x₀ = 0`,
and `∑ i, u i * e i x x₀ ≤ ⟪gradient f x₀ + ∑ i, u i • gradient (g i) x₀, x - x₀⟫_ℝ`
for all `x ∈ feasibleSetIneq K g`. -/
def IsGeneralizedKKTPoint {ι : Type*} [Fintype ι] (K : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (e : ι → E → E → ℝ) (x₀ : E) (u : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧
  (∀ i, g i x₀ ≤ 0) ∧
  (∑ i, u i * g i x₀ = 0) ∧
  ∀ x ∈ feasibleSetIneq K g,
    ∑ i, u i * e i x x₀ ≤ inner ℝ (gradient f x₀ + ∑ i, u i • gradient (g i) x₀) (x - x₀)

/-- Definitional unfolding of `IsGeneralizedKKTPoint`. -/
theorem isGeneralizedKKTPoint_def {ι : Type*} [Fintype ι] (K : Set E) (f : E → ℝ)
    (g : ι → E → ℝ) (e : ι → E → E → ℝ) (x₀ : E) (u : ι → ℝ) :
    IsGeneralizedKKTPoint K f g e x₀ u =
      ((∀ i, 0 ≤ u i) ∧
       (∀ i, g i x₀ ≤ 0) ∧
       (∑ i, u i * g i x₀ = 0) ∧
       ∀ x ∈ feasibleSetIneq K g,
         ∑ i, u i * e i x x₀ ≤
           inner ℝ (gradient f x₀ + ∑ i, u i • gradient (g i) x₀) (x - x₀)) := (rfl)

@[simp, grind =] theorem isGeneralizedKKTPoint_iff {ι : Type*} [Fintype ι] {K : Set E}
    {f : E → ℝ} {g : ι → E → ℝ} {e : ι → E → E → ℝ} {x₀ : E} {u : ι → ℝ} :
    IsGeneralizedKKTPoint K f g e x₀ u ↔
      (∀ i, 0 ≤ u i) ∧
      (∀ i, g i x₀ ≤ 0) ∧
      (∑ i, u i * g i x₀ = 0) ∧
      ∀ x ∈ feasibleSetIneq K g,
        ∑ i, u i * e i x x₀ ≤
          inner ℝ (gradient f x₀ + ∑ i, u i • gradient (g i) x₀) (x - x₀) := (Iff.rfl)

/-- Theorem 18 (`\label{theo:suff}`, `AL-2026.tex:835-891`): if `f` is pseudoconvex on
`feasibleSetIneq K g`, each `g i` is `e i`-quasiconvex on `K` and differentiable at `x₀ ∈ K`, and
`(x₀, u)` is a generalized KKT point, then `x₀` is a global minimizer of `f` on
`feasibleSetIneq K g`. (Openness of `K` and convexity of `feasibleSetIneq K g` from the paper's
statement are not required once `IsRealEQuasiconvexOn` provides convexity of `K` and
`IsPseudoconvexOn` provides differentiability of `f` on `feasibleSetIneq K g`.) -/
theorem isRealGlobalMinOn_of_isGeneralizedKKTPoint
    {ι : Type*} [Fintype ι] {K : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {e : ι → E → E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ K) {u : ι → ℝ}
    (hf_pseudo : IsPseudoconvexOn (feasibleSetIneq K g) f)
    (hg_qcx : ∀ i, IsRealEQuasiconvexOn (e i) K (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x₀)
    (hkkt : IsGeneralizedKKTPoint K f g e x₀ u) :
    IsRealGlobalMinOn f (feasibleSetIneq K g) x₀ := by
  obtain ⟨hu_nonneg, hg₀, hu_comp, hstat⟩ := hkkt
  have hx₀C : x₀ ∈ feasibleSetIneq K g := ⟨hx₀, hg₀⟩
  have hcomp_term : ∀ i, u i = 0 ∨ g i x₀ = 0 := by
    have hall : ∀ i ∈ Finset.univ, -(u i * g i x₀) = 0 := by
      rw [← Finset.sum_eq_zero_iff_of_nonneg]
      · simp [Finset.sum_neg_distrib, hu_comp]
      · intro i _
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hu_nonneg i) (hg₀ i))
    intro i
    have hi : u i * g i x₀ = 0 := neg_eq_zero.1 (hall i (Finset.mem_univ i))
    exact mul_eq_zero.1 hi
  refine isRealGlobalMinOn_iff.2 ⟨hx₀C, fun x hx ↦ ?_⟩
  have hsum_g : ∑ i, u i * inner ℝ (gradient (g i) x₀) (x - x₀) ≤ ∑ i, u i * e i x x₀ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hcomp_term i with hui | hgi
    · simp [hui]
    · have hgle : g i x ≤ g i x₀ := by linarith [hx.2 i]
      have hgrad_le := (hg_qcx i).inner_gradient_sub_le hx₀ hx.1 (hg_diff i) hgle
      rw [(hg_qcx i).isRealErrorBifunction.symm x₀ x] at hgrad_le
      exact mul_le_mul_of_nonneg_left hgrad_le (hu_nonneg i)
  have hinner_expand :
      inner ℝ (gradient f x₀ + ∑ i, u i • gradient (g i) x₀) (x - x₀) =
        inner ℝ (gradient f x₀) (x - x₀) +
          ∑ i, u i * inner ℝ (gradient (g i) x₀) (x - x₀) := by
    rw [inner_add_left, sum_inner]
    refine congrArg (inner ℝ (gradient f x₀) (x - x₀) + ·) ?_
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  have hstat_x := hstat x hx
  rw [hinner_expand] at hstat_x
  exact hf_pseudo.le_of_inner_nonneg hx₀C hx (by linarith)

/-- Corollary 19 (`\label{coro:suff}`, `AL-2026.tex:895-898`, Mangasarian's sufficiency theorem):
if `K` is convex, `f` is pseudoconvex on `feasibleSetIneq K g`, each `g i` is quasiconvex on `K`
and differentiable at `x₀ ∈ K`, and `(x₀, u)` satisfies the standard KKT conditions, then `x₀` is
a global minimizer of `f` on `feasibleSetIneq K g`. -/
theorem isRealGlobalMinOn_of_kkt_quasiconvex
    {ι : Type*} [Fintype ι] {K : Set E} (hK_conv : Convex ℝ K)
    {f : E → ℝ} {g : ι → E → ℝ} {x₀ : E} (hx₀ : x₀ ∈ K) {u : ι → ℝ}
    (hf_pseudo : IsPseudoconvexOn (feasibleSetIneq K g) f)
    (hg_qcx : ∀ i, QuasiconvexOn ℝ K (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x₀)
    (hkkt : IsGeneralizedKKTPoint K f g (fun _ _ _ ↦ 0) x₀ u) :
    IsRealGlobalMinOn f (feasibleSetIneq K g) x₀ := by
  have hg_eqcx : ∀ i, IsRealEQuasiconvexOn (fun _ _ ↦ 0) K (g i) := by
    intro i
    refine isRealEQuasiconvexOn_iff.2 ⟨hK_conv,
      isRealErrorBifunction_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩,
      fun x hx y hy t ht0 ht1 ↦ ?_⟩
    have hle := (quasiconvexOn_iff_le_max.1 (hg_qcx i)).2 hx hy ht0.le
      (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
    simpa using hle
  exact isRealGlobalMinOn_of_isGeneralizedKKTPoint hx₀ hf_pseudo hg_eqcx hg_diff hkkt

end SufficientKKT

/-! ### Example 20: Sine-Constrained Minimization on `(-π, π)` -/

section Example20

/-- In Example 20 (`AL-2026.tex`, line 903), the feasible set `{x ∈ (-π, π) | sin x ≤ 0}`
equals `(-π, 0]`. -/
theorem feasibleSetIneq_example20 :
    feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin) =
      Set.Ioc (-Real.pi) 0 := by
  ext x
  simp only [mem_feasibleSetIneq_iff, Set.mem_Ioo, Set.mem_Ioc, forall_const]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hsin⟩
    refine ⟨hx1, ?_⟩
    by_contra hpos
    push Not at hpos
    have hgt := Real.sin_pos_of_pos_of_lt_pi hpos hx2
    linarith
  · rintro ⟨hx1, hx2⟩
    refine ⟨⟨hx1, lt_of_le_of_lt hx2 Real.pi_pos⟩, ?_⟩
    rcases eq_or_lt_of_le hx2 with rfl | hneg
    · simp
    · have hpos1 : 0 < -x := neg_pos.2 hneg
      have hpos2 : -x < Real.pi := by linarith
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpos1 hpos2
      rw [Real.sin_neg] at hsin_pos
      linarith

/-- In Example 20 (`AL-2026.tex`, line 906), `sin` is not quasiconvex on `(-π, π)`. -/
theorem not_quasiconvexOn_sin_Ioo :
    ¬ QuasiconvexOn ℝ (Set.Ioo (-Real.pi) Real.pi) Real.sin := by
  intro hq
  have hx : Real.pi / 6 ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  have hy : 5 * Real.pi / 6 ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]
  have hmid := (quasiconvexOn_iff_le_max.1 hq).2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (Real.pi / 6) + (1 / 2 : ℝ) • (5 * Real.pi / 6) = Real.pi / 2 := by
    simp only [smul_eq_mul]
    ring
  have hsin_y : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    have hsub : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [hsub, Real.sin_pi_sub, Real.sin_pi_div_six]
  rw [hcomb, Real.sin_pi_div_two, Real.sin_pi_div_six, hsin_y] at hmid
  norm_num at hmid

/-- In Example 20 (`AL-2026.tex`, line 906), `sin` is `e`-quasiconvex on `(-π, π)` with
`e x y = 2 * |x - y|`. -/
theorem isRealEQuasiconvexOn_sin_Ioo :
    IsRealEQuasiconvexOn (fun x y : ℝ ↦ 2 * |x - y|) (Set.Ioo (-Real.pi) Real.pi) Real.sin := by
  have hlip : LipschitzWith 1 Real.sin := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun _ ↦ Real.differentiableAt_sin) fun x ↦ ?_
    rw [(Real.hasDerivAt_sin x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  have hbase := LipschitzWith.isRealEQuasiconvexOn (convex_Ioo (-Real.pi) Real.pi) hlip
  simpa [Real.norm_eq_abs] using hbase

/-- In Example 20 (`AL-2026.tex`, `\eqref{KKT1ex}`, lines 908–912), `(0, u₁)` is a generalized
KKT point whenever `0 ≤ u₁ ≤ 1 / 3`. -/
theorem isGeneralizedKKTPoint_example20 {u₁ : ℝ} (hu₀ : 0 ≤ u₁) (hu₁ : u₁ ≤ 1 / 3) :
    IsGeneralizedKKTPoint (Set.Ioo (-Real.pi) Real.pi) (fun x : ℝ ↦ -x)
      (fun _ : Unit ↦ Real.sin) (fun _ : Unit ↦ fun x y ↦ 2 * |x - y|) 0
      (fun _ : Unit ↦ u₁) := by
  have hgrad_f : gradient (fun x : ℝ ↦ -x) 0 = -1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ -x) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    rw [gradient_eq_deriv, hd.deriv]
    simp
  have hgrad_g : gradient Real.sin 0 = 1 := by
    rw [gradient_eq_deriv, (Real.hasDerivAt_sin 0).deriv, Real.cos_zero]
    simp
  refine ⟨fun _ ↦ hu₀, fun _ ↦ by simp, by simp, fun x hx ↦ ?_⟩
  rw [feasibleSetIneq_example20] at hx
  simp only [Finset.univ_unique, Finset.sum_singleton, hgrad_f, hgrad_g, smul_eq_mul, mul_one,
    sub_zero, RCLike.inner_apply, conj_trivial, abs_of_nonpos hx.2]
  nlinarith [hx.2]

/-- In Example 20 (`AL-2026.tex`, line 912), `x₀ = 0` is a global minimizer of `f x = -x` on
`{x ∈ (-π, π) | sin x ≤ 0}` by Theorem 18. -/
theorem isRealGlobalMinOn_example20 :
    IsRealGlobalMinOn (fun x : ℝ ↦ -x)
      (feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin)) 0 := by
  have hx₀ : (0 : ℝ) ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
  have hC_conv : Convex ℝ
      (feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin)) := by
    rw [feasibleSetIneq_example20]
    exact convex_Ioc (-Real.pi) 0
  have hf_conv : ConvexOn ℝ
      (feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin))
      (fun x : ℝ ↦ -x) :=
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn hC_conv
  have hf_pseudo : IsPseudoconvexOn
      (feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin))
      (fun x : ℝ ↦ -x) :=
    ConvexOn.isPseudoconvexOn hf_conv fun _ _ ↦ differentiableAt_id.neg
  exact isRealGlobalMinOn_of_isGeneralizedKKTPoint hx₀ hf_pseudo
    (fun _ ↦ isRealEQuasiconvexOn_sin_Ioo)
    (fun _ ↦ Real.differentiableAt_sin)
    (isGeneralizedKKTPoint_example20 (by norm_num) le_rfl)

/-- In Example 20 (`AL-2026.tex`, line 906), `realArgminOn (fun x ↦ -x) C = {0}`. -/
theorem realArgminOn_example20_eq :
    realArgminOn (fun x : ℝ ↦ -x)
      (feasibleSetIneq (Set.Ioo (-Real.pi) Real.pi) (fun _ : Unit ↦ Real.sin)) = {0} := by
  ext x
  rw [mem_realArgminOn_iff, mem_singleton_iff]
  constructor
  · intro hmin
    have hmem : x ∈ Set.Ioc (-Real.pi) 0 := by
      rw [← feasibleSetIneq_example20]
      exact (isRealGlobalMinOn_iff.1 hmin).1
    have hle :=
      (isRealGlobalMinOn_iff.1 hmin).2 0 (isRealGlobalMinOn_iff.1 isRealGlobalMinOn_example20).1
    linarith [hmem.2]
  · rintro rfl
    exact isRealGlobalMinOn_example20

end Example20

end Papers.arxiv_2602_12455
