module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alonso Castillo-Ramirez, Luguis De Los
   Santos Baños, "Topological Dynamics of Pullback Maps on Full Shifts", arXiv:2607.06423,
   https://arxiv.org/abs/2607.06423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.CantorMetric
public import PaperLib.Dynamics.Topological.Sensitivity

/-!
# Pullback Maps on Full Shifts: Algebraic and Topological Foundations

This module develops generalized cellular automata, pullback maps, the fixed-identity-coordinate
obstruction to transitivity, invariant identity components, full-shift symmetry conjugacies, and
eventual periodicity under endomorphisms.

## Main declarations

* `leftShift` / `addLeftShift`: left shift action on configurations `G → A`.
* `IsPhiCellularAutomaton` / `IsAddPhiCellularAutomaton`: generalized `φ`-cellular automata.
* `pullback`: pullback map `pullback φ x = x ∘ φ`, continuity, iteration, and `φ`-CA witness.
* `pullback_iterate_apply_one`, `not_isTopologicallyTransitive_pullback`,
  `not_isPosTopologicallyTransitive_pullback`: fixed identity coordinate and non-transitivity.
* `idFiber` / `addIdFiber`, `restrictPullback` / `addRestrictPullback`,
  `exists_cylinder_subset_of_isOpen_idFiber`, `exists_insert_one_cylinder_subset_of_isOpen_idFiber`:
  closed invariant identity fibers, compactness, restricted pullbacks, and open cylinder bases.
* `autPullbackHomeomorph` / `addAutPullbackHomeomorph`, `permPostHomeomorph`: full-shift symmetry
  homeomorphisms and conjugacy invariance for equicontinuity, sensitivity, cofinite sensitivity,
  positive topological transitivity, topological transitivity, and topological mixing.
* `IsPeriodicUnder`, `IsEventuallyPeriodicUnder`, `isEventuallyPeriodicUnder_iff_finite_orbit`,
  `eventually_notMem_iterate_of_not_isEventuallyPeriodicUnder`, `isEventuallyPeriodicUnder_one`,
  `injective_of_forall_not_isEventuallyPeriodicUnder`, `isEventuallyPeriodicUnder_dichotomy`:
  eventual periodicity foundations.

## Source correspondence

Corresponds to Sections 2, 3, and 4 preliminaries of `paper_ver7.tex`
(Section 2: `leftShift`, `IsPhiCellularAutomaton`, `pullback`, `pullback_iterate_apply_one`,
`not_isTopologicallyTransitive_pullback`; Section 3 & Subsection 4.2: `idFiber`, `restrictPullback`,
`exists_cylinder_subset_of_isOpen_idFiber`; `\label{def:eventually-periodic}`:
`IsPeriodicUnder`, `IsEventuallyPeriodicUnder`, `isEventuallyPeriodicUnder_iff_finite_orbit`,
`injective_of_forall_not_isEventuallyPeriodicUnder`, `isEventuallyPeriodicUnder_dichotomy`;
`\label{rem:full-shift-symmetries}`: `autPullbackHomeomorph`, `permPostHomeomorph`, and conjugacy
invariance).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06423

open SymbolicDynamics.FullShift

/-! ### 1. Left Shift Action -/

section LeftShift

variable {G A : Type*} [Group G]

/-- The left shift action of `G` on `G → A`: `(leftShift g x) h = x (g⁻¹ * h)`. -/
@[to_additive addLeftShift
/-- The additive left shift action of `G` on `G → A`: `(addLeftShift g x) h = x (-g + h)`. -/]
def leftShift (g : G) (x : G → A) : G → A := fun h ↦ x (g⁻¹ * h)

@[to_additive addLeftShift_def]
lemma leftShift_def (g : G) (x : G → A) : leftShift g x = fun h ↦ x (g⁻¹ * h) := rfl

@[to_additive (attr := simp, grind =) addLeftShift_apply]
lemma leftShift_apply (g : G) (x : G → A) (h : G) : leftShift g x h = x (g⁻¹ * h) := rfl

@[to_additive (attr := simp) addLeftShift_zero]
lemma leftShift_one (x : G → A) : leftShift (1 : G) x = x := by ext h; simp

/-- `leftShift` defines a left action of `G` on `G → A`. -/
@[to_additive addLeftShift_add /-- `addLeftShift` defines a left action of `G` on `G → A`. -/]
lemma leftShift_mul (g₁ g₂ : G) (x : G → A) :
    leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x) := by ext h; simp [mul_assoc]

/-- `leftShift g` is continuous for the product topology. -/
@[to_additive (attr := fun_prop) continuous_addLeftShift
/-- `addLeftShift g` is continuous for the product topology. -/]
lemma continuous_leftShift [TopologicalSpace A] (g : G) : Continuous (leftShift (A := A) g) :=
  continuous_pi fun h ↦ continuous_apply (g⁻¹ * h)

end LeftShift

/-! ### 2. Generalized φ-Cellular Automata -/

section PhiCellularAutomaton

variable {G H A : Type*} [Group G] [Group H]

/-- A map `τ : (G → A) → (H → A)` is a generalized `φ`-cellular automaton for `φ : H →* G` if
there exist `S : Finset G` and `μ : (S → A) → A` with `τ x h = μ (fun s ↦ leftShift (φ h⁻¹) x s.1)`
for all `x, h`. -/
@[to_additive IsAddPhiCellularAutomaton /-- A map `τ : (G → A) → (H → A)` is a generalized
additive `φ`-cellular automaton for `φ : H →+ G` if there exist `S : Finset G` and `μ : (S → A) → A`
with `τ x h = μ (fun s ↦ addLeftShift (φ (-h)) x s.1)` for all `x, h`. -/]
def IsPhiCellularAutomaton (φ : H →* G) (τ : (G → A) → (H → A)) : Prop :=
  ∃ (S : Finset G) (μ : (S → A) → A), ∀ (x : G → A) (h : H),
    τ x h = μ (fun s ↦ leftShift (φ h⁻¹) x s.1)

@[to_additive isAddPhiCellularAutomaton_def]
lemma isPhiCellularAutomaton_def (φ : H →* G) (τ : (G → A) → (H → A)) :
    IsPhiCellularAutomaton φ τ = (∃ (S : Finset G) (μ : (S → A) → A), ∀ (x : G → A) (h : H),
      τ x h = μ (fun s ↦ leftShift (φ h⁻¹) x s.1)) := rfl

@[to_additive (attr := simp, grind =) isAddPhiCellularAutomaton_iff]
lemma isPhiCellularAutomaton_iff {φ : H →* G} {τ : (G → A) → (H → A)} :
    IsPhiCellularAutomaton φ τ ↔ ∃ (S : Finset G) (μ : (S → A) → A), ∀ (x : G → A) (h : H),
      τ x h = μ (fun s ↦ leftShift (φ h⁻¹) x s.1) := Iff.rfl

end PhiCellularAutomaton

/-! ### 3. Pullback Maps -/

section Pullback

/-- The pullback map `pullback φ : (G → A) → (H → A)` induced by `φ : H → G`:
`pullback φ x = x ∘ φ`. -/
def pullback {H G A : Type*} (φ : H → G) (x : G → A) : H → A := fun h ↦ x (φ h)

lemma pullback_def {H G A : Type*} (φ : H → G) (x : G → A) :
    pullback φ x = fun h ↦ x (φ h) := rfl

@[simp, grind =]
lemma pullback_apply {H G A : Type*} (φ : H → G) (x : G → A) (h : H) :
    pullback φ x h = x (φ h) := rfl

@[simp]
lemma pullback_id {G A : Type*} : pullback (A := A) (id : G → G) = id := rfl

/-- Pullback is contravariantly functorial under composition. -/
lemma pullback_comp {K H G A : Type*} (ψ : K → H) (φ : H → G) :
    pullback (A := A) (φ ∘ ψ) = pullback ψ ∘ pullback φ := rfl

@[simp]
lemma pullback_iterate {G A : Type*} (φ : G → G) (n : ℕ) :
    (pullback (A := A) φ)^[n] = pullback (φ^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ', ih, ← pullback_comp, ← Function.iterate_succ]

/-- Pullback along any map `φ : H → G` is continuous for the product topology. -/
@[fun_prop]
lemma continuous_pullback {H G A : Type*} [TopologicalSpace A] (φ : H → G) :
    Continuous (pullback (A := A) φ) := continuous_pi fun h ↦ continuous_apply (φ h)

/-- Every homomorphism `φ : H →* G` induces a `φ`-cellular automaton via `pullback φ`. -/
@[to_additive isAddPhiCellularAutomaton_pullback
/-- Every additive homomorphism `φ : H →+ G` induces an additive `φ`-CA via `pullback φ`. -/]
theorem isPhiCellularAutomaton_pullback {G H A : Type*} [Group G] [Group H] (φ : H →* G) :
    IsPhiCellularAutomaton (A := A) φ (pullback φ) := by
  refine ⟨{1}, fun y ↦ y ⟨1, Finset.mem_singleton_self 1⟩, fun x h ↦ ?_⟩
  simp [leftShift_apply]

end Pullback

/-! ### 4. Fixed Identity Coordinate and Global Non-Transitivity -/

section FixedIdentityCoordinate

@[to_additive]
private lemma iterate_map_one {G : Type*} [Monoid G] (φ : G →* G) (n : ℕ) : φ^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]

/-- Every iterate of the pullback of a monoid endomorphism fixes the coordinate at `1 : G`. -/
@[to_additive /-- Every iterate of the pullback of an additive monoid endomorphism fixes the
coordinate at `0 : G`. -/]
theorem pullback_iterate_apply_one {G A : Type*} [Monoid G] (φ : G →* G) (n : ℕ) (x : G → A) :
    (pullback φ)^[n] x 1 = x 1 := by
  rw [pullback_iterate, pullback_apply, iterate_map_one]

/-- On a full shift over a nontrivial discrete alphabet, the pullback of any monoid endomorphism
is never topologically transitive because the coordinate at `1` is fixed. -/
@[to_additive not_isTopologicallyTransitive_pullback_add /-- On a full shift over a nontrivial
discrete alphabet, the pullback of any additive monoid endomorphism is never topologically
transitive because the coordinate at `0` is fixed. -/]
theorem not_isTopologicallyTransitive_pullback {G A : Type*} [Monoid G] [TopologicalSpace A]
    [DiscreteTopology A] [Nontrivial A] (φ : G →* G) :
    ¬ Dynamics.IsTopologicallyTransitive (pullback (A := A) φ) := by
  rw [Dynamics.isTopologicallyTransitive_iff]
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let U : Set (G → A) := cylinder ({1} : Finset G) (fun _ ↦ a)
  let V : Set (G → A) := cylinder ({1} : Finset G) (fun _ ↦ b)
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := h U V (isOpen_cylinder _ _)
    ⟨fun _ ↦ a, fun _ _ ↦ rfl⟩ (isOpen_cylinder _ _) ⟨fun _ ↦ b, fun _ _ ↦ rfl⟩
  have h1 : (pullback φ)^[n] x 1 = b := hyV 1 (Finset.mem_singleton_self 1)
  have h2 : (pullback φ)^[n] x 1 = a := by
    rw [pullback_iterate_apply_one]
    exact hxU 1 (Finset.mem_singleton_self 1)
  exact hab (h2.symm.trans h1)

/-- On a full shift over a nontrivial discrete alphabet, the pullback of any monoid endomorphism
is never positively topologically transitive. -/
@[to_additive not_isPosTopologicallyTransitive_pullback_add /-- On a full shift over a nontrivial
discrete alphabet, the pullback of any additive monoid endomorphism is never positively
topologically transitive. -/]
theorem not_isPosTopologicallyTransitive_pullback {G A : Type*} [Monoid G] [TopologicalSpace A]
    [DiscreteTopology A] [Nontrivial A] (φ : G →* G) :
    ¬ Dynamics.IsPosTopologicallyTransitive (pullback (A := A) φ) :=
  fun h ↦ not_isTopologicallyTransitive_pullback φ h.isTopologicallyTransitive

end FixedIdentityCoordinate

/-! ### 5. Invariant Identity Components -/

section IdFiber

/-- The invariant identity component `{x : G → A | x 1 = a}` of configurations taking value `a`
at `1 : G`. -/
@[to_additive addIdFiber /-- The invariant identity component `{x : G → A | x 0 = a}` of
configurations taking value `a` at `0 : G`. -/]
def idFiber (A G : Type*) [One G] (a : A) : Set (G → A) := {x | x 1 = a}

@[to_additive addIdFiber_def]
lemma idFiber_def (A G : Type*) [One G] (a : A) : idFiber A G a = {x | x 1 = a} := rfl

@[to_additive (attr := simp, grind =) mem_addIdFiber_iff]
lemma mem_idFiber_iff {A G : Type*} [One G] {a : A} {x : G → A} :
    x ∈ idFiber A G a ↔ x 1 = a := Iff.rfl

@[to_additive (attr := simp) addIdFiber_apply_zero]
lemma idFiber_apply_one {A G : Type*} [One G] {a : A} (x : idFiber A G a) : x.1 1 = a := x.2

/-- The constant configuration `fun _ ↦ a` lies in `idFiber A G a`. -/
@[to_additive const_mem_addIdFiber
/-- The constant configuration `fun _ ↦ a` lies in `addIdFiber A G a`. -/]
lemma const_mem_idFiber {A G : Type*} [One G] (a : A) : (fun _ : G ↦ a) ∈ idFiber A G a := rfl

/-- Every identity fiber `idFiber A G a` is nonempty. -/
@[to_additive addIdFiber_nonempty /-- Every identity fiber `addIdFiber A G a` is nonempty. -/]
lemma idFiber_nonempty (A G : Type*) [One G] (a : A) : (idFiber A G a).Nonempty :=
  ⟨fun _ ↦ a, const_mem_idFiber a⟩

/-- When `A` is a `T₁` space, every identity fiber `idFiber A G a` is closed in `G → A`. -/
@[to_additive isClosed_addIdFiber
/-- When `A` is a `T₁` space, every identity fiber `addIdFiber A G a` is closed in `G → A`. -/]
lemma isClosed_idFiber (A G : Type*) [One G] [TopologicalSpace A] [T1Space A] (a : A) :
    IsClosed (idFiber A G a) := isClosed_singleton.preimage (continuous_apply 1)

/-- When `A` is compact and `T₁`, `idFiber A G a` is compact as a subspace. -/
@[to_additive compactSpace_addIdFiber
/-- When `A` is compact and `T₁`, `addIdFiber A G a` is compact as a subspace. -/]
lemma compactSpace_idFiber (A G : Type*) [One G] [TopologicalSpace A] [CompactSpace A] [T1Space A]
    (a : A) : CompactSpace (idFiber A G a) :=
  isCompact_iff_compactSpace.mp (isClosed_idFiber A G a).isCompact

/-- Pullback by any monoid endomorphism maps each identity fiber into itself. -/
@[to_additive mapsTo_pullback_addIdFiber
/-- Pullback by any additive monoid endomorphism maps each identity fiber into itself. -/]
lemma mapsTo_pullback_idFiber {A G : Type*} [Monoid G] (φ : G →* G) (a : A) :
    Set.MapsTo (pullback (A := A) φ) (idFiber A G a) (idFiber A G a) := fun _ hx ↦ by
  simpa [mem_idFiber_iff] using hx

/-- Restriction of `pullback φ` to the invariant identity component `idFiber A G a`. -/
@[to_additive addRestrictPullback
/-- Restriction of `pullback φ` to the invariant identity component `addIdFiber A G a`. -/]
def restrictPullback {A G : Type*} [Monoid G] (φ : G →* G) (a : A) :
    idFiber A G a → idFiber A G a :=
  fun x ↦ ⟨pullback φ x.1, mapsTo_pullback_idFiber φ a x.2⟩

@[to_additive addRestrictPullback_def]
lemma restrictPullback_def {A G : Type*} [Monoid G] (φ : G →* G) (a : A) (x : idFiber A G a) :
    restrictPullback (A := A) φ a x = ⟨pullback φ x.1, mapsTo_pullback_idFiber φ a x.2⟩ := rfl

@[to_additive (attr := simp, grind =) coe_addRestrictPullback]
lemma coe_restrictPullback {A G : Type*} [Monoid G] (φ : G →* G) (a : A) (x : idFiber A G a) :
    ((restrictPullback (A := A) φ a x : idFiber A G a) : G → A) = pullback φ x.1 := rfl

@[to_additive (attr := simp) coe_addRestrictPullback_iterate]
lemma coe_restrictPullback_iterate {A G : Type*} [Monoid G] (φ : G →* G) (a : A)
    (n : ℕ) (x : idFiber A G a) :
    ((restrictPullback (A := A) φ a)^[n] x : G → A) = (pullback φ)^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_restrictPullback, ih]

/-- The restricted pullback map `restrictPullback φ a` is continuous for the subspace topology. -/
@[to_additive (attr := fun_prop) continuous_addRestrictPullback /-- The restricted pullback map
`addRestrictPullback φ a` is continuous for the subspace topology. -/]
lemma continuous_restrictPullback {A G : Type*} [TopologicalSpace A] [Monoid G]
    (φ : G →* G) (a : A) : Continuous (restrictPullback (A := A) φ a) :=
  ((continuous_pullback φ).comp continuous_subtype_val).subtype_mk _

/-- Every open neighborhood of `x` in `idFiber A G a` contains the preimage of a cylinder set
whose support `F` excludes `1`. -/
@[to_additive exists_cylinder_subset_of_isOpen_addIdFiber /-- Every open neighborhood of `x` in
`addIdFiber A G a` contains the preimage of a cylinder set whose support `F` excludes `0`. -/]
theorem exists_cylinder_subset_of_isOpen_idFiber {A G : Type*} [One G] [TopologicalSpace A]
    {a : A} {U : Set (idFiber A G a)} (hU : IsOpen U)
    {x : idFiber A G a} (hx : x ∈ U) :
    ∃ F : Finset G, 1 ∉ F ∧ Subtype.val ⁻¹' cylinder F x.1 ⊆ U := by
  classical
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW x.1 hx
  refine ⟨I.erase 1, Finset.notMem_erase 1 I, fun y hy ↦ hpi fun i hi ↦ ?_⟩
  have hyi : y.1 i = x.1 i := by
    by_cases hi1 : i = 1
    · subst hi1; exact y.2.trans x.2.symm
    · exact hy i (Finset.mem_erase.mpr ⟨hi1, Finset.mem_coe.mp hi⟩)
  exact hyi ▸ (hu i (Finset.mem_coe.mp hi)).2

/-- Every open neighborhood of `x` in `idFiber A G a` contains the preimage of a cylinder set
whose support `F` contains `1`. -/
@[to_additive exists_insert_zero_cylinder_subset_of_isOpen_addIdFiber /-- Every open neighborhood
of `x` in `addIdFiber A G a` contains the preimage of a cylinder set whose support `F` contains
`0`. -/]
theorem exists_insert_one_cylinder_subset_of_isOpen_idFiber {A G : Type*} [One G]
    [TopologicalSpace A] {a : A} {U : Set (idFiber A G a)}
    (hU : IsOpen U) {x : idFiber A G a} (hx : x ∈ U) :
    ∃ F : Finset G, 1 ∈ F ∧ Subtype.val ⁻¹' cylinder F x.1 ⊆ U := by
  classical
  obtain ⟨F, _, hsub⟩ := exists_cylinder_subset_of_isOpen_idFiber hU hx
  exact ⟨insert 1 F, Finset.mem_insert_self 1 F, fun _ hy ↦
    hsub (mem_cylinder.mpr fun g hg ↦ mem_cylinder.mp hy g (Finset.mem_insert_of_mem hg))⟩

end IdFiber

/-! ### 6. Full-Shift Symmetries and Conjugacy Invariance -/

section Symmetries

/-- Pullback along a multiplicative automorphism `α : G ≃* G` is a self-homeomorphism of
`G → A`. -/
@[to_additive addAutPullbackHomeomorph /-- Pullback along an additive automorphism `α : G ≃+ G`
is a self-homeomorphism of `G → A`. -/]
def autPullbackHomeomorph {G A : Type*} [Mul G] [TopologicalSpace A] (α : G ≃* G) :
    (G → A) ≃ₜ (G → A) where
  toFun := pullback α
  invFun := pullback α.symm
  left_inv x := by ext g; simp
  right_inv x := by ext g; simp
  continuous_toFun := continuous_pullback α
  continuous_invFun := continuous_pullback α.symm

@[to_additive (attr := simp) addAutPullbackHomeomorph_apply]
lemma autPullbackHomeomorph_apply {G A : Type*} [Mul G] [TopologicalSpace A]
    (α : G ≃* G) (x : G → A) : autPullbackHomeomorph (A := A) α x = pullback α x := rfl

@[to_additive (attr := simp) addAutPullbackHomeomorph_symm_apply]
lemma autPullbackHomeomorph_symm_apply {G A : Type*} [Mul G] [TopologicalSpace A]
    (α : G ≃* G) (x : G → A) :
    (autPullbackHomeomorph (A := A) α).symm x = pullback α.symm x := rfl

/-- Post-composition with a permutation `f : Equiv.Perm A` of a discrete alphabet `A` is a
self-homeomorphism of `G → A`. -/
def permPostHomeomorph {G A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : Equiv.Perm A) : (G → A) ≃ₜ (G → A) where
  toFun x := f ∘ x
  invFun x := f.symm ∘ x
  left_inv x := by ext g; simp
  right_inv x := by ext g; simp
  continuous_toFun := continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)
  continuous_invFun := continuous_pi fun g ↦
    continuous_of_discreteTopology.comp (continuous_apply g)

@[simp]
lemma permPostHomeomorph_apply {G A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : Equiv.Perm A) (x : G → A) : permPostHomeomorph (G := G) f x = f ∘ x := rfl

@[simp]
lemma permPostHomeomorph_symm_apply {G A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (f : Equiv.Perm A) (x : G → A) : (permPostHomeomorph (G := G) f).symm x = f.symm ∘ x := rfl

@[to_additive uniformContinuous_pullback_addAut]
private lemma uniformContinuous_pullback_aut {G A : Type*} [Mul G] [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (α : G ≃* G) :
    @UniformContinuous (G → A) (G → A) (E.cantorMetricSpace A).toUniformSpace
      (E.cantorMetricSpace A).toUniformSpace (pullback α) := by
  classical
  let _ : MetricSpace (G → A) := E.cantorMetricSpace A
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
    simpa only [zpow_neg, zpow_natCast, ← one_div, one_div_pow] using hn
  obtain ⟨m, hm⟩ := E.subset_of_finset ((E n).image α)
  refine ⟨(2 : ℝ) ^ (-(m : ℤ)), zpow_pos zero_lt_two _, fun {x y} hxy ↦ ?_⟩
  have hagree : ∀ g ∈ E (m + 1), x g = y g := (E.cantorDist_lt_pow_iff x y m).mp hxy
  have hagree_pb : ∀ g ∈ E n, pullback α x g = pullback α y g := fun g hg ↦
    hagree (α g) (E.mono_le (Nat.le_succ m) (hm (Finset.mem_image_of_mem α hg)))
  exact ((E.cantorDist_le_pow_iff (pullback α x) (pullback α y) n).mpr hagree_pb).trans_lt hpow

@[to_additive addAutPullbackUniformEquiv]
private noncomputable def autPullbackUniformEquiv {G A : Type*} [Mul G] [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (α : G ≃* G) :
    @UniformEquiv (G → A) (G → A) (E.cantorMetricSpace A).toUniformSpace
      (E.cantorMetricSpace A).toUniformSpace :=
  @UniformEquiv.mk (G → A) (G → A) (E.cantorMetricSpace A).toUniformSpace
    (E.cantorMetricSpace A).toUniformSpace (autPullbackHomeomorph (A := A) α).toEquiv
    (uniformContinuous_pullback_aut E α) (uniformContinuous_pullback_aut E α.symm)

private noncomputable def permPostUniformEquiv {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (f : Equiv.Perm A) :
    @UniformEquiv (G → A) (G → A) (E.cantorMetricSpace A).toUniformSpace
      (E.cantorMetricSpace A).toUniformSpace := by
  let _ : MetricSpace (G → A) := E.cantorMetricSpace A
  exact
    { toEquiv := (permPostHomeomorph (G := G) f).toEquiv
      uniformContinuous_toFun := (E.isometry_post_comp_of_injective f.injective).uniformContinuous
      uniformContinuous_invFun :=
        (E.isometry_post_comp_of_injective f.symm.injective).uniformContinuous }

private lemma semiconj_comp_symm {X : Type*} (e : X ≃ X) (T : X → X) :
    Function.Semiconj e T (⇑e ∘ T ∘ ⇑e.symm) := fun x ↦ by
  simp [Function.comp_apply]

/-- Conjugating `T` by `autPullbackHomeomorph α` preserves equicontinuity wrt `E`. -/
@[to_additive equicontinuous_conj_addAutPullbackHomeomorph_iff
/-- Conjugating `T` by `addAutPullbackHomeomorph α` preserves equicontinuity wrt `E`. -/]
theorem equicontinuous_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G] [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (α : G ≃* G) (T : (G → A) → (G → A)) :
    @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace (E.cantorMetricSpace A).toUniformSpace
        (fun n : ℕ ↦ (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
          ⇑(autPullbackHomeomorph (A := A) α).symm)^[n]) ↔
      @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace (E.cantorMetricSpace A).toUniformSpace
        (fun n : ℕ ↦ T^[n]) :=
  (@Dynamics.equicontinuous_iff_of_uniformEquiv (G → A) (G → A)
    (E.cantorMetricSpace A).toUniformSpace (E.cantorMetricSpace A).toUniformSpace
    (autPullbackUniformEquiv (A := A) E α) T _
    (semiconj_comp_symm (autPullbackHomeomorph (A := A) α).toEquiv T)).symm

/-- Conjugating `T` by `autPullbackHomeomorph α` preserves open-set sensitivity wrt `E`. -/
@[to_additive isOpenSetSensitive_conj_addAutPullbackHomeomorph_iff
/-- Conjugating `T` by `addAutPullbackHomeomorph α` preserves open-set sensitivity wrt `E`. -/]
theorem isOpenSetSensitive_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G] [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (α : G ≃* G) (T : (G → A) → (G → A)) :
    @Dynamics.IsOpenSetSensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
        (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
          ⇑(autPullbackHomeomorph (A := A) α).symm) ↔
      @Dynamics.IsOpenSetSensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace T :=
  (@Dynamics.isOpenSetSensitive_iff_of_uniformEquiv (G → A) (G → A)
    (E.cantorMetricSpace A).toPseudoMetricSpace (E.cantorMetricSpace A).toPseudoMetricSpace
    (autPullbackUniformEquiv (A := A) E α) T _
    (semiconj_comp_symm (autPullbackHomeomorph (A := A) α).toEquiv T)).symm

/-- Over finite discrete `A`, conjugating `T` by `autPullbackHomeomorph α` preserves cofinite
sensitivity wrt `E`. -/
@[to_additive isCofinitelySensitive_conj_addAutPullbackHomeomorph_iff /-- Over finite discrete
`A`, conjugating `T` by `addAutPullbackHomeomorph α` preserves cofinite sensitivity wrt `E`. -/]
theorem isCofinitelySensitive_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (E : Exhaustion G) (α : G ≃* G)
    (T : (G → A) → (G → A)) :
    @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
        (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
          ⇑(autPullbackHomeomorph (A := A) α).symm) ↔
      @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace T := by
  let _ : MetricSpace (G → A) := E.cantorMetricSpace A
  exact (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (autPullbackHomeomorph (A := A) α).IsTopologicalConjugacy T
      _).isCofinitelySensitive_iff_of_compactSpace.symm

/-- Conjugating `T` by `autPullbackHomeomorph α` preserves positive topological transitivity. -/
@[to_additive isPosTopologicallyTransitive_conj_addAutPullbackHomeomorph_iff
/-- Conjugating `T` by `addAutPullbackHomeomorph α` preserves positive topological transitivity. -/]
theorem isPosTopologicallyTransitive_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G]
    [TopologicalSpace A] (α : G ≃* G) (T : (G → A) → (G → A)) :
    Dynamics.IsPosTopologicallyTransitive (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
        ⇑(autPullbackHomeomorph (A := A) α).symm) ↔
      Dynamics.IsPosTopologicallyTransitive T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (autPullbackHomeomorph (A := A) α).IsTopologicalConjugacy T
      _).isPosTopologicallyTransitive_iff.symm

/-- Conjugating `T` by `autPullbackHomeomorph α` preserves topological transitivity. -/
@[to_additive isTopologicallyTransitive_conj_addAutPullbackHomeomorph_iff
/-- Conjugating `T` by `addAutPullbackHomeomorph α` preserves topological transitivity. -/]
theorem isTopologicallyTransitive_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G]
    [TopologicalSpace A] (α : G ≃* G) (T : (G → A) → (G → A)) :
    Dynamics.IsTopologicallyTransitive (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
        ⇑(autPullbackHomeomorph (A := A) α).symm) ↔
      Dynamics.IsTopologicallyTransitive T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (autPullbackHomeomorph (A := A) α).IsTopologicalConjugacy T
      _).isTopologicallyTransitive_iff.symm

/-- Conjugating `T` by `autPullbackHomeomorph α` preserves topological mixing. -/
@[to_additive isTopologicallyMixing_conj_addAutPullbackHomeomorph_iff
/-- Conjugating `T` by `addAutPullbackHomeomorph α` preserves topological mixing. -/]
theorem isTopologicallyMixing_conj_autPullbackHomeomorph_iff {G A : Type*} [Mul G]
    [TopologicalSpace A] (α : G ≃* G) (T : (G → A) → (G → A)) :
    Dynamics.IsTopologicallyMixing (⇑(autPullbackHomeomorph (A := A) α) ∘ T ∘
        ⇑(autPullbackHomeomorph (A := A) α).symm) ↔
      Dynamics.IsTopologicallyMixing T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (autPullbackHomeomorph (A := A) α).IsTopologicalConjugacy T _).isTopologicallyMixing_iff.symm

/-- Conjugating `T` by `permPostHomeomorph f` preserves equicontinuity wrt `E`. -/
theorem equicontinuous_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (f : Equiv.Perm A) (T : (G → A) → (G → A)) :
    @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace (E.cantorMetricSpace A).toUniformSpace
        (fun n : ℕ ↦ (⇑(permPostHomeomorph (G := G) f) ∘ T ∘
          ⇑(permPostHomeomorph (G := G) f).symm)^[n]) ↔
      @Equicontinuous ℕ (G → A) (G → A) Pi.topologicalSpace (E.cantorMetricSpace A).toUniformSpace
        (fun n : ℕ ↦ T^[n]) :=
  (@Dynamics.equicontinuous_iff_of_uniformEquiv (G → A) (G → A)
    (E.cantorMetricSpace A).toUniformSpace (E.cantorMetricSpace A).toUniformSpace
    (permPostUniformEquiv (G := G) E f) T _
    (semiconj_comp_symm (permPostHomeomorph (G := G) f).toEquiv T)).symm

/-- Conjugating `T` by `permPostHomeomorph f` preserves open-set sensitivity wrt `E`. -/
theorem isOpenSetSensitive_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (E : Exhaustion G) (f : Equiv.Perm A) (T : (G → A) → (G → A)) :
    @Dynamics.IsOpenSetSensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
        (⇑(permPostHomeomorph (G := G) f) ∘ T ∘ ⇑(permPostHomeomorph (G := G) f).symm) ↔
      @Dynamics.IsOpenSetSensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace T :=
  (@Dynamics.isOpenSetSensitive_iff_of_uniformEquiv (G → A) (G → A)
    (E.cantorMetricSpace A).toPseudoMetricSpace (E.cantorMetricSpace A).toPseudoMetricSpace
    (permPostUniformEquiv (G := G) E f) T _
    (semiconj_comp_symm (permPostHomeomorph (G := G) f).toEquiv T)).symm

/-- Over finite discrete `A`, conjugating `T` by `permPostHomeomorph f` preserves cofinite
sensitivity wrt `E`. -/
theorem isCofinitelySensitive_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (E : Exhaustion G) (f : Equiv.Perm A)
    (T : (G → A) → (G → A)) :
    @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace
        (⇑(permPostHomeomorph (G := G) f) ∘ T ∘ ⇑(permPostHomeomorph (G := G) f).symm) ↔
      @Dynamics.IsCofinitelySensitive (G → A) (E.cantorMetricSpace A).toPseudoMetricSpace T := by
  let _ : MetricSpace (G → A) := E.cantorMetricSpace A
  exact (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (permPostHomeomorph (G := G) f).IsTopologicalConjugacy T
      _).isCofinitelySensitive_iff_of_compactSpace.symm

/-- Conjugating `T` by `permPostHomeomorph f` preserves positive topological transitivity. -/
theorem isPosTopologicallyTransitive_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (f : Equiv.Perm A) (T : (G → A) → (G → A)) :
    Dynamics.IsPosTopologicallyTransitive (⇑(permPostHomeomorph (G := G) f) ∘ T ∘
        ⇑(permPostHomeomorph (G := G) f).symm) ↔
      Dynamics.IsPosTopologicallyTransitive T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (permPostHomeomorph (G := G) f).IsTopologicalConjugacy T
      _).isPosTopologicallyTransitive_iff.symm

/-- Conjugating `T` by `permPostHomeomorph f` preserves topological transitivity. -/
theorem isTopologicallyTransitive_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (f : Equiv.Perm A) (T : (G → A) → (G → A)) :
    Dynamics.IsTopologicallyTransitive (⇑(permPostHomeomorph (G := G) f) ∘ T ∘
        ⇑(permPostHomeomorph (G := G) f).symm) ↔
      Dynamics.IsTopologicallyTransitive T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (permPostHomeomorph (G := G) f).IsTopologicalConjugacy T _).isTopologicallyTransitive_iff.symm

/-- Conjugating `T` by `permPostHomeomorph f` preserves topological mixing. -/
theorem isTopologicallyMixing_conj_permPostHomeomorph_iff {G A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (f : Equiv.Perm A) (T : (G → A) → (G → A)) :
    Dynamics.IsTopologicallyMixing (⇑(permPostHomeomorph (G := G) f) ∘ T ∘
        ⇑(permPostHomeomorph (G := G) f).symm) ↔
      Dynamics.IsTopologicallyMixing T :=
  (Homeomorph.isTopologicalConjugacy_iff_comp_symm.mpr rfl :
    (permPostHomeomorph (G := G) f).IsTopologicalConjugacy T _).isTopologicallyMixing_iff.symm

end Symmetries

/-! ### 7. Eventual Periodicity Under Endomorphisms -/

section EventualPeriodicity

/-- An element `g : G` is periodic under `φ : G → G` if `φ^[p] g = g` for some `p ≥ 1`. -/
def IsPeriodicUnder {G : Type*} (φ : G → G) (g : G) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ φ^[p] g = g

lemma isPeriodicUnder_def {G : Type*} (φ : G → G) (g : G) :
    IsPeriodicUnder φ g = (∃ p : ℕ, 1 ≤ p ∧ φ^[p] g = g) := rfl

@[simp, grind =]
lemma isPeriodicUnder_iff {G : Type*} {φ : G → G} {g : G} :
    IsPeriodicUnder φ g ↔ ∃ p : ℕ, 1 ≤ p ∧ φ^[p] g = g := Iff.rfl

/-- `IsPeriodicUnder φ g` holds if and only if `g ∈ Function.periodicPts φ`. -/
lemma isPeriodicUnder_iff_mem_periodicPts {G : Type*} {φ : G → G} {g : G} :
    IsPeriodicUnder φ g ↔ g ∈ Function.periodicPts φ := Iff.rfl

/-- An element `g : G` is eventually periodic under `φ : G → G` if `φ^[l + p] g = φ^[l] g` for
some `l : ℕ` and `p ≥ 1`. -/
def IsEventuallyPeriodicUnder {G : Type*} (φ : G → G) (g : G) : Prop :=
  ∃ l p : ℕ, 1 ≤ p ∧ φ^[l + p] g = φ^[l] g

lemma isEventuallyPeriodicUnder_def {G : Type*} (φ : G → G) (g : G) :
    IsEventuallyPeriodicUnder φ g = (∃ l p : ℕ, 1 ≤ p ∧ φ^[l + p] g = φ^[l] g) := rfl

@[simp, grind =]
lemma isEventuallyPeriodicUnder_iff {G : Type*} {φ : G → G} {g : G} :
    IsEventuallyPeriodicUnder φ g ↔ ∃ l p : ℕ, 1 ≤ p ∧ φ^[l + p] g = φ^[l] g := Iff.rfl

/-- Every periodic element under `φ` is eventually periodic under `φ`. -/
lemma IsPeriodicUnder.isEventuallyPeriodicUnder {G : Type*} {φ : G → G} {g : G}
    (h : IsPeriodicUnder φ g) : IsEventuallyPeriodicUnder φ g := by
  obtain ⟨p, hp, hpg⟩ := h
  exact ⟨0, p, hp, by simpa using hpg⟩

private lemma iterate_add_mul_eq_of_iterate_add_eq {G : Type*} {φ : G → G} {g : G} {l p : ℕ}
    (hlp : φ^[l + p] g = φ^[l] g) (m k : ℕ) :
    φ^[l + m + k * p] g = φ^[l + m] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : φ^[m + (l + p)] g = φ^[m + l] g := by
      rw [Function.iterate_add_apply, hlp, ← Function.iterate_add_apply]
    rw [show l + m + (k + 1) * p = p + (l + m + k * p) by ring, Function.iterate_add_apply, ih,
      ← Function.iterate_add_apply, show p + (l + m) = m + (l + p) by ring, hstep, add_comm m l]

/-- An element `g : G` is eventually periodic under `φ : G → G` if and only if the iterate map
`n ↦ φ^[n] g` is not injective. -/
theorem isEventuallyPeriodicUnder_iff_not_injective_iterate {G : Type*} (φ : G → G) (g : G) :
    IsEventuallyPeriodicUnder φ g ↔ ¬ Function.Injective (fun n : ℕ ↦ φ^[n] g) := by
  constructor
  · rintro ⟨l, p, hp, hlp⟩ hinj
    have heq : l + p = l := hinj hlp
    omega
  · intro hninj
    rw [Function.Injective] at hninj
    push Not at hninj
    obtain ⟨a, b, hab, hne⟩ := hninj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hab.symm⟩
    · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact hab⟩

/-- An element `g : G` is eventually periodic under `φ : G → G` if and only if its forward orbit
`{φ^[n] g | n : ℕ}` is finite. -/
theorem isEventuallyPeriodicUnder_iff_finite_orbit {G : Type*} (φ : G → G) (g : G) :
    IsEventuallyPeriodicUnder φ g ↔ (Set.range fun n : ℕ ↦ φ^[n] g).Finite := by
  constructor
  · rintro ⟨l, p, hp, hlp⟩
    refine ((Finset.finite_toSet (Finset.range (l + p))).image fun k : ℕ ↦ φ^[k] g).subset ?_
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n l with hlt | hge
    · exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
    · refine ⟨l + (n - l) % p,
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.add_lt_add_left (Nat.mod_lt _ hp) l)), ?_⟩
      change φ^[l + (n - l) % p] g = φ^[n] g
      symm
      calc φ^[n] g = φ^[l + ((n - l) % p + p * ((n - l) / p))] g := by
            rw [Nat.mod_add_div, Nat.add_sub_of_le hge]
        _ = φ^[l + (n - l) % p + ((n - l) / p) * p] g := by rw [← add_assoc, mul_comm p]
        _ = φ^[l + (n - l) % p] g := iterate_add_mul_eq_of_iterate_add_eq hlp _ _
  · intro hfin
    rw [isEventuallyPeriodicUnder_iff_not_injective_iterate]
    exact fun hinj ↦ (Set.infinite_range_of_injective hinj).not_finite hfin

/-- If `g : G` is not eventually periodic under `φ : G → G`, then its forward orbit `n ↦ φ^[n] g`
eventually avoids every finite subset `s : Set G`. -/
theorem eventually_notMem_iterate_of_not_isEventuallyPeriodicUnder {G : Type*} {φ : G → G} {g : G}
    (hg : ¬ IsEventuallyPeriodicUnder φ g) {s : Set G} (hs : s.Finite) :
    ∀ᶠ n : ℕ in Filter.atTop, φ^[n] g ∉ s := by
  have hinj : Function.Injective (fun n : ℕ ↦ φ^[n] g) :=
    not_not.mp ((isEventuallyPeriodicUnder_iff_not_injective_iterate φ g).not.mp hg)
  obtain ⟨N, hN⟩ := (hs.preimage hinj.injOn).bddAbove
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn hmem ↦ ?_⟩
  have hle : n ≤ N := hN hmem
  omega

/-- The identity element `1 : G` is eventually periodic under any monoid endomorphism `φ`. -/
@[to_additive /-- `0 : G` is eventually periodic under any additive monoid endomorphism `φ`. -/]
lemma isEventuallyPeriodicUnder_one {G : Type*} [Monoid G] (φ : G →* G) :
    IsEventuallyPeriodicUnder φ (1 : G) :=
  ⟨0, 1, le_rfl, by simp⟩

/-- A group endomorphism `φ : G →* G` with no nontrivial eventually periodic elements is
injective. -/
@[to_additive injective_of_forall_not_isEventuallyPeriodicUnder_add /-- An additive group
endomorphism `φ : G →+ G` with no nonzero eventually periodic elements is injective. -/]
theorem injective_of_forall_not_isEventuallyPeriodicUnder {G : Type*} [Group G] (φ : G →* G)
    (h : ∀ g : G, g ≠ 1 → ¬ IsEventuallyPeriodicUnder φ g) : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  refine h g hg1 ⟨1, 1, le_rfl, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hg, map_one]

/-- Every eventually periodic element `g` under a monoid endomorphism `φ : G →* G` either enters
a nontrivial periodic cycle `φ^[p] (φ^[k] g) = φ^[k] g` with `φ^[k] g ≠ 1` and `1 ≤ p`, or
eventually collapses to `1 : G`. -/
@[to_additive isEventuallyPeriodicUnder_dichotomy_add /-- Every eventually periodic element `g`
under an additive monoid endomorphism `φ : G →+ G` either enters a nontrivial periodic cycle
`φ^[p] (φ^[k] g) = φ^[k] g` with `φ^[k] g ≠ 0` and `1 ≤ p`, or eventually collapses to `0 : G`. -/]
theorem isEventuallyPeriodicUnder_dichotomy {G : Type*} [Monoid G] (φ : G →* G) {g : G}
    (hg : IsEventuallyPeriodicUnder φ g) :
    (∃ k p : ℕ, 1 ≤ p ∧ φ^[k] g ≠ 1 ∧ φ^[p] (φ^[k] g) = φ^[k] g) ∨
      (∃ N : ℕ, ∀ n ≥ N, φ^[n] g = 1) := by
  obtain ⟨l, p, hp, hlp⟩ := hg
  have hcyc : φ^[p] (φ^[l] g) = φ^[l] g := by
    rw [← Function.iterate_add_apply, add_comm p l]; exact hlp
  by_cases hl1 : φ^[l] g = 1
  · exact Or.inr ⟨l, fun n hn ↦ by
      rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply, hl1, iterate_map_one]⟩
  · exact Or.inl ⟨l, p, hp, hl1, hcyc⟩

end EventualPeriodicity

end Papers.arxiv_2607_06423
