module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scozzari, Gianluca Amato,
   "Experimental evaluation of optimal abstract operators for sharing and linearity analysis",
   arXiv:2606.10056, https://arxiv.org/abs/2606.10056. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10056.AbstractInterp
public import Papers.arxiv_2606_10056.Terms
import Mathlib.Data.Finset.Powerset

/-!
# Abstract Domains for Sharing and Linearity Analysis (`arXiv:2606.10056`, Sections 2.1, 2.2, 2.4)

Formalizes the three abstract domains studied in Scozzari and Amato (`arXiv:2606.10056`):
`Sharing` (Section 2.1, `main.tex:289-300`), `ShLin` (Section 2.2, `main.tex:302-315`), and
`ShLin²` (Section 2.4, `main.tex:345-359`), together with their complete-lattice precision
orders, approximation relations, best abstractions, Galois connections, reduced-product
reduction, and domain-refinement projections.

## Main definitions

* `Papers.arxiv_2606_10056.SharingElem`, `Papers.arxiv_2606_10056.SharingDomain`:
  the `Sharing` abstract domain `{ [A, U] | A ⊆ P(U), (A ≠ ∅ → ∅ ∈ A), U ∈ P_f(V) }`
  with `A = ∅` representing `⊥` (`main.tex:294-299`).
* `Papers.arxiv_2606_10056.ShLinElem`, `Papers.arxiv_2606_10056.ShLinDomain`:
  the `ShLin` reduced-product domain `{ [S, L, U] | ... , U \ vars(S) ⊆ L }`
  (`main.tex:309-311`).
* `Papers.arxiv_2606_10056.TwoSharingGroup`, `Papers.arxiv_2606_10056.ShLin2Elem`,
  `Papers.arxiv_2606_10056.ShLin2Domain`: 2-sharing groups with linearity exponents,
  downward closure w.r.t. linearity, and the `ShLin²` domain (`main.tex:346-357`).

## Main results

* Complete lattice instances and `AbstractInterpretation` / `GaloisConnection` bridges
  for `SharingDomain U`, `ShLinDomain U`, and `ShLin2Domain U` over infinite variable sets.
* `Papers.arxiv_2606_10056.sharingApprox_ground`: variables absent from `vars(A)` are
  ground (`main.tex:299`).
* `Papers.arxiv_2606_10056.reduceShLin_approx_iff`: reduced-product characterization of
  `ShLin = Sharing × Lin` (`main.tex:303`).
* `Papers.arxiv_2606_10056.shLin2Approx_downClose_iff`: downward closure preserves
  concretization (`main.tex:350` footnote 3).
* `Papers.arxiv_2606_10056.shLin2Approx_toShLin`: concretization inclusion along the
  refinement `ShLin² → ShLin`.
-/

public section

namespace Papers.arxiv_2606_10056

universe u v w

open FirstOrder

section VarsOf

variable {V : Type w} [DecidableEq V]

/-- The set `vars(S)` of all variables appearing in some sharing group of `S`
(`main.tex:306`). -/
def varsOf (S : Finset (Finset V)) : Finset V :=
  S.biUnion id

@[simp]
theorem mem_varsOf_iff {S : Finset (Finset V)} {x : V} :
    x ∈ varsOf S ↔ ∃ g ∈ S, x ∈ g := by
  simp [varsOf]

@[simp]
theorem varsOf_empty : varsOf (∅ : Finset (Finset V)) = ∅ := by
  simp [varsOf]

@[gcongr]
theorem varsOf_mono {S₁ S₂ : Finset (Finset V)} (h : S₁ ⊆ S₂) :
    varsOf S₁ ⊆ varsOf S₂ := by
  intro x hx
  rw [mem_varsOf_iff] at hx ⊢
  rcases hx with ⟨g, hg, hxg⟩
  exact ⟨g, h hg, hxg⟩

theorem varsOf_union (S₁ S₂ : Finset (Finset V)) :
    varsOf (S₁ ∪ S₂) = varsOf S₁ ∪ varsOf S₂ := by
  ext x
  simp only [mem_varsOf_iff, Finset.mem_union]
  constructor
  · rintro ⟨g, hg | hg, hxg⟩
    · exact Or.inl ⟨g, hg, hxg⟩
    · exact Or.inr ⟨g, hg, hxg⟩
  · rintro (⟨g, hg, hxg⟩ | ⟨g, hg, hxg⟩)
    · exact ⟨g, Or.inl hg, hxg⟩
    · exact ⟨g, Or.inr hg, hxg⟩

theorem varsOf_subset_of_forall_subset {S : Finset (Finset V)} {U : Finset V}
    (h : ∀ g ∈ S, g ⊆ U) : varsOf S ⊆ U := by
  intro x hx
  rw [mem_varsOf_iff] at hx
  rcases hx with ⟨g, hg, hxg⟩
  exact h g hg hxg

theorem varsOf_powerset (U : Finset V) : varsOf U.powerset = U := by
  ext x
  simp only [mem_varsOf_iff, Finset.mem_powerset]
  constructor
  · rintro ⟨g, hg, hxg⟩
    exact hg hxg
  · intro hx
    exact ⟨{x}, Finset.singleton_subset_iff.2 hx, Finset.mem_singleton_self x⟩

end VarsOf

/-! ### Section 2.1: The `Sharing` abstract domain -/

section Sharing

variable {V : Type w}

/-- An element `[A, U]` of the `Sharing` abstract domain (`main.tex:294-299`), where `A`
is a set of sharing groups over finite variable scope `U` satisfying `A ≠ ∅ → ∅ ∈ A`.
When `groups = ∅`, the element represents `⊥` (the empty set of substitutions). -/
@[ext]
structure SharingElem (V : Type w) where
  /-- The set `A ⊆ P(U)` of allowed sharing groups. -/
  groups : Finset (Finset V)
  /-- The finite set `U ∈ P_f(V)` of variables of interest. -/
  vars : Finset V
  /-- Every sharing group is contained in `vars`. -/
  groups_subset : ∀ g ∈ groups, g ⊆ vars
  /-- Whenever `groups` is nonempty, it contains the empty sharing group `∅`. -/
  empty_mem : groups.Nonempty → ∅ ∈ groups

/-- Elements of `Sharing` over a fixed finite set of variables of interest `U`. -/
@[ext]
structure SharingDomain (U : Finset V) where
  /-- The set `A ⊆ P(U)` of allowed sharing groups. -/
  groups : Finset (Finset V)
  /-- Every sharing group is contained in `U`. -/
  groups_subset : ∀ g ∈ groups, g ⊆ U
  /-- Whenever `groups` is nonempty, it contains `∅`. -/
  empty_mem : groups.Nonempty → ∅ ∈ groups

/-- Embed a fixed-scope `SharingDomain U` element into `SharingElem V`. -/
def SharingDomain.toElem {U : Finset V} (d : SharingDomain U) : SharingElem V where
  groups := d.groups
  vars := U
  groups_subset := d.groups_subset
  empty_mem := d.empty_mem

@[simp]
theorem SharingDomain.toElem_groups {U : Finset V} (d : SharingDomain U) :
    d.toElem.groups = d.groups := by
  rfl

@[simp]
theorem SharingDomain.toElem_vars {U : Finset V} (d : SharingDomain U) :
    d.toElem.vars = U := by
  rfl

/-- Precision partial order on `SharingDomain U`: fewer sharing groups mean greater
precision (`d₁ ≤ d₂ ↔ d₁.groups ⊆ d₂.groups`). -/
instance SharingDomain.instPartialOrder (U : Finset V) : PartialOrder (SharingDomain U) where
  le d₁ d₂ := d₁.groups ⊆ d₂.groups
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SharingDomain.ext (Finset.Subset.antisymm h₁ h₂)

theorem SharingDomain.le_iff {U : Finset V} {d₁ d₂ : SharingDomain U} :
    d₁ ≤ d₂ ↔ d₁.groups ⊆ d₂.groups := Iff.rfl

/-- Complete lattice structure on `SharingDomain U` with `⊥ = ∅` and `⊤ = P(U)`. -/
noncomputable instance SharingDomain.instCompleteLattice [DecidableEq V] (U : Finset V) :
    CompleteLattice (SharingDomain U) where
  bot :=
    ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun ⟨_, h⟩ ↦ absurd h (Finset.notMem_empty _)⟩
  bot_le d := Finset.empty_subset d.groups
  top := ⟨U.powerset, fun _ h ↦ Finset.mem_powerset.1 h, fun _ ↦ Finset.empty_mem_powerset U⟩
  le_top d := fun g hg ↦ Finset.mem_powerset.2 (d.groups_subset g hg)
  sup d₁ d₂ :=
    ⟨d₁.groups ∪ d₂.groups,
      fun g hg ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact d₁.groups_subset g h
        · exact d₂.groups_subset g h,
      fun ⟨g, hg⟩ ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact Finset.mem_union_left _ (d₁.empty_mem ⟨g, h⟩)
        · exact Finset.mem_union_right _ (d₂.empty_mem ⟨g, h⟩)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂
  inf d₁ d₂ :=
    ⟨d₁.groups ∩ d₂.groups,
      fun g hg ↦ d₁.groups_subset g (Finset.mem_inter.1 hg).1,
      fun ⟨g, hg⟩ ↦
        Finset.mem_inter.2
          ⟨d₁.empty_mem ⟨g, (Finset.mem_inter.1 hg).1⟩,
            d₂.empty_mem ⟨g, (Finset.mem_inter.1 hg).2⟩⟩⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Finset.subset_inter h₁ h₂
  sSup S := by
    classical
    exact
      ⟨U.powerset.filter (fun g ↦ ∃ d ∈ S, g ∈ d.groups),
        fun g hg ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hg).1,
        fun ⟨g, hg⟩ ↦ by
          rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
          exact Finset.mem_filter.2 ⟨Finset.empty_mem_powerset U, d, hd, d.empty_mem ⟨g, hgd⟩⟩⟩
  isLUB_sSup S := by
    classical
    refine ⟨fun d hd g hg ↦ Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (d.groups_subset g hg), d, hd, hg⟩,
      fun b hb g hg ↦ ?_⟩
    rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
    exact hb hd hgd
  sInf S := by
    classical
    exact
      ⟨U.powerset.filter (fun g ↦ ∀ d ∈ S, g ∈ d.groups),
        fun g hg ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hg).1,
        fun ⟨g, hg⟩ ↦ by
          have hall := (Finset.mem_filter.1 hg).2
          exact Finset.mem_filter.2
            ⟨Finset.empty_mem_powerset U, fun d hd ↦ d.empty_mem ⟨g, hall d hd⟩⟩⟩
  isGLB_sInf S := by
    classical
    refine ⟨fun d hd g hg ↦ (Finset.mem_filter.1 hg).2 d hd,
      fun b hb g hg ↦ Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (b.groups_subset g hg), fun d hd ↦ hb hd hg⟩⟩

/-- Approximation relation `[A, U] ▷ θ` for `Sharing` (`main.tex:299`): every variable
`v` induces a sharing group `occ θ U v` belonging to `A`. -/
def sharingApprox {L : Language.{u, v}} [DecidableEq V]
    (d : SharingElem V) (θ : Subst L V) : Prop :=
  ∀ v : V, occ θ d.vars v ∈ d.groups

/-- Semantic characterization of `sharingApprox`. -/
theorem sharingApprox_iff {L : Language.{u, v}} [DecidableEq V]
    {d : SharingElem V} {θ : Subst L V} :
    sharingApprox d θ ↔ ∀ v : V, occ θ d.vars v ∈ d.groups := by
  rfl

/-- The bottom element `[∅, U]` represents the empty set of substitutions (`main.tex:299`). -/
theorem not_sharingApprox_bot {L : Language.{u, v}} [DecidableEq V] [Nonempty V]
    (U : Finset V) (θ : Subst L V) :
    ¬ sharingApprox (⊥ : SharingDomain U).toElem θ := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := h v
  exact Finset.notMem_empty _ hv

/-- Groundness soundness in `Sharing` (`main.tex:299`): any variable `w ∈ U` not appearing
in `vars(A)` must be ground in every substitution approximated by `[A, U]`. -/
theorem sharingApprox_ground {L : Language.{u, v}} [DecidableEq V]
    {d : SharingElem V} {θ : Subst L V}
    (h : sharingApprox d θ) {w : V} (hw : w ∈ d.vars) (hnot : w ∉ varsOf d.groups) :
    IsGroundVar θ w := by
  rw [isGroundVar_iff]
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hmem : w ∈ occ θ d.vars v := mem_occ_iff.2 ⟨hw, hv⟩
  exact hnot (mem_varsOf_iff.2 ⟨occ θ d.vars v, h v, hmem⟩)

/-- Best abstraction `α_Sh(θ)` of a substitution `θ` into `SharingDomain U`. -/
def alphaSharing {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) : SharingDomain U where
  groups := insert ∅ ((U.biUnion (fun x ↦ (θ x).varFinset)).image (fun v ↦ occ θ U v))
  groups_subset := by
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | himg
    · exact Finset.empty_subset U
    · rcases Finset.mem_image.1 himg with ⟨v, _, rfl⟩
      exact occ_subset θ U v
  empty_mem := fun _ ↦ Finset.mem_insert_self ∅ _

/-- Over an infinite variable set `V` (`main.tex:291`), the groups in `alphaSharing U θ`
are precisely `{ occ θ U v | v : V }`. -/
theorem mem_alphaSharing_iff {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) (θ : Subst L V) (g : Finset V) :
    g ∈ (alphaSharing U θ).groups ↔ ∃ v : V, occ θ U v = g := by
  simp only [alphaSharing, Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (rfl | ⟨v, _, rfl⟩)
    · obtain ⟨v, _, hv⟩ := exists_fresh_var θ U
      exact ⟨v, hv⟩
    · exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    by_cases hv : ∃ x ∈ U, v ∈ (θ x).varFinset
    · exact Or.inr ⟨v, hv, rfl⟩
    · push Not at hv
      left
      ext x
      simp only [Finset.notMem_empty, mem_occ_iff, iff_false, not_and]
      exact hv x

/-- `SharingDomain U` forms a formal `AbstractInterpretation` of substitutions
(`main.tex:261-267, 294-299`). -/
def sharingAbstractInterp {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) : AbstractInterpretation (Subst L V) (SharingDomain U) where
  approx d θ := sharingApprox d.toElem θ
  approx_mono := by
    intro a a' θ h hle v
    exact hle (h v)
  bestAbstraction θ := alphaSharing U θ
  bestAbstraction_approx := by
    intro θ v
    exact (mem_alphaSharing_iff U θ _).2 ⟨v, rfl⟩
  bestAbstraction_le := by
    intro a θ h g hg
    rcases (mem_alphaSharing_iff U θ g).1 hg with ⟨v, rfl⟩
    exact h v

/-- Induced Galois connection between sets of substitutions and `SharingDomain U`. -/
theorem sharingGaloisConnection {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) :
    GaloisConnection
      (sharingAbstractInterp (L := L) U).setAbstraction
      (sharingAbstractInterp (L := L) U).concretization :=
  (sharingAbstractInterp (L := L) U).galoisConnection

end Sharing

/-! ### Section 2.2: The `ShLin` abstract domain -/

section ShLin

variable {V : Type w}

/-- An element `[S, L, U]` of the `ShLin` abstract domain (`main.tex:303-311`), the
reduced product of `Sharing` and `Lin`. Every ground variable in `U \ vars(S)` is
recorded as linear (`U \ vars(S) ⊆ L`). -/
@[ext]
structure ShLinElem (V : Type w) [DecidableEq V] where
  /-- The set `S ⊆ P(U)` of allowed sharing groups. -/
  groups : Finset (Finset V)
  /-- The set `L ⊆ U` of variables that must be linear. -/
  lin : Finset V
  /-- The finite set `U ∈ P_f(V)` of variables of interest. -/
  vars : Finset V
  /-- Every sharing group is contained in `vars`. -/
  groups_subset : ∀ g ∈ groups, g ⊆ vars
  /-- Whenever `groups` is nonempty, it contains `∅`. -/
  empty_mem : groups.Nonempty → ∅ ∈ groups
  /-- Linear variables are tracked within `vars`. -/
  lin_subset : lin ⊆ vars
  /-- Reduced-product invariant: every ground variable `U \ vars(S)` is linear. -/
  ground_subset_lin : vars \ varsOf groups ⊆ lin

/-- Elements of `ShLin` over a fixed finite set of variables of interest `U`. -/
@[ext]
structure ShLinDomain [DecidableEq V] (U : Finset V) where
  /-- The set `S ⊆ P(U)` of allowed sharing groups. -/
  groups : Finset (Finset V)
  /-- The set `L ⊆ U` of variables that must be linear. -/
  lin : Finset V
  /-- Every sharing group is contained in `U`. -/
  groups_subset : ∀ g ∈ groups, g ⊆ U
  /-- Whenever `groups` is nonempty, it contains `∅`. -/
  empty_mem : groups.Nonempty → ∅ ∈ groups
  /-- Linear variables are contained in `U`. -/
  lin_subset : lin ⊆ U
  /-- Reduced-product invariant: every ground variable `U \ vars(S)` is linear. -/
  ground_subset_lin : U \ varsOf groups ⊆ lin

/-- Embed a fixed-scope `ShLinDomain U` element into `ShLinElem V`. -/
def ShLinDomain.toElem [DecidableEq V] {U : Finset V} (d : ShLinDomain U) : ShLinElem V where
  groups := d.groups
  lin := d.lin
  vars := U
  groups_subset := d.groups_subset
  empty_mem := d.empty_mem
  lin_subset := d.lin_subset
  ground_subset_lin := d.ground_subset_lin

@[simp]
theorem ShLinDomain.toElem_groups [DecidableEq V] {U : Finset V} (d : ShLinDomain U) :
    d.toElem.groups = d.groups := by
  rfl

@[simp]
theorem ShLinDomain.toElem_lin [DecidableEq V] {U : Finset V} (d : ShLinDomain U) :
    d.toElem.lin = d.lin := by
  rfl

@[simp]
theorem ShLinDomain.toElem_vars [DecidableEq V] {U : Finset V} (d : ShLinDomain U) :
    d.toElem.vars = U := by
  rfl

/-- Forgetful projection from `ShLinDomain U` to `SharingDomain U`. -/
def ShLinDomain.toSharing [DecidableEq V] {U : Finset V} (d : ShLinDomain U) :
    SharingDomain U where
  groups := d.groups
  groups_subset := d.groups_subset
  empty_mem := d.empty_mem

/-- Precision partial order on `ShLinDomain U`: fewer sharing groups and more linear
variables mean greater precision (`d₁ ≤ d₂ ↔ d₁.groups ⊆ d₂.groups ∧ d₂.lin ⊆ d₁.lin`). -/
instance ShLinDomain.instPartialOrder [DecidableEq V] (U : Finset V) :
    PartialOrder (ShLinDomain U) where
  le d₁ d₂ := d₁.groups ⊆ d₂.groups ∧ d₂.lin ⊆ d₁.lin
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ :=
    ShLinDomain.ext (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₂.2 h₁.2)

theorem ShLinDomain.le_iff [DecidableEq V] {U : Finset V} {d₁ d₂ : ShLinDomain U} :
    d₁ ≤ d₂ ↔ d₁.groups ⊆ d₂.groups ∧ d₂.lin ⊆ d₁.lin := Iff.rfl

/-- Complete lattice structure on `ShLinDomain U` incorporating the reduced-product
closure `U \ vars(S)` in meets. -/
noncomputable instance ShLinDomain.instCompleteLattice [DecidableEq V] (U : Finset V) :
    CompleteLattice (ShLinDomain U) where
  bot :=
    ⟨∅, U,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun ⟨_, h⟩ ↦ absurd h (Finset.notMem_empty _),
      Finset.Subset.refl U,
      Finset.sdiff_subset⟩
  bot_le d := ⟨Finset.empty_subset _, d.lin_subset⟩
  top :=
    ⟨U.powerset, ∅,
      fun _ h ↦ Finset.mem_powerset.1 h,
      fun _ ↦ Finset.empty_mem_powerset U,
      Finset.empty_subset U,
      by simp [varsOf_powerset]⟩
  le_top d := ⟨fun g hg ↦ Finset.mem_powerset.2 (d.groups_subset g hg), Finset.empty_subset _⟩
  sup d₁ d₂ :=
    ⟨d₁.groups ∪ d₂.groups, d₁.lin ∩ d₂.lin,
      fun g hg ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact d₁.groups_subset g h
        · exact d₂.groups_subset g h,
      fun ⟨g, hg⟩ ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact Finset.mem_union_left _ (d₁.empty_mem ⟨g, h⟩)
        · exact Finset.mem_union_right _ (d₂.empty_mem ⟨g, h⟩),
      Finset.inter_subset_left.trans d₁.lin_subset,
      fun x hx ↦ by
        rw [Finset.mem_sdiff, varsOf_union, Finset.mem_union, not_or] at hx
        exact Finset.mem_inter.2
          ⟨d₁.ground_subset_lin (Finset.mem_sdiff.2 ⟨hx.1, hx.2.1⟩),
            d₂.ground_subset_lin (Finset.mem_sdiff.2 ⟨hx.1, hx.2.2⟩)⟩⟩
  le_sup_left _ _ := ⟨Finset.subset_union_left, Finset.inter_subset_left⟩
  le_sup_right _ _ := ⟨Finset.subset_union_right, Finset.inter_subset_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Finset.union_subset h₁.1 h₂.1, Finset.subset_inter h₁.2 h₂.2⟩
  inf d₁ d₂ :=
    ⟨d₁.groups ∩ d₂.groups, d₁.lin ∪ d₂.lin ∪ (U \ varsOf (d₁.groups ∩ d₂.groups)),
      fun g hg ↦ d₁.groups_subset g (Finset.mem_inter.1 hg).1,
      fun ⟨g, hg⟩ ↦
        Finset.mem_inter.2
          ⟨d₁.empty_mem ⟨g, (Finset.mem_inter.1 hg).1⟩,
            d₂.empty_mem ⟨g, (Finset.mem_inter.1 hg).2⟩⟩,
      Finset.union_subset (Finset.union_subset d₁.lin_subset d₂.lin_subset) Finset.sdiff_subset,
      Finset.subset_union_right⟩
  inf_le_left _ _ :=
    ⟨Finset.inter_subset_left, Finset.subset_union_left.trans Finset.subset_union_left⟩
  inf_le_right _ _ :=
    ⟨Finset.inter_subset_right, Finset.subset_union_right.trans Finset.subset_union_left⟩
  le_inf d d₁ d₂ h₁ h₂ := by
    refine ⟨Finset.subset_inter h₁.1 h₂.1, ?_⟩
    refine Finset.union_subset (Finset.union_subset h₁.2 h₂.2) ?_
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hnot : x ∉ varsOf d.groups := fun hmem ↦
      hx.2 (varsOf_mono (Finset.subset_inter h₁.1 h₂.1) hmem)
    exact d.ground_subset_lin (Finset.mem_sdiff.2 ⟨hx.1, hnot⟩)
  sSup S := by
    classical
    refine
      ⟨U.powerset.filter (fun g ↦ ∃ d ∈ S, g ∈ d.groups),
        U.filter (fun x ↦ ∀ d ∈ S, x ∈ d.lin),
        fun g hg ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hg).1,
        fun ⟨g, hg⟩ ↦ ?_,
        Finset.filter_subset _ U,
        fun x hx ↦ ?_⟩
    · rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
      exact Finset.mem_filter.2 ⟨Finset.empty_mem_powerset U, d, hd, d.empty_mem ⟨g, hgd⟩⟩
    · rw [Finset.mem_sdiff] at hx
      refine Finset.mem_filter.2 ⟨hx.1, fun d hd ↦ ?_⟩
      have hnot : x ∉ varsOf d.groups := fun hmem ↦ by
        rcases mem_varsOf_iff.1 hmem with ⟨g, hgd, hxg⟩
        have hgf : g ∈ U.powerset.filter (fun g ↦ ∃ d ∈ S, g ∈ d.groups) :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (d.groups_subset g hgd), d, hd, hgd⟩
        exact hx.2 (mem_varsOf_iff.2 ⟨g, hgf, hxg⟩)
      exact d.ground_subset_lin (Finset.mem_sdiff.2 ⟨hx.1, hnot⟩)
  isLUB_sSup S := by
    classical
    refine ⟨fun d hd ↦
        ⟨fun g hg ↦ Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 (d.groups_subset g hg), d, hd, hg⟩,
          fun x hx ↦ (Finset.mem_filter.1 hx).2 d hd⟩,
      fun b hb ↦ ⟨fun g hg ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
      exact (hb hd).1 hgd
    · exact Finset.mem_filter.2 ⟨b.lin_subset hx, fun d hd ↦ (hb hd).2 hx⟩
  sInf S := by
    classical
    let G := U.powerset.filter (fun g ↦ ∀ d ∈ S, g ∈ d.groups)
    refine
      ⟨G, U.filter (fun x ↦ (∃ d ∈ S, x ∈ d.lin) ∨ x ∉ varsOf G),
        fun g hg ↦ Finset.mem_powerset.1 (Finset.mem_filter.1 hg).1,
        fun ⟨g, hg⟩ ↦ ?_,
        Finset.filter_subset _ U,
        fun x hx ↦ ?_⟩
    · have hall := (Finset.mem_filter.1 hg).2
      exact Finset.mem_filter.2
        ⟨Finset.empty_mem_powerset U, fun d hd ↦ d.empty_mem ⟨g, hall d hd⟩⟩
    · rw [Finset.mem_sdiff] at hx
      exact Finset.mem_filter.2 ⟨hx.1, Or.inr hx.2⟩
  isGLB_sInf S := by
    classical
    let G := U.powerset.filter (fun g ↦ ∀ d ∈ S, g ∈ d.groups)
    refine ⟨fun d hd ↦
        ⟨fun g hg ↦ (Finset.mem_filter.1 hg).2 d hd,
          fun x hx ↦ Finset.mem_filter.2 ⟨d.lin_subset hx, Or.inl ⟨d, hd, hx⟩⟩⟩,
      fun b hb ↦ ⟨fun g hg ↦ Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (b.groups_subset g hg), fun d hd ↦ (hb hd).1 hg⟩,
        fun x hx ↦ ?_⟩⟩
    rcases Finset.mem_filter.1 hx with ⟨hxU, ⟨d, hd, hxd⟩ | hnotG⟩
    · exact (hb hd).2 hxd
    · have hsub : b.groups ⊆ G := fun g hg ↦
        Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (b.groups_subset g hg), fun d hd ↦ (hb hd).1 hg⟩
      exact b.ground_subset_lin (Finset.mem_sdiff.2 ⟨hxU, fun h ↦ hnotG (varsOf_mono hsub h)⟩)

/-- Approximation relation `[S, L, U] ▷ θ` for `ShLin` (`main.tex:303-314`): every sharing
group of `θ` over `U` lies in `S`, and every variable in `L` is bound to a linear term. -/
def shLinApprox {L : Language.{u, v}} [DecidableEq V]
    (d : ShLinElem V) (θ : Subst L V) : Prop :=
  (∀ v : V, occ θ d.vars v ∈ d.groups) ∧ (∀ x ∈ d.lin, IsLinearVar θ x)

/-- Semantic characterization of `shLinApprox`. -/
theorem shLinApprox_iff {L : Language.{u, v}} [DecidableEq V]
    {d : ShLinElem V} {θ : Subst L V} :
    shLinApprox d θ ↔
      (∀ v : V, occ θ d.vars v ∈ d.groups) ∧ (∀ x ∈ d.lin, IsLinearVar θ x) := by
  rfl

/-- Concretization inclusion along the forgetful projection `ShLin → Sharing`. -/
theorem shLinApprox_toSharing {L : Language.{u, v}} [DecidableEq V]
    {U : Finset V} {d : ShLinDomain U} {θ : Subst L V}
    (h : shLinApprox d.toElem θ) : sharingApprox d.toSharing.toElem θ :=
  h.1

/-- Reduced-product constructor `ρ(s, L) = [s.groups, L ∪ (U \ vars(s.groups)), U]` from
the Cartesian product `SharingDomain U × P(U)` into `ShLinDomain U` (`main.tex:303`). -/
def reduceShLin [DecidableEq V] {U : Finset V} (s : SharingDomain U) (L : Finset V)
    (hL : L ⊆ U) : ShLinDomain U where
  groups := s.groups
  lin := L ∪ (U \ varsOf s.groups)
  groups_subset := s.groups_subset
  empty_mem := s.empty_mem
  lin_subset := Finset.union_subset hL Finset.sdiff_subset
  ground_subset_lin := Finset.subset_union_right

/-- Reduced-product soundness (`main.tex:303`): adding the ground variables `U \ vars(S)`
to `L` preserves the exact concretization of `(S, L)`. -/
theorem reduceShLin_approx_iff {L : Language.{u, v}} [DecidableEq V]
    {U : Finset V} (s : SharingDomain U) (linSet : Finset V) (hL : linSet ⊆ U)
    (θ : Subst L V) :
    shLinApprox (reduceShLin s linSet hL).toElem θ ↔
      sharingApprox s.toElem θ ∧ ∀ x ∈ linSet, IsLinearVar θ x := by
  constructor
  · rintro ⟨hsh, hlin⟩
    exact ⟨hsh, fun x hx ↦ hlin x (Finset.mem_union_left _ hx)⟩
  · rintro ⟨hsh, hlin⟩
    refine ⟨hsh, fun x hx ↦ ?_⟩
    rcases Finset.mem_union.1 hx with hxL | hxg
    · exact hlin x hxL
    · rw [Finset.mem_sdiff] at hxg
      exact (sharingApprox_ground hsh hxg.1 hxg.2).isLinearVar

/-- Best abstraction `α_ShLin(θ)` of a substitution `θ` into `ShLinDomain U`. -/
noncomputable def alphaShLin {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) : ShLinDomain U := by
  classical
  refine
    { groups := (alphaSharing U θ).groups
      lin := U.filter (fun x ↦ IsLinearVar θ x)
      groups_subset := (alphaSharing U θ).groups_subset
      empty_mem := (alphaSharing U θ).empty_mem
      lin_subset := Finset.filter_subset _ U
      ground_subset_lin := fun x hx ↦ ?_ }
  rw [Finset.mem_sdiff] at hx
  refine Finset.mem_filter.2 ⟨hx.1, ?_⟩
  have hground : IsGroundVar θ x := by
    rw [isGroundVar_iff]
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    have hvUsed : v ∈ U.biUnion (fun y ↦ (θ y).varFinset) :=
      Finset.mem_biUnion.2 ⟨x, hx.1, hv⟩
    have hoccMem : occ θ U v ∈ (alphaSharing U θ).groups :=
      Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, hvUsed, rfl⟩)
    exact hx.2 (mem_varsOf_iff.2 ⟨occ θ U v, hoccMem, mem_occ_iff.2 ⟨hx.1, hv⟩⟩)
  exact hground.isLinearVar

/-- Sharing component of `alphaShLin U θ` coincides with `alphaSharing U θ`. -/
@[simp]
theorem alphaShLin_groups {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) :
    (alphaShLin U θ).groups = (alphaSharing U θ).groups := by
  simp [alphaShLin]

/-- Membership characterization for the linearity component of `alphaShLin U θ`. -/
theorem mem_alphaShLin_lin_iff {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) (x : V) :
    x ∈ (alphaShLin U θ).lin ↔ x ∈ U ∧ IsLinearVar θ x := by
  classical
  simp [alphaShLin]

/-- `ShLinDomain U` forms a formal `AbstractInterpretation` of substitutions
(`main.tex:261-267, 303-314`). -/
noncomputable def shLinAbstractInterp {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) : AbstractInterpretation (Subst L V) (ShLinDomain U) where
  approx d θ := shLinApprox d.toElem θ
  approx_mono := by
    intro a a' θ h hle
    exact ⟨fun v ↦ hle.1 (h.1 v), fun x hx ↦ h.2 x (hle.2 hx)⟩
  bestAbstraction θ := alphaShLin U θ
  bestAbstraction_approx := by
    intro θ
    refine ⟨fun v ↦ ?_, fun x hx ↦ (mem_alphaShLin_lin_iff U θ x).1 hx |>.2⟩
    rw [ShLinDomain.toElem_groups, alphaShLin_groups]
    exact (mem_alphaSharing_iff U θ _).2 ⟨v, rfl⟩
  bestAbstraction_le := by
    intro a θ h
    refine ⟨fun g hg ↦ ?_, fun x hx ↦ (mem_alphaShLin_lin_iff U θ x).2 ⟨a.lin_subset hx, h.2 x hx⟩⟩
    rw [alphaShLin_groups] at hg
    rcases (mem_alphaSharing_iff U θ g).1 hg with ⟨v, rfl⟩
    exact h.1 v

/-- Induced Galois connection between sets of substitutions and `ShLinDomain U`. -/
theorem shLinGaloisConnection {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) :
    GaloisConnection
      (shLinAbstractInterp (L := L) U).setAbstraction
      (shLinAbstractInterp (L := L) U).concretization :=
  (shLinAbstractInterp (L := L) U).galoisConnection

/-- Projecting `alphaShLin U θ` to `SharingDomain U` recovers `alphaSharing U θ`. -/
theorem alphaShLin_toSharing {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) :
    (alphaShLin U θ).toSharing = alphaSharing U θ := by
  ext g
  simp [ShLinDomain.toSharing, alphaShLin]

end ShLin

/-! ### Section 2.4: The `ShLin²` abstract domain -/

section ShLin2

variable {V : Type w}

/-- A 2-sharing group (`main.tex:346-350`): a sharing group `support` together with the
subset `nonlin ⊆ support` of variables annotated with exponent `ω` (possibly non-linear).
For example, `x y^ω z` has `support = {x, y, z}` and `nonlin = {y}`. -/
@[ext]
structure TwoSharingGroup (V : Type w) where
  /-- The underlying set of variables sharing a common variable. -/
  support : Finset V
  /-- The subset of variables in `support` that may occur nonlinearly (exponent `ω`). -/
  nonlin : Finset V
  /-- Every nonlinearly occurring variable belongs to `support`. -/
  nonlin_subset : nonlin ⊆ support

/-- Computable equality on 2-sharing groups. -/
instance TwoSharingGroup.instDecidableEq [DecidableEq V] :
    DecidableEq (TwoSharingGroup V) :=
  fun g₁ g₂ ↦
    decidable_of_iff (g₁.support = g₂.support ∧ g₁.nonlin = g₂.nonlin)
      ⟨fun ⟨hs, hn⟩ ↦ TwoSharingGroup.ext hs hn, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

/-- The empty 2-sharing group `∅`. -/
def TwoSharingGroup.empty : TwoSharingGroup V where
  support := ∅
  nonlin := ∅
  nonlin_subset := Finset.empty_subset ∅

@[simp]
theorem TwoSharingGroup.empty_support :
    (TwoSharingGroup.empty : TwoSharingGroup V).support = ∅ := by
  rfl

@[simp]
theorem TwoSharingGroup.empty_nonlin :
    (TwoSharingGroup.empty : TwoSharingGroup V).nonlin = ∅ := by
  rfl

/-- Linearity precision order on 2-sharing groups (`main.tex:350` footnote 3):
`g₁ ≤ g₂` iff `g₁` and `g₂` have the same sharing group (`support`) and every variable
marked `ω` in `g₁` is also marked `ω` in `g₂`. Thus `xyz ≤ xy^ω z`. -/
instance TwoSharingGroup.instPartialOrder : PartialOrder (TwoSharingGroup V) where
  le g₁ g₂ := g₁.support = g₂.support ∧ g₁.nonlin ⊆ g₂.nonlin
  le_refl _ := ⟨rfl, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := TwoSharingGroup.ext h₁.1 (Finset.Subset.antisymm h₁.2 h₂.2)

theorem TwoSharingGroup.le_iff {g₁ g₂ : TwoSharingGroup V} :
    g₁ ≤ g₂ ↔ g₁.support = g₂.support ∧ g₁.nonlin ⊆ g₂.nonlin := Iff.rfl

/-- The 2-sharing group induced by variable `v` in substitution `θ` over `U`
(`main.tex:347`): `support = occ θ U v` and `nonlin = { x ∈ U | 2 ≤ varCount v (θ x) }`. -/
def occ2 {L : Language.{u, v}} [DecidableEq V]
    (θ : Subst L V) (U : Finset V) (v : V) : TwoSharingGroup V where
  support := occ θ U v
  nonlin := U.filter (fun x ↦ 2 ≤ varCount v (θ x))
  nonlin_subset := fun x hx ↦ by
    rcases Finset.mem_filter.1 hx with ⟨hxU, hcnt⟩
    exact mem_occ_iff.2 ⟨hxU, (varCount_pos_iff_mem_varFinset v (θ x)).1 (by omega)⟩

@[simp]
theorem occ2_support {L : Language.{u, v}} [DecidableEq V]
    (θ : Subst L V) (U : Finset V) (v : V) :
    (occ2 θ U v).support = occ θ U v := by
  rfl

theorem mem_occ2_nonlin_iff {L : Language.{u, v}} [DecidableEq V]
    {θ : Subst L V} {U : Finset V} {v x : V} :
    x ∈ (occ2 θ U v).nonlin ↔ x ∈ U ∧ 2 ≤ varCount v (θ x) :=
  Finset.mem_filter

/-- Downward closure predicate on a set of 2-sharing groups with respect to linearity
information (`main.tex:350` footnote 3). -/
def IsDownwardClosed (S : Finset (TwoSharingGroup V)) : Prop :=
  ∀ g ∈ S, ∀ g' : TwoSharingGroup V, g' ≤ g → g' ∈ S

/-- Semantic characterization of `IsDownwardClosed`. -/
theorem isDownwardClosed_iff {S : Finset (TwoSharingGroup V)} :
    IsDownwardClosed S ↔ ∀ g ∈ S, ∀ g' : TwoSharingGroup V, g' ≤ g → g' ∈ S := by
  rfl

/-- Downward closure of a finite set of 2-sharing groups with respect to linearity
information (`main.tex:350` footnote 3). -/
def downClosure [DecidableEq V] (S : Finset (TwoSharingGroup V)) :
    Finset (TwoSharingGroup V) :=
  S.biUnion fun g ↦
    g.nonlin.powerset.attach.image fun n ↦
      ⟨g.support, n.1, (Finset.mem_powerset.1 n.2).trans g.nonlin_subset⟩

/-- Membership characterization for `downClosure`. -/
theorem mem_downClosure_iff [DecidableEq V] {S : Finset (TwoSharingGroup V)}
    {g' : TwoSharingGroup V} :
    g' ∈ downClosure S ↔ ∃ g ∈ S, g' ≤ g := by
  simp only [downClosure, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_powerset]
  constructor
  · rintro ⟨g, hgS, n, hn, rfl⟩
    exact ⟨g, hgS, rfl, hn⟩
  · rintro ⟨g, hgS, hs, hn⟩
    refine ⟨g, hgS, g'.nonlin, hn, ?_⟩
    exact TwoSharingGroup.ext hs.symm rfl

theorem subset_downClosure [DecidableEq V] (S : Finset (TwoSharingGroup V)) :
    S ⊆ downClosure S :=
  fun g hg ↦ mem_downClosure_iff.2 ⟨g, hg, le_rfl⟩

theorem isDownwardClosed_downClosure [DecidableEq V] (S : Finset (TwoSharingGroup V)) :
    IsDownwardClosed (downClosure S) := by
  intro g hg g' hle
  rcases mem_downClosure_iff.1 hg with ⟨g₀, hg₀, hg_le⟩
  exact mem_downClosure_iff.2 ⟨g₀, hg₀, hle.trans hg_le⟩

theorem downClosure_eq_self [DecidableEq V] {S : Finset (TwoSharingGroup V)}
    (h : IsDownwardClosed S) : downClosure S = S := by
  ext g
  simp only [mem_downClosure_iff]
  exact ⟨fun ⟨g₀, hg₀, hle⟩ ↦ h g₀ hg₀ g hle, fun hg ↦ ⟨g, hg, le_rfl⟩⟩

/-- Finite set of all 2-sharing groups whose support lies in `U`. -/
def allTwoSharingGroups [DecidableEq V] (U : Finset V) : Finset (TwoSharingGroup V) :=
  U.powerset.biUnion fun s ↦
    s.powerset.attach.image fun n ↦ ⟨s, n.1, Finset.mem_powerset.1 n.2⟩

theorem mem_allTwoSharingGroups_iff [DecidableEq V] {U : Finset V}
    {g : TwoSharingGroup V} :
    g ∈ allTwoSharingGroups U ↔ g.support ⊆ U := by
  simp only [allTwoSharingGroups, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨s, hsU, n, _, rfl⟩
    exact hsU
  · intro hgU
    exact ⟨g.support, hgU, g.nonlin, g.nonlin_subset, rfl⟩

/-- An element `[S, U]` of the `ShLin²` abstract domain (`main.tex:353-356`). -/
@[ext]
structure ShLin2Elem (V : Type w) where
  /-- The set `S` of 2-sharing groups over `U`. -/
  groups : Finset (TwoSharingGroup V)
  /-- The finite set `U ∈ P_f(V)` of variables of interest. -/
  vars : Finset V
  /-- Every 2-sharing group has support contained in `vars`. -/
  groups_subset : ∀ g ∈ groups, g.support ⊆ vars
  /-- Whenever `groups` is nonempty, it contains the empty 2-sharing group `∅`. -/
  empty_mem : groups.Nonempty → TwoSharingGroup.empty ∈ groups

/-- Apply linearity downward closure to a `ShLin2Elem V`. -/
def ShLin2Elem.downClose [DecidableEq V] (d : ShLin2Elem V) : ShLin2Elem V where
  groups := downClosure d.groups
  vars := d.vars
  groups_subset := fun g hg ↦ by
    rcases mem_downClosure_iff.1 hg with ⟨g₀, hg₀, hs, _⟩
    simpa [hs] using d.groups_subset g₀ hg₀
  empty_mem := fun ⟨g, hg⟩ ↦ by
    rcases mem_downClosure_iff.1 hg with ⟨g₀, hg₀, _⟩
    exact subset_downClosure d.groups (d.empty_mem ⟨g₀, hg₀⟩)

/-- Approximation relation `[S, U] ▷ θ` for `ShLin²` (`main.tex:346-358`): for every
variable `v`, its induced 2-sharing group `occ2 θ U v` is dominated in linearity
precision by some 2-sharing group in `S`. -/
def shLin2Approx {L : Language.{u, v}} [DecidableEq V]
    (d : ShLin2Elem V) (θ : Subst L V) : Prop :=
  ∀ v : V, ∃ g ∈ d.groups, occ2 θ d.vars v ≤ g

/-- Semantic characterization of `shLin2Approx`. -/
theorem shLin2Approx_iff {L : Language.{u, v}} [DecidableEq V]
    {d : ShLin2Elem V} {θ : Subst L V} :
    shLin2Approx d θ ↔ ∀ v : V, ∃ g ∈ d.groups, occ2 θ d.vars v ≤ g := by
  rfl

/-- Downward closure with respect to linearity information leaves the concretization of
a `ShLin²` element unchanged (`main.tex:350` footnote 3). -/
theorem shLin2Approx_downClose_iff {L : Language.{u, v}} [DecidableEq V]
    (d : ShLin2Elem V) (θ : Subst L V) :
    shLin2Approx d.downClose θ ↔ shLin2Approx d θ := by
  constructor
  · intro h v
    rcases h v with ⟨g', hg', hle⟩
    rcases mem_downClosure_iff.1 hg' with ⟨g, hg, hle'⟩
    exact ⟨g, hg, hle.trans hle'⟩
  · intro h v
    rcases h v with ⟨g, hg, hle⟩
    exact ⟨g, subset_downClosure d.groups hg, hle⟩

/-- On a downward-closed `ShLin²` element, approximation simplifies to direct membership
`∀ v, occ2 θ U v ∈ S`. -/
theorem shLin2Approx_iff_forall_mem {L : Language.{u, v}} [DecidableEq V]
    {d : ShLin2Elem V} (hdc : IsDownwardClosed d.groups) (θ : Subst L V) :
    shLin2Approx d θ ↔ ∀ v : V, occ2 θ d.vars v ∈ d.groups := by
  constructor
  · intro h v
    rcases h v with ⟨g, hg, hle⟩
    exact hdc g hg _ hle
  · intro h v
    exact ⟨occ2 θ d.vars v, h v, le_rfl⟩

/-- Canonical downward-closed `ShLin²` domain over a fixed finite scope `U`
(`main.tex:350-357`). -/
@[ext]
structure ShLin2Domain (U : Finset V) where
  /-- Downward-closed set of 2-sharing groups over `U`. -/
  groups : Finset (TwoSharingGroup V)
  /-- Every 2-sharing group has support contained in `U`. -/
  groups_subset : ∀ g ∈ groups, g.support ⊆ U
  /-- Whenever `groups` is nonempty, it contains `TwoSharingGroup.empty`. -/
  empty_mem : groups.Nonempty → TwoSharingGroup.empty ∈ groups
  /-- Downward closure with respect to linearity exponents. -/
  downward_closed : IsDownwardClosed groups

/-- Embed a fixed-scope `ShLin2Domain U` element into `ShLin2Elem V`. -/
def ShLin2Domain.toElem {U : Finset V} (d : ShLin2Domain U) : ShLin2Elem V where
  groups := d.groups
  vars := U
  groups_subset := d.groups_subset
  empty_mem := d.empty_mem

@[simp]
theorem ShLin2Domain.toElem_groups {U : Finset V} (d : ShLin2Domain U) :
    d.toElem.groups = d.groups := by
  rfl

@[simp]
theorem ShLin2Domain.toElem_vars {U : Finset V} (d : ShLin2Domain U) :
    d.toElem.vars = U := by
  rfl

/-- Precision partial order on `ShLin2Domain U` (`d₁ ≤ d₂ ↔ d₁.groups ⊆ d₂.groups`). -/
instance ShLin2Domain.instPartialOrder (U : Finset V) : PartialOrder (ShLin2Domain U) where
  le d₁ d₂ := d₁.groups ⊆ d₂.groups
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ShLin2Domain.ext (Finset.Subset.antisymm h₁ h₂)

/-- Complete lattice structure on `ShLin2Domain U`. -/
noncomputable instance ShLin2Domain.instCompleteLattice [DecidableEq V] (U : Finset V) :
    CompleteLattice (ShLin2Domain U) where
  bot :=
    ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun ⟨_, h⟩ ↦ absurd h (Finset.notMem_empty _),
      by intro _ h; exact absurd h (Finset.notMem_empty _)⟩
  bot_le d := Finset.empty_subset d.groups
  top :=
    ⟨allTwoSharingGroups U,
      fun _ hg ↦ mem_allTwoSharingGroups_iff.1 hg,
      by
        intro _
        rw [mem_allTwoSharingGroups_iff, TwoSharingGroup.empty_support]
        exact Finset.empty_subset U,
      by
        rw [isDownwardClosed_iff]
        intro g hg g' hle
        rw [mem_allTwoSharingGroups_iff] at hg ⊢
        rw [TwoSharingGroup.le_iff] at hle
        simpa [hle.1] using hg⟩
  le_top d := fun g hg ↦ mem_allTwoSharingGroups_iff.2 (d.groups_subset g hg)
  sup d₁ d₂ :=
    ⟨d₁.groups ∪ d₂.groups,
      fun g hg ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact d₁.groups_subset g h
        · exact d₂.groups_subset g h,
      fun ⟨g, hg⟩ ↦ by
        rcases Finset.mem_union.1 hg with h | h
        · exact Finset.mem_union_left _ (d₁.empty_mem ⟨g, h⟩)
        · exact Finset.mem_union_right _ (d₂.empty_mem ⟨g, h⟩),
      by
        intro g hg g' hle
        rcases Finset.mem_union.1 hg with h | h
        · exact Finset.mem_union_left _ (d₁.downward_closed g h g' hle)
        · exact Finset.mem_union_right _ (d₂.downward_closed g h g' hle)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := Finset.union_subset h₁ h₂
  inf d₁ d₂ :=
    ⟨d₁.groups ∩ d₂.groups,
      fun g hg ↦ d₁.groups_subset g (Finset.mem_inter.1 hg).1,
      fun ⟨g, hg⟩ ↦
        Finset.mem_inter.2
          ⟨d₁.empty_mem ⟨g, (Finset.mem_inter.1 hg).1⟩,
            d₂.empty_mem ⟨g, (Finset.mem_inter.1 hg).2⟩⟩,
      by
        intro g hg g' hle
        exact Finset.mem_inter.2
          ⟨d₁.downward_closed g (Finset.mem_inter.1 hg).1 g' hle,
            d₂.downward_closed g (Finset.mem_inter.1 hg).2 g' hle⟩⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Finset.subset_inter h₁ h₂
  sSup S := by
    classical
    refine
      ⟨(allTwoSharingGroups U).filter (fun g ↦ ∃ d ∈ S, g ∈ d.groups),
        fun g hg ↦ mem_allTwoSharingGroups_iff.1 (Finset.mem_filter.1 hg).1,
        ?_, ?_⟩
    · rintro ⟨g, hg⟩
      rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
      refine Finset.mem_filter.2 ⟨?_, d, hd, d.empty_mem ⟨g, hgd⟩⟩
      rw [mem_allTwoSharingGroups_iff, TwoSharingGroup.empty_support]
      exact Finset.empty_subset U
    · rw [isDownwardClosed_iff]
      intro g hg g' hle
      rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
      have hg' := (isDownwardClosed_iff.1 d.downward_closed) g hgd g' hle
      exact Finset.mem_filter.2 ⟨mem_allTwoSharingGroups_iff.2 (d.groups_subset g' hg'), d, hd, hg'⟩
  isLUB_sSup S := by
    classical
    refine ⟨fun d hd g hg ↦ Finset.mem_filter.2
        ⟨mem_allTwoSharingGroups_iff.2 (d.groups_subset g hg), d, hd, hg⟩,
      fun b hb g hg ↦ ?_⟩
    rcases (Finset.mem_filter.1 hg).2 with ⟨d, hd, hgd⟩
    exact hb hd hgd
  sInf S := by
    classical
    refine
      ⟨(allTwoSharingGroups U).filter (fun g ↦ ∀ d ∈ S, g ∈ d.groups),
        fun g hg ↦ mem_allTwoSharingGroups_iff.1 (Finset.mem_filter.1 hg).1,
        ?_, ?_⟩
    · rintro ⟨g, hg⟩
      have hall := (Finset.mem_filter.1 hg).2
      refine Finset.mem_filter.2 ⟨?_, fun d hd ↦ d.empty_mem ⟨g, hall d hd⟩⟩
      rw [mem_allTwoSharingGroups_iff, TwoSharingGroup.empty_support]
      exact Finset.empty_subset U
    · rw [isDownwardClosed_iff]
      intro g hg g' hle
      have hall := (Finset.mem_filter.1 hg).2
      have hsup : g'.support ⊆ U := by
        have h1 := mem_allTwoSharingGroups_iff.1 (Finset.mem_filter.1 hg).1
        rw [TwoSharingGroup.le_iff] at hle
        simpa [hle.1] using h1
      exact Finset.mem_filter.2
        ⟨mem_allTwoSharingGroups_iff.2 hsup,
          fun d hd ↦ (isDownwardClosed_iff.1 d.downward_closed) g (hall d hd) g' hle⟩
  isGLB_sInf S := by
    classical
    refine ⟨fun d hd g hg ↦ (Finset.mem_filter.1 hg).2 d hd,
      fun b hb g hg ↦ Finset.mem_filter.2
        ⟨mem_allTwoSharingGroups_iff.2 (b.groups_subset g hg), fun d hd ↦ hb hd hg⟩⟩

/-- Best abstraction `α_{ShLin²}(θ)` of a substitution `θ` into `ShLin2Domain U`. -/
def alphaShLin2 {L : Language.{u, v}} [DecidableEq V]
    (U : Finset V) (θ : Subst L V) : ShLin2Domain U where
  groups :=
    downClosure (insert TwoSharingGroup.empty
      ((U.biUnion (fun x ↦ (θ x).varFinset)).image (fun v ↦ occ2 θ U v)))
  groups_subset := fun g hg ↦ by
    rcases mem_downClosure_iff.1 hg with ⟨g₀, hg₀, hs, _⟩
    rw [hs]
    rcases Finset.mem_insert.1 hg₀ with rfl | himg
    · exact Finset.empty_subset U
    · rcases Finset.mem_image.1 himg with ⟨v, _, rfl⟩
      exact occ_subset θ U v
  empty_mem := fun _ ↦ subset_downClosure _ (Finset.mem_insert_self _ _)
  downward_closed := isDownwardClosed_downClosure _

/-- Over an infinite variable set `V`, `g ∈ alphaShLin2 U θ` iff `g ≤ occ2 θ U v` for
some variable `v`. -/
theorem mem_alphaShLin2_iff {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) (θ : Subst L V) (g : TwoSharingGroup V) :
    g ∈ (alphaShLin2 U θ).groups ↔ ∃ v : V, g ≤ occ2 θ U v := by
  simp only [alphaShLin2, mem_downClosure_iff, Finset.mem_insert, Finset.mem_image,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨g₀, rfl | ⟨v, _, rfl⟩, hle⟩
    · obtain ⟨v, hnot, hocc⟩ := exists_fresh_var θ U
      refine ⟨v, ?_⟩
      have hocc2 : occ2 θ U v = TwoSharingGroup.empty := by
        apply TwoSharingGroup.ext
        · exact hocc
        · ext x
          simp only [mem_occ2_nonlin_iff, TwoSharingGroup.empty, Finset.notMem_empty,
            iff_false, not_and]
          intro hxU hcnt
          exact hnot x hxU ((varCount_pos_iff_mem_varFinset v (θ x)).1 (by omega))
      simpa [hocc2] using hle
    · exact ⟨v, hle⟩
  · rintro ⟨v, hle⟩
    by_cases hv : ∃ x ∈ U, v ∈ (θ x).varFinset
    · exact ⟨occ2 θ U v, Or.inr ⟨v, hv, rfl⟩, hle⟩
    · push Not at hv
      refine ⟨TwoSharingGroup.empty, Or.inl rfl, ?_⟩
      have hocc2 : occ2 θ U v = TwoSharingGroup.empty := by
        apply TwoSharingGroup.ext
        · ext x
          simp only [occ2_support, mem_occ_iff, TwoSharingGroup.empty, Finset.notMem_empty,
            iff_false, not_and]
          exact hv x
        · ext x
          simp only [mem_occ2_nonlin_iff, TwoSharingGroup.empty, Finset.notMem_empty,
            iff_false, not_and]
          intro hxU hcnt
          exact hv x hxU ((varCount_pos_iff_mem_varFinset v (θ x)).1 (by omega))
      simpa [hocc2] using hle

/-- `ShLin2Domain U` forms a formal `AbstractInterpretation` of substitutions
(`main.tex:261-267, 346-358`). -/
def shLin2AbstractInterp {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) : AbstractInterpretation (Subst L V) (ShLin2Domain U) where
  approx d θ := shLin2Approx d.toElem θ
  approx_mono := by
    intro a a' θ h hle v
    rcases h v with ⟨g, hg, hle'⟩
    exact ⟨g, hle hg, hle'⟩
  bestAbstraction θ := alphaShLin2 U θ
  bestAbstraction_approx := by
    intro θ v
    exact ⟨occ2 θ U v, (mem_alphaShLin2_iff U θ _).2 ⟨v, le_rfl⟩, le_rfl⟩
  bestAbstraction_le := by
    intro a θ h g hg
    rcases (mem_alphaShLin2_iff U θ g).1 hg with ⟨v, hle⟩
    rcases h v with ⟨g₀, hg₀, hocc_le⟩
    exact a.downward_closed g₀ hg₀ g (hle.trans hocc_le)

/-- Induced Galois connection between sets of substitutions and `ShLin2Domain U`. -/
theorem shLin2GaloisConnection {L : Language.{u, v}} [DecidableEq V] [Infinite V]
    (U : Finset V) :
    GaloisConnection
      (shLin2AbstractInterp (L := L) U).setAbstraction
      (shLin2AbstractInterp (L := L) U).concretization :=
  (shLin2AbstractInterp (L := L) U).galoisConnection

/-- Forgetful abstraction map from `ShLin2Domain U` to `ShLinDomain U`: drops per-group
linearity exponents while recording a variable as globally linear iff it has exponent `ω`
in no 2-sharing group. -/
def ShLin2Domain.toShLin [DecidableEq V] {U : Finset V} (d : ShLin2Domain U) :
    ShLinDomain U where
  groups := d.groups.image TwoSharingGroup.support
  lin := U.filter (fun x ↦ ∀ g ∈ d.groups, x ∉ g.nonlin)
  groups_subset := fun s hs ↦ by
    rcases Finset.mem_image.1 hs with ⟨g, hg, rfl⟩
    exact d.groups_subset g hg
  empty_mem := fun ⟨s, hs⟩ ↦ by
    rcases Finset.mem_image.1 hs with ⟨g, hg, _⟩
    exact Finset.mem_image.2 ⟨TwoSharingGroup.empty, d.empty_mem ⟨g, hg⟩, rfl⟩
  lin_subset := Finset.filter_subset _ U
  ground_subset_lin := fun x hx ↦ by
    rw [Finset.mem_sdiff] at hx
    refine Finset.mem_filter.2 ⟨hx.1, fun g hg hxn ↦ ?_⟩
    exact hx.2 (mem_varsOf_iff.2
      ⟨g.support, Finset.mem_image.2 ⟨g, hg, rfl⟩, g.nonlin_subset hxn⟩)

/-- Concretization inclusion along the refinement `ShLin² → ShLin`: every substitution
approximated by `d : ShLin2Domain U` is also approximated by `d.toShLin`. -/
theorem shLin2Approx_toShLin {L : Language.{u, v}} [DecidableEq V]
    {U : Finset V} {d : ShLin2Domain U} {θ : Subst L V}
    (h : shLin2Approx d.toElem θ) :
    shLinApprox d.toShLin.toElem θ := by
  refine ⟨fun v ↦ ?_, fun x hx ↦ ?_⟩
  · rcases h v with ⟨g, hg, hs, _⟩
    exact Finset.mem_image.2 ⟨g, hg, hs.symm⟩
  · rw [isLinearVar_iff, isLinearTerm_iff]
    intro v
    have hxF := Finset.mem_filter.1 hx
    rcases h v with ⟨g, hg, _, hsub⟩
    by_contra hgt
    have hge : 2 ≤ varCount v (θ x) := by omega
    have hxn : x ∈ (occ2 θ U v).nonlin := mem_occ2_nonlin_iff.2 ⟨hxF.1, hge⟩
    exact hxF.2 g hg (hsub hxn)

/-- The forgetful abstraction `ShLin² → ShLin` is monotone in the precision ordering. -/
@[gcongr]
theorem ShLin2Domain.toShLin_mono [DecidableEq V] {U : Finset V} :
    Monotone (ShLin2Domain.toShLin (U := U)) := by
  intro d₁ d₂ hle
  refine ⟨Finset.image_subset_image hle, fun x hx ↦ ?_⟩
  rcases Finset.mem_filter.1 hx with ⟨hxU, hall⟩
  exact Finset.mem_filter.2 ⟨hxU, fun g hg ↦ hall g (hle hg)⟩

end ShLin2

end Papers.arxiv_2606_10056
