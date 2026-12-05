module

public import Mathlib.CategoryTheory.Category.Basic
public import PaperLib.Order.CompleteLattice.CoframeHom
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Basic Zero-Dimensional Spaces and Basic Continuous Maps

This module formalizes Definitions 3.1–3.3 and Propositions 3.2 and 3.4 of *Basic zero-dimensional
spaces: a unifying framework for continuity and openness* (`arXiv:2608.06285`, by João Areias and
Jorge Picado, CC0 1.0).

## Main declarations

- `B0Space`: a basic zero-dimensional space `(X, 𝒞, Bd)` consisting of a carrier type `X`, a
  closure system `Bd` on `X` that is a distributive lattice, and a family `𝒞 ⊆ Bd` of closed
  domains whose members admit complements in `Bd` and whose pairwise joins `C ⊔ ¬D` generate `Bd`
  via finite joins and arbitrary meets (`B0Space.Bd`, `B0Space.zeroDom`, `B0Space.closedElem`,
  `B0Space.openOfClosed`, `B0Space.opens`, `B0Space.openElem`, `B0Space.basisElem`,
  `B0Space.basis`, `B0Space.basis_generates'`).
- `B0Space.isCompl_unique_of_inf_sup`, `B0Space.isCompl_residuation_distrib`,
  `B0Space.isCompl_iSup_basisElem`: complement uniqueness, residuation equivalence, and
  complements of finite joins of basic elements.
- `B0Space.instCoframe`: the lattice `S.Bd` of basic domains of any b0-space `S` is an
  `Order.Coframe`.
- `BasicContinuousMap`, `IsBasicContinuous`, `BasicContinuousMap.id`, `BasicContinuousMap.comp`,
  `BasicContinuousMap.comp_closedPreimage`, `B0Space.instCategory`, `B0ds`: basic continuous maps
  satisfying (BC1)–(BC4), uniqueness of the closed preimage map `closedPreimage`, composition, and
  the category `B0ds` of b0-spaces.

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 3:
    - Definition 3.1: `B0Space`, `B0Space.Bd`, `B0Space.zeroDom`,
      `B0Space.closedElem`, `B0Space.openOfClosed`, `B0Space.isCompl_openOfClosed`,
      `B0Space.opens`, `B0Space.openElem`, `B0Space.basisElem`, `B0Space.basis`,
      `B0Space.basis_generates'`.
    - Proposition 3.2: `B0Space.instCoframe`.
    - Definition 3.3: `BasicContinuousMap`, `IsBasicContinuous`,
      `BasicContinuousMap.closedPreimage_eq_sSup`, `BasicContinuousMap.ext`.
    - Proposition 3.4: `BasicContinuousMap.id`, `BasicContinuousMap.comp`,
      `BasicContinuousMap.comp_closedPreimage`, `B0Space.instCategory`, `B0ds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06285

universe u v w

open Set CategoryTheory Order

/-! ### Section 3: Basic zero-dimensional spaces -/

/-- A *basic zero-dimensional space* (b0-space) `(X, 𝒞, Bd)` consists of a carrier type `X`, a
closure system `Bd` on `X` that is a distributive lattice, and a family `𝒞 ⊆ Bd` of closed domains
whose members admit complements in `Bd` and whose pairwise joins `C ⊔ ¬D` generate `Bd` under
finite joins and arbitrary intersections. -/
structure B0Space where
  /-- The underlying carrier type of the b0-space. -/
  Carrier : Type u
  /-- The family of closed domains of the b0-space. -/
  closeds : Set (Set Carrier)
  /-- The closure system of basic domains of the b0-space. -/
  basicDomains : Order.ClosureSystem Carrier
  /-- Every closed domain is a basic domain. -/
  closeds_subset : closeds ⊆ basicDomains
  /-- The lattice of basic domains is distributive (`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`). -/
  inf_sup_left : ∀ a b c : basicDomains, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)
  /-- Every closed domain admits a complement in the lattice of basic domains. -/
  exists_isCompl_closed :
    ∀ C : closeds, ∃ O : basicDomains, IsCompl (⟨C.1, closeds_subset C.2⟩ : basicDomains) O
  /-- Every basic domain is an intersection of finite joins of basic elements `C ⊔ ¬D`. -/
  basis_generates :
    ∀ M : basicDomains, M.1 ∈ Order.ClosureSystem.sInfClosure
      {W : Set Carrier | ∃ (n : ℕ) (C D : Fin n → closeds),
        W = ((⨆ i : Fin n, ((⟨C i, closeds_subset (C i).2⟩ : basicDomains) ⊔
          (exists_isCompl_closed (D i)).choose)) : basicDomains).1}

namespace B0Space

instance : CoeSort B0Space.{u} (Type u) where
  coe S := S.Carrier

/-- The closure system `Bd(S)` of basic domains of a b0-space `S`. -/
abbrev Bd (S : B0Space.{u}) : Order.ClosureSystem S.Carrier :=
  S.basicDomains

instance instDistribLatticeBd (S : B0Space.{u}) : DistribLattice S.Bd :=
  { S.Bd.instCompleteLatticeSubtype.toLattice with
    le_sup_inf := fun x y z ↦ by
      calc
        (x ⊔ y) ⊓ (x ⊔ z) = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := S.inf_sup_left (x ⊔ y) x z
        _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
        _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [inf_comm (x ⊔ y) z, S.inf_sup_left z x y]
        _ = (x ⊔ (x ⊓ z)) ⊔ (y ⊓ z) := by rw [inf_comm z x, inf_comm z y, sup_assoc]
        _ ≤ x ⊔ (y ⊓ z) := by rw [sup_inf_self] }

/-- The bottom basic domain `O = ⊥` in `S.Bd`. -/
def zeroDom (S : B0Space.{u}) : S.Bd := ⊥

/-- Unfolding formula for `zeroDom`. -/
theorem zeroDom_def (S : B0Space.{u}) : S.zeroDom = ⊥ := rfl

@[simp]
theorem zeroDom_eq_bot (S : B0Space.{u}) : S.zeroDom = ⊥ := rfl

/-- View a closed domain `C : S.closeds` as an element of `S.Bd`. -/
def closedElem {S : B0Space.{u}} (C : S.closeds) : S.Bd :=
  ⟨C.1, S.closeds_subset C.2⟩

/-- Unfolding formula for `closedElem`. -/
theorem closedElem_def {S : B0Space.{u}} (C : S.closeds) :
    S.closedElem C = ⟨C.1, S.closeds_subset C.2⟩ := rfl

@[simp, grind =]
theorem coe_closedElem {S : B0Space.{u}} (C : S.closeds) :
    (S.closedElem C : Set S) = C.1 := rfl

/-- The open domain `¬C` in `S.Bd` complementary to a closed domain `C : S.closeds`. -/
noncomputable def openOfClosed {S : B0Space.{u}} (C : S.closeds) : S.Bd :=
  (S.exists_isCompl_closed C).choose

/-- `S.openOfClosed C` is a complement of `S.closedElem C` in `S.Bd`. -/
theorem isCompl_openOfClosed {S : B0Space.{u}} (C : S.closeds) :
    IsCompl (S.closedElem C) (S.openOfClosed C) :=
  (S.exists_isCompl_closed C).choose_spec

/-- Uniqueness of the complement `S.openOfClosed C` in the distributive lattice `S.Bd`. -/
theorem openOfClosed_eq_of_isCompl {S : B0Space.{u}} {C : S.closeds} {O : S.Bd}
    (h : IsCompl (S.closedElem C) O) : S.openOfClosed C = O :=
  (S.isCompl_openOfClosed C).right_unique h

/-- Characterization of `S.openOfClosed C` via `IsCompl`. -/
theorem isCompl_closedElem_iff {S : B0Space.{u}} {C : S.closeds} {O : S.Bd} :
    IsCompl (S.closedElem C) O ↔ O = S.openOfClosed C :=
  ⟨fun h ↦ (S.openOfClosed_eq_of_isCompl h).symm, fun h ↦ h ▸ S.isCompl_openOfClosed C⟩

/-- The family `𝒪(S) = {¬C | C ∈ 𝒞(S)}` of open domains of a b0-space `S`. -/
noncomputable def opens (S : B0Space.{u}) : Set (Set S) :=
  Set.range (fun C : S.closeds ↦ (S.openOfClosed C : Set S))

/-- Unfolding formula for `opens`. -/
theorem opens_def (S : B0Space.{u}) :
    S.opens = Set.range (fun C : S.closeds ↦ (S.openOfClosed C : Set S)) := rfl

@[simp, grind =]
theorem mem_opens_iff {S : B0Space.{u}} {U : Set S} :
    U ∈ S.opens ↔ ∃ C : S.closeds, (S.openOfClosed C : Set S) = U := Iff.rfl

/-- Every open domain belongs to `S.Bd`. -/
theorem opens_subset (S : B0Space.{u}) : S.opens ⊆ S.Bd := by
  rintro _ ⟨C, rfl⟩
  exact (S.openOfClosed C).2

/-- View an open domain `U : S.opens` as an element of `S.Bd`. -/
def openElem {S : B0Space.{u}} (U : S.opens) : S.Bd :=
  ⟨U.1, S.opens_subset U.2⟩

/-- Unfolding formula for `openElem`. -/
theorem openElem_def {S : B0Space.{u}} (U : S.opens) :
    S.openElem U = ⟨U.1, S.opens_subset U.2⟩ := rfl

@[simp, grind =]
theorem coe_openElem {S : B0Space.{u}} (U : S.opens) :
    (S.openElem U : Set S) = U.1 := rfl

/-- The basic element `C ⊔ ¬D` in `S.Bd` formed from closed domains `C, D : S.closeds`. -/
noncomputable def basisElem {S : B0Space.{u}} (C D : S.closeds) : S.Bd :=
  S.closedElem C ⊔ S.openOfClosed D

/-- Unfolding formula for `basisElem`. -/
theorem basisElem_def {S : B0Space.{u}} (C D : S.closeds) :
    S.basisElem C D = S.closedElem C ⊔ S.openOfClosed D := rfl

/-- The basis `ℬ(S) = {C ⊔ ¬D | C, D ∈ 𝒞(S)}` of `S.Bd`. -/
def basis (S : B0Space.{u}) : Set S.Bd :=
  {M : S.Bd | ∃ C D : S.closeds, M = S.basisElem C D}

/-- Unfolding formula for `basis`. -/
theorem basis_def (S : B0Space.{u}) :
    S.basis = {M : S.Bd | ∃ C D : S.closeds, M = S.basisElem C D} := rfl

@[simp, grind =]
theorem mem_basis_iff {S : B0Space.{u}} {M : S.Bd} :
    M ∈ S.basis ↔ ∃ C D : S.closeds, M = S.basisElem C D := Iff.rfl

/-- Every basic domain `M : S.Bd` admits an indexed representation as an infimum of finite
joins of basic elements `S.basisElem (C i j) (D i j)`. -/
theorem basis_generates' (S : B0Space.{u}) (M : S.Bd) :
    ∃ (ι : Type u) (n : ι → ℕ) (C D : ∀ i : ι, Fin (n i) → S.closeds),
      M = ⨅ i : ι, ⨆ j : Fin (n i), S.basisElem (C i j) (D i j) := by
  classical
  rcases S.basis_generates M with ⟨𝒴, h𝒴, hInter⟩
  let ι := {W : Set S // W ∈ 𝒴}
  have hrep : ∀ i : ι, ∃ (n : ℕ) (C D : Fin n → S.closeds),
      i.1 = ((⨆ j : Fin n, S.basisElem (C j) (D j)) : S.Bd).1 := fun i ↦ h𝒴 i.2
  refine ⟨ι, fun i ↦ (hrep i).choose, fun i ↦ (hrep i).choose_spec.choose,
    fun i ↦ (hrep i).choose_spec.choose_spec.choose, ?_⟩
  apply Subtype.ext
  rw [← hInter, ← sInf_range, Order.ClosureSystem.coe_sInf]
  ext x
  rw [Set.mem_sInter]
  refine ⟨fun hx t ht ↦ ?_, fun hx W hW ↦ ?_⟩
  · rcases ht with ⟨_, ⟨i, rfl⟩, rfl⟩
    have hW' := (hrep i).choose_spec.choose_spec.choose_spec
    rw [← hW']; exact hx i.1 i.2
  · have hW' := (hrep ⟨W, hW⟩).choose_spec.choose_spec.choose_spec
    change x ∈ (⟨W, hW⟩ : ι).1
    rw [hW']; exact hx _ ⟨_, ⟨⟨W, hW⟩, rfl⟩, rfl⟩

private lemma isCompl_residuation_of_inf_sup {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {a a' : L} (ha : IsCompl a a') (y z : L) : a ⊓ y ≤ z ↔ y ≤ a' ⊔ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      y = (a ⊔ a') ⊓ y := by rw [ha.sup_eq_top, top_inf_eq]
      _ = (a ⊓ y) ⊔ (a' ⊓ y) := by rw [inf_comm, hinf_sup, inf_comm y a, inf_comm y a']
      _ ≤ z ⊔ a' := sup_le_sup h inf_le_left
      _ = a' ⊔ z := sup_comm (a := z) (b := a')
  · calc
      a ⊓ y ≤ a ⊓ (a' ⊔ z) := inf_le_inf_left a h
      _ = (a ⊓ a') ⊔ (a ⊓ z) := hinf_sup a a' z
      _ = a ⊓ z := by rw [ha.inf_eq_bot, bot_sup_eq]
      _ ≤ z := inf_le_right

/-- Uniqueness of complements in any bounded lattice satisfying
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem isCompl_unique_of_inf_sup {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {a b c : L} (hb : IsCompl a b) (hc : IsCompl a c) : b = c :=
  le_antisymm
    (by simpa using (isCompl_residuation_of_inf_sup hinf_sup hc b ⊥).mp hb.inf_eq_bot.le)
    (by simpa using (isCompl_residuation_of_inf_sup hinf_sup hb c ⊥).mp hc.inf_eq_bot.le)

/-- Residuation equivalence `a ⊓ y ≤ z ↔ y ≤ a' ⊔ z` for complemented elements in a bounded
distributive lattice. -/
theorem isCompl_residuation_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a a' : L} (ha : IsCompl a a') (y z : L) : a ⊓ y ≤ z ↔ y ≤ a' ⊔ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      y = (a ⊓ y) ⊔ (a' ⊓ y) := by rw [← inf_sup_right, ha.sup_eq_top, top_inf_eq]
      _ ≤ z ⊔ a' := sup_le_sup h inf_le_left
      _ = a' ⊔ z := sup_comm (a := z) (b := a')
  · calc
      a ⊓ y ≤ a ⊓ (a' ⊔ z) := inf_le_inf_left a h
      _ = (a ⊓ a') ⊔ (a ⊓ z) := _root_.inf_sup_left a a' z
      _ = a ⊓ z := by rw [ha.inf_eq_bot, bot_sup_eq]
      _ ≤ z := inf_le_right

private lemma isCompl_sup_inf_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a a' b b' : L} (ha : IsCompl a a') (hb : IsCompl b b') :
    IsCompl (a ⊔ b) (a' ⊓ b') := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · calc
      (a ⊔ b) ⊓ (a' ⊓ b') = (a ⊓ (a' ⊓ b')) ⊔ (b ⊓ (a' ⊓ b')) := inf_sup_right a b (a' ⊓ b')
      _ = ((a ⊓ a') ⊓ b') ⊔ ((b ⊓ b') ⊓ a') := by
        rw [inf_assoc a a' b', inf_left_comm b a' b', inf_comm a' (b ⊓ b')]
      _ = ⊥ := by rw [ha.inf_eq_bot, hb.inf_eq_bot, bot_inf_eq, bot_inf_eq, bot_sup_eq]
  · calc
      (a ⊔ b) ⊔ (a' ⊓ b') = ((a ⊔ b) ⊔ a') ⊓ ((a ⊔ b) ⊔ b') := sup_inf_left (a ⊔ b) a' b'
      _ = ((a ⊔ a') ⊔ b) ⊓ (a ⊔ (b ⊔ b')) := by rw [sup_right_comm a b a', sup_assoc a b b']
      _ = ⊤ := by rw [ha.sup_eq_top, hb.sup_eq_top, top_sup_eq, sup_top_eq, top_inf_eq]

private lemma sup_sInf_eq_iInf_of_isCompl {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {w w' : L} (hw : IsCompl w w') (U : Set L) : w ⊔ sInf U = ⨅ u ∈ U, w ⊔ u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ sup_le_sup_left (sInf_le hu) w) ?_
  rw [← isCompl_residuation_of_inf_sup hinf_sup hw.symm]
  refine le_sInf fun u hu ↦ ?_
  rw [isCompl_residuation_of_inf_sup hinf_sup hw.symm]
  exact iInf₂_le u hu

/-- The complement of any finite join `⨆ i, (C i ⊔ ¬D i)` of basic elements in `S.Bd` is
`⨅ i, (¬C i ⊓ D i)`. -/
theorem isCompl_iSup_basisElem {S : B0Space.{u}} (n : ℕ) (C D : Fin n → S.closeds) :
    IsCompl (⨆ i : Fin n, S.basisElem (C i) (D i))
      (⨅ i : Fin n, (S.openOfClosed (C i) ⊓ S.closedElem (D i))) := by
  classical
  have hsup : (⨆ i : Fin n, S.basisElem (C i) (D i)) =
      Finset.univ.sup (fun i : Fin n ↦ S.basisElem (C i) (D i)) := by
    rw [Finset.sup_eq_iSup]; simp
  have hinf : (⨅ i : Fin n, (S.openOfClosed (C i) ⊓ S.closedElem (D i))) =
      Finset.univ.inf (fun i : Fin n ↦ S.openOfClosed (C i) ⊓ S.closedElem (D i)) := by
    rw [Finset.inf_eq_iInf]; simp
  rw [hsup, hinf]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, Finset.inf_empty]; exact isCompl_bot_top
  | @insert k s _ ih =>
    rw [Finset.sup_insert, Finset.inf_insert]
    exact isCompl_sup_inf_distrib
      (isCompl_sup_inf_distrib (S.isCompl_openOfClosed (C k))
        (S.isCompl_openOfClosed (D k)).symm) ih

/-- **Proposition 3.2**: For every b0-space `S`, the lattice `S.Bd` of basic domains is an
`Order.Coframe`. -/
instance instCoframe (S : B0Space.{u}) : Order.Coframe S.Bd :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf := fun a T ↦ by
        let M : Set S.Bd := {m : S.Bd | ∃ m' : S.Bd, IsCompl m m'}
        have hcomp_sup : ∀ m ∈ M, ∀ U : Set S.Bd, m ⊔ sInf U = ⨅ u ∈ U, m ⊔ u :=
          fun _ ⟨_, hm'⟩ U ↦ sup_sInf_eq_iInf_of_isCompl S.inf_sup_left hm' U
        have hcomp_iInf : ∀ m ∈ M, ∀ {ι : Type u} (f : ι → S.Bd),
            m ⊔ (⨅ i, f i) = ⨅ i, (m ⊔ f i) := by
          intro m hm ι f
          rw [← sInf_range, hcomp_sup m hm (Set.range f)]
          refine le_antisymm (le_iInf fun i ↦ iInf₂_le (f i) ⟨i, rfl⟩) ?_
          refine le_iInf fun b ↦ le_iInf fun hmem ↦ ?_
          rcases Set.mem_range.mp hmem with ⟨i, rfl⟩
          exact iInf_le (fun j ↦ m ⊔ f j) i
        have hmeet : ∀ x : S.Bd, x = sInf {m ∈ M | x ≤ m} := fun x ↦ by
          refine le_antisymm (le_sInf fun _ hm ↦ hm.2) ?_
          rcases S.basis_generates' x with ⟨ι, n, C, D, hx⟩
          rw [hx]
          refine le_iInf fun i ↦ sInf_le ⟨⟨_, isCompl_iSup_basisElem (n i) (C i) (D i)⟩, ?_⟩
          exact iInf_le _ i
        have hjoin : ∀ {ι κ : Type u} (f : ι → S.Bd) (g : κ → S.Bd),
            (∀ i, f i ∈ M) → (∀ j, g j ∈ M) →
              (⨅ i, f i) ⊔ (⨅ j, g j) = ⨅ i, ⨅ j, (f i ⊔ g j) := by
          intro ι κ f g hf hg
          refine le_antisymm
            (le_iInf fun i ↦ le_iInf fun j ↦ sup_le_sup (iInf_le f i) (iInf_le g j)) ?_
          rw [hmeet ((⨅ i, f i) ⊔ (⨅ j, g j))]
          refine le_sInf fun m ⟨hmM, hfg⟩ ↦ ?_
          have hfm : m = ⨅ i, (m ⊔ f i) := by
            calc m = m ⊔ (⨅ i, f i) := (sup_of_le_left (le_sup_left.trans hfg)).symm
              _ = ⨅ i, (m ⊔ f i) := hcomp_iInf m hmM f
          have hgm : m = ⨅ j, (g j ⊔ m) := by
            calc m = m ⊔ (⨅ j, g j) := (sup_of_le_left (le_sup_right.trans hfg)).symm
              _ = ⨅ j, (m ⊔ g j) := hcomp_iInf m hmM g
              _ = ⨅ j, (g j ⊔ m) := iInf_congr fun j ↦ sup_comm m (g j)
          calc
            (⨅ i, ⨅ j, (f i ⊔ g j))
              ≤ ⨅ j, ⨅ i, (g j ⊔ (m ⊔ f i)) := by
                refine le_iInf fun j ↦ le_iInf fun i ↦ ?_
                exact (iInf_le_of_le i (iInf_le (fun j' ↦ f i ⊔ g j') j)).trans
                  (by rw [sup_comm (f i) (g j)]; exact sup_le_sup_left le_sup_right (g j))
            _ = ⨅ j, (g j ⊔ ⨅ i, (m ⊔ f i)) :=
                iInf_congr fun j ↦ (hcomp_iInf (g j) (hg j) _).symm
            _ = m := by rw [← hfm, ← hgm]
        rcases S.basis_generates' a with ⟨ι, n, C, D, ha⟩
        let W : ι → S.Bd := fun i ↦ ⨆ j : Fin (n i), S.basisElem (C i j) (D i j)
        have hWM : ∀ i, W i ∈ M := fun i ↦ ⟨_, isCompl_iSup_basisElem (n i) (C i) (D i)⟩
        let Y : Set S.Bd := {m ∈ M | ∃ t ∈ T, t ≤ m}
        have hTY : sInf T = ⨅ m : Y, m.1 := by
          rw [← sInf_range, Subtype.range_coe]
          refine le_antisymm
            (le_sInf fun _ ⟨_, t, htT, htm⟩ ↦ (sInf_le htT).trans htm)
            (le_sInf fun t htT ↦ ?_)
          rw [hmeet t]
          exact le_sInf fun m ⟨hmM, htm⟩ ↦ sInf_le ⟨hmM, t, htT, htm⟩
        have hjoin_aY : a ⊔ sInf T = ⨅ i : ι, ⨅ m : Y, (W i ⊔ m.1) := by
          rw [ha, hTY]
          exact hjoin W (fun m : Y ↦ m.1) hWM fun m ↦ m.2.1
        rw [hjoin_aY]
        refine le_iInf fun i ↦ le_iInf fun m ↦ ?_
        rcases m.2.2 with ⟨t, htT, htm⟩
        refine (iInf₂_le t htT).trans ?_
        rw [ha]
        exact (sup_le_sup_right (iInf_le W i) t).trans (sup_le_sup_left htm (W i)) }

end B0Space

/-! ### Definition 3.3 and Proposition 3.4: Basic continuous maps and the category `B0ds` -/

/-- A *basic continuous map* `f : BasicContinuousMap S T` between b0-spaces `S` and `T` is a
function `toFun : S → T` equipped with a closed-domain preimage map
`closedPreimage : T.closeds → S.closeds` satisfying (BC1)–(BC4). -/
@[ext]
structure BasicContinuousMap (S : B0Space.{u}) (T : B0Space.{v}) where
  /-- The underlying map between carrier types. -/
  toFun : S → T
  /-- The closed-domain preimage map `f_←^𝔠 : 𝒞(T) → 𝒞(S)`. -/
  closedPreimage : T.closeds → S.closeds
  /-- (BC1): The preimage of the bottom basic domain `O` of `T` is `O` of `S`. -/
  preimage_zeroDom' : toFun ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S)
  /-- (BC2): Image-preimage adjunction on closed domains. -/
  image_subset_iff_subset_closedPreimage' :
    ∀ (B : S.closeds) (C : T.closeds), toFun '' B.1 ⊆ C.1 ↔ B.1 ⊆ (closedPreimage C).1
  /-- (BC3): Complement compatibility on closed domains. -/
  openOfClosed_closedPreimage_le_preimage' :
    ∀ C : T.closeds,
      (S.openOfClosed (closedPreimage C) : Set S) ⊆ toFun ⁻¹' (T.openOfClosed C : Set T)
  /-- (BC4): Finite join preservation inequality on basic elements. -/
  iSup_basisElem_closedPreimage_le_preimage' :
    ∀ (n : ℕ) (C D : Fin n → T.closeds),
      ((⨆ i : Fin n, S.basisElem (closedPreimage (C i)) (closedPreimage (D i)) : S.Bd) : Set S) ⊆
        toFun ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T)

namespace BasicContinuousMap

section Basic

variable {S : B0Space.{u}} {T : B0Space.{v}}

instance : FunLike (BasicContinuousMap S T) S T where
  coe f := f.toFun
  coe_injective f g h := by
    have hfun : f.toFun = g.toFun := h
    have hcl : f.closedPreimage = g.closedPreimage := by
      funext C
      apply Subtype.ext
      apply Set.Subset.antisymm
      · have h1 : f.toFun '' (f.closedPreimage C).1 ⊆ C.1 :=
          (f.image_subset_iff_subset_closedPreimage' (f.closedPreimage C) C).mpr Subset.rfl
        rw [hfun] at h1
        exact (g.image_subset_iff_subset_closedPreimage' (f.closedPreimage C) C).mp h1
      · have h2 : g.toFun '' (g.closedPreimage C).1 ⊆ C.1 :=
          (g.image_subset_iff_subset_closedPreimage' (g.closedPreimage C) C).mpr Subset.rfl
        rw [← hfun] at h2
        exact (f.image_subset_iff_subset_closedPreimage' (g.closedPreimage C) C).mp h2
    cases f
    cases g
    subst hfun
    subst hcl
    rfl

@[simp]
theorem toFun_eq_coe (f : BasicContinuousMap S T) : f.toFun = f := rfl

/-- (BC1) for a `BasicContinuousMap`. -/
theorem preimage_zeroDom (f : BasicContinuousMap S T) :
    f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) :=
  f.preimage_zeroDom'

/-- (BC1) in bottom-element normal form. -/
@[simp]
theorem preimage_bot (f : BasicContinuousMap S T) :
    f ⁻¹' ((⊥ : T.Bd) : Set T) = ((⊥ : S.Bd) : Set S) :=
  f.preimage_zeroDom'

/-- (BC2) for a `BasicContinuousMap`. -/
theorem image_subset_iff_subset_closedPreimage (f : BasicContinuousMap S T)
    (B : S.closeds) (C : T.closeds) :
    f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (f.closedPreimage C).1 :=
  f.image_subset_iff_subset_closedPreimage' B C

/-- (BC3) for a `BasicContinuousMap`. -/
theorem openOfClosed_closedPreimage_le_preimage (f : BasicContinuousMap S T) (C : T.closeds) :
    (S.openOfClosed (f.closedPreimage C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T) :=
  f.openOfClosed_closedPreimage_le_preimage' C

/-- (BC4) for a `BasicContinuousMap`. -/
theorem iSup_basisElem_closedPreimage_le_preimage (f : BasicContinuousMap S T)
    (n : ℕ) (C D : Fin n → T.closeds) :
    ((⨆ i : Fin n, S.basisElem (f.closedPreimage (C i)) (f.closedPreimage (D i)) : S.Bd) : Set S) ⊆
      f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T) :=
  f.iSup_basisElem_closedPreimage_le_preimage' n C D

/-- Every closed preimage `f.closedPreimage C` is contained in `f ⁻¹' C`. -/
theorem closedPreimage_subset_preimage (f : BasicContinuousMap S T) (C : T.closeds) :
    (f.closedPreimage C).1 ⊆ f ⁻¹' C.1 :=
  Set.image_subset_iff.mp
    ((f.image_subset_iff_subset_closedPreimage (f.closedPreimage C) C).mpr Subset.rfl)

/-- Uniqueness formula: `S.closedElem (f.closedPreimage C)` is the supremum in `S.Bd` of all
closed domains contained in `f ⁻¹' C`. -/
theorem closedPreimage_eq_sSup (f : BasicContinuousMap S T) (C : T.closeds) :
    S.closedElem (f.closedPreimage C) =
      sSup {M : S.Bd | ∃ B : S.closeds, M = S.closedElem B ∧ B.1 ⊆ f ⁻¹' C.1} := by
  refine le_antisymm (le_sSup ⟨f.closedPreimage C, rfl, f.closedPreimage_subset_preimage C⟩) ?_
  refine sSup_le ?_
  rintro _ ⟨B, rfl, hB⟩
  exact (f.image_subset_iff_subset_closedPreimage B C).mp (Set.image_subset_iff.mpr hB)

end Basic

end BasicContinuousMap

/-- Predicate stating that a function `f : S → T` between b0-spaces is *basic continuous*, i.e.,
satisfies (BC1) and admits a closed-domain preimage map satisfying (BC2)–(BC4). -/
def IsBasicContinuous {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) : Prop :=
  f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
    ∃ fCl : T.closeds → S.closeds,
      (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
      (∀ C : T.closeds,
        (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
      (∀ (n : ℕ) (C D : Fin n → T.closeds),
        ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
          f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))

/-- Unfolding formula for `IsBasicContinuous`. -/
theorem isBasicContinuous_def {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) :
    IsBasicContinuous f =
      (f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
        ∃ fCl : T.closeds → S.closeds,
          (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
          (∀ C : T.closeds,
            (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
          (∀ (n : ℕ) (C D : Fin n → T.closeds),
            ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
              f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))) := rfl

@[simp, grind =]
theorem isBasicContinuous_iff {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) :
    IsBasicContinuous f ↔
      (f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
        ∃ fCl : T.closeds → S.closeds,
          (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
          (∀ C : T.closeds,
            (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
          (∀ (n : ℕ) (C D : Fin n → T.closeds),
            ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
              f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))) := Iff.rfl

/-- Every `BasicContinuousMap` satisfies `IsBasicContinuous`. -/
theorem BasicContinuousMap.isBasicContinuous {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) : IsBasicContinuous f :=
  ⟨f.preimage_zeroDom, f.closedPreimage, f.image_subset_iff_subset_closedPreimage,
    f.openOfClosed_closedPreimage_le_preimage, f.iSup_basisElem_closedPreimage_le_preimage⟩

/-- Package a function satisfying `IsBasicContinuous` as a `BasicContinuousMap`. -/
noncomputable def IsBasicContinuous.toBasicContinuousMap {S : B0Space.{u}} {T : B0Space.{v}}
    {f : S → T} (hf : IsBasicContinuous f) : BasicContinuousMap S T where
  toFun := f
  closedPreimage := hf.2.choose
  preimage_zeroDom' := hf.1
  image_subset_iff_subset_closedPreimage' := hf.2.choose_spec.1
  openOfClosed_closedPreimage_le_preimage' := hf.2.choose_spec.2.1
  iSup_basisElem_closedPreimage_le_preimage' := hf.2.choose_spec.2.2

@[simp]
theorem IsBasicContinuous.coe_toBasicContinuousMap {S : B0Space.{u}} {T : B0Space.{v}}
    {f : S → T} (hf : IsBasicContinuous f) : ⇑hf.toBasicContinuousMap = f := rfl

namespace BasicContinuousMap

/-- The identity basic continuous map on a b0-space `S`. -/
def id (S : B0Space.{u}) : BasicContinuousMap S S where
  toFun := _root_.id
  closedPreimage := _root_.id
  preimage_zeroDom' := rfl
  image_subset_iff_subset_closedPreimage' B C := by simp
  openOfClosed_closedPreimage_le_preimage' _ := Subset.rfl
  iSup_basisElem_closedPreimage_le_preimage' _ _ _ := Subset.rfl

@[simp]
theorem coe_id (S : B0Space.{u}) : ⇑(id S) = _root_.id := rfl

@[simp]
theorem id_apply (S : B0Space.{u}) (x : S) : id S x = x := rfl

@[simp]
theorem id_closedPreimage (S : B0Space.{u}) : (id S).closedPreimage = _root_.id := rfl

/-- **Proposition 3.4**: Composition of two basic continuous maps is a basic continuous map, with
`(g.comp f).closedPreimage = f.closedPreimage ∘ g.closedPreimage`. -/
def comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) : BasicContinuousMap S₁ S₃ where
  toFun := g ∘ f
  closedPreimage := f.closedPreimage ∘ g.closedPreimage
  preimage_zeroDom' := by
    rw [Set.preimage_comp, g.preimage_zeroDom, f.preimage_zeroDom]
  image_subset_iff_subset_closedPreimage' B D := by
    refine ⟨fun hBD ↦ ?_, fun hBD ↦ ?_⟩
    · have hB1 : B.1 ⊆ f ⁻¹' (g ⁻¹' D.1) := by
        rw [← Set.preimage_comp]
        exact Set.image_subset_iff.mp hBD
      have hopen : (S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) : Set S₁) ⊆
          f ⁻¹' (g ⁻¹' (S₃.openOfClosed D : Set S₃)) :=
        (f.openOfClosed_closedPreimage_le_preimage (g.closedPreimage D)).trans
          (Set.preimage_mono (g.openOfClosed_closedPreimage_le_preimage D))
      have hdisj : ((S₁.closedElem B ⊓
          S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) : S₁.Bd) : Set S₁) ⊆
            (S₁.zeroDom : Set S₁) := by
        rw [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem, ← f.preimage_zeroDom,
          ← g.preimage_zeroDom, ← Set.preimage_comp]
        intro x ⟨hxB, hxO⟩
        have h1 : g (f x) ∈ (S₃.closedElem D : Set S₃) := hB1 hxB
        have h2 : g (f x) ∈ (S₃.openOfClosed D : Set S₃) := hopen hxO
        have h3 : g (f x) ∈ ((S₃.closedElem D ⊓ S₃.openOfClosed D : S₃.Bd) : Set S₃) := ⟨h1, h2⟩
        rwa [(S₃.isCompl_openOfClosed D).inf_eq_bot] at h3
      have hbot : S₁.closedElem B ⊓
          S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) ≤ ⊥ := hdisj
      have hle : S₁.closedElem B ≤ S₁.closedElem (f.closedPreimage (g.closedPreimage D)) := by
        have hres := (B0Space.isCompl_residuation_distrib
          (S₁.isCompl_openOfClosed (f.closedPreimage (g.closedPreimage D))).symm
          (S₁.closedElem B) ⊥).mp (by rwa [inf_comm])
        simpa using hres
      exact hle
    · have hsub : B.1 ⊆ f ⁻¹' (g ⁻¹' D.1) :=
        hBD.trans ((f.closedPreimage_subset_preimage (g.closedPreimage D)).trans
          (Set.preimage_mono (g.closedPreimage_subset_preimage D)))
      rw [← Set.preimage_comp] at hsub
      exact Set.image_subset_iff.mpr hsub
  openOfClosed_closedPreimage_le_preimage' D := by
    rw [Function.comp_apply, Set.preimage_comp]
    exact (f.openOfClosed_closedPreimage_le_preimage (g.closedPreimage D)).trans
      (Set.preimage_mono (g.openOfClosed_closedPreimage_le_preimage D))
  iSup_basisElem_closedPreimage_le_preimage' n C D := by
    rw [Set.preimage_comp]
    exact (f.iSup_basisElem_closedPreimage_le_preimage n (g.closedPreimage ∘ C)
      (g.closedPreimage ∘ D)).trans
        (Set.preimage_mono (g.iSup_basisElem_closedPreimage_le_preimage n C D))

@[simp]
theorem coe_comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem comp_apply {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) (x : S₁) :
    (g.comp f) x = g (f x) := rfl

@[simp]
theorem comp_closedPreimage {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) :
    (g.comp f).closedPreimage = f.closedPreimage ∘ g.closedPreimage := rfl

end BasicContinuousMap

/-- The category `B0ds` of basic zero-dimensional spaces and basic continuous maps. -/
instance B0Space.instCategory : CategoryTheory.Category B0Space.{u} where
  Hom S T := BasicContinuousMap S T
  id S := BasicContinuousMap.id S
  comp f g := g.comp f
  id_comp _ := BasicContinuousMap.ext rfl rfl
  comp_id _ := BasicContinuousMap.ext rfl rfl
  assoc _ _ _ := BasicContinuousMap.ext rfl rfl

/-- Alias `B0ds` for the category of basic zero-dimensional spaces. -/
abbrev B0ds := B0Space


end Papers.arxiv_2608_06285
