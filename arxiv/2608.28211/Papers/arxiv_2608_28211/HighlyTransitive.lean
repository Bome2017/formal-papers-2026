module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, Y. Péresse,
   "Maximal subgroups of homeomorphism groups", arXiv:2608.28211,
   https://arxiv.org/abs/2608.28211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from S. Bardyla, L. Elliott, and Y. Péresse, "Maximal subgroups of homeomorphism groups",
arXiv:2608.28211 (v1), https://arxiv.org/abs/2608.28211. Copyright © 2026 S. Bardyla, L. Elliott,
and Y. Péresse, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (subject to the Section 5 disclaimer of
warranties: provided without warranties of any kind). This file is an AI-generated Lean 4
adaptation of the source preprint and does not imply endorsement by the authors or licensor.
-/

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Highly Transitive Permutation Groups and Pointwise Homeomorphism Topologies

This module formalizes the multiple-transitivity and open maximal subgroup theory for permutation
groups and homeomorphism groups from Section 5 and Section 2 of S. Bardyla, L. Elliott, and
Y. Péresse, *"Maximal subgroups of homeomorphism groups"* (`arXiv:2608.28211v1`).

For a subgroup `G ≤ Equiv.Perm X`, we define `n`-transitivity (`Equiv.Perm.IsNTransitive`) and high
transitivity (`Equiv.Perm.IsHighlyTransitive`) via tuples of pairwise distinct points, identify
them with Mathlib's `MulAction.IsMultiplyPretransitive`, prove that point stabilizers in
`2`-transitive subgroups on nontrivial carriers are maximal subgroups, and prove that every highly
transitive subgroup `G ≤ Equiv.Perm X` of an infinite discrete space `X` has exactly `#X` open
maximal subgroups in the subspace topology inherited from `Equiv.Perm X`.

We also construct the pointwise convergence topology `Homeomorph.pointwiseTopology X` on the
homeomorphism group `X ≃ₜ X` as an explicit `TopologicalSpace` value (without registering a global
instance on `X ≃ₜ X`), identify it with the topology induced along `Homeomorph.toPermHom X` from
the discrete pointwise topology on `Equiv.Perm X`, establish its topological group structure,
second countability, and continuum upper bound on closed subsets for countable `X`, and transfer
the maximal point-stabilizer and open maximal subgroup cardinality results to `X ≃ₜ X`.

## Main declarations

* `Equiv.Perm.IsNTransitive`, `Equiv.Perm.IsHighlyTransitive`: `n`-transitivity and high
  transitivity of a subgroup `G : Subgroup (Equiv.Perm X)`, together with
  `Equiv.Perm.isNTransitive_iff_isMultiplyPretransitive`,
  `Equiv.Perm.isHighlyTransitive_iff_forall_isMultiplyPretransitive`, and
  `Equiv.Perm.isHighlyTransitive_top`.
* `Equiv.Perm.isCoatom_stabilizer_of_isNTransitive_two`: point stabilizers in a `2`-transitive
  permutation group on a nontrivial carrier are maximal subgroups.
* `Equiv.Perm.not_isCoatom_stabilizer_top_fin_one`: sharpness witness on `Fin 1` showing that
  `[Nontrivial X]` cannot be omitted under the tuple quantifier definition of `2`-transitivity.
* `Equiv.Perm.card_open_maximalSubgroups_eq_of_isHighlyTransitive`: a highly transitive subgroup
  `G ≤ Equiv.Perm X` on an infinite discrete space `X` has exactly `#X` open maximal subgroups.
* `Equiv.Perm.card_open_maximalSubgroups_top_fin_three`: sharpness witness on `Fin 3` showing that
  `Equiv.Perm (Fin 3)` is highly transitive in the tuple quantifier sense yet has `4 ≠ 3` open
  maximal subgroups.
* `Homeomorph.toPermHom`, `Homeomorph.pointwiseTopology`: forgetful homomorphism `(X ≃ₜ X) →*
  Equiv.Perm X` and the topology of pointwise convergence on `X ≃ₜ X`.
* `Homeomorph.pointwiseTopology_eq_induced`, `Homeomorph.isTopologicalGroup_pointwiseTopology`,
  `Homeomorph.secondCountableTopology_pointwiseTopology`,
  `Homeomorph.card_isClosed_pointwiseTopology_le_continuum`: comparison with the discrete
  permutation topology, topological group property, second countability, and continuum bound on
  closed sets when `X` is countable.
* `Homeomorph.card_open_maximalSubgroups_pointwiseTopology`,
  `Homeomorph.isCoatom_stabilizer_of_isNTransitive_two`: transfer of the open maximal subgroup
  count and point-stabilizer maximality to `X ≃ₜ X`.

## Source correspondence

* Section 5, Definition 5.2 (lines 669–671 of `Moieties.tex`, `arXiv:2608.28211v1`):
  `Equiv.Perm.IsNTransitive`, `Equiv.Perm.IsHighlyTransitive`.
* Section 5, Theorem 5.3 (, lines 674–682):
  `Equiv.Perm.isCoatom_stabilizer_of_isNTransitive_two`,
  `Homeomorph.isCoatom_stabilizer_of_isNTransitive_two`.
* Section 5, Lemma 5.4 (, lines 684–704):
  `Equiv.Perm.card_open_maximalSubgroups_eq_of_isHighlyTransitive`,
  `Homeomorph.card_open_maximalSubgroups_pointwiseTopology`.
* Section 2, Theorem 2.13 (, lines 315–324) and Section 5 proof
  (lines 708–716): `Homeomorph.pointwiseTopology`, `Homeomorph.pointwiseTopology_eq_induced`,
  `Homeomorph.isTopologicalGroup_pointwiseTopology`,
  `Homeomorph.secondCountableTopology_pointwiseTopology`,
  `Homeomorph.card_isClosed_pointwiseTopology_le_continuum`.

## Formalization Notes

* Formalization note on Section 5, Definition 5.2, Theorem 5.3, and Lemma 5.4 in
  `arXiv:2608.28211v1`: Definition 5.2 formulates `n`-transitivity by
  universal quantification over `n`-tuples of pairwise distinct elements of `X` without recording
  the cardinality condition `|X| ≥ n`. When `|X| < n`, this universal quantification holds
  vacuously for every subgroup of `Equiv.Perm X`. Consequently:
  1. Theorem 5.3 requires `[Nontrivial X]` (`|X| ≥ 2`): on `Fin 1`, the full symmetric group is
     vacuously `2`-transitive while the stabilizer of `0` is `⊤` and hence not maximal
     (`Equiv.Perm.not_isCoatom_stabilizer_top_fin_one`).
  2. Lemma 5.4 requires `[Infinite X]` (which the proof implicitly uses at line 694 when equating
     the cardinality of the set of finite subsets of `X` with `|X|`): on a finite discrete space
     `X`, every subgroup of `Equiv.Perm X` is vacuously `n`-transitive for all `n > |X|` and hence
     highly transitive whenever it equals `⊤`, yet on `Fin 3` the full symmetric group has `4` open
     maximal subgroups rather than `|Fin 3| = 3`
     (`Equiv.Perm.card_open_maximalSubgroups_top_fin_three`).
-/

public section

open Cardinal Filter Function Set Topology
open scoped Pointwise

universe u

namespace Equiv.Perm

section MultipleTransitivity

/-- A subgroup `G` of `Equiv.Perm X` is `n`-transitive if for every pair of injective `n`-tuples
`x, y : Fin n → X`, some permutation `g ∈ G` maps `x i` to `y i` for every `i : Fin n`. -/
def IsNTransitive {X : Type u} (G : Subgroup (Equiv.Perm X)) (n : ℕ) : Prop :=
  ∀ x y : Fin n → X, Function.Injective x → Function.Injective y →
    ∃ g ∈ G, ∀ i : Fin n, g (x i) = y i

/-- Unfolding characterization of `Equiv.Perm.IsNTransitive`. -/
theorem isNTransitive_def {X : Type u} (G : Subgroup (Equiv.Perm X)) (n : ℕ) :
    IsNTransitive G n ↔
      ∀ x y : Fin n → X, Function.Injective x → Function.Injective y →
        ∃ g ∈ G, ∀ i : Fin n, g (x i) = y i := by
  rfl

/-- A subgroup `G` of `Equiv.Perm X` is highly transitive if it is `n`-transitive for every
`n : ℕ`. -/
def IsHighlyTransitive {X : Type u} (G : Subgroup (Equiv.Perm X)) : Prop :=
  ∀ n : ℕ, IsNTransitive G n

/-- Unfolding characterization of `Equiv.Perm.IsHighlyTransitive`. -/
theorem isHighlyTransitive_def {X : Type u} (G : Subgroup (Equiv.Perm X)) :
    IsHighlyTransitive G ↔ ∀ n : ℕ, IsNTransitive G n := by
  rfl

/-- Equivalence between `Equiv.Perm.IsNTransitive` and Mathlib's
`MulAction.IsMultiplyPretransitive`. -/
@[simp, grind =]
theorem isNTransitive_iff_isMultiplyPretransitive {X : Type u}
    {G : Subgroup (Equiv.Perm X)} {n : ℕ} :
    IsNTransitive G n ↔ MulAction.IsMultiplyPretransitive G X n := by
  rw [isNTransitive_def, MulAction.isMultiplyPretransitive_iff]
  constructor
  · intro h x y
    obtain ⟨g, hgG, hgi⟩ := h x y x.injective y.injective
    exact ⟨⟨g, hgG⟩, Function.Embedding.ext hgi⟩
  · intro h x y hx hy
    obtain ⟨⟨g, hgG⟩, hg⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨g, hgG, fun i ↦ DFunLike.congr_fun hg i⟩

/-- Equivalence between `Equiv.Perm.IsHighlyTransitive` and `n`-pretransitivity for all `n : ℕ`. -/
@[simp, grind =]
theorem isHighlyTransitive_iff_forall_isMultiplyPretransitive {X : Type u}
    {G : Subgroup (Equiv.Perm X)} :
    IsHighlyTransitive G ↔ ∀ n : ℕ, MulAction.IsMultiplyPretransitive G X n := by
  simp [isHighlyTransitive_def]

/-- The full symmetric group `⊤ : Subgroup (Equiv.Perm X)` is highly transitive on every carrier
`X`. -/
theorem isHighlyTransitive_top {X : Type u} :
    IsHighlyTransitive (⊤ : Subgroup (Equiv.Perm X)) := by
  rw [isHighlyTransitive_iff_forall_isMultiplyPretransitive]
  intro n
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_smul_eq_embedding x y
  exact ⟨⟨σ, Subgroup.mem_top σ⟩, hσ⟩

end MultipleTransitivity

section StabilizerMaximality

/-- If `G ≤ Equiv.Perm X` is `2`-transitive on a nontrivial type `X`, then the point stabilizer of
every `x : X` in `G` is a maximal subgroup of `G`. -/
theorem isCoatom_stabilizer_of_isNTransitive_two {X : Type u} [Nontrivial X]
    (G : Subgroup (Equiv.Perm X)) (hG : IsNTransitive G 2) (x : X) :
    IsCoatom (MulAction.stabilizer G x) := by
  have h2 : ∀ {a b c d : X}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d :=
    MulAction.is_two_pretransitive_iff.mp (isNTransitive_iff_isMultiplyPretransitive.mp hG)
  refine ⟨?_, fun H hH ↦ ?_⟩
  · intro htop
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨g, hgx, _⟩ := h2 hyx.symm hyx
    have hgmem : g ∈ MulAction.stabilizer G x := htop ▸ Subgroup.mem_top g
    exact hyx (hgx.symm.trans (MulAction.mem_stabilizer_iff.mp hgmem))
  · obtain ⟨h, hhH, hhstab⟩ := IsConcreteLE.exists_of_lt hH
    have hhx : x ≠ h • x := fun heq ↦ hhstab (MulAction.mem_stabilizer_iff.mpr heq.symm)
    rw [eq_top_iff]
    intro g _
    by_cases hgx : g • x = x
    · exact hH.le (MulAction.mem_stabilizer_iff.mpr hgx)
    · obtain ⟨a, hax, hahx⟩ := h2 hhx (Ne.symm hgx)
      have haH : a ∈ H := hH.le (MulAction.mem_stabilizer_iff.mpr hax)
      have hk : (a * h)⁻¹ * g ∈ MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hahx]
      have hkH : (a * h)⁻¹ * g ∈ H := hH.le hk
      have hmul : (a * h) * ((a * h)⁻¹ * g) ∈ H := H.mul_mem (H.mul_mem haH hhH) hkH
      have heq : (a * h) * ((a * h)⁻¹ * g) = g := by group
      exact heq ▸ hmul

/-- On `Fin 1`, the full symmetric group `⊤` is vacuously `2`-transitive under the tuple
quantifier definition, whereas the stabilizer of `0` equals `⊤` and is not a maximal subgroup. -/
theorem not_isCoatom_stabilizer_top_fin_one :
    IsNTransitive (⊤ : Subgroup (Equiv.Perm (Fin 1))) 2 ∧
      ¬ IsCoatom (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 1))) (0 : Fin 1)) := by
  refine ⟨isHighlyTransitive_top 2, ?_⟩
  have htop : MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 1))) (0 : Fin 1) = ⊤ := by
    ext g
    simp [MulAction.mem_stabilizer_iff, Subsingleton.elim (g • (0 : Fin 1)) 0]
  rw [htop]
  exact fun h ↦ h.1 rfl

end StabilizerMaximality

section OpenMaximalSubgroups

/-- In a highly transitive permutation group `G`, given any finite set `S` and points `a, b ∉ S`,
some element of `G` fixes `S` pointwise and maps `a` to `b`. -/
private lemma exists_fixing_finset_smul_eq {X : Type u}
    {G : Subgroup (Equiv.Perm X)} (hG : IsHighlyTransitive G)
    (S : Finset X) {a b : X} (ha : a ∉ S) (hb : b ∉ S) :
    ∃ g : G, (∀ z ∈ S, g • z = z) ∧ g • a = b := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let u : Fin (S.card + 1) → X := Fin.snoc (fun i ↦ (e i : X)) a
  let v : Fin (S.card + 1) → X := Fin.snoc (fun i ↦ (e i : X)) b
  have hinj : ∀ {c : X}, c ∉ S → Function.Injective (Fin.snoc (fun i ↦ (e i : X)) c) := by
    intro c hc i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (hc (hij ▸ (e j').2))
    · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact False.elim (hc (hij.symm ▸ (e i').2))
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (e.injective (Subtype.ext hij))
  obtain ⟨g, hgG, hgi⟩ := (isNTransitive_def G (S.card + 1)).mp (hG (S.card + 1))
    u v (hinj ha) (hinj hb)
  refine ⟨⟨g, hgG⟩, fun z hz ↦ ?_, ?_⟩
  · let i : Fin S.card := e.symm ⟨z, hz⟩
    have hi : (e i : X) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    have hstep := hgi (Fin.castSucc i)
    simpa [u, v, Fin.snoc_castSucc, hi, Subgroup.smul_def, Equiv.Perm.smul_def] using hstep
  · simpa [u, v, Fin.snoc_last, Subgroup.smul_def, Equiv.Perm.smul_def] using
      hgi (Fin.last S.card)

/-- Every open subgroup `H` of `G ≤ Equiv.Perm X` (with discrete `X`) contains the pointwise
stabilizer in `G` of some finite subset `F : Finset X`. -/
private lemma exists_finset_fixingSubgroup_le_of_isOpen {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] {G : Subgroup (Equiv.Perm X)}
    {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    ∃ F : Finset X, fixingSubgroup G (F : Set X) ≤ H := by
  classical
  have hmem : (H : Set G) ∈ 𝓝 (1 : G) := hH.mem_nhds H.one_mem
  rw [nhds_induced, Filter.mem_comap] at hmem
  obtain ⟨U, hU, hUH⟩ := hmem
  obtain ⟨s, hsfin, hsU⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU
  refine ⟨hsfin.toFinset, fun g hg ↦ hUH ?_⟩
  apply hsU
  rw [SetLike.mem_coe, mem_fixingSubgroup_iff]
  rw [mem_fixingSubgroup_iff] at hg
  intro y hy
  exact hg y (hsfin.mem_toFinset.mpr hy)

/-- Key reduction step: if `X` is infinite, `G` is highly transitive, every `H`-orbit on `X` is
infinite, and `fixingSubgroup G (F : Set X) ≤ H`, then erasing any `x ∈ F` still satisfies
`fixingSubgroup G (F.erase x : Set X) ≤ H`. -/
private lemma fixingSubgroup_erase_le_of_forall_orbit_infinite {X : Type u} [Infinite X]
    [DecidableEq X] {G : Subgroup (Equiv.Perm X)} (hG : IsHighlyTransitive G) {H : Subgroup G}
    (horb : ∀ a : X, (MulAction.orbit H a).Infinite) {F : Finset X}
    (hF : fixingSubgroup G (F : Set X) ≤ H) {x : X} (hx : x ∈ F) :
    fixingSubgroup G ((F.erase x : Finset X) : Set X) ≤ H := by
  have hnotsub : ¬ (MulAction.orbit H x ⊆ (F : Set X)) := fun hsub ↦
    horb x (F.finite_toSet.subset hsub)
  obtain ⟨_, ⟨h, rfl⟩, hhx⟩ := Set.not_subset.mp hnotsub
  have hhx' : (h : G) • x ∉ F := by
    rw [Finset.mem_coe] at hhx
    exact hhx
  let B : Finset X := F ∪ F.image (fun t ↦ (h : G) • t)
  obtain ⟨z, hzB⟩ := Infinite.exists_notMem_finset B
  have hzx : (h : G) • x ∉ B.erase ((h : G) • x) := Finset.notMem_erase _ _
  have hzBe : z ∉ B.erase ((h : G) • x) := fun hm ↦ hzB (Finset.erase_subset _ _ hm)
  obtain ⟨k, hkfix, hkz⟩ := exists_fixing_finset_smul_eq hG (B.erase ((h : G) • x)) hzx hzBe
  have hkH : k ∈ H := by
    apply hF
    rw [mem_fixingSubgroup_iff]
    intro t ht
    have ht' : t ∈ F := ht
    have htne : t ≠ (h : G) • x := fun heq ↦ hhx' (heq ▸ ht')
    exact hkfix t (Finset.mem_erase.mpr ⟨htne, Finset.mem_union_left _ ht'⟩)
  let m : G := (h : G)⁻¹ * k * (h : G)
  have hmH : m ∈ H := H.mul_mem (H.mul_mem (H.inv_mem h.2) hkH) h.2
  have hmfix : ∀ t ∈ F.erase x, m • t = t := by
    intro t ht
    obtain ⟨htne, htF⟩ := Finset.mem_erase.mp ht
    have hhtne : (h : G) • t ≠ (h : G) • x := fun heq ↦ htne (MulAction.injective (h : G) heq)
    have hhtB : (h : G) • t ∈ B.erase ((h : G) • x) :=
      Finset.mem_erase.mpr ⟨hhtne, Finset.mem_union_right _ (Finset.mem_image_of_mem _ htF)⟩
    calc
      m • t = (h : G)⁻¹ • (k • ((h : G) • t)) := by simp [m, mul_smul]
      _ = (h : G)⁻¹ • ((h : G) • t) := by rw [hkfix _ hhtB]
      _ = t := inv_smul_smul (h : G) t
  let w : X := m • x
  have hmx : w = (h : G)⁻¹ • z := by
    change ((h : G)⁻¹ * k * (h : G)) • x = (h : G)⁻¹ • z
    rw [mul_smul, mul_smul, hkz]
  have hwF : w ∉ F := by
    intro hw
    have hzIm : z ∈ F.image (fun t ↦ (h : G) • t) := by
      refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      rw [hmx, smul_inv_smul]
    exact hzB (Finset.mem_union_right _ hzIm)
  intro g hg
  rw [mem_fixingSubgroup_iff] at hg
  by_cases hgx : g • x = x
  · apply hF
    rw [mem_fixingSubgroup_iff]
    intro t ht
    by_cases htx : t = x
    · exact htx ▸ hgx
    · exact hg t (Finset.mem_erase.mpr ⟨htx, ht⟩)
  · let y : X := g • x
    have hyF : y ∉ F := by
      intro hy
      have hyer : y ∈ (F.erase x : Finset X) := Finset.mem_erase.mpr ⟨hgx, hy⟩
      have hgy : g • y = y := hg y hyer
      exact hgx (MulAction.injective g hgy)
    obtain ⟨s, hsfix, hsy⟩ := exists_fixing_finset_smul_eq hG F hyF hwF
    have hsH : s ∈ H := by
      apply hF
      rw [mem_fixingSubgroup_iff]
      intro t ht
      exact hsfix t ht
    let l : G := m⁻¹ * s
    have hlH : l ∈ H := H.mul_mem (H.inv_mem hmH) hsH
    have hlgF : l * g ∈ fixingSubgroup G (F : Set X) := by
      rw [mem_fixingSubgroup_iff]
      intro t ht
      by_cases htx : t = x
      · subst htx
        calc
          (l * g) • t = m⁻¹ • (s • y) := by simp [l, y, mul_smul]
          _ = m⁻¹ • (m • t) := by rw [hsy]
          _ = t := inv_smul_smul m t
      · have hter : t ∈ F.erase x := Finset.mem_erase.mpr ⟨htx, ht⟩
        have hm_inv_t : m⁻¹ • t = t := by
          rw [inv_smul_eq_iff, eq_comm]
          exact hmfix t hter
        calc
          (l * g) • t = m⁻¹ • (s • (g • t)) := by simp [l, mul_smul]
          _ = m⁻¹ • (s • t) := by rw [hg t hter]
          _ = m⁻¹ • t := by rw [hsfix t ht]
          _ = t := hm_inv_t
    have hlgH : l * g ∈ H := hF hlgF
    have hgH : l⁻¹ * (l * g) ∈ H := H.mul_mem (H.inv_mem hlH) hlgH
    have heq : l⁻¹ * (l * g) = g := by group
    exact heq ▸ hgH

/-- Every open proper subgroup `H` of a highly transitive permutation group `G` on an infinite
discrete space `X` admits a finite `H`-orbit on `X`. -/
private lemma exists_finite_orbit_of_isOpen_of_ne_top {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] [Infinite X]
    {G : Subgroup (Equiv.Perm X)} (hG : IsHighlyTransitive G)
    {H : Subgroup G} (hHopen : IsOpen (H : Set G)) (hHne : H ≠ ⊤) :
    ∃ a : X, (MulAction.orbit H a).Finite := by
  classical
  by_contra! horb
  obtain ⟨F₀, hF₀⟩ := exists_finset_fixingSubgroup_le_of_isOpen hHopen
  suffices ∀ n : ℕ, ∀ F : Finset X, F.card = n → fixingSubgroup G (F : Set X) ≤ H → H = ⊤ by
    exact hHne (this F₀.card F₀ rfl hF₀)
  intro n
  induction n with
  | zero =>
    intro F hcard hF
    rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, fixingSubgroup_empty, top_le_iff] at hF
    exact hF
  | succ n ih =>
    intro F hcard hF
    have hpos : 0 < F.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have herase := fixingSubgroup_erase_le_of_forall_orbit_infinite hG horb hF hx
    have hcard' : (F.erase x).card = n := by
      rw [Finset.card_erase_of_mem hx, hcard, Nat.add_sub_cancel]
    exact ih (F.erase x) hcard' herase

/-- Every open maximal subgroup of a highly transitive permutation group `G` on an infinite
discrete space `X` equals the setwise stabilizer in `G` of some finite subset of `X`. -/
private lemma eq_stabilizer_finset_of_isCoatom_of_isOpen {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] [Infinite X]
    {G : Subgroup (Equiv.Perm X)} (hG : IsHighlyTransitive G)
    {H : Subgroup G} (hHmax : IsCoatom H) (hHopen : IsOpen (H : Set G)) :
    ∃ F : Finset X, H = MulAction.stabilizer G (F : Set X) := by
  classical
  obtain ⟨a, haFin⟩ := exists_finite_orbit_of_isOpen_of_ne_top hG hHopen hHmax.1
  let O : Set X := MulAction.orbit H a
  have hle : H ≤ MulAction.stabilizer G O := by
    intro h hh
    rw [MulAction.mem_stabilizer_iff]
    ext y
    constructor
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      exact ⟨(⟨h, hh⟩ : H) * k, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨((⟨h, hh⟩ : H)⁻¹ * k) • a, ⟨(⟨h, hh⟩ : H)⁻¹ * k, rfl⟩, ?_⟩
      change h • (h⁻¹ • ((k : G) • a)) = (k : G) • a
      exact smul_inv_smul h ((k : G) • a)
  have hne_top : MulAction.stabilizer G O ≠ ⊤ := by
    intro htop
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset haFin.toFinset
    have hbO : b ∉ O := fun hm ↦ hb (haFin.mem_toFinset.mpr hm)
    have h1 : MulAction.IsPretransitive G X :=
      MulAction.is_one_pretransitive_iff.mp
        (isNTransitive_iff_isMultiplyPretransitive.mp (hG 1))
    obtain ⟨g, hga⟩ := MulAction.exists_smul_eq G a b
    have hgmem : g ∈ MulAction.stabilizer G O := htop ▸ Subgroup.mem_top g
    have haO : a ∈ O := MulAction.mem_orbit_self a
    have hbO' : b ∈ O := by
      rw [← MulAction.mem_stabilizer_iff.mp hgmem, ← hga]
      exact Set.smul_mem_smul_set haO
    exact hbO hbO'
  have hEq : H = MulAction.stabilizer G O := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact False.elim (hne_top (hHmax.2 _ hlt))
    · exact heq
  exact ⟨haFin.toFinset, by simpa [O] using hEq⟩

/-- If `G ≤ Equiv.Perm X` is highly transitive on an infinite discrete space `X` and carries the
subspace topology from `Equiv.Perm X`, then `G` has exactly `#X` open maximal subgroups. -/
theorem card_open_maximalSubgroups_eq_of_isHighlyTransitive {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] [Infinite X]
    (G : Subgroup (Equiv.Perm X)) (hG : IsHighlyTransitive G) :
    #{M : Subgroup G | IsCoatom M ∧ IsOpen (M : Set G)} = #X := by
  classical
  apply le_antisymm
  · have hex : ∀ M : {M : Subgroup G | IsCoatom M ∧ IsOpen (M : Set G)},
        ∃ F : Finset X, M.1 = MulAction.stabilizer G (F : Set X) :=
      fun M ↦ eq_stabilizer_finset_of_isCoatom_of_isOpen hG M.2.1 M.2.2
    let φ : {M : Subgroup G | IsCoatom M ∧ IsOpen (M : Set G)} → Finset X :=
      fun M ↦ (hex M).choose
    have hφ : Function.Injective φ := by
      intro M₁ M₂ hEq
      change (hex M₁).choose = (hex M₂).choose at hEq
      apply Subtype.ext
      rw [(hex M₁).choose_spec, (hex M₂).choose_spec, hEq]
    calc
      #{M : Subgroup G | IsCoatom M ∧ IsOpen (M : Set G)} ≤ #(Finset X) :=
        Cardinal.mk_le_of_injective hφ
      _ = #X := Cardinal.mk_finset_of_infinite X
  · have hopen : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G) := by
      intro x
      have hcont : Continuous (fun g : G ↦ (g : Equiv.Perm X) x) :=
        (Equiv.Perm.continuous_apply x).comp continuous_subtype_val
      have hset : (MulAction.stabilizer G x : Set G) =
          (fun g : G ↦ (g : Equiv.Perm X) x) ⁻¹' {x} := by
        ext g
        simp [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def]
      rw [hset]
      exact (isOpen_discrete ({x} : Set X)).preimage hcont
    let ψ : X → {M : Subgroup G | IsCoatom M ∧ IsOpen (M : Set G)} := fun x ↦
      ⟨MulAction.stabilizer G x,
        isCoatom_stabilizer_of_isNTransitive_two G (hG 2) x, hopen x⟩
    have hψ : Function.Injective ψ := by
      intro x y hEq
      by_contra hxy
      have hstab : MulAction.stabilizer G x = MulAction.stabilizer G y :=
        congrArg Subtype.val hEq
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x, y} : Finset X)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have h2 : ∀ {a b c d : X}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d :=
        MulAction.is_two_pretransitive_iff.mp
          (isNTransitive_iff_isMultiplyPretransitive.mp (hG 2))
      obtain ⟨g, hgx, hgy⟩ := h2 hxy (Ne.symm hz.1)
      have hgmem : g ∈ MulAction.stabilizer G y :=
        hstab ▸ MulAction.mem_stabilizer_iff.mpr hgx
      exact hz.2 (hgy.symm.trans (MulAction.mem_stabilizer_iff.mp hgmem))
    exact Cardinal.mk_le_of_injective hψ

/-- Classification of the four maximal subgroups of `Equiv.Perm (Fin 3)` into the three point
stabilizers and `alternatingGroup (Fin 3)`. -/
private lemma isCoatom_perm_fin_three_iff (M : Subgroup (Equiv.Perm (Fin 3))) :
    IsCoatom M ↔
      M = MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ∨
      M = MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) ∨
      M = MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) ∨
      M = alternatingGroup (Fin 3) := by
  let oIso : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃o Subgroup (Equiv.Perm (Fin 3)) :=
    MulEquiv.mapSubgroup Subgroup.topEquiv
  have hstab_coatom : ∀ i : Fin 3, IsCoatom (MulAction.stabilizer (Equiv.Perm (Fin 3)) i) := by
    intro i
    have htop_stab : oIso (MulAction.stabilizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) i) =
        MulAction.stabilizer (Equiv.Perm (Fin 3)) i := by
      ext σ
      simp [oIso, Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
    rw [← htop_stab, oIso.isCoatom_iff]
    exact isCoatom_stabilizer_of_isNTransitive_two _ (isHighlyTransitive_top 2) i
  have halt_ne_top : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro htop
    have hm : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) :=
      htop ▸ Subgroup.mem_top _
    rw [Equiv.Perm.mem_alternatingGroup] at hm
    exact (by decide : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1) hm
  have halt_coatom : IsCoatom (alternatingGroup (Fin 3)) := by
    refine ⟨halt_ne_top, fun H hlt ↦ ?_⟩
    obtain ⟨σ, hσH, hσA⟩ := IsConcreteLE.exists_of_lt hlt
    rw [Equiv.Perm.mem_alternatingGroup] at hσA
    have hσsign : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact False.elim (hσA h1)
      · exact hm1
    rw [eq_top_iff]
    intro τ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
    · exact hlt.le (Equiv.Perm.mem_alternatingGroup.mpr h1)
    · have heven : σ⁻¹ * τ ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hσsign, hm1]
        decide
      have hmul : σ * (σ⁻¹ * τ) ∈ H := H.mul_mem hσH (hlt.le heven)
      simpa using hmul
  have hodd : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ ≠ 1 →
      ∃ i : Fin 3, ∀ τ : Equiv.Perm (Fin 3), τ i = i → τ = 1 ∨ τ = σ := by decide
  constructor
  · intro hM
    by_cases hMA : M ≤ alternatingGroup (Fin 3)
    · right; right; right
      rcases lt_or_eq_of_le hMA with hlt | heq
      · exact False.elim (halt_ne_top (hM.2 _ hlt))
      · exact heq
    · obtain ⟨σ, hσM, hσA⟩ := Set.not_subset.mp hMA
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hσA
      obtain ⟨i, hi⟩ := hodd σ hσA
      have hle : MulAction.stabilizer (Equiv.Perm (Fin 3)) i ≤ M := by
        intro τ hτ
        rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def] at hτ
        rcases hi τ hτ with rfl | rfl
        · exact M.one_mem
        · exact hσM
      have heq : M = MulAction.stabilizer (Equiv.Perm (Fin 3)) i := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact False.elim (hM.1 ((hstab_coatom i).2 _ hlt))
        · exact heq.symm
      fin_cases i
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (Or.inl heq))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hstab_coatom 0
    · exact hstab_coatom 1
    · exact hstab_coatom 2
    · exact halt_coatom

/-- On the finite discrete space `Fin 3`, the full symmetric group `⊤` is highly transitive in the
tuple quantifier sense, yet has `4` open maximal subgroups (three point stabilizers of order `2`
and the alternating group of order `3`) rather than `#(Fin 3) = 3`. -/
theorem card_open_maximalSubgroups_top_fin_three :
    IsHighlyTransitive (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      #{M : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) |
        IsCoatom M ∧ IsOpen (M : Set (⊤ : Subgroup (Equiv.Perm (Fin 3))))} = 4 ∧
      (4 : Cardinal) ≠ #(Fin 3) := by
  classical
  refine ⟨isHighlyTransitive_top, ?_, ?_⟩
  · let oIso : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃o Subgroup (Equiv.Perm (Fin 3)) :=
      MulEquiv.mapSubgroup Subgroup.topEquiv
    let S : Finset (Subgroup (Equiv.Perm (Fin 3))) :=
      {MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3),
       MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3),
       MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3),
       alternatingGroup (Fin 3)}
    have hmemS : ∀ N : Subgroup (Equiv.Perm (Fin 3)), IsCoatom N ↔ N ∈ S := by
      intro N
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      exact isCoatom_perm_fin_three_iff N
    have hstab_ne : ∀ {i j : Fin 3}, i ≠ j →
        MulAction.stabilizer (Equiv.Perm (Fin 3)) i ≠
          MulAction.stabilizer (Equiv.Perm (Fin 3)) j := by
      intro i j hij hEq
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact False.elim (hij rfl)
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact False.elim (hij rfl)
      have hmem : Equiv.swap j k ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) i := by
        rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
        exact Equiv.swap_apply_of_ne_of_ne hij hki.symm
      rw [hEq, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_apply_left] at hmem
      exact hkj hmem
    have hstab_ne_alt : ∀ i : Fin 3,
        MulAction.stabilizer (Equiv.Perm (Fin 3)) i ≠ alternatingGroup (Fin 3) := by
      intro i hEq
      obtain ⟨j, k, hjk, hji, hki⟩ : ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
        fin_cases i
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have hmem : Equiv.swap j k ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) i := by
        rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
        exact Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm
      rw [hEq, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hjk] at hmem
      exact (by decide : (-1 : ℤˣ) ≠ 1) hmem
    have hcardS : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hstab_ne_alt 2]
      · simp [hstab_ne (by decide : (1 : Fin 3) ≠ 2), hstab_ne_alt 1]
      · simp [hstab_ne (by decide : (0 : Fin 3) ≠ 1),
          hstab_ne (by decide : (0 : Fin 3) ≠ 2), hstab_ne_alt 0]
    let e : {M : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin 3))) |
        IsCoatom M ∧ IsOpen (M : Set (⊤ : Subgroup (Equiv.Perm (Fin 3))))} ≃ S :=
      { toFun := fun M ↦ ⟨oIso M.1, (hmemS (oIso M.1)).mp ((oIso.isCoatom_iff M.1).mpr M.2.1)⟩
        invFun := fun N ↦ ⟨oIso.symm N.1,
          (oIso.symm.isCoatom_iff N.1).mpr ((hmemS N.1).mpr N.2), isOpen_discrete _⟩
        left_inv := fun M ↦ Subtype.ext (oIso.symm_apply_apply M.1)
        right_inv := fun N ↦ Subtype.ext (oIso.apply_symm_apply N.1) }
    rw [Cardinal.mk_congr e, Cardinal.mk_coe_finset, hcardS]
    rfl
  · simp

/-- On a discrete space `α`, the topology `Equiv.Perm.instTopologicalSpace` coincides with the
topology generated by the point-evaluation fibers `{σ : Equiv.Perm α | σ x = y}`. -/
private theorem instTopologicalSpace_eq_generateFrom {α : Type u}
    [TopologicalSpace α] [DiscreteTopology α] :
    (instTopologicalSpace : TopologicalSpace (Equiv.Perm α)) =
      TopologicalSpace.generateFrom
        {U : Set (Equiv.Perm α) | ∃ x y : α, U = {σ : Equiv.Perm α | σ x = y}} := by
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨x, y, rfl⟩
    exact (isOpen_discrete ({y} : Set α)).preimage (continuous_apply x)
  · let τgen : TopologicalSpace (Equiv.Perm α) :=
      TopologicalSpace.generateFrom
        {U : Set (Equiv.Perm α) | ∃ x y : α, U = {σ : Equiv.Perm α | σ x = y}}
    have hid : @Continuous (Equiv.Perm α) (Equiv.Perm α) τgen instTopologicalSpace id := by
      let _ : TopologicalSpace (Equiv.Perm α) := τgen
      refine continuous_iff_apply.mpr fun x ↦ continuous_discrete_rng.mpr fun y ↦ ?_
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, y, rfl⟩
    simpa only [induced_id] using hid.le_induced

end OpenMaximalSubgroups

end Equiv.Perm

namespace Homeomorph

/-- The forgetful group homomorphism sending each homeomorphism of `X` to its underlying
permutation in `Equiv.Perm X`. -/
def toPermHom (X : Type u) [TopologicalSpace X] : (X ≃ₜ X) →* Equiv.Perm X where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unfolding lemma for `Homeomorph.toPermHom`. -/
theorem toPermHom_def {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) :
    toPermHom X f = f.toEquiv := by
  rfl

/-- Evaluation of `Homeomorph.toPermHom` on a homeomorphism `f`. -/
@[simp, grind =]
theorem toPermHom_apply {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) :
    toPermHom X f = f.toEquiv := by
  rfl

/-- The forgetful homomorphism `Homeomorph.toPermHom X` is injective. -/
theorem toPermHom_injective {X : Type u} [TopologicalSpace X] :
    Function.Injective (toPermHom X) := by
  intro f g h
  rw [toPermHom_apply, toPermHom_apply] at h
  exact Homeomorph.ext (Equiv.congr_fun h)

/-- The topology of pointwise convergence on `X ≃ₜ X`, generated by the subbasic open sets
`{f : X ≃ₜ X | f x = y}` over all `x, y : X`. -/
@[instance_reducible]
def pointwiseTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.generateFrom {U : Set (X ≃ₜ X) | ∃ x y : X, U = {f : X ≃ₜ X | f x = y}}

/-- Unfolding lemma for `Homeomorph.pointwiseTopology`. -/
theorem pointwiseTopology_def (X : Type u) [TopologicalSpace X] :
    pointwiseTopology X =
      TopologicalSpace.generateFrom
        {U : Set (X ≃ₜ X) | ∃ x y : X, U = {f : X ≃ₜ X | f x = y}} := by
  rfl

/-- Every point-evaluation fiber `{f : X ≃ₜ X | f x = y}` is open in
`Homeomorph.pointwiseTopology X`. -/
theorem isOpen_pointwiseEq {X : Type u} [TopologicalSpace X] (x y : X) :
    @IsOpen (X ≃ₜ X) (Homeomorph.pointwiseTopology X) {f : X ≃ₜ X | f x = y} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, y, rfl⟩

/-- The pointwise convergence topology on `X ≃ₜ X` equals the subspace topology induced along
`Homeomorph.toPermHom X` from `Equiv.Perm X` equipped with the discrete pointwise topology on
`X`. -/
theorem pointwiseTopology_eq_induced (X : Type u) [TopologicalSpace X] :
    Homeomorph.pointwiseTopology X =
      @TopologicalSpace.induced (X ≃ₜ X) (Equiv.Perm X) (Homeomorph.toPermHom X)
        (@Equiv.Perm.instTopologicalSpace X ⊥) := by
  have hperm : @Equiv.Perm.instTopologicalSpace X ⊥ =
      TopologicalSpace.generateFrom
        {V : Set (Equiv.Perm X) | ∃ x y : X, V = {σ : Equiv.Perm X | σ x = y}} :=
    @Equiv.Perm.instTopologicalSpace_eq_generateFrom X ⊥ (discreteTopology_bot X)
  rw [hperm, induced_generateFrom_eq, pointwiseTopology_def]
  congr 1
  ext U
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨{σ : Equiv.Perm X | σ x = y}, ⟨x, y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨x, y, rfl⟩

/-- Equipped with `Homeomorph.pointwiseTopology X`, the homeomorphism group `X ≃ₜ X` is a
topological group. -/
theorem isTopologicalGroup_pointwiseTopology (X : Type u) [TopologicalSpace X] :
    @IsTopologicalGroup (X ≃ₜ X) (Homeomorph.pointwiseTopology X) _ := by
  rw [pointwiseTopology_eq_induced X]
  let _ : TopologicalSpace (Equiv.Perm X) := @Equiv.Perm.instTopologicalSpace X ⊥
  have _ : IsTopologicalGroup (Equiv.Perm X) :=
    @Equiv.Perm.instIsTopologicalGroup X ⊥ (discreteTopology_bot X)
  exact isTopologicalGroup_induced (toPermHom X)

/-- When `X` is countable, `Homeomorph.pointwiseTopology X` is second-countable. -/
theorem secondCountableTopology_pointwiseTopology (X : Type u) [TopologicalSpace X]
    [Countable X] :
    @SecondCountableTopology (X ≃ₜ X) (Homeomorph.pointwiseTopology X) := by
  rw [pointwiseTopology_def]
  apply TopologicalSpace.SecondCountableTopology.mk'
  have hrange : {U : Set (X ≃ₜ X) | ∃ x y : X, U = {f : X ≃ₜ X | f x = y}} =
      Set.range (fun p : X × X ↦ {f : X ≃ₜ X | f p.1 = p.2}) := by
    ext U
    simp [Prod.exists, eq_comm]
  rw [hrange]
  exact Set.countable_range _

/-- When `X` is countable, `X ≃ₜ X` has at most continuum many closed subsets with respect to
`Homeomorph.pointwiseTopology X`. -/
theorem card_isClosed_pointwiseTopology_le_continuum (X : Type u) [TopologicalSpace X]
    [Countable X] :
    #{C : Set (X ≃ₜ X) | @IsClosed (X ≃ₜ X) (Homeomorph.pointwiseTopology X) C} ≤
      Cardinal.continuum := by
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.pointwiseTopology X
  have _ : SecondCountableTopology (X ≃ₜ X) := secondCountableTopology_pointwiseTopology X
  let B : Set (Set (X ≃ₜ X)) := TopologicalSpace.countableBasis (X ≃ₜ X)
  have hBbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis (X ≃ₜ X)
  have hBcount : B.Countable := TopologicalSpace.countable_countableBasis (X ≃ₜ X)
  let φ : {C : Set (X ≃ₜ X) | IsClosed C} → Set B :=
    fun C ↦ {b : B | (b : Set (X ≃ₜ X)) ⊆ C.1ᶜ}
  have hφ : Function.Injective φ := by
    intro C₁ C₂ hEq
    apply Subtype.ext
    rw [← compl_inj_iff]
    have h₁ : IsOpen C₁.1ᶜ := C₁.2.isOpen_compl
    have h₂ : IsOpen C₂.1ᶜ := C₂.2.isOpen_compl
    ext f
    constructor
    · intro hf
      obtain ⟨b, hbB, hfb, hbsub⟩ := hBbasis.isOpen_iff.mp h₁ f hf
      have hmem : (⟨b, hbB⟩ : B) ∈ φ C₁ := hbsub
      rw [hEq] at hmem
      exact hmem hfb
    · intro hf
      obtain ⟨b, hbB, hfb, hbsub⟩ := hBbasis.isOpen_iff.mp h₂ f hf
      have hmem : (⟨b, hbB⟩ : B) ∈ φ C₂ := hbsub
      rw [← hEq] at hmem
      exact hmem hfb
  have hcardB : #B ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hBcount
  calc
    #{C : Set (X ≃ₜ X) | IsClosed C} ≤ #(Set B) := Cardinal.mk_le_of_injective hφ
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hcardB
    _ = Cardinal.continuum := rfl

/-- If the permutation image `(Homeomorph.toPermHom X).range` of `X ≃ₜ X` on an infinite space `X`
is highly transitive, then `X ≃ₜ X` has exactly `#X` open maximal subgroups with respect to
`Homeomorph.pointwiseTopology X`. -/
theorem card_open_maximalSubgroups_pointwiseTopology {X : Type u} [TopologicalSpace X]
    [Infinite X] (hG : Equiv.Perm.IsHighlyTransitive (Homeomorph.toPermHom X).range) :
    #{M : Subgroup (X ≃ₜ X) |
      IsCoatom M ∧ @IsOpen (X ≃ₜ X) (Homeomorph.pointwiseTopology X) (M : Set (X ≃ₜ X))} = #X := by
  let G : Subgroup (Equiv.Perm X) := (Homeomorph.toPermHom X).range
  let τPerm : TopologicalSpace (Equiv.Perm X) := @Equiv.Perm.instTopologicalSpace X ⊥
  let τG : TopologicalSpace G := @instTopologicalSpaceSubtype (Equiv.Perm X) (· ∈ G) τPerm
  let e : (X ≃ₜ X) ≃* G := MonoidHom.ofInjective toPermHom_injective
  let oIso : Subgroup (X ≃ₜ X) ≃o Subgroup G := MulEquiv.mapSubgroup e
  have htop_eq : Homeomorph.pointwiseTopology X = @TopologicalSpace.induced (X ≃ₜ X) G e τG := by
    rw [pointwiseTopology_eq_induced X]
    change @TopologicalSpace.induced (X ≃ₜ X) (Equiv.Perm X) (toPermHom X) τPerm =
      @TopologicalSpace.induced (X ≃ₜ X) G e (@TopologicalSpace.induced G (Equiv.Perm X)
        Subtype.val τPerm)
    rw [induced_compose]
    rfl
  have hopen_iff : ∀ M : Subgroup (X ≃ₜ X),
      @IsOpen (X ≃ₜ X) (Homeomorph.pointwiseTopology X) (M : Set (X ≃ₜ X)) ↔
        @IsOpen G τG ((oIso M : Subgroup G) : Set G) := by
    intro M
    have hpre : e ⁻¹' ((oIso M : Subgroup G) : Set G) = (M : Set (X ≃ₜ X)) := by
      ext f
      change (e f : G) ∈ Subgroup.map e.toMonoidHom M ↔ f ∈ M
      simp [e.injective.eq_iff]
    rw [htop_eq, isOpen_induced_iff]
    constructor
    · rintro ⟨U, hU, hUM⟩
      convert hU using 1
      apply e.surjective.preimage_injective
      rw [hpre, hUM]
    · intro hU
      exact ⟨((oIso M : Subgroup G) : Set G), hU, hpre⟩
  let equivSub : {M : Subgroup (X ≃ₜ X) |
      IsCoatom M ∧ @IsOpen (X ≃ₜ X) (Homeomorph.pointwiseTopology X) (M : Set (X ≃ₜ X))} ≃
      {N : Subgroup G | IsCoatom N ∧ @IsOpen G τG (N : Set G)} :=
    { toFun := fun M ↦ ⟨oIso M.1, (oIso.isCoatom_iff M.1).mpr M.2.1, (hopen_iff M.1).mp M.2.2⟩
      invFun := fun N ↦ ⟨oIso.symm N.1, (oIso.symm.isCoatom_iff N.1).mpr N.2.1,
        (hopen_iff (oIso.symm N.1)).mpr (by simpa using N.2.2)⟩
      left_inv := fun M ↦ Subtype.ext (oIso.symm_apply_apply M.1)
      right_inv := fun N ↦ Subtype.ext (oIso.apply_symm_apply N.1) }
  rw [Cardinal.mk_congr equivSub]
  exact @Equiv.Perm.card_open_maximalSubgroups_eq_of_isHighlyTransitive X ⊥
    (discreteTopology_bot X) _ G hG

/-- If the permutation image `(Homeomorph.toPermHom X).range` of `X ≃ₜ X` on a nontrivial space `X`
is `2`-transitive, then the point stabilizer of every `x : X` in `X ≃ₜ X` is a maximal subgroup. -/
theorem isCoatom_stabilizer_of_isNTransitive_two {X : Type u} [TopologicalSpace X]
    [Nontrivial X] (hG : Equiv.Perm.IsNTransitive (Homeomorph.toPermHom X).range 2) (x : X) :
    IsCoatom (MulAction.stabilizer (X ≃ₜ X) x) := by
  let G : Subgroup (Equiv.Perm X) := (Homeomorph.toPermHom X).range
  let e : (X ≃ₜ X) ≃* G := MonoidHom.ofInjective toPermHom_injective
  let oIso : Subgroup (X ≃ₜ X) ≃o Subgroup G := MulEquiv.mapSubgroup e
  have hstab : oIso (MulAction.stabilizer (X ≃ₜ X) x) = MulAction.stabilizer G x := by
    ext g
    obtain ⟨f, rfl⟩ := e.surjective g
    change e f ∈ Subgroup.map e.toMonoidHom (MulAction.stabilizer (X ≃ₜ X) x) ↔
      e f ∈ MulAction.stabilizer G x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, e.injective.eq_iff, exists_eq_right,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← oIso.isCoatom_iff, hstab]
  exact Equiv.Perm.isCoatom_stabilizer_of_isNTransitive_two G hG x

end Homeomorph
