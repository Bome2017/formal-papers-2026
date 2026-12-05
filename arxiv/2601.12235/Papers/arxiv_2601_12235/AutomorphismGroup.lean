module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2601_12235.HyperovalPartition
public import Papers.arxiv_2601_12235.OctonionGroupOrder
public import Papers.arxiv_2601_12235.OctonionIdempotents
public import Papers.arxiv_2601_12235.OctonionUnitaryBridge
public import Papers.arxiv_2601_12235.Preliminaries
public import Papers.arxiv_2601_12235.SwitchedGraph
public import Papers.arxiv_2601_12235.SwitchedGraphSRG
public import Papers.arxiv_2601_12235.UnitarySpace
public import Papers.arxiv_2601_12235.UnitarySymplecticGraph

import Papers.arxiv_2601_12235.G2TwoGraph
import Papers.arxiv_2601_12235.OctonionAutomorphisms

/-!
# Automorphism group `Aut Γ' ≃ G₂(2)`, rank-3 action, and end-to-end verification

Formalizes Lemma 4.4 (`lem:4.4`, `G2_2_graph_Construction.tex`, lines 183–188), the switching-class
link from Section 2/4, the degree-36 rank-3 permutation representation from Section 3 (lines
115–119), and a concrete non-vacuity witness on `(Fin 3 → F4, stdHermForm)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `unitarySymplecticGraph_isSeidelSwitchingEquiv_switchedGraph`,
  `unitarySymplecticGraph_toTwoGraph_eq_switchedGraph`,
  `isRegularTwoGraph_switchedGraph`: `Γ` and `Γ'` lie in the same regular two-graph switching class.
- `switchedGraph_compl_autMulEquiv`, `switchedGraph_autMulEquiv`: group isomorphisms
  `SimpleGraph.Aut (switchedGraph h H₀)ᶜ ≃* RingAut (TauCeti.Octonion (ZMod 2))` and
  `SimpleGraph.Aut (switchedGraph h H₀) ≃* RingAut (TauCeti.Octonion (ZMod 2))` (`lem:4.4`).
- `natCard_switchedGraph_aut`, `natCard_switchedGraph_compl_aut`: exact group order `12096`.
- `switchedGraph_aut_transitive`, `switchedGraph_compl_aut_rank_three`: degree-`36` rank-`3`
  permutation action on `UnitaryVertex h`.
- `std_construction_nonvacuity_witness`: concrete joint instantiation of every Section 4 theorem
  on `(Fin 3 → F4, stdHermForm)` with the standard hyperoval partition.
-/

public section

namespace Papers.arxiv_2601_12235

open SimpleGraph
open scoped LinearAlgebra.Projectivization

/-! ### 1. Seidel switching equivalence and regular two-graph bridge -/

section SwitchingBridge

variable {V : Type*} [AddCommGroup V] [Module F4 V]

/-- `unitarySymplecticGraph h` and `switchedGraph h H₀` lie in the same Seidel switching class. -/
theorem unitarySymplecticGraph_isSeidelSwitchingEquiv_switchedGraph
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    (unitarySymplecticGraph h).IsSeidelSwitchingEquiv (switchedGraph h H₀) :=
  ⟨partW h H₀, switchedGraph_def h H₀⟩

variable [FiniteDimensional F4 V]

/-- `unitarySymplecticGraph h` and `switchedGraph h H₀` induce the same associated two-graph. -/
theorem unitarySymplecticGraph_toTwoGraph_eq_switchedGraph
    (h : V →ₛₗ[σF4] V →ₗ[F4] F4) (H₀ : Set (ℙ F4 V)) :
    (unitarySymplecticGraph h).toTwoGraph = (switchedGraph h H₀).toTwoGraph :=
  (toTwoGraph_eq_iff_isSeidelSwitchingEquiv_paper _ _).mpr
    (unitarySymplecticGraph_isSeidelSwitchingEquiv_switchedGraph h H₀)

/-- The two-graph associated with `unitarySymplecticGraph h` is regular (`2-(36, 3, 18)`). -/
theorem isRegularTwoGraph_unitarySymplecticGraph {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3) :
    IsRegularTwoGraph (unitarySymplecticGraph h).toTwoGraph :=
  isRegularTwoGraph_of_isProperSRGWith
    (isProperSRGWith_unitarySymplecticGraph hh hnd hdim) (by decide) (by decide)

/-- The two-graph associated with `switchedGraph h H₀` is regular (`2-(36, 3, 18)`). -/
theorem isRegularTwoGraph_switchedGraph {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    IsRegularTwoGraph (switchedGraph h H₀).toTwoGraph :=
  isRegularTwoGraph_of_isProperSRGWith
    (isProperSRGWith_switchedGraph hh hnd hdim hp) (by decide) (by decide)

end SwitchingBridge

/-! ### 2. Group isomorphism `SimpleGraph.Aut (switchedGraph h H₀) ≃* G₂(2)` -/

section AutomorphismIso

private def complAutMulEquiv {α : Type*} (G : SimpleGraph α) :
    SimpleGraph.Aut G ≃* SimpleGraph.Aut Gᶜ where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [RelIso.coe_fn_toEquiv, SimpleGraph.compl_adj,
          φ.injective.ne_iff, φ.map_rel_iff] }
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · have hne : ψ a ≠ ψ b := ψ.injective.ne hab
          have hc := ψ.map_rel_iff (a := a) (b := b)
          simp only [SimpleGraph.compl_adj, hab, hne, ne_eq, not_false_eq_true, true_and] at hc
          exact not_iff_not.mp hc }
  left_inv φ := RelIso.ext fun _ ↦ rfl
  right_inv ψ := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

private lemma complAutMulEquiv_symm_apply {α : Type*} (G : SimpleGraph α)
    (ψ : SimpleGraph.Aut Gᶜ) (x : α) :
    ((complAutMulEquiv G).symm ψ) x = ψ x :=
  rfl

private def isoAutCongr {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    SimpleGraph.Aut G ≃* SimpleGraph.Aut H where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := RelIso.ext fun x ↦ by simp
  right_inv ψ := RelIso.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := RelIso.ext fun y ↦ by simp

private lemma isoAutCongr_apply {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (φ : SimpleGraph.Aut G) (y : β) :
    isoAutCongr e φ y = e (φ (e.symm y)) :=
  rfl

variable {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]

/-- Group isomorphism between the automorphism group of the complementary graph
`(switchedGraph h H₀)ᶜ` and the split-octonion Chevalley group
`G₂(2) = RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def switchedGraph_compl_autMulEquiv {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    SimpleGraph.Aut (switchedGraph h H₀)ᶜ ≃* RingAut (TauCeti.Octonion (ZMod 2)) :=
  (isoAutCongr (switchedGraphComplIsoG2 hh hnd hdim hp)).trans ringAutMulEquivGraphAut.symm

/-- Explicit vertex action of the inverse map `(switchedGraph_compl_autMulEquiv ...).symm`:
an octonion automorphism `g` acts by conjugating along `switchedGraphComplIsoG2`. -/
@[simp]
theorem switchedGraph_compl_autMulEquiv_symm_apply {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    (g : RingAut (TauCeti.Octonion (ZMod 2))) (x : UnitaryVertex h) :
    ((switchedGraph_compl_autMulEquiv hh hnd hdim hp).symm g) x =
      (switchedGraphComplIsoG2 hh hnd hdim hp).symm
        (g • switchedGraphComplIsoG2 hh hnd hdim hp x) := by
  have hsymm : (switchedGraph_compl_autMulEquiv hh hnd hdim hp).symm g =
      (isoAutCongr (switchedGraphComplIsoG2 hh hnd hdim hp)).symm
        (ringAutMulEquivGraphAut g) := by
    rw [MulEquiv.symm_apply_eq]
    dsimp only [switchedGraph_compl_autMulEquiv]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  rw [hsymm]
  simp only [isoAutCongr, MulEquiv.symm_mk, Equiv.coe_fn_symm_mk, MulEquiv.coe_mk,
    RelIso.trans_apply, ringAutMulEquivGraphAut_apply, ringAutToGraphAut_apply]

/-- Group isomorphism between `SimpleGraph.Aut (switchedGraph h H₀)` and the split-octonion
Chevalley group `G₂(2) = RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def switchedGraph_autMulEquiv {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    SimpleGraph.Aut (switchedGraph h H₀) ≃* RingAut (TauCeti.Octonion (ZMod 2)) :=
  (complAutMulEquiv (switchedGraph h H₀)).trans (switchedGraph_compl_autMulEquiv hh hnd hdim hp)

/-- Explicit vertex action of `(switchedGraph_autMulEquiv ...).symm`: an octonion
automorphism `g` acts on `switchedGraph h H₀` by conjugating along `switchedGraphComplIsoG2`. -/
@[simp]
theorem switchedGraph_autMulEquiv_symm_apply {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    (g : RingAut (TauCeti.Octonion (ZMod 2))) (x : UnitaryVertex h) :
    ((switchedGraph_autMulEquiv hh hnd hdim hp).symm g) x =
      (switchedGraphComplIsoG2 hh hnd hdim hp).symm
        (g • switchedGraphComplIsoG2 hh hnd hdim hp x) := by
  have hsymm : (switchedGraph_autMulEquiv hh hnd hdim hp).symm g =
      (complAutMulEquiv (switchedGraph h H₀)).symm
        ((switchedGraph_compl_autMulEquiv hh hnd hdim hp).symm g) := by
    rw [MulEquiv.symm_apply_eq]
    dsimp only [switchedGraph_autMulEquiv]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [hsymm, complAutMulEquiv_symm_apply, switchedGraph_compl_autMulEquiv_symm_apply]

/-- Exact order of `SimpleGraph.Aut (switchedGraph h H₀)`: `|Aut Γ'| = 12096 = |G₂(2)|`. -/
theorem natCard_switchedGraph_aut {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    Nat.card (SimpleGraph.Aut (switchedGraph h H₀)) = 12096 := by
  rw [Nat.card_congr (switchedGraph_autMulEquiv hh hnd hdim hp).toEquiv,
    natCard_ringAut_octonion]

/-- Exact order of `SimpleGraph.Aut (switchedGraph h H₀)ᶜ`: `12096`. -/
theorem natCard_switchedGraph_compl_aut {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    Nat.card (SimpleGraph.Aut (switchedGraph h H₀)ᶜ) = 12096 := by
  rw [Nat.card_congr (switchedGraph_compl_autMulEquiv hh hnd hdim hp).toEquiv,
    natCard_ringAut_octonion]

end AutomorphismIso

/-! ### 3. Degree-36 rank-3 permutation action on `UnitaryVertex h` -/

section RankThreeAction

variable {V : Type*} [AddCommGroup V] [Module F4 V] [FiniteDimensional F4 V]

/-- `SimpleGraph.Aut (switchedGraph h H₀)` acts transitively on the `36` vertices of
`UnitaryVertex h`. -/
theorem switchedGraph_aut_transitive {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    (u v : UnitaryVertex h) :
    ∃ φ : SimpleGraph.Aut (switchedGraph h H₀), φ u = v := by
  let e := switchedGraphComplIsoG2 hh hnd hdim hp
  obtain ⟨g, hg⟩ := ringAut_transitive_idempotentPair (e u) (e v)
  refine ⟨(switchedGraph_autMulEquiv hh hnd hdim hp).symm g, ?_⟩
  rw [switchedGraph_autMulEquiv_symm_apply]
  exact e.symm_apply_eq.mpr hg

/-- `SimpleGraph.Aut (switchedGraph h H₀)` acts with rank `3` on the complementary graph
`(switchedGraph h H₀)ᶜ` over `36` vertices: the vertex stabilizer of any `u₀ : UnitaryVertex h`
acts transitively on the `14` neighbors of `u₀` and transitively on the `21` distinct
non-neighbors of `u₀`. -/
theorem switchedGraph_compl_aut_rank_three {h : V →ₛₗ[σF4] V →ₗ[F4] F4}
    (hh : h.IsSymm) (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁)
    (u₀ : UnitaryVertex h) :
    (∀ u v : UnitaryVertex h, (switchedGraph h H₀)ᶜ.Adj u₀ u →
      (switchedGraph h H₀)ᶜ.Adj u₀ v →
      ∃ φ : SimpleGraph.Aut (switchedGraph h H₀)ᶜ, φ u₀ = u₀ ∧ φ u = v) ∧
    (∀ u v : UnitaryVertex h, u ≠ u₀ → ¬(switchedGraph h H₀)ᶜ.Adj u₀ u →
      v ≠ u₀ → ¬(switchedGraph h H₀)ᶜ.Adj u₀ v →
      ∃ φ : SimpleGraph.Aut (switchedGraph h H₀)ᶜ, φ u₀ = u₀ ∧ φ u = v) := by
  let e := switchedGraphComplIsoG2 hh hnd hdim hp
  obtain ⟨k, hk⟩ := ringAut_transitive_idempotentPair (e u₀) baseIdempPair
  have transport : ∀ {p q : IdempotentPair},
      (∃ g : RingAut (TauCeti.Octonion (ZMod 2)), g • baseIdempPair = baseIdempPair ∧ g • p = q) →
      ∀ u v : UnitaryVertex h, k • e u = p → k • e v = q →
      ∃ φ : SimpleGraph.Aut (switchedGraph h H₀)ᶜ, φ u₀ = u₀ ∧ φ u = v := by
    rintro p q ⟨g, hgb, hgpq⟩ u v hu hv
    refine ⟨(switchedGraph_compl_autMulEquiv hh hnd hdim hp).symm (k⁻¹ * g * k), ?_, ?_⟩
    · rw [switchedGraph_compl_autMulEquiv_symm_apply]
      apply e.symm_apply_eq.mpr
      calc (k⁻¹ * g * k) • e u₀ = k⁻¹ • (g • (k • e u₀)) := by simp [mul_smul]
        _ = k⁻¹ • baseIdempPair := by rw [hk, hgb]
        _ = e u₀ := (inv_smul_eq_iff).mpr hk.symm
    · rw [switchedGraph_compl_autMulEquiv_symm_apply]
      apply e.symm_apply_eq.mpr
      calc (k⁻¹ * g * k) • e u = k⁻¹ • (g • (k • e u)) := by simp [mul_smul]
        _ = k⁻¹ • q := by rw [hu, hgpq]
        _ = e v := (inv_smul_eq_iff).mpr hv.symm
  have hk_adj : ∀ x, (switchedGraph h H₀)ᶜ.Adj u₀ x →
      g2TwoGraph.Adj baseIdempPair (k • e x) := fun x hx ↦ by
    rw [← hk, ← ringAutToGraphAut_apply k, ← ringAutToGraphAut_apply k,
      (ringAutToGraphAut k).map_rel_iff]
    exact e.map_rel_iff.mpr hx
  constructor
  · intro u v hu hv
    exact transport (ringAut_rank_three.1 (k • e u) (k • e v) (hk_adj u hu) (hk_adj v hv))
      u v rfl rfl
  · intro u v hu hnuhv hv hnv
    have hne : ∀ x, x ≠ u₀ → k • e x ≠ baseIdempPair := fun x hx heq ↦ hx <| e.injective <| by
      simpa [← hk] using smul_left_cancel k (heq.trans hk.symm)
    have hnadj : ∀ x, ¬(switchedGraph h H₀)ᶜ.Adj u₀ x →
        ¬g2TwoGraph.Adj baseIdempPair (k • e x) := fun x hx hadj ↦ hx <| by
      rw [← hk, ← ringAutToGraphAut_apply k, ← ringAutToGraphAut_apply k,
        (ringAutToGraphAut k).map_rel_iff] at hadj
      exact e.map_rel_iff.mp hadj
    exact transport (ringAut_rank_three.2 (k • e u) (k • e v)
      (hne u hu) (hnadj u hnuhv) (hne v hv) (hnadj v hnv)) u v rfl rfl

end RankThreeAction

/-! ### 4. Joint non-vacuity witness on `(Fin 3 → F4, stdHermForm)` -/

section ConcreteWitness

/-- Joint non-vacuity and full-construction witness on the concrete `3`-dimensional
`F4`-Hermitian space `(Fin 3 → F4, stdHermForm)` with the explicit hyperoval partition:
simultaneously verifies the `6`-dimensional binary alternating space `(altFormZ2)`, `36` unit-norm
vertices, `18 + 18` partition, `srg(36, 15, 6, 6)` for `Γ`, `21`-regularity and
`srg(36, 21, 12, 12)` for `Γ'`, switching equivalence, `|Aut Γ'| = 12096`, and
`srg(36, 14, 4, 6)` with the three-type edge characterization and explicit isomorphism
`Γ'ᶜ ≃g g2TwoGraph` for the complement `Γ'ᶜ`. -/
theorem std_construction_nonvacuity_witness :
    Module.finrank (ZMod 2) (RestrictScalars (ZMod 2) F4 (Fin 3 → F4)) = 6 ∧
    (altFormZ2 stdHermForm isSymm_stdHermForm).IsAlt ∧
    (altFormZ2 stdHermForm isSymm_stdHermForm).Nondegenerate ∧
    Fintype.card (UnitaryVertex stdHermForm) = 36 ∧
    IsNonIsoHyperovalPartition stdHermForm (stdT₀ ∪ stdT 1)
      (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) ∧
    IsProperSRGWith (unitarySymplecticGraph stdHermForm) 36 15 6 6 ∧
    (unitarySymplecticGraph stdHermForm).IsSeidelSwitchingEquiv
      (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)) ∧
    (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)).IsRegularOfDegree 21 ∧
    IsProperSRGWith (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)) 36 21 12 12 ∧
    Nonempty (SimpleGraph.Aut (switchedGraph stdHermForm (stdT₀ ∪ stdT 1)) ≃*
      RingAut (TauCeti.Octonion (ZMod 2))) ∧
    Nat.card (SimpleGraph.Aut (switchedGraph stdHermForm (stdT₀ ∪ stdT 1))) = 12096 ∧
    IsProperSRGWith (switchedGraph stdHermForm (stdT₀ ∪ stdT 1))ᶜ 36 14 4 6 ∧
    Nonempty ((switchedGraph stdHermForm (stdT₀ ∪ stdT 1))ᶜ ≃g g2TwoGraph) := by
  have hdim : Module.finrank F4 (Fin 3 → F4) = 3 := by simp
  have hp : IsNonIsoHyperovalPartition stdHermForm (stdT₀ ∪ stdT 1)
      (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) :=
    isNonIsoHyperovalPartition_std
  refine ⟨finrank_ZMod2_restrictScalars hdim,
    altFormZ2_isAlt isSymm_stdHermForm,
    altFormZ2_nondegenerate isSymm_stdHermForm nondegenerate_stdHermForm,
    card_unitaryVertex isSymm_stdHermForm nondegenerate_stdHermForm hdim,
    hp,
    isProperSRGWith_unitarySymplecticGraph isSymm_stdHermForm nondegenerate_stdHermForm hdim,
    unitarySymplecticGraph_isSeidelSwitchingEquiv_switchedGraph stdHermForm (stdT₀ ∪ stdT 1),
    isRegularOfDegree_switchedGraph isSymm_stdHermForm nondegenerate_stdHermForm hdim hp,
    isProperSRGWith_switchedGraph isSymm_stdHermForm nondegenerate_stdHermForm hdim hp,
    ⟨switchedGraph_autMulEquiv isSymm_stdHermForm nondegenerate_stdHermForm hdim hp⟩,
    natCard_switchedGraph_aut isSymm_stdHermForm nondegenerate_stdHermForm hdim hp,
    (switchedGraph_compl_thm45 isSymm_stdHermForm nondegenerate_stdHermForm hdim hp).1,
    ⟨switchedGraphComplIsoG2 isSymm_stdHermForm nondegenerate_stdHermForm hdim hp⟩⟩

end ConcreteWitness

end Papers.arxiv_2601_12235
