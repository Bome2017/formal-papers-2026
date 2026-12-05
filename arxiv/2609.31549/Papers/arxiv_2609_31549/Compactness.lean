module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Set-Based Shift-Chains, Carrier Bridges, and Compactness Reduction

This module develops coordinatewise edge orders (`EdgeLe`, `EdgeLt`) and shift-chains
(`IsShiftChain`) on general `Hypergraph V` over an arbitrary linear order `V`, connects them to
`TauCeti.UniformHypergraph` via carrier bridge lemmas, establishes the finite-subset reduction
bridge, and proves the Tychonoff compactness reduction for `k`-colorability (`1 ≤ k`) and
`2`-colorability.

## Main declarations

- **Set-based shift-chains (`SetChain`)**:
  - `Papers.arxiv_2609_31549.SetChain.orderEmb_eq_of_range_eq`: uniqueness of strictly
    increasing enumerations of `r`-element subsets.
  - `Papers.arxiv_2609_31549.SetChain.EdgeLe`,
    `Papers.arxiv_2609_31549.SetChain.EdgeLt`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain`: coordinatewise edge order and shift-chain
    predicate on `Hypergraph V`.
  - `Papers.arxiv_2609_31549.SetChain.isShiftChain_image_orderEmbedding_iff`,
    `Papers.arxiv_2609_31549.SetChain.isShiftChain_image_orderIso_iff`: invariance under
    order embeddings and order isomorphisms.
- **Carrier bridge (`UniformChain`)**:
  - `Papers.arxiv_2609_31549.UniformChain.edgeLe_coe_iff`,
    `Papers.arxiv_2609_31549.UniformChain.edgeLt_coe_iff`,
    `Papers.arxiv_2609_31549.UniformChain.isShiftChain_toHypergraph_iff`: equivalences between
    `UniformChain` and `SetChain` under `toHypergraph`.
- **Finite reduction and compactness (`SetChain`)**:
  - `Papers.arxiv_2609_31549.SetChain.exists_fin_shiftChain_of_finset_subset`,
    `Papers.arxiv_2609_31549.SetChain.exists_nonMono_finset_of_proper`,
    `Papers.arxiv_2609_31549.SetChain.isColorable_of_forall_fin`,
    `Papers.arxiv_2609_31549.SetChain.isTwoColorable_of_forall_fin`.

## Source correspondence

Coverage of `main.tex`:
- Edge order `≤_E`, `<_E`, and shift-chains on ordered vertex sets:
  `Papers.arxiv_2609_31549.SetChain.EdgeLe`,
  `Papers.arxiv_2609_31549.SetChain.EdgeLt`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain`.
- Bridge between `TauCeti.UniformHypergraph` and `Hypergraph` shift-chains and finite reduction
  via Tychonoff compactness:
  `Papers.arxiv_2609_31549.UniformChain.isShiftChain_toHypergraph_iff`,
  `Papers.arxiv_2609_31549.SetChain.exists_fin_shiftChain_of_finset_subset`,
  `Papers.arxiv_2609_31549.SetChain.isColorable_of_forall_fin`,
  `Papers.arxiv_2609_31549.SetChain.isTwoColorable_of_forall_fin`.

## Formalization Notes

None.
-/

public section

open scoped Finset Function

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)

/-! ### Set-based edge order and shift-chains on `Hypergraph V` -/

namespace SetChain

section SetShiftChain

variable {V W : Type*} [LinearOrder V]

/-- Every `r`-element subset of a linear order `V` has a unique strictly increasing
enumeration. -/
theorem orderEmb_eq_of_range_eq {r : ℕ} {u₁ u₂ : Fin r ↪o V}
    (h : Set.range u₁ = Set.range u₂) : u₁ = u₂ := by
  let s : Finset V := Finset.univ.map u₁.toEmbedding
  have hs : #s = r := by simp [s]
  have hu₁ : u₁ = s.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique' hs fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hu₂ : u₂ = s.orderEmbOfFin hs := Finset.orderEmbOfFin_unique' hs fun i ↦ by
    obtain ⟨j, hj⟩ := (Set.ext_iff.mp h (u₂ i)).mpr (Set.mem_range_self i)
    exact hj ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j)
  exact hu₁.trans hu₂.symm

/-- Coordinatewise partial order `e ≤_E f` on `r`-element subsets of a linear order `V`. -/
def EdgeLe (r : ℕ) (e f : Set V) : Prop :=
  ∃ (u v : Fin r ↪o V), Set.range u = e ∧ Set.range v = f ∧ ∀ i : Fin r, u i ≤ v i

/-- Strict coordinatewise order `e <_E f` on `r`-element subsets of `V`. -/
def EdgeLt (r : ℕ) (e f : Set V) : Prop := EdgeLe r e f ∧ e ≠ f

lemma edgeLe_def (r : ℕ) (e f : Set V) :
    EdgeLe r e f ↔
      ∃ (u v : Fin r ↪o V), Set.range u = e ∧ Set.range v = f ∧ ∀ i : Fin r, u i ≤ v i := Iff.rfl

@[grind =]
theorem edgeLe_iff {r : ℕ} {e f : Set V} :
    EdgeLe r e f ↔
      ∃ (u v : Fin r ↪o V), Set.range u = e ∧ Set.range v = f ∧ ∀ i : Fin r, u i ≤ v i := Iff.rfl

lemma edgeLt_def (r : ℕ) (e f : Set V) : EdgeLt r e f ↔ EdgeLe r e f ∧ e ≠ f := Iff.rfl

@[grind =]
theorem edgeLt_iff {r : ℕ} {e f : Set V} : EdgeLt r e f ↔ EdgeLe r e f ∧ e ≠ f := Iff.rfl

/-- Reflexivity of `SetChain.EdgeLe r` on any finite subset `e` of cardinality `r`. -/
theorem EdgeLe.refl_of_finite_ncard {r : ℕ} {e : Set V} (hfin : e.Finite) (hcard : e.ncard = r) :
    EdgeLe r e e := by
  have hs : #hfin.toFinset = r := by rw [← Set.ncard_eq_toFinset_card e hfin, hcard]
  refine ⟨hfin.toFinset.orderEmbOfFin hs, hfin.toFinset.orderEmbOfFin hs, ?_, ?_, fun _ ↦ le_rfl⟩
  all_goals rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]

/-- Antisymmetry of `SetChain.EdgeLe`. -/
theorem EdgeLe.antisymm {r : ℕ} {e f : Set V} (hef : EdgeLe r e f) (hfe : EdgeLe r f e) :
    e = f := by
  obtain ⟨u₁, v₁, rfl, hvf, h1⟩ := hef
  obtain ⟨v₂, u₂, hvf₂, hu₂, h2⟩ := hfe
  obtain rfl : v₁ = v₂ := orderEmb_eq_of_range_eq (hvf.trans hvf₂.symm)
  obtain rfl : u₁ = u₂ := orderEmb_eq_of_range_eq hu₂.symm
  have huv : (u₁ : Fin r → V) = v₁ := funext fun i ↦ le_antisymm (h1 i) (h2 i)
  rw [huv, hvf]

/-- Transitivity of `SetChain.EdgeLe`. -/
theorem EdgeLe.trans {r : ℕ} {e f g : Set V} (hef : EdgeLe r e f) (hfg : EdgeLe r f g) :
    EdgeLe r e g := by
  obtain ⟨u₁, v₁, rfl, hvf, h1⟩ := hef
  obtain ⟨v₂, w₂, hvf₂, rfl, h2⟩ := hfg
  obtain rfl : v₁ = v₂ := orderEmb_eq_of_range_eq (hvf.trans hvf₂.symm)
  exact ⟨u₁, w₂, rfl, rfl, fun i ↦ (h1 i).trans (h2 i)⟩

/-- Strict-order image equivalence for `SetChain.EdgeLe`. -/
@[simp]
theorem edgeLe_image_orderEmbedding_iff [LinearOrder W] (φ : V ↪o W) {r : ℕ} {e f : Set V} :
    EdgeLe r (φ '' e) (φ '' f) ↔ EdgeLe r e f := by
  classical
  constructor
  · rintro ⟨u', v', hu', hv', hle'⟩
    have hu_mem : ∀ i : Fin r, ∃ x ∈ e, φ x = u' i := fun i ↦
      (Set.mem_image _ _ _).mp (hu' ▸ Set.mem_range_self i)
    have hv_mem : ∀ i : Fin r, ∃ x ∈ f, φ x = v' i := fun i ↦
      (Set.mem_image _ _ _).mp (hv' ▸ Set.mem_range_self i)
    let u : Fin r ↪o V := OrderEmbedding.ofMapLEIff (fun i ↦ (hu_mem i).choose) fun i j ↦ by
      rw [← φ.le_iff_le, (hu_mem i).choose_spec.2, (hu_mem j).choose_spec.2, u'.le_iff_le]
    let v : Fin r ↪o V := OrderEmbedding.ofMapLEIff (fun i ↦ (hv_mem i).choose) fun i j ↦ by
      rw [← φ.le_iff_le, (hv_mem i).choose_spec.2, (hv_mem j).choose_spec.2, v'.le_iff_le]
    have hu_eq : Set.range u = e := Set.Subset.antisymm
      (by rintro _ ⟨i, rfl⟩; exact (hu_mem i).choose_spec.1) fun x hx ↦ by
        obtain ⟨i, hi⟩ := hu' ▸ Set.mem_image_of_mem φ hx
        exact ⟨i, φ.injective ((hu_mem i).choose_spec.2.trans hi)⟩
    have hv_eq : Set.range v = f := Set.Subset.antisymm
      (by rintro _ ⟨i, rfl⟩; exact (hv_mem i).choose_spec.1) fun x hx ↦ by
        obtain ⟨i, hi⟩ := hv' ▸ Set.mem_image_of_mem φ hx
        exact ⟨i, φ.injective ((hv_mem i).choose_spec.2.trans hi)⟩
    refine ⟨u, v, hu_eq, hv_eq, fun i ↦ φ.le_iff_le.mp ?_⟩
    change φ (hu_mem i).choose ≤ φ (hv_mem i).choose
    rw [(hu_mem i).choose_spec.2, (hv_mem i).choose_spec.2]
    exact hle' i
  · rintro ⟨u, v, rfl, rfl, hle⟩
    refine ⟨u.trans φ, v.trans φ, ?_, ?_, fun i ↦ φ.le_iff_le.mpr (hle i)⟩ <;> ext w <;>
      simp [Set.mem_range]

/-- A hypergraph `H` over a linear order `V` is an *`r`-shift-chain* if `H` is `r`-uniform and
every pair of hyperedges in `E(H)` is comparable under `SetChain.EdgeLe r`. -/
def IsShiftChain (H : Hypergraph V) (r : ℕ) : Prop :=
  H.IsUniform r ∧ ∀ e ∈ E(H), ∀ f ∈ E(H), EdgeLe r e f ∨ EdgeLe r f e

lemma isShiftChain_def (H : Hypergraph V) (r : ℕ) :
    IsShiftChain H r ↔ H.IsUniform r ∧ ∀ e ∈ E(H), ∀ f ∈ E(H), EdgeLe r e f ∨ EdgeLe r f e :=
  Iff.rfl

@[grind =]
theorem isShiftChain_iff {H : Hypergraph V} {r : ℕ} :
    IsShiftChain H r ↔ H.IsUniform r ∧ ∀ e ∈ E(H), ∀ f ∈ E(H), EdgeLe r e f ∨ EdgeLe r f e :=
  Iff.rfl

/-- Every `r`-shift-chain is `r`-uniform. -/
theorem IsShiftChain.isUniform {H : Hypergraph V} {r : ℕ} (hH : IsShiftChain H r) :
    H.IsUniform r := hH.1

/-- Totality of `SetChain.EdgeLe r` on the hyperedges of an `r`-shift-chain. -/
theorem IsShiftChain.edgeLe_or_edgeLe {H : Hypergraph V} {r : ℕ} (hH : IsShiftChain H r)
    {e : Set V} (he : e ∈ E(H)) {f : Set V} (hf : f ∈ E(H)) :
    EdgeLe r e f ∨ EdgeLe r f e := hH.2 e he f hf

/-- Subhypergraph closure of `SetChain.IsShiftChain`. -/
theorem IsShiftChain.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {r : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (h₂ : IsShiftChain H₂ r) : IsShiftChain H₁ r :=
  ⟨fun e he ↦ h₂.1 e (hsub.2 he), fun e he f hf ↦ h₂.2 e (hsub.2 he) f (hsub.2 hf)⟩

/-- Edge-induced subhypergraphs preserve `SetChain.IsShiftChain`. -/
theorem IsShiftChain.edgeInduce {H : Hypergraph V} {r : ℕ} (hH : IsShiftChain H r)
    (F : Set (Set V)) : IsShiftChain (H.edgeInduce F) r :=
  hH.of_isSubhypergraph (H.isSubhypergraph_edgeInduce F)

/-- Order-embedding transport of `SetChain.IsShiftChain`. -/
theorem isShiftChain_image_orderEmbedding_iff [LinearOrder W] (φ : V ↪o W) (H : Hypergraph V)
    (r : ℕ) : IsShiftChain (H.image φ) r ↔ IsShiftChain H r := by
  rw [isShiftChain_def, isShiftChain_def, isUniform_def, isUniform_def]
  refine ⟨fun ⟨hunif, hcomp⟩ ↦ ⟨fun e he ↦ ?_, fun e he f hf ↦ ?_⟩, fun ⟨hunif, hcomp⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hfin, hcard⟩ := hunif (φ '' e) (Set.mem_image_of_mem _ he)
    exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hfin,
      by rwa [Set.ncard_image_of_injective e φ.injective] at hcard⟩
  · exact (hcomp _ (Set.mem_image_of_mem _ he) _ (Set.mem_image_of_mem _ hf)).imp
      (edgeLe_image_orderEmbedding_iff φ).mp (edgeLe_image_orderEmbedding_iff φ).mp
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨(hunif e he).1.image φ,
      by rw [Set.ncard_image_of_injective e φ.injective, (hunif e he).2]⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    exact (hcomp e he f hf).imp (edgeLe_image_orderEmbedding_iff φ).mpr
      (edgeLe_image_orderEmbedding_iff φ).mpr

@[simp]
theorem isShiftChain_image_orderIso_iff [LinearOrder W] (φ : V ≃o W) (H : Hypergraph V)
    (r : ℕ) : IsShiftChain (H.image φ) r ↔ IsShiftChain H r :=
  isShiftChain_image_orderEmbedding_iff φ.toOrderEmbedding H r

end SetShiftChain

end SetChain

/-! ### Carrier bridge between `UniformChain` and `SetChain` -/

namespace UniformChain

section CarrierBridge

variable {V : Type*} [LinearOrder V] {r : ℕ}

@[simp]
theorem edgeLe_coe_iff {e f : Finset V} (he : #e = r) (hf : #f = r) :
    SetChain.EdgeLe r (e : Set V) (f : Set V) ↔ EdgeLe e f he hf := by
  rw [edgeLe_iff]
  constructor
  · rintro ⟨u, v, hu, hv, hle⟩
    obtain rfl : u = e.orderEmbOfFin he :=
      SetChain.orderEmb_eq_of_range_eq (hu.trans (Finset.range_orderEmbOfFin e he).symm)
    obtain rfl : v = f.orderEmbOfFin hf :=
      SetChain.orderEmb_eq_of_range_eq (hv.trans (Finset.range_orderEmbOfFin f hf).symm)
    exact hle
  · exact fun hle ↦ ⟨e.orderEmbOfFin he, f.orderEmbOfFin hf, Finset.range_orderEmbOfFin e he,
      Finset.range_orderEmbOfFin f hf, hle⟩

@[simp]
theorem edgeLt_coe_iff {e f : Finset V} (he : #e = r) (hf : #f = r) :
    SetChain.EdgeLt r (e : Set V) (f : Set V) ↔ EdgeLt e f he hf := by
  rw [SetChain.edgeLt_def, edgeLt_def, edgeLe_coe_iff he hf, ne_eq, ne_eq, Finset.coe_inj]

@[simp]
theorem isShiftChain_toHypergraph_iff {H : UniformHypergraph r V} :
    SetChain.IsShiftChain H.toHypergraph r ↔ IsShiftChain H := by
  rw [SetChain.isShiftChain_def, isShiftChain_def]
  refine ⟨fun ⟨_, h⟩ e he f hf ↦ ?_, fun h ↦ ⟨H.isUniform_toHypergraph, ?_⟩⟩
  · exact (h (e : Set V) (H.coe_mem_toHypergraph_edgeSet.mpr he)
      (f : Set V) (H.coe_mem_toHypergraph_edgeSet.mpr hf)).imp
      (edgeLe_coe_iff (H.edge_card e he) (H.edge_card f hf)).mp
      (edgeLe_coe_iff (H.edge_card f hf) (H.edge_card e he)).mp
  · rw [H.toHypergraph_edgeSet]
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    exact (h e he f hf).imp (edgeLe_coe_iff (H.edge_card e he) (H.edge_card f hf)).mpr
      (edgeLe_coe_iff (H.edge_card f hf) (H.edge_card e he)).mpr

end CarrierBridge

end UniformChain

/-! ### Finite-subset reduction and compactness for shift-chain colorability -/

namespace SetChain

section FiniteReductionAndCompactness

variable {V : Type*} [LinearOrder V]

/-- **Finite-reduction bridge for shift-chains.** Given any finite subset `F ⊆ E(H)` of hyperedges
of an `r`-shift-chain `H : Hypergraph V`, there exist `n : ℕ` (with `r ≤ n` whenever `F` is
nonempty), a finite shift-chain `H₀ : TauCeti.UniformHypergraph r (Fin n)` with `#H₀.edges = #F`,
and an order embedding `φ : Fin n ↪o V` with `Set.range φ = ⋃ e ∈ F, e` such that every `e ∈ F` is
`φ '' a` for some `a ∈ H₀.edges`. -/
theorem exists_fin_shiftChain_of_finset_subset {H : Hypergraph V} {r : ℕ}
    (hH : IsShiftChain H r) {F : Finset (Set V)} (hF : (F : Set (Set V)) ⊆ E(H)) :
    ∃ (n : ℕ) (H₀ : UniformHypergraph r (Fin n)) (φ : Fin n ↪o V),
      (F.Nonempty → r ≤ n) ∧
      Set.range φ = (⋃ e ∈ (F : Set (Set V)), e) ∧
      #H₀.edges = #F ∧
      UniformChain.IsShiftChain H₀ ∧
      ∀ e ∈ F, ∃ a ∈ H₀.edges, φ '' (a : Set (Fin n)) = e := by
  classical
  have hU_fin : (⋃ e ∈ (F : Set (Set V)), e).Finite :=
    F.finite_toSet.biUnion fun e he ↦ hH.1.finite_of_mem (hF he)
  let U : Finset V := hU_fin.toFinset
  let n : ℕ := #U
  let φ : Fin n ↪o V := U.orderEmbOfFin rfl
  have hrange : Set.range φ = (⋃ e ∈ (F : Set (Set V)), e) := by
    rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  let pull : {e // e ∈ F} → Finset (Fin n) := fun e ↦
    Finset.univ.filter fun i : Fin n ↦ φ i ∈ e.1
  have hpull_img : ∀ e : {e // e ∈ F}, φ '' (pull e : Set (Fin n)) = e.1 := fun e ↦ by
    ext v
    simp only [pull, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ ?_⟩
    have hv_union : v ∈ (⋃ x ∈ (F : Set (Set V)), x) :=
      Set.mem_iUnion₂.mpr ⟨e.1, Finset.mem_coe.mpr e.2, hv⟩
    obtain ⟨i, rfl⟩ : v ∈ Set.range φ := hrange.symm ▸ hv_union
    exact ⟨i, hv, rfl⟩
  have hpull_inj : Function.Injective pull := fun e₁ e₂ heq ↦
    Subtype.ext (by rw [← hpull_img e₁, ← hpull_img e₂, heq])
  have hpull_card : ∀ e : {e // e ∈ F}, #(pull e) = r := fun e ↦ by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ φ.injective, hpull_img e]
    exact hH.1.ncard_eq (hF e.2)
  let H₀ : UniformHypergraph r (Fin n) :=
    { edges := F.attach.image pull
      edge_card := fun _ ha ↦ let ⟨e, _, h⟩ := Finset.mem_image.mp ha; h ▸ hpull_card e }
  refine ⟨n, H₀, φ, ?_, hrange, ?_, ?_, ?_⟩
  · rintro ⟨e₀, he₀⟩
    have hsub : e₀ ⊆ (U : Set V) := fun x hx ↦ by
      rw [Set.Finite.coe_toFinset]
      exact Set.mem_iUnion₂.mpr ⟨e₀, Finset.mem_coe.mpr he₀, hx⟩
    calc r = e₀.ncard := (hH.1.ncard_eq (hF he₀)).symm
      _ ≤ (U : Set V).ncard := Set.ncard_le_ncard hsub U.finite_toSet
      _ = n := Set.ncard_coe_finset U
  · rw [Finset.card_image_of_injective _ hpull_inj, Finset.card_attach]
  · rw [UniformChain.isShiftChain_iff]
    intro a ha b hb
    obtain ⟨ea, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨eb, _, rfl⟩ := Finset.mem_image.mp hb
    have hcomp := hH.2 ea.1 (hF ea.2) eb.1 (hF eb.2)
    rw [← hpull_img ea, ← hpull_img eb, edgeLe_image_orderEmbedding_iff φ,
      edgeLe_image_orderEmbedding_iff φ,
      UniformChain.edgeLe_coe_iff (H₀.edge_card _ ha) (H₀.edge_card _ hb),
      UniformChain.edgeLe_coe_iff (H₀.edge_card _ hb) (H₀.edge_card _ ha)] at hcomp
    exact hcomp
  · exact fun e he ↦ ⟨pull ⟨e, he⟩,
      Finset.mem_image_of_mem pull (Finset.mem_attach F ⟨e, he⟩), hpull_img ⟨e, he⟩⟩

/-- Extending a proper coloring `c' : Fin n → C` of `H₀` along `φ : Fin n ↪o V` yields a map
`c : V → C` non-monochromatic on every image edge in `F`. -/
theorem exists_nonMono_finset_of_proper {C : Type*} {n r : ℕ}
    {H₀ : UniformHypergraph r (Fin n)} {φ : Fin n ↪o V} {F : Finset (Set V)}
    (hcov : ∀ e ∈ F, ∃ a ∈ H₀.edges, φ '' (a : Set (Fin n)) = e)
    {c' : Fin n → C} (hc' : H₀.toHypergraph.IsProperColoring c') (c₀ : C) :
    ∃ c : V → C, ∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  classical
  rw [isProperColoring_def] at hc'
  let c : V → C := fun v ↦ if hv : v ∈ Set.range φ then c' hv.choose else c₀
  have hc_apply : ∀ i : Fin n, c (φ i) = c' i := fun i ↦
    let hi : φ i ∈ Set.range φ := Set.mem_range_self i
    (dite_eq_left hi).trans (congrArg c' (φ.injective hi.choose_spec))
  refine ⟨c, fun e he ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hcov e he
  obtain ⟨i, hi, j, hj, hij⟩ :=
    hc' (a : Set (Fin n)) (H₀.coe_mem_toHypergraph_edgeSet.mpr ha)
  exact ⟨φ i, Set.mem_image_of_mem φ hi, φ j, Set.mem_image_of_mem φ hj,
    by rwa [hc_apply, hc_apply]⟩

/-- **Compactness reduction for shift-chain `k`-colorability (`1 ≤ k`).** -/
theorem isColorable_of_forall_fin {r k : ℕ} (hk : 1 ≤ k)
    (hfin : ∀ (n : ℕ), r ≤ n → ∀ H₀ : UniformHypergraph r (Fin n),
      UniformChain.IsShiftChain H₀ → IsColorable H₀.toHypergraph k)
    {H : Hypergraph V} (hH : IsShiftChain H r) : IsColorable H k := by
  classical
  let _ : TopologicalSpace (Fin k) := ⊥
  have _ : DiscreteTopology (Fin k) := ⟨rfl⟩
  let S : E(H) → Set (V → Fin k) := fun e ↦ {c | ∃ u ∈ e.1, ∃ v ∈ e.1, c u ≠ c v}
  have hneq_closed : ∀ u v : V, IsClosed {c : V → Fin k | c u ≠ c v} := fun u v ↦ by
    have hU : {c : V → Fin k | c u = c v} =
        ⋃ a : Fin k, ((fun c : V → Fin k ↦ c u) ⁻¹' {a}) ∩ ((fun c ↦ c v) ⁻¹' {a}) := by
      ext c; simp [eq_comm]
    refine IsOpen.isClosed_compl (hU ▸ isOpen_iUnion fun a ↦ ?_)
    exact ((isOpen_discrete {a}).preimage (continuous_apply u)).inter
      ((isOpen_discrete {a}).preimage (continuous_apply v))
  have hS_closed : ∀ e : E(H), IsClosed (S e) := fun e ↦ by
    have he_fin : e.1.Finite := hH.1.finite_of_mem e.2
    have hEq :
        S e = ⋃ u ∈ he_fin.toFinset, ⋃ v ∈ he_fin.toFinset, {c : V → Fin k | c u ≠ c v} := by
      ext c; simp [S]
    exact hEq ▸ isClosed_biUnion_finset fun u _ ↦
      isClosed_biUnion_finset fun v _ ↦ hneq_closed u v
  let T : Finset E(H) → Set (V → Fin k) := fun G ↦ ⋂ e ∈ G, S e
  have hT_closed : ∀ G, IsClosed (T G) := fun G ↦ isClosed_biInter fun e _ ↦ hS_closed e
  have hT_dir : Directed (· ⊇ ·) T := fun G₁ G₂ ↦
    ⟨G₁ ∪ G₂, Set.biInter_subset_biInter_left Finset.subset_union_left,
      Set.biInter_subset_biInter_left Finset.subset_union_right⟩
  have hT_ne : ∀ G : Finset E(H), (T G).Nonempty := fun G ↦ by
    by_cases hG : G.Nonempty
    · let F : Finset (Set V) := G.image Subtype.val
      have hF_sub : (F : Set (Set V)) ⊆ E(H) := fun x hxF ↦ by
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxF); exact e.2
      obtain ⟨n, H₀, _, hrn, _, _, hH₀, hcov⟩ := exists_fin_shiftChain_of_finset_subset hH hF_sub
      obtain ⟨c', hc'⟩ := isColorable_iff.mp (hfin n (hrn (hG.image Subtype.val)) H₀ hH₀)
      obtain ⟨c, hc⟩ := exists_nonMono_finset_of_proper hcov hc' ⟨0, hk⟩
      exact ⟨c, Set.mem_iInter₂.mpr fun e he ↦ hc e.1 (Finset.mem_image_of_mem Subtype.val he)⟩
    · exact ⟨fun _ ↦ ⟨0, hk⟩, by simp [T, Finset.not_nonempty_iff_eq_empty.mp hG]⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hT_dir
    hT_ne (fun G ↦ (hT_closed G).isCompact) hT_closed
  exact isColorable_iff.mpr ⟨c, isProperColoring_def _ _ |>.mpr fun e he ↦
    Set.mem_iInter₂.mp (Set.mem_iInter.mp hc {⟨e, he⟩}) ⟨e, he⟩ (Finset.mem_singleton_self _)⟩

/-- **Compactness reduction for shift-chain `2`-colorability.** -/
theorem isTwoColorable_of_forall_fin {r : ℕ}
    (hfin : ∀ (n : ℕ), r ≤ n → ∀ H₀ : UniformHypergraph r (Fin n),
      UniformChain.IsShiftChain H₀ → H₀.toHypergraph.IsTwoColorable)
    {H : Hypergraph V} (hH : IsShiftChain H r) : H.IsTwoColorable := by
  rw [← isColorable_two_iff_isTwoColorable]
  exact isColorable_of_forall_fin (by decide) (fun n hrn H₀ hH₀ ↦
    isColorable_two_iff_isTwoColorable.mpr (hfin n hrn H₀ hH₀)) hH

end FiniteReductionAndCompactness

end SetChain

end Papers.arxiv_2609_31549
