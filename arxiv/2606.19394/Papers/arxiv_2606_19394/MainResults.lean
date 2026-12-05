module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "On Epimorphisms of
   Hypergraphic Automata and Input Symbol Semigroups", arXiv:2606.19394,
   https://arxiv.org/abs/2606.19394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2606_19394.Automata

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

/-!
# Sound Results and Sharp Repairs for Sections 3 and 4

This module proves all mathematically sound statements and sharp repairs corresponding to
Section 3 and Proposition 4.1 of Jasem
Hamoud, "On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups"
(`arXiv:2606.19394`). Counterexamples disproving the false literal converse statements of
Lemmas 3.1–3.2, Theorem 3.3, Corollary 3.4, and Propositions 4.1–4.4 appear in
`Papers.arxiv_2606_19394.Refutations`.

## Main definitions

- `HasUnboundedImageSet`: the non-triviality hypothesis of Theorem 3.3 (`main.tex:742-745`)
  asserting a `(p + 1)`-element subset `V ⊆ X` whose `p`-element subsets are bounded in `H_X`
  while `f '' V` is unbounded in `H_X₁`.

## Main results

- `inducedAutomatonHom_isEpi_of_surjective_inducedHom`, `inducedAutomatonHom_isEpi_of_section`:
  sound sufficient conditions for `P_s = (f², f × g)` and `γ = (f, P_s, g)` to be epimorphisms
  (repaired Lemma 3.1).
- `isStrongEpi_of_surjective_inducedHom_of_edge_dominance`,
  `isStrongEpi_of_surjective_inducedHom_of_card_eq_succ`: sharp edge-dominance repair of
  Lemma 3.2.
- `state_iso_and_output_weakEpi_of_compatible_surj`, `automaton_epi_implies_iso_and_weakEpi`,
  `main_general_corrected_tfae`: complete proofs of the sound directions `(3) → (1)`,
  `(1) → (2)`, `(3) → (2)`, `(1) ↔ (3)`, and the exact corrected characterization for
  Theorem 3.3.
- `state_rigidity_and_edge_card_le`: state rigidity (`|X| = |X₁|`, `|E(H_X)| = |E(H_X₁)|`) and
  output compression (`|Y₁| ≤ |Y|`, `|E(H_Y₁)| ≤ |E(H_Y)|`) under `HasUnboundedImageSet`
  (repaired Proposition 4.1).
-/

public section

namespace Papers.arxiv_2606_19394

open Set

universe u v u₁ v₁

section RepairedLemma3_1

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- Sound sufficient condition corresponding to Lemma 3.1: if `f` is
a hypergraph isomorphism, `g` is a weak epimorphism, and the induced map `f × g` is surjective
onto `Hom(H_X₁, H_Y₁)`, then `P_s = (f², f × g)` is a surjective semigroup homomorphism and
`γ = (f, P_s, g)` is an epimorphism of automata. -/
theorem inducedAutomatonHom_isEpi_of_surjective_inducedHom
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (hg : g.IsWeakEpi) (hsurj : Function.Surjective (inducedHom f g)) :
    Function.Surjective (inducedSemigroupMap f g) ∧ (inducedAutomatonHom f g).IsEpi := by
  have hPs : Function.Surjective (inducedSemigroupMap f g) :=
    (surjective_inducedSemigroupMap_iff f g).mpr hsurj
  refine ⟨hPs, AutomatonHom.isEpi_iff.mpr ?_⟩
  simp only [inducedAutomatonHom_stateMap, inducedAutomatonHom_semigroupMap,
    inducedAutomatonHom_outputMap]
  refine ⟨fun x₁ ↦ ⟨f.symm x₁, by simp⟩, hPs, hg.surjective⟩

/-- If `f` is a hypergraph isomorphism and `g : H_Y → H_Y₁` is a *split* epimorphism (admitting a
homomorphism section `s : H_Y₁ → H_Y` with `g.comp s = id`), then `f × g` is surjective,
`P_s = (f², f × g)` is a surjective semigroup homomorphism, and `γ = (f, P_s, g)` is an
epimorphism of automata. -/
theorem inducedAutomatonHom_isEpi_of_section
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (s : HypergraphHom H_Y₁ H_Y) (hgs : g.comp s = HypergraphHom.id H_Y₁) :
    Function.Surjective (inducedSemigroupMap f g) ∧ (inducedAutomatonHom f g).IsEpi := by
  have hgs_apply : ∀ y₁ : Y₁, g (s y₁) = y₁ := fun y₁ ↦ by
    have h := congrFun (congrArg DFunLike.coe hgs) y₁
    simpa only [HypergraphHom.comp_apply, HypergraphHom.id_apply] using h
  have hg_surj : g.IsWeakEpi :=
    HypergraphHom.isWeakEpi_iff.mpr fun y₁ ↦ ⟨s y₁, hgs_apply y₁⟩
  have hhom_surj : Function.Surjective (inducedHom f g) := by
    intro ψ₁
    refine ⟨(s.comp ψ₁).comp f.toHom, ?_⟩
    ext x₁
    simp only [inducedHom_apply, HypergraphHom.comp_apply, HypergraphIso.toHom_apply,
      HypergraphIso.apply_symm_apply]
    exact hgs_apply (ψ₁ x₁)
  exact inducedAutomatonHom_isEpi_of_surjective_inducedHom f g hg_surj hhom_surj

end RepairedLemma3_1

section RepairedLemma3_2

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- Sharp repair of Lemma 3.2 (`\label{lem02weakimpliesstrong}`, `main.tex:618-624`): if `H_Y₁`
has `p`-definable edges, `f : H_X ≃ H_X₁` is an isomorphism, `g : H_Y → H_Y₁` is a weak
epimorphism with `f × g` surjective onto `Hom(H_X₁, H_Y₁)`, and every edge of `H_Y₁` has
cardinality dominated by some edge of `H_X₁`, then `g` is a strong epimorphism. -/
theorem isStrongEpi_of_surjective_inducedHom_of_edge_dominance
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hY₁ : HasPDefinableEdges H_Y₁ p)
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (hg : g.IsWeakEpi) (hsurj : Function.Surjective (inducedHom f g))
    (hdom : ∀ l₁ ∈ H_Y₁.edgeSet, ∃ e₁ ∈ H_X₁.edgeSet,
      Cardinal.lift.{u₁} (Cardinal.mk l₁) ≤ Cardinal.lift.{v₁} (Cardinal.mk e₁)) :
    g.IsStrongEpi := by
  classical
  refine HypergraphHom.isStrongEpi_iff.mpr ⟨hg.surjective, fun l₁ hl₁ ↦ ?_⟩
  obtain ⟨e₁, he₁, hcard⟩ := hdom l₁ hl₁
  have hl₁_ne : l₁.Nonempty := hY₁.nonempty_of_mem_edgeSet hl₁
  obtain ⟨y₀, hy₀⟩ := hl₁_ne
  have : Nonempty l₁ := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨⟨ι, hι⟩⟩ := Cardinal.lift_mk_le'.mp hcard
  let α : e₁ → l₁ := Function.invFun ι
  have hα_surj : Function.Surjective α := Function.invFun_surjective hι
  let ψ₁_fun : X₁ → Y₁ := fun x₁ ↦ if hx : x₁ ∈ e₁ then (α ⟨x₁, hx⟩).1 else y₀
  have hrange : Set.range ψ₁_fun ⊆ l₁ := by
    rintro y ⟨x₁, rfl⟩
    by_cases hx : x₁ ∈ e₁
    · simp only [ψ₁_fun, hx, ↓reduceDIte]
      exact (α ⟨x₁, hx⟩).2
    · simp only [ψ₁_fun, hx, ↓reduceDIte]
      exact hy₀
  let ψ₁ : HypergraphHom H_X₁ H_Y₁ :=
    HypergraphHom.ofRangeBounded ψ₁_fun (isBounded_iff.mpr ⟨l₁, hl₁, hrange⟩)
  obtain ⟨ψ, hψ⟩ := hsurj ψ₁
  have hf_edge : f.symm '' e₁ ∈ H_X.edgeSet := (f.symm.map_edge_iff e₁).mp he₁
  obtain ⟨r, hr, hψr⟩ := isBounded_iff.mp (ψ.map_edge hf_edge)
  obtain ⟨l₁', hl₁', hgr⟩ := isBounded_iff.mp (g.map_edge hr)
  have hl₁_sub : l₁ ⊆ g '' r := by
    intro y hy
    obtain ⟨⟨x₁, hx₁⟩, hαx⟩ := hα_surj ⟨y, hy⟩
    refine ⟨ψ (f.symm x₁), hψr (Set.mem_image_of_mem ψ (Set.mem_image_of_mem f.symm hx₁)), ?_⟩
    have hval := congrFun (congrArg DFunLike.coe hψ) x₁
    simp only [inducedHom_apply, ψ₁, HypergraphHom.ofRangeBounded_apply, ψ₁_fun,
      hx₁, ↓reduceDIte] at hval
    rw [hval]
    exact congrArg Subtype.val hαx
  have hl₁_eq : l₁ = l₁' := hY₁.eq_of_subset hl₁ hl₁' (hl₁_sub.trans hgr)
  exact ⟨r, hr, Set.Subset.antisymm (hl₁_eq ▸ hgr) hl₁_sub⟩

/-- Corollary of `isStrongEpi_of_surjective_inducedHom_of_edge_dominance`: when every edge of
`H_Y₁` has cardinality `p + 1` and `H_X₁` is effective with `p`-definable edges on a nonempty
vertex type, surjectivity of `f × g` forces `g` to be a strong epimorphism. -/
theorem isStrongEpi_of_surjective_inducedHom_of_card_eq_succ [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_p : HasPDefinableEdges H_Y₁ p)
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (hg : g.IsWeakEpi) (hsurj : Function.Surjective (inducedHom f g))
    (hcard_eq : ∀ l₁ ∈ H_Y₁.edgeSet, l₁.encard = p + 1) :
    g.IsStrongEpi := by
  classical
  apply isStrongEpi_of_surjective_inducedHom_of_edge_dominance hY₁_p f g hg hsurj
  intro l₁ hl₁
  obtain ⟨e₁, he₁⟩ := hX₁_eff.edgeSet_nonempty
  refine ⟨e₁, he₁, ?_⟩
  have hle : l₁.encard ≤ e₁.encard := (hcard_eq l₁ hl₁).symm ▸ hX₁_p.edge_card_ge e₁ he₁
  have hl₁_fin : l₁.Finite := Set.finite_of_encard_eq_coe (hcard_eq l₁ hl₁)
  obtain ⟨e₀, he₀_sub, he₀_card⟩ := Set.exists_subset_encard_eq (hcard_eq l₁ hl₁ ▸ hle)
  have he₀_fin : e₀.Finite := Set.finite_of_encard_eq_coe he₀_card
  have hnc_eq : l₁.ncard = e₀.ncard := by
    have h1 : (l₁.ncard : ℕ∞) = (e₀.ncard : ℕ∞) := by
      rw [hl₁_fin.cast_ncard_eq, he₀_fin.cast_ncard_eq, hcard_eq l₁ hl₁, he₀_card]
    exact_mod_cast h1
  have : Fintype l₁ := hl₁_fin.fintype
  have : Fintype e₀ := he₀_fin.fintype
  have hcard_eq' : Fintype.card l₁ = Fintype.card e₀ := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hnc_eq]
  obtain ⟨eqv⟩ := Fintype.card_eq.mp hcard_eq'
  exact Cardinal.lift_mk_le'.mpr ⟨⟨fun x ↦ ⟨(eqv x).1, he₀_sub (eqv x).2⟩,
    fun a b hab ↦ eqv.injective (Subtype.ext (Subtype.mk.inj hab))⟩⟩

end RepairedLemma3_2

section CombinatorialHelpers

variable {X : Type u} {Y : Type v}

/-- In a hypergraph with `p`-definable edges, any unbounded subset `s` of cardinality at least
`p + 1` contains a `(p + 1)`-element unbounded subset. -/
theorem exists_unbounded_subset_encard_eq_succ {H : Hypergraph X} {p : ℕ}
    (hH : HasPDefinableEdges H p) {s : Set X} (hs_card : (p + 1 : ℕ∞) ≤ s.encard)
    (hs_unb : ¬IsBounded H s) :
    ∃ t ⊆ s, t.encard = p + 1 ∧ ¬IsBounded H t := by
  classical
  by_contra h
  push Not at h
  have hp_le : (p : ℕ∞) ≤ s.encard := le_trans (by exact_mod_cast Nat.le_succ p) hs_card
  obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hp_le
  have hdiff_ne : (s \ u).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : s.encard ≤ p := hu_card ▸ Set.encard_le_encard hemp
    have hlt : (p : ℕ∞) < p + 1 := by exact_mod_cast Nat.lt_succ_self p
    exact (not_le_of_gt hlt) (hs_card.trans hle)
  obtain ⟨b, hb_s, hb_notu⟩ := hdiff_ne
  have hub_card : (insert b u).encard = p + 1 := by
    rw [Set.encard_insert_of_notMem hb_notu, hu_card]
  obtain ⟨e, he, hube⟩ :=
    isBounded_iff.mp (h (insert b u) (Set.insert_subset hb_s hu_sub) hub_card)
  apply hs_unb
  refine isBounded_iff.mpr ⟨e, he, fun c hc ↦ ?_⟩
  by_cases hcu : c ∈ u
  · exact hube (Set.mem_insert_of_mem b hcu)
  · have huc_card : (insert c u).encard = p + 1 := by
      rw [Set.encard_insert_of_notMem hcu, hu_card]
    obtain ⟨e', he', huce'⟩ :=
      isBounded_iff.mp (h (insert c u) (Set.insert_subset hc hu_sub) huc_card)
    have heq : e' = e :=
      hH.unique_of_subset u hu_card e' he' e he
        ((Set.subset_insert c u).trans huce') ((Set.subset_insert b u).trans hube)
    exact heq ▸ huce' (Set.mem_insert c u)

/-- Given a finite nonempty set `t : Set Y` and a set `e : Set X` with `t.encard ≤ e.encard`,
there exists a map `α : X → Y` with `α '' e = t` and `Set.range α ⊆ t`. -/
private theorem exists_map_image_eq_of_encard_le {e : Set X} {t : Set Y}
    (ht_ne : t.Nonempty) (ht_fin : t.Finite) (hle : t.encard ≤ e.encard) :
    ∃ α : X → Y, α '' e = t ∧ Set.range α ⊆ t := by
  classical
  obtain ⟨y₀, hy₀⟩ := ht_ne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t.encard = k := ⟨t.ncard, ht_fin.cast_ncard_eq.symm⟩
  have hk_le : (k : ℕ∞) ≤ e.encard := hk ▸ hle
  obtain ⟨e₀, he₀_sub, he₀_card⟩ := Set.exists_subset_encard_eq hk_le
  have he₀_fin : e₀.Finite := Set.finite_of_encard_eq_coe he₀_card
  have hnc_eq : e₀.ncard = t.ncard := by
    have h1 : (e₀.ncard : ℕ∞) = (t.ncard : ℕ∞) := by
      rw [he₀_fin.cast_ncard_eq, ht_fin.cast_ncard_eq, he₀_card, hk]
    exact_mod_cast h1
  have : Fintype e₀ := he₀_fin.fintype
  have : Fintype t := ht_fin.fintype
  have hcard_eq : Fintype.card e₀ = Fintype.card t := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hnc_eq]
  obtain ⟨eqv⟩ := Fintype.card_eq.mp hcard_eq
  let α : X → Y := fun x ↦ if hx : x ∈ e₀ then (eqv ⟨x, hx⟩).1 else y₀
  refine ⟨α, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro y ⟨x, _, rfl⟩
      by_cases hx : x ∈ e₀
      · simp only [α, hx, ↓reduceDIte]
        exact (eqv ⟨x, hx⟩).2
      · simp only [α, hx, ↓reduceDIte]
        exact hy₀
    · intro y hy
      let xsub : e₀ := eqv.symm ⟨y, hy⟩
      refine ⟨xsub.1, he₀_sub xsub.2, ?_⟩
      simp only [α, xsub.2, ↓reduceDIte]
      exact congrArg Subtype.val (eqv.apply_symm_apply ⟨y, hy⟩)
  · rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ e₀
    · simp only [α, hx, ↓reduceDIte]
      exact (eqv ⟨x, hx⟩).2
    · simp only [α, hx, ↓reduceDIte]
      exact hy₀

end CombinatorialHelpers

section Theorem3_3

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- The non-triviality hypothesis of Theorem 3.3 (`main.tex:742-745`): there exists a
`(p + 1)`-element subset `V ⊆ X` whose `p`-element subsets are all bounded in `H_X`, while
`f '' V` is unbounded in `H_X₁`. -/
def HasUnboundedImageSet (H_X : Hypergraph X) (H_X₁ : Hypergraph X₁) (p : ℕ)
    (f : X → X₁) : Prop :=
  ∃ V : Set X, V.encard = p + 1 ∧
    (∀ s ⊆ V, s.encard = p → IsBounded H_X s) ∧
    ¬IsBounded H_X₁ (f '' V)

/-- Every surjection between `p`-hypergraphs automatically satisfies `HasUnboundedImageSet`. -/
theorem hasUnboundedImageSet_of_isPHypergraph {H_X : Hypergraph X} {H_X₁ : Hypergraph X₁} {p : ℕ}
    (hX : IsPHypergraph H_X p) (hX₁ : IsPHypergraph H_X₁ p)
    {f : X → X₁} (hf : Function.Surjective f) :
    HasUnboundedImageSet H_X H_X₁ p f := by
  classical
  obtain ⟨W, hW_card, hW_unb⟩ := hX₁.exists_unbounded
  let s : X₁ → X := Function.surjInv hf
  have hs_inj : Function.Injective s := Function.injective_surjInv hf
  refine ⟨s '' W, ?_, ?_, ?_⟩
  · rw [hs_inj.injOn.encard_image, hW_card]
  · intro u _ hu_card
    exact hX.isBounded_of_encard_le (le_of_eq hu_card)
  · have himg : f '' (s '' W) = W := by
      ext w
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨w', hw', hww'⟩
        have hfs : f (s w') = w' := Function.surjInv_eq hf w'
        exact (hfs ▸ hww') ▸ hw'
      · intro hw
        exact ⟨w, hw, Function.surjInv_eq hf w⟩
    rw [himg]
    exact hW_unb

/-- **Case 1 of Theorem 3.3** (`main.tex:765-771`): if `P_s : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)` is
surjective and compatible with `(f, g)` on output maps, then `g` is surjective. -/
theorem output_surjective_of_compatible_surj [Nonempty X] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (hX₁ : IsEffective H_X₁) (hY₁ : IsEffective H_Y₁)
    {f : X → X₁} {g : Y → Y₁}
    (P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁)
    (hP_surj : Function.Surjective P_s)
    (hcomm_lambda : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      g (s.hom x) = (P_s s).hom (f x)) :
    Function.Surjective g := by
  intro b₁
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a₁⟩ := ‹Nonempty X₁›
  let z₁ : InputSemigroup H_X₁ H_Y₁ :=
    ⟨HypergraphEnd.const hX₁ a₁, HypergraphHom.const H_X₁ hY₁ b₁⟩
  obtain ⟨s, hs⟩ := hP_surj z₁
  refine ⟨s.hom x₀, ?_⟩
  rw [hcomm_lambda x₀ s, hs]
  simp only [z₁, HypergraphHom.const_apply]

/-- **Case 3 of Theorem 3.3 (repaired proof)**: under `HasUnboundedImageSet H_X H_X₁ p f` and
surjectivity of `f`, compatibility `f (φ x) = (P_s (φ, ψ)).endo (f x)` forces `f` to be
injective for every `p : ℕ`. -/
theorem state_injective_of_compatible [Nonempty Y]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_eff : IsEffective H_X) (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    {f : X → X₁} (hf_surj : Function.Surjective f)
    (hV : HasUnboundedImageSet H_X H_X₁ p f)
    (P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁)
    (hcomm_delta : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      f (s.endo x) = (P_s s).endo (f x)) :
    Function.Injective f := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Y›
  let ψ₀ : HypergraphHom H_X H_Y := HypergraphHom.const H_X hY_eff b₀
  obtain ⟨V, hV_card, hV_sub, hV_unb⟩ := hV
  have hV_fin : V.Finite := Set.finite_of_encard_eq_coe hV_card
  have hinj_of_nonconst_edge :
      (∃ e ∈ H_X.edgeSet, ∃ c ∈ e, ∃ d ∈ e, f c ≠ f d) → Function.Injective f := by
    rintro ⟨e, he, c, hc, d, hd, hcd⟩ a b hab
    by_contra hne
    let φ_fun : X → X := fun x ↦ if x = a then c else d
    have hrange : Set.range φ_fun ⊆ e := by
      rintro y ⟨x, rfl⟩
      by_cases hx : x = a
      · simp only [φ_fun, hx, ↓reduceIte]; exact hc
      · simp only [φ_fun, hx, ↓reduceIte]; exact hd
    let φ : HypergraphEnd H_X :=
      ⟨HypergraphHom.ofRangeBounded φ_fun (isBounded_iff.mpr ⟨e, he, hrange⟩)⟩
    have ha := hcomm_delta a ⟨φ, ψ₀⟩
    have hb := hcomm_delta b ⟨φ, ψ₀⟩
    rw [hab] at ha
    have heq : f (φ a) = f (φ b) := ha.trans hb.symm
    have hφa : φ a = c := by simp [φ, φ_fun]
    have hφb : φ b = d := by simp [φ, φ_fun, Ne.symm hne]
    rw [hφa, hφb] at heq
    exact hcd heq
  have hex_two : ∃ v₁ ∈ V, ∃ v₂ ∈ V, f v₁ ≠ f v₂ := by
    have hV_ne : V.Nonempty := by
      have hpos : (0 : ℕ∞) < V.encard := hV_card ▸ by exact_mod_cast Nat.succ_pos p
      exact Set.encard_pos.mp hpos
    obtain ⟨v₁, hv₁⟩ := hV_ne
    by_contra hall
    push Not at hall
    apply hV_unb
    exact (hX₁_eff.isBounded_singleton (f v₁)).subset (by
      rintro y ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr (hall v hv v₁ hv₁))
  rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp2
  · have hp_eq : p = 0 := Nat.lt_one_iff.mp hp0
    subst hp_eq
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := hex_two
    have hv_eq : v₁ = v₂ := by
      have hsub : V.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (by rw [hV_card]; rfl)
      exact hsub hv₁ hv₂
    exact (hne (congrArg f hv_eq)).elim
  · by_cases hnc : ∃ e ∈ H_X.edgeSet, ∃ c ∈ e, ∃ d ∈ e, f c ≠ f d
    · exact hinj_of_nonconst_edge hnc
    · exfalso
      push Not at hnc
      obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ := hex_two
      have hV_sub_pair : V = {v₁, v₂} := by
        have hsub : ({v₁, v₂} : Set X) ⊆ V := Set.pair_subset hv₁ hv₂
        have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hv_ne (congrArg f h)
        have hV_nc : V.ncard = 2 := by
          rw [← hV_fin.cast_ncard_eq] at hV_card
          exact_mod_cast hV_card
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hv₁₂, hV_nc]) hV_fin).symm
      have : Nonempty X₁ := ⟨f v₁⟩
      obtain ⟨l₁, hl₁⟩ := hX₁_eff.edgeSet_nonempty
      have hl₁_card : (2 : ℕ∞) ≤ l₁.encard := hX₁_p.edge_card_ge l₁ hl₁
      obtain ⟨t₁, ht₁_sub, ht₁_card⟩ := Set.exists_subset_encard_eq hl₁_card
      obtain ⟨x₁, x₁', hne₁, ht₁_eq⟩ := Set.encard_eq_two.mp ht₁_card
      have hx₁_mem : x₁ ∈ l₁ := ht₁_sub (ht₁_eq.symm ▸ Set.mem_insert x₁ {x₁'})
      have hx₁'_mem : x₁' ∈ l₁ := ht₁_sub (ht₁_eq.symm ▸ Set.mem_insert_of_mem x₁ rfl)
      obtain ⟨u, rfl⟩ := hf_surj x₁
      obtain ⟨w, rfl⟩ := hf_surj x₁'
      obtain ⟨e_u, he_u, hu_mem⟩ := isEffective_iff.mp hX_eff u
      have hw_notMem : w ∉ e_u := fun hw_mem ↦ hne₁ (hnc e_u he_u u hu_mem w hw_mem)
      let φ_fun : X → X := fun x ↦ if x ∈ e_u then v₁ else v₂
      have hφ_hom : ∀ e ∈ H_X.edgeSet, IsBounded H_X (φ_fun '' e) := by
        intro e he
        by_cases hee : e = e_u
        · subst hee
          refine (hX_eff.isBounded_singleton v₁).subset ?_
          rintro y ⟨x, hx, rfl⟩
          simp [φ_fun, hx]
        · have hdisj : Disjoint e e_u := by
            rw [Set.disjoint_iff_inter_eq_empty]
            by_contra hne_int
            obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne_int
            have hlt := (hasPDefinableEdges_iff_inter_lt.mp hX_p).2 e he e_u he_u hee
            have hpos : (1 : ℕ∞) ≤ (e ∩ e_u).encard :=
              Set.one_le_encard_iff_nonempty.mpr ⟨z, hz⟩
            exact (not_le_of_gt hlt) hpos
          refine (hX_eff.isBounded_singleton v₂).subset ?_
          rintro y ⟨x, hx, rfl⟩
          have hx_not : x ∉ e_u := Set.disjoint_left.mp hdisj hx
          simp [φ_fun, hx_not]
      let φ : HypergraphEnd H_X := ⟨⟨φ_fun, hφ_hom⟩⟩
      have hfu := hcomm_delta u ⟨φ, ψ₀⟩
      have hfw := hcomm_delta w ⟨φ, ψ₀⟩
      have hφu : φ u = v₁ := by simp [φ, φ_fun, hu_mem]
      have hφw : φ w = v₂ := by simp [φ, φ_fun, hw_notMem]
      rw [hφu] at hfu
      rw [hφw] at hfw
      have hsub_img : f '' V ⊆ (P_s ⟨φ, ψ₀⟩).endo '' l₁ := by
        rw [hV_sub_pair]
        rintro y ⟨v, hv, rfl⟩
        rcases hv with rfl | rfl
        · exact ⟨f u, hx₁_mem, hfu.symm⟩
        · exact ⟨f w, hx₁'_mem, hfw.symm⟩
      exact hV_unb (((P_s ⟨φ, ψ₀⟩).endo.toHom.map_edge hl₁).subset hsub_img)
  · obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne⟩ := hex_two
    have hv₁₂_ne : v₁ ≠ v₂ := fun h ↦ hv_ne (congrArg f h)
    have hV_ncard : V.ncard = p + 1 := by
      rw [← hV_fin.cast_ncard_eq] at hV_card
      exact_mod_cast hV_card
    have hdiff_ge : ((p - 2 : ℕ) : ℕ∞) ≤ (V \ {v₁, v₂}).encard := by
      have hfin_diff : (V \ {v₁, v₂}).Finite := hV_fin.subset Set.sdiff_subset
      have hle : V.ncard ≤ (V \ {v₁, v₂}).ncard + ({v₁, v₂} : Set X).ncard := by
        have hsub : V ⊆ (V \ {v₁, v₂}) ∪ {v₁, v₂} := fun x hx ↦
          if h : x ∈ ({v₁, v₂} : Set X) then Or.inr h else Or.inl ⟨hx, h⟩
        calc V.ncard ≤ ((V \ {v₁, v₂}) ∪ {v₁, v₂}).ncard :=
              Set.ncard_le_ncard hsub (hfin_diff.union (Set.toFinite _))
          _ ≤ (V \ {v₁, v₂}).ncard + ({v₁, v₂} : Set X).ncard := Set.ncard_union_le _ _
      have hpair_ncard : ({v₁, v₂} : Set X).ncard = 2 := Set.ncard_pair hv₁₂_ne
      rw [← hfin_diff.cast_ncard_eq]
      norm_cast
      omega
    obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hdiff_ge
    have hdisj : Disjoint ({v₁, v₂} : Set X) u :=
      Set.disjoint_left.mpr fun x hx hxu ↦ (hu_sub hxu).2 hx
    have hs_sub : ({v₁, v₂} : Set X) ∪ u ⊆ V :=
      Set.union_subset (Set.pair_subset hv₁ hv₂) (hu_sub.trans Set.sdiff_subset)
    have hs_card : (({v₁, v₂} : Set X) ∪ u).encard = p := by
      rw [Set.encard_union_eq hdisj, Set.encard_pair hv₁₂_ne, hu_card]
      norm_cast
      omega
    obtain ⟨e, he, hse⟩ := isBounded_iff.mp (hV_sub (({v₁, v₂} : Set X) ∪ u) hs_sub hs_card)
    exact hinj_of_nonconst_edge ⟨e, he, v₁, hse (Or.inl (Set.mem_insert v₁ _)),
      v₂, hse (Or.inl (Set.mem_insert_of_mem v₁ rfl)), hv_ne⟩

/-- **Case 2 of Theorem 3.3** (`main.tex:774-783`): for a bijection `e : X ≃ X₁` and a map
`g : Y → Y₁`, if `P_s : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)` satisfies the transition and output
compatibility laws with `(e, g)`, then both `e` and `g` are hypergraph homomorphisms. -/
theorem state_and_output_hom_of_compatible [Nonempty X₁] [Nonempty Y]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_p : HasPDefinableEdges H_Y₁ p)
    (e : X ≃ X₁) (g : Y → Y₁)
    (P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁)
    (hcomm_delta : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      e (s.endo x) = (P_s s).endo (e x))
    (hcomm_lambda : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      g (s.hom x) = (P_s s).hom (e x)) :
    (∀ l ∈ H_X.edgeSet, IsBounded H_X₁ (e '' l)) ∧
    (∀ l ∈ H_Y.edgeSet, IsBounded H_Y₁ (g '' l)) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Y›
  let ψ₀ : HypergraphHom H_X H_Y := HypergraphHom.const H_X hY_eff b₀
  obtain ⟨e₁, he₁⟩ := hX₁_eff.edgeSet_nonempty
  have he₁_card : (p + 1 : ℕ∞) ≤ e₁.encard := hX₁_p.edge_card_ge e₁ he₁
  constructor
  · intro l hl
    by_contra hunb
    have hel_card : (p + 1 : ℕ∞) ≤ (e '' l).encard := by
      rw [e.injective.injOn.encard_image]
      exact hX_p.edge_card_ge l hl
    obtain ⟨t, ht_sub, ht_card, ht_unb⟩ :=
      exists_unbounded_subset_encard_eq_succ hX₁_p hel_card hunb
    have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
    have ht_ne : t.Nonempty := Set.encard_pos.mp (ht_card ▸ by exact_mod_cast Nat.succ_pos p)
    obtain ⟨α, hα_img, hα_range⟩ :=
      exists_map_image_eq_of_encard_le ht_ne ht_fin (ht_card.symm ▸ he₁_card)
    let φ_fun : X → X := fun x ↦ e.symm (α (e x))
    have hφ_range : Set.range φ_fun ⊆ l := by
      rintro x ⟨z, rfl⟩
      have hmem : α (e z) ∈ e '' l := ht_sub (hα_range (Set.mem_range_self (e z)))
      obtain ⟨w, hw, hwe⟩ := hmem
      simp only [φ_fun, ← hwe, Equiv.symm_apply_apply]
      exact hw
    let φ : HypergraphEnd H_X :=
      ⟨HypergraphHom.ofRangeBounded φ_fun (isBounded_iff.mpr ⟨l, hl, hφ_range⟩)⟩
    have ht_in : t ⊆ (P_s ⟨φ, ψ₀⟩).endo '' e₁ := by
      intro y hy
      rw [← hα_img] at hy
      obtain ⟨x₁, hx₁, rfl⟩ := hy
      refine ⟨x₁, hx₁, ?_⟩
      have hc := hcomm_delta (e.symm x₁) ⟨φ, ψ₀⟩
      simp only [Equiv.apply_symm_apply, φ, HypergraphEnd.coe_mk,
        HypergraphHom.ofRangeBounded_apply, φ_fun] at hc
      exact hc.symm
    exact ht_unb (((P_s ⟨φ, ψ₀⟩).endo.toHom.map_edge he₁).subset ht_in)
  · intro l hl
    by_contra hunb
    have hl_ne : l.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      apply hunb
      obtain ⟨l₁, hl₁, -⟩ := isBounded_iff.mp ((P_s ⟨1, ψ₀⟩).hom.map_edge he₁)
      exact isBounded_iff.mpr ⟨l₁, hl₁, by simp⟩
    have hgl_ne : (g '' l).Nonempty := hl_ne.image g
    have hex_t : ∃ t ⊆ g '' l, t.Nonempty ∧ t.Finite ∧ t.encard ≤ p + 1 ∧ ¬IsBounded H_Y₁ t := by
      by_cases hle : (p + 1 : ℕ∞) ≤ (g '' l).encard
      · obtain ⟨t, ht_sub, ht_card, ht_unb⟩ :=
          exists_unbounded_subset_encard_eq_succ hY₁_p hle hunb
        exact ⟨t, ht_sub,
          Set.encard_pos.mp (ht_card ▸ by exact_mod_cast Nat.succ_pos p),
          Set.finite_of_encard_eq_coe ht_card, le_of_eq ht_card, ht_unb⟩
      · push Not at hle
        exact ⟨g '' l, Set.Subset.rfl, hgl_ne,
          Set.finite_of_encard_le_coe (le_of_lt hle), le_of_lt hle, hunb⟩
    obtain ⟨t, ht_sub, ht_ne, ht_fin, ht_le, ht_unb⟩ := hex_t
    obtain ⟨α, hα_img, hα_range⟩ :=
      exists_map_image_eq_of_encard_le ht_ne ht_fin (ht_le.trans he₁_card)
    have hlift : ∀ x₁ : X₁, ∃ y ∈ l, g y = α x₁ := fun x₁ ↦
      ht_sub (hα_range (Set.mem_range_self x₁))
    let ψ_fun : X → Y := fun x ↦ Classical.choose (hlift (e x))
    have hψ_range : Set.range ψ_fun ⊆ l := by
      rintro y ⟨x, rfl⟩
      exact (Classical.choose_spec (hlift (e x))).1
    let ψ : HypergraphHom H_X H_Y :=
      HypergraphHom.ofRangeBounded ψ_fun (isBounded_iff.mpr ⟨l, hl, hψ_range⟩)
    have ht_in : t ⊆ (P_s ⟨1, ψ⟩).hom '' e₁ := by
      intro y₁ hy₁
      rw [← hα_img] at hy₁
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      refine ⟨x₁, hx₁, ?_⟩
      have hc := hcomm_lambda (e.symm x₁) ⟨1, ψ⟩
      simp only [Equiv.apply_symm_apply, ψ, HypergraphHom.ofRangeBounded_apply, ψ_fun] at hc
      have hspec := (Classical.choose_spec (hlift x₁)).2
      exact hc.symm.trans hspec
    exact ht_unb (((P_s ⟨1, ψ⟩).hom.map_edge he₁).subset ht_in)

/-- **Case 4 of Theorem 3.3** (`main.tex:803-849`): for a bijection `e : X ≃ X₁` satisfying
`HasUnboundedImageSet H_X H_X₁ p e`, if `P_s : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)` satisfies transition
compatibility with `e`, then `e.symm` is a hypergraph homomorphism `H_X₁ → H_X`. -/
theorem state_symm_hom_of_compatible [Nonempty Y]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_p : HasPDefinableEdges H_X p) (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (e : X ≃ X₁) (hV : HasUnboundedImageSet H_X H_X₁ p e)
    (P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁)
    (hcomm_delta : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      e (s.endo x) = (P_s s).endo (e x)) :
    ∀ l₁ ∈ H_X₁.edgeSet, IsBounded H_X (e.symm '' l₁) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Y›
  let ψ₀ : HypergraphHom H_X H_Y := HypergraphHom.const H_X hY_eff b₀
  obtain ⟨V, hV_card, hV_sub, hV_unb⟩ := hV
  have hV_fin : V.Finite := Set.finite_of_encard_eq_coe hV_card
  have hV_ncard : V.ncard = p + 1 := by
    rw [← hV_fin.cast_ncard_eq] at hV_card
    exact_mod_cast hV_card
  have : Fintype V := hV_fin.fintype
  have hV_fcard : Fintype.card V = p + 1 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hV_ncard]
  let vEquiv : Fin (p + 1) ≃ V := (Fintype.equivFinOfCardEq hV_fcard).symm
  let v : Fin (p + 1) → X := fun i ↦ (vEquiv i).1
  have hv_inj : Function.Injective v := Subtype.val_injective.comp vEquiv.injective
  have hv_range : Set.range v = V := by
    ext x
    simp only [Set.mem_range, v]
    constructor
    · rintro ⟨i, rfl⟩; exact (vEquiv i).2
    · intro hx; exact ⟨vEquiv.symm ⟨x, hx⟩, congrArg Subtype.val (vEquiv.apply_symm_apply _)⟩
  have hbounded_miss : ∀ (j : Fin (p + 1)) (s : Set X), s ⊆ V → v j ∉ s → IsBounded H_X s := by
    intro j s hs_sub hj_not
    have hs_sub' : s ⊆ V \ {v j} := fun x hx ↦ ⟨hs_sub hx, fun h ↦ hj_not (h ▸ hx)⟩
    have hcard_miss : (V \ {v j}).encard = p := by
      have hvj : v j ∈ V := (vEquiv j).2
      have h1 : (insert (v j) (V \ {v j})).encard = V.encard := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvj]
      have hnot : v j ∉ V \ {v j} := fun h ↦ h.2 rfl
      rw [Set.encard_insert_of_notMem hnot, hV_card] at h1
      have hfin_m : (V \ {v j}).Finite := hV_fin.subset Set.sdiff_subset
      rw [← hfin_m.cast_ncard_eq] at h1 ⊢
      norm_cast at h1 ⊢
      omega
    exact (hV_sub (V \ {v j}) Set.sdiff_subset hcard_miss).subset hs_sub'
  intro l₁ hl₁
  by_contra hunb
  have hcard_pre : (p + 1 : ℕ∞) ≤ (e.symm '' l₁).encard := by
    rw [e.symm.injective.injOn.encard_image]
    exact hX₁_p.edge_card_ge l₁ hl₁
  obtain ⟨Y₀, hY₀_sub, hY₀_card, hY₀_unb⟩ :=
    exists_unbounded_subset_encard_eq_succ hX_p hcard_pre hunb
  have hY₀_fin : Y₀.Finite := Set.finite_of_encard_eq_coe hY₀_card
  have hY₀_ncard : Y₀.ncard = p + 1 := by
    rw [← hY₀_fin.cast_ncard_eq] at hY₀_card
    exact_mod_cast hY₀_card
  have hcontra : ∀ (φ : HypergraphEnd H_X), V ⊆ φ '' Y₀ → False := by
    intro φ hV_sub_img
    apply hV_unb
    refine ((P_s ⟨φ, ψ₀⟩).endo.toHom.map_edge hl₁).subset ?_
    rintro x₁ ⟨w, hwV, rfl⟩
    obtain ⟨y, hyY₀, rfl⟩ := hV_sub_img hwV
    have hyl₁ : e y ∈ l₁ := by
      obtain ⟨z₁, hz₁, hzy⟩ := hY₀_sub hyY₀
      simpa [← hzy] using hz₁
    exact ⟨e y, hyl₁, (hcomm_delta y ⟨φ, ψ₀⟩).symm⟩
  by_cases hsubcase : ∃ s ⊆ Y₀, s.encard = p ∧ IsBounded H_X s
  · -- Subcase 2 (`main.tex:829-845`).
    obtain ⟨s, hs_sub, hs_card, hs_bdd⟩ := hsubcase
    obtain ⟨r, hr, hsr⟩ := isBounded_iff.mp hs_bdd
    have hs_fin : s.Finite := Set.finite_of_encard_eq_coe hs_card
    have hs_ncard : s.ncard = p := by
      rw [← hs_fin.cast_ncard_eq] at hs_card
      exact_mod_cast hs_card
    have hex_last : ∃ y_last ∈ Y₀, y_last ∉ r := by
      by_contra hall
      push Not at hall
      exact hY₀_unb (isBounded_iff.mpr ⟨r, hr, hall⟩)
    obtain ⟨y_last, hy_last_Y₀, hy_last_notr⟩ := hex_last
    have : Fintype s := hs_fin.fintype
    have hs_fcard : Fintype.card s = p := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hs_ncard]
    let yEquiv : Fin p ≃ s := (Fintype.equivFinOfCardEq hs_fcard).symm
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · exfalso
      apply hV_unb
      have hV_eq : V = {v 0} := by
        rw [← hv_range]
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; rw [Fin.eq_zero i]
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hV_eq, Set.image_singleton]
      exact hX₁_eff.isBounded_singleton (e (v 0))
    · let lastIdx : Fin (p + 1) := Fin.last p
      let penultIdx : Fin (p + 1) := ⟨p - 1, by omega⟩
      let φ_fun : X → X := fun x ↦
        if hx : x ∈ s then
          let i : Fin p := yEquiv.symm ⟨x, hx⟩
          if hlt : i.1 < p - 1 then v ⟨i.1, by omega⟩ else v penultIdx
        else if x ∈ r then v penultIdx
        else v lastIdx
      have hφ_range_V : ∀ x, φ_fun x ∈ V := by
        intro x
        by_cases hx : x ∈ s
        · simp only [φ_fun, hx, ↓reduceDIte]
          split_ifs <;> exact (vEquiv _).2
        · simp only [φ_fun, hx, ↓reduceDIte]
          split_ifs <;> exact (vEquiv _).2
      have hφ_hom : ∀ r' ∈ H_X.edgeSet, IsBounded H_X (φ_fun '' r') := by
        intro r' hr'
        by_cases hrr : r' = r
        · have hrr' : r' = r := hrr
          subst hrr'
          apply hbounded_miss lastIdx (φ_fun '' r') (by rintro _ ⟨x, _, rfl⟩; exact hφ_range_V x)
          rintro ⟨x, hx, hfx⟩
          by_cases hxs : x ∈ s
          · simp only [φ_fun, hxs, ↓reduceDIte] at hfx
            split_ifs at hfx with hlt
            · have := hv_inj hfx
              simp only [Fin.ext_iff, lastIdx, Fin.val_last] at this
              omega
            · have := hv_inj hfx
              simp only [Fin.ext_iff, penultIdx, lastIdx, Fin.val_last] at this
              omega
          · simp only [φ_fun, hxs, hx, ↓reduceDIte, ↓reduceIte] at hfx
            have := hv_inj hfx
            simp only [Fin.ext_iff, penultIdx, lastIdx, Fin.val_last] at this
            omega
        · have hinter_lt : (r' ∩ r).encard < p :=
            (hasPDefinableEdges_iff_inter_lt.mp hX_p).2 r' hr' r hr hrr
          have himg_lt : (φ_fun '' (r' ∩ r)).encard < p :=
            lt_of_le_of_lt (Set.encard_image_le φ_fun (r' ∩ r)) hinter_lt
          let initSet : Set X := (fun i : Fin p ↦ v i.castSucc) '' Set.univ
          have hinit_card : initSet.encard = p := by
            have hinj' : Function.Injective (fun i : Fin p ↦ v i.castSucc) :=
              hv_inj.comp (Fin.castSucc_injective p)
            rw [hinj'.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
              Fintype.card_fin]
          have hex_miss : ∃ i : Fin p, v i.castSucc ∉ φ_fun '' (r' ∩ r) := by
            by_contra hall
            push Not at hall
            have hsub : initSet ⊆ φ_fun '' (r' ∩ r) := by
              rintro _ ⟨i, _, rfl⟩
              exact hall i
            have hle : (p : ℕ∞) ≤ (φ_fun '' (r' ∩ r)).encard :=
              hinit_card ▸ Set.encard_le_encard hsub
            exact (not_le_of_gt himg_lt) hle
          obtain ⟨i, hi_not⟩ := hex_miss
          apply hbounded_miss i.castSucc (φ_fun '' r')
            (by rintro _ ⟨x, _, rfl⟩; exact hφ_range_V x)
          rintro ⟨x, hxr', hfx⟩
          by_cases hxr : x ∈ r
          · exact hi_not ⟨x, ⟨hxr', hxr⟩, hfx⟩
          · have hxs : x ∉ s := fun h ↦ hxr (hsr h)
            simp only [φ_fun, hxs, hxr, ↓reduceDIte, ↓reduceIte] at hfx
            have := hv_inj hfx
            simp only [Fin.ext_iff, Fin.val_castSucc, lastIdx, Fin.val_last] at this
            omega
      let φ : HypergraphEnd H_X := ⟨⟨φ_fun, hφ_hom⟩⟩
      apply hcontra φ
      rw [← hv_range]
      rintro _ ⟨j, rfl⟩
      by_cases hj_last : j = lastIdx
      · subst hj_last
        refine ⟨y_last, hy_last_Y₀, ?_⟩
        have hy_nots : y_last ∉ s := fun h ↦ hy_last_notr (hsr h)
        simp [φ, φ_fun, hy_nots, hy_last_notr]
      · have hj_lt : j.1 < p := by
          have := j.2
          have hne : j.1 ≠ p := fun h ↦ hj_last (Fin.ext h)
          omega
        let i : Fin p := ⟨j.1, hj_lt⟩
        refine ⟨(yEquiv i).1, hs_sub (yEquiv i).2, ?_⟩
        have hsym : yEquiv.symm ⟨(yEquiv i).1, (yEquiv i).2⟩ = i := by
          apply yEquiv.injective
          exact yEquiv.apply_symm_apply (yEquiv i)
        simp only [φ, HypergraphEnd.coe_mk, HypergraphHom.coe_mk, φ_fun, (yEquiv i).2,
          ↓reduceDIte, hsym]
        split_ifs with hlt
        · congr 1
        · congr 1
          apply Fin.ext
          simp only [penultIdx]
          dsimp only [i] at hlt
          omega
  · -- Subcase 1 (`main.tex:814-828`).
    push Not at hsubcase
    have : Fintype Y₀ := hY₀_fin.fintype
    have hY₀_fcard : Fintype.card Y₀ = p + 1 := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hY₀_ncard]
    let yEquiv : Fin (p + 1) ≃ Y₀ := (Fintype.equivFinOfCardEq hY₀_fcard).symm
    let y : Fin (p + 1) → X := fun i ↦ (yEquiv i).1
    have hy_inj : Function.Injective y := Subtype.val_injective.comp yEquiv.injective
    let P_set : Set X := (fun i : Fin p ↦ y i.castSucc) '' Set.univ
    have hP_sub : P_set ⊆ Y₀ := by
      rintro _ ⟨i, _, rfl⟩
      exact (yEquiv i.castSucc).2
    have hP_card : P_set.encard = p := by
      have hinj' : Function.Injective (fun i : Fin p ↦ y i.castSucc) :=
        hy_inj.comp (Fin.castSucc_injective p)
      rw [hinj'.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    have hP_unb : ¬IsBounded H_X P_set := hsubcase P_set hP_sub hP_card
    let lastIdx : Fin (p + 1) := Fin.last p
    let φ_fun : X → X := fun x ↦
      if hx : x ∈ Y₀ then
        let i : Fin (p + 1) := yEquiv.symm ⟨x, hx⟩
        if i = lastIdx then v lastIdx else v i
      else v lastIdx
    have hφ_hom : ∀ r ∈ H_X.edgeSet, IsBounded H_X (φ_fun '' r) := by
      intro r hr
      have hnot_sub : ¬P_set ⊆ r := fun hsub ↦ hP_unb (isBounded_iff.mpr ⟨r, hr, hsub⟩)
      obtain ⟨_, ⟨i, _, rfl⟩, hi_notr⟩ := Set.not_subset.mp hnot_sub
      apply hbounded_miss i.castSucc (φ_fun '' r)
      · rintro _ ⟨x, _, rfl⟩
        by_cases hx : x ∈ Y₀
        · simp only [φ_fun, hx, ↓reduceDIte]
          split_ifs <;> exact (vEquiv _).2
        · simp only [φ_fun, hx, ↓reduceDIte]
          exact (vEquiv _).2
      · rintro ⟨x, hxr, hfx⟩
        by_cases hx : x ∈ Y₀
        · simp only [φ_fun, hx, ↓reduceDIte] at hfx
          split_ifs at hfx with hlast
          · have := hv_inj hfx
            exact (Fin.castSucc_ne_last i) this.symm
          · have heq_idx : yEquiv.symm ⟨x, hx⟩ = i.castSucc := hv_inj hfx
            have hxy : x = y i.castSucc := by
              have := congrArg (fun k ↦ (yEquiv k).1) heq_idx
              simpa [y] using this
            have hmem : y i.castSucc ∈ r := hxy ▸ hxr
            exact hi_notr hmem
        · simp only [φ_fun, hx, ↓reduceDIte] at hfx
          have := hv_inj hfx
          exact (Fin.castSucc_ne_last i) this.symm
    let φ : HypergraphEnd H_X := ⟨⟨φ_fun, hφ_hom⟩⟩
    apply hcontra φ
    rw [← hv_range]
    rintro _ ⟨j, rfl⟩
    refine ⟨y j, (yEquiv j).2, ?_⟩
    have hyj_mem : y j ∈ Y₀ := (yEquiv j).2
    have hsym : yEquiv.symm ⟨y j, hyj_mem⟩ = j := by
      apply yEquiv.injective
      apply Subtype.ext
      exact congrArg Subtype.val (yEquiv.apply_symm_apply ⟨y j, hyj_mem⟩)
    simp only [φ, HypergraphEnd.coe_mk, HypergraphHom.coe_mk, φ_fun, hyj_mem, ↓reduceDIte, hsym]
    split_ifs with hlast
    · rw [hlast]
    · rfl

/-- **Sound Direction `(1) → (2)` of Theorem 3.3** (`\label{thm:main-general}`, `main.tex:739-852`):
for effective `p`-definable hypergraphs, a surjection `f : X → X₁` satisfying
`HasUnboundedImageSet H_X H_X₁ p f`, a map `g : Y → Y₁`, and a surjective semigroup homomorphism
`P_s : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)` compatible with `(f, g)`, `f` is a hypergraph isomorphism,
`g` is a weak epimorphism, `P_s = (f², f × g)`, and `f × g` is surjective. -/
theorem state_iso_and_output_weakEpi_of_compatible_surj [Nonempty X] [Nonempty Y] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_eff : IsEffective H_X) (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_eff : IsEffective H_Y₁) (hY₁_p : HasPDefinableEdges H_Y₁ p)
    {f : X → X₁} (hf_surj : Function.Surjective f)
    (hV : HasUnboundedImageSet H_X H_X₁ p f)
    (g : Y → Y₁)
    (P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁)
    (hP_surj : Function.Surjective P_s)
    (hcomm_delta : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      f (s.endo x) = (P_s s).endo (f x))
    (hcomm_lambda : ∀ (x : X) (s : InputSemigroup H_X H_Y),
      g (s.hom x) = (P_s s).hom (f x)) :
    ∃ (f_iso : HypergraphIso H_X H_X₁) (g_hom : HypergraphHom H_Y H_Y₁),
      ⇑f_iso = f ∧ ⇑g_hom = g ∧ g_hom.IsWeakEpi ∧
      P_s = inducedSemigroupMap f_iso g_hom ∧
      Function.Surjective (inducedHom f_iso g_hom) := by
  have hf_inj : Function.Injective f :=
    state_injective_of_compatible hX_eff hX_p hY_eff hX₁_eff hX₁_p hf_surj hV P_s hcomm_delta
  let e : X ≃ X₁ := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcomm_d' : ∀ x s, e (s.endo x) = (P_s s).endo (e x) := hcomm_delta
  have hcomm_l' : ∀ x s, g (s.hom x) = (P_s s).hom (e x) := hcomm_lambda
  obtain ⟨he_hom, hg_hom⟩ :=
    state_and_output_hom_of_compatible hX_p hY_eff hX₁_eff hX₁_p hY₁_p e g P_s hcomm_d' hcomm_l'
  have he_symm_hom : ∀ l₁ ∈ H_X₁.edgeSet, IsBounded H_X (e.symm '' l₁) :=
    state_symm_hom_of_compatible hX_p hY_eff hX₁_eff hX₁_p e hV P_s hcomm_d'
  let f_iso : HypergraphIso H_X H_X₁ :=
    HypergraphIso.ofBijectiveHom hX_p hX₁_p e he_hom he_symm_hom
  let g_hom : HypergraphHom H_Y H_Y₁ := ⟨g, hg_hom⟩
  have hg_surj : g_hom.IsWeakEpi :=
    HypergraphHom.isWeakEpi_iff.mpr
      (output_surjective_of_compatible_surj hX₁_eff hY₁_eff P_s hP_surj hcomm_lambda)
  have hf_coe : ⇑f_iso = f := funext fun x ↦ by
    simp only [f_iso, HypergraphIso.ofBijectiveHom_apply, e]
    rfl
  have hPs_eq : P_s = inducedSemigroupMap f_iso g_hom := by
    ext s x₁
    · have hc := hcomm_d' (e.symm x₁) s
      simp only [Equiv.apply_symm_apply] at hc
      simpa only [inducedSemigroupMap_endo, inducedEnd_apply, f_iso,
        HypergraphIso.ofBijectiveHom_apply, HypergraphIso.ofBijectiveHom_symm_apply] using hc.symm
    · have hc := hcomm_l' (e.symm x₁) s
      simp only [Equiv.apply_symm_apply] at hc
      simpa only [inducedSemigroupMap_hom, inducedHom_apply, f_iso, g_hom,
        HypergraphIso.ofBijectiveHom_symm_apply, HypergraphHom.coe_mk] using hc.symm
  have hhom_surj : Function.Surjective (inducedHom f_iso g_hom) :=
    (surjective_inducedSemigroupMap_iff f_iso g_hom).mp (hPs_eq ▸ hP_surj)
  exact ⟨f_iso, g_hom, hf_coe, funext fun _ ↦ rfl, hg_surj, hPs_eq, hhom_surj⟩

/-- **Sound Direction `(3) → (2)` of Theorem 3.3**: any epimorphism of universal hypergraphic
automata `γ : AutomatonHom H_X H_Y H_X₁ H_Y₁` with `HasUnboundedImageSet H_X H_X₁ p γ.stateMap`
has `γ.stateMap` an isomorphism, `γ.outputMap` a weak epimorphism, and
`γ.semigroupMap = inducedSemigroupMap f_iso γ.outputMap`. -/
theorem automaton_epi_implies_iso_and_weakEpi [Nonempty X] [Nonempty Y] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_eff : IsEffective H_X) (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_eff : IsEffective H_Y₁) (hY₁_p : HasPDefinableEdges H_Y₁ p)
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) (hγ : γ.IsEpi)
    (hV : HasUnboundedImageSet H_X H_X₁ p γ.stateMap) :
    ∃ (f_iso : HypergraphIso H_X H_X₁),
      f_iso.toHom = γ.stateMap ∧ γ.outputMap.IsWeakEpi ∧
      γ.semigroupMap = inducedSemigroupMap f_iso γ.outputMap ∧
      Function.Surjective (inducedHom f_iso γ.outputMap) := by
  have hγ' := AutomatonHom.isEpi_iff.mp hγ
  obtain ⟨f_iso, g_hom, hf_eq, hg_eq, hg_weak, hPs_eq, hhom_surj⟩ :=
    state_iso_and_output_weakEpi_of_compatible_surj hX_eff hX_p hY_eff hX₁_eff hX₁_p hY₁_eff hY₁_p
      hγ'.1 hV γ.outputMap γ.semigroupMap hγ'.2.1 γ.comm_delta γ.comm_lambda
  have hg_hom_eq : g_hom = γ.outputMap := DFunLike.coe_injective hg_eq
  subst hg_hom_eq
  refine ⟨f_iso, ?_, hg_weak, hPs_eq, hhom_surj⟩
  ext x
  rw [HypergraphIso.toHom_apply]
  exact congrFun hf_eq x

/-- **Exact corrected equivalence for Theorem 3.3**:
for effective `p`-definable hypergraphs, a surjection `f : X → X₁` with
`HasUnboundedImageSet H_X H_X₁ p f`, and a map `g : Y → Y₁`, the following are equivalent:
(1) there exists a surjective semigroup homomorphism `P_s : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)`
    compatible with `(f, g)`;
(2) `f` underlies a hypergraph isomorphism `f_iso : H_X ≃ H_X₁`, `g` underlies a weak epimorphism
    `g_hom : H_Y → H_Y₁`, and the induced map `f_iso × g_hom` is surjective onto `Hom(H_X₁, H_Y₁)`;
(3) there exists an epimorphism of automata `γ : Atm(H_X, H_Y) → Atm(H_X₁, H_Y₁)` with
    `stateMap = f` and `outputMap = g`. -/
theorem main_general_corrected_tfae [Nonempty X] [Nonempty Y] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_eff : IsEffective H_X) (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_eff : IsEffective H_Y₁) (hY₁_p : HasPDefinableEdges H_Y₁ p)
    {f : X → X₁} (hf_surj : Function.Surjective f)
    (hV : HasUnboundedImageSet H_X H_X₁ p f)
    (g : Y → Y₁) :
    ((∃ P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁,
        Function.Surjective P_s ∧
        (∀ x s, f (s.endo x) = (P_s s).endo (f x)) ∧
        (∀ x s, g (s.hom x) = (P_s s).hom (f x))) ↔
     (∃ (f_iso : HypergraphIso H_X H_X₁) (g_hom : HypergraphHom H_Y H_Y₁),
        ⇑f_iso = f ∧ ⇑g_hom = g ∧ g_hom.IsWeakEpi ∧
        Function.Surjective (inducedHom f_iso g_hom))) ∧
    ((∃ P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁,
        Function.Surjective P_s ∧
        (∀ x s, f (s.endo x) = (P_s s).endo (f x)) ∧
        (∀ x s, g (s.hom x) = (P_s s).hom (f x))) ↔
     (∃ γ : AutomatonHom H_X H_Y H_X₁ H_Y₁,
        γ.IsEpi ∧ ⇑γ.stateMap = f ∧ ⇑γ.outputMap = g)) := by
  have h12 : (∃ P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁,
        Function.Surjective P_s ∧
        (∀ x s, f (s.endo x) = (P_s s).endo (f x)) ∧
        (∀ x s, g (s.hom x) = (P_s s).hom (f x))) →
      (∃ (f_iso : HypergraphIso H_X H_X₁) (g_hom : HypergraphHom H_Y H_Y₁),
        ⇑f_iso = f ∧ ⇑g_hom = g ∧ g_hom.IsWeakEpi ∧
        Function.Surjective (inducedHom f_iso g_hom)) := by
    rintro ⟨P_s, hPs, hd, hl⟩
    obtain ⟨f_iso, g_hom, hf, hg, hweak, _, hhom⟩ :=
      state_iso_and_output_weakEpi_of_compatible_surj hX_eff hX_p hY_eff hX₁_eff hX₁_p
        hY₁_eff hY₁_p hf_surj hV g P_s hPs hd hl
    exact ⟨f_iso, g_hom, hf, hg, hweak, hhom⟩
  have h23 : (∃ (f_iso : HypergraphIso H_X H_X₁) (g_hom : HypergraphHom H_Y H_Y₁),
        ⇑f_iso = f ∧ ⇑g_hom = g ∧ g_hom.IsWeakEpi ∧
        Function.Surjective (inducedHom f_iso g_hom)) →
      (∃ γ : AutomatonHom H_X H_Y H_X₁ H_Y₁,
        γ.IsEpi ∧ ⇑γ.stateMap = f ∧ ⇑γ.outputMap = g) := by
    rintro ⟨f_iso, g_hom, hf, hg, hweak, hhom⟩
    refine ⟨inducedAutomatonHom f_iso g_hom, ?_, ?_, ?_⟩
    · exact (inducedAutomatonHom_isEpi_of_surjective_inducedHom f_iso g_hom hweak hhom).2
    · ext x
      simp only [inducedAutomatonHom_stateMap, HypergraphIso.toHom_apply]
      exact congrFun hf x
    · simp only [inducedAutomatonHom_outputMap]
      exact hg
  have h31 : (∃ γ : AutomatonHom H_X H_Y H_X₁ H_Y₁,
        γ.IsEpi ∧ ⇑γ.stateMap = f ∧ ⇑γ.outputMap = g) →
      (∃ P_s : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁,
        Function.Surjective P_s ∧
        (∀ x s, f (s.endo x) = (P_s s).endo (f x)) ∧
        (∀ x s, g (s.hom x) = (P_s s).hom (f x))) := by
    rintro ⟨γ, hγ, hf, hg⟩
    refine ⟨γ.semigroupMap, (AutomatonHom.isEpi_iff.mp hγ).2.1, ?_, ?_⟩
    · intro x s; rw [← hf]; exact γ.comm_delta x s
    · intro x s; rw [← hf, ← hg]; exact γ.comm_lambda x s
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨fun h1 ↦ h23 (h12 h1), h31⟩⟩

end Theorem3_3

section RepairedProposition4_1

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- When `f : H_X ≃ H_X₁` is an isomorphism, `H_X₁` and `H_Y₁` have `p`-definable edges (`H_X₁`
effective on nonempty `X₁`), and `f × g` is surjective onto `Hom(H_X₁, H_Y₁)`, the edge-set
cardinality satisfies `|E(H_Y₁)| ≤ |E(H_Y)|`. -/
theorem card_edgeSet_output_le_of_surjective_inducedHom [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_p : HasPDefinableEdges H_Y₁ p)
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (hsurj : Function.Surjective (inducedHom f g)) :
    Cardinal.lift.{v} (Cardinal.mk H_Y₁.edgeSet) ≤
      Cardinal.lift.{v₁} (Cardinal.mk H_Y.edgeSet) := by
  classical
  obtain ⟨e₁, he₁⟩ := hX₁_eff.edgeSet_nonempty
  have he₁_card : (p + 1 : ℕ∞) ≤ e₁.encard := hX₁_p.edge_card_ge e₁ he₁
  have hex_r : ∀ l₁ : H_Y₁.edgeSet, ∃ r : H_Y.edgeSet,
      g '' r.1 ⊆ l₁.1 ∧ (p + 1 : ℕ∞) ≤ (g '' r.1).encard := by
    intro ⟨l₁, hl₁⟩
    obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq (hY₁_p.edge_card_ge l₁ hl₁)
    have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
    have ht_ne : t.Nonempty := Set.encard_pos.mp (ht_card ▸ by exact_mod_cast Nat.succ_pos p)
    obtain ⟨α, hα_img, hα_range⟩ :=
      exists_map_image_eq_of_encard_le ht_ne ht_fin (ht_card.symm ▸ he₁_card)
    let ψ₁ : HypergraphHom H_X₁ H_Y₁ :=
      HypergraphHom.ofRangeBounded α (isBounded_iff.mpr ⟨l₁, hl₁, hα_range.trans ht_sub⟩)
    obtain ⟨ψ, hψ⟩ := hsurj ψ₁
    have hf_edge : f.symm '' e₁ ∈ H_X.edgeSet := (f.symm.map_edge_iff e₁).mp he₁
    obtain ⟨r, hr, hψr⟩ := isBounded_iff.mp (ψ.map_edge hf_edge)
    obtain ⟨l₁', hl₁', hgr⟩ := isBounded_iff.mp (g.map_edge hr)
    have ht_in_gr : t ⊆ g '' r := by
      intro y hy
      rw [← hα_img] at hy
      obtain ⟨x₁, hx₁, rfl⟩ := hy
      refine ⟨ψ (f.symm x₁), hψr (Set.mem_image_of_mem ψ (Set.mem_image_of_mem f.symm hx₁)), ?_⟩
      have hval := congrFun (congrArg DFunLike.coe hψ) x₁
      simpa only [inducedHom_apply, ψ₁, HypergraphHom.ofRangeBounded_apply] using hval
    have hl₁_eq : l₁ = l₁' := by
      apply hY₁_p.eq_of_inter_ge hl₁ hl₁'
      have hsub : t ⊆ l₁ ∩ l₁' := Set.subset_inter ht_sub (ht_in_gr.trans hgr)
      exact le_trans (by exact_mod_cast Nat.le_succ p) (ht_card ▸ Set.encard_le_encard hsub)
    exact ⟨⟨r, hr⟩, hl₁_eq ▸ hgr, ht_card ▸ Set.encard_le_encard ht_in_gr⟩
  let Φ : H_Y₁.edgeSet → H_Y.edgeSet := fun l₁ ↦ Classical.choose (hex_r l₁)
  have hΦ_inj : Function.Injective Φ := by
    intro l₁ l₂ hEq
    have h₁ := Classical.choose_spec (hex_r l₁)
    have h₂ := Classical.choose_spec (hex_r l₂)
    have hsame : g '' (Φ l₁).1 = g '' (Φ l₂).1 := congrArg (fun r : H_Y.edgeSet ↦ g '' r.1) hEq
    apply Subtype.ext
    apply hY₁_p.eq_of_inter_ge l₁.2 l₂.2
    have hsub : g '' (Φ l₁).1 ⊆ l₁.1 ∩ l₂.1 := Set.subset_inter h₁.1 (hsame ▸ h₂.1)
    exact le_trans (by exact_mod_cast Nat.le_succ p) (h₁.2.trans (Set.encard_le_encard hsub))
  exact Cardinal.lift_mk_le'.mpr ⟨⟨Φ, hΦ_inj⟩⟩

/-- **Repaired Proposition 4.1 (`\label{prop0state0rigid}`, `main.tex:895-910`)**:
under the non-triviality hypothesis `HasUnboundedImageSet H_X H_X₁ p γ.stateMap`, any epimorphism
`γ : Atm(H_X, H_Y) → Atm(H_X₁, H_Y₁)` satisfies:
1. state rigidity: `γ.stateMap` is an isomorphism, with `|X| = |X₁|` and `|E(H_X)| = |E(H_X₁)|`;
2. output compression: `γ.outputMap` is a weak epimorphism with `|Y₁| ≤ |Y|` and
   `|E(H_Y₁)| ≤ |E(H_Y)|`. -/
theorem state_rigidity_and_edge_card_le [Nonempty X] [Nonempty Y] [Nonempty X₁]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁} {p : ℕ}
    (hX_eff : IsEffective H_X) (hX_p : HasPDefinableEdges H_X p)
    (hY_eff : IsEffective H_Y)
    (hX₁_eff : IsEffective H_X₁) (hX₁_p : HasPDefinableEdges H_X₁ p)
    (hY₁_eff : IsEffective H_Y₁) (hY₁_p : HasPDefinableEdges H_Y₁ p)
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) (hγ : γ.IsEpi)
    (hV : HasUnboundedImageSet H_X H_X₁ p γ.stateMap) :
    (∃ f_iso : HypergraphIso H_X H_X₁, f_iso.toHom = γ.stateMap) ∧
    Cardinal.lift.{u₁} (Cardinal.mk X) = Cardinal.lift.{u} (Cardinal.mk X₁) ∧
    Cardinal.lift.{u₁} (Cardinal.mk H_X.edgeSet) =
      Cardinal.lift.{u} (Cardinal.mk H_X₁.edgeSet) ∧
    γ.outputMap.IsWeakEpi ∧
    Cardinal.lift.{v} (Cardinal.mk Y₁) ≤ Cardinal.lift.{v₁} (Cardinal.mk Y) ∧
    Cardinal.lift.{v} (Cardinal.mk H_Y₁.edgeSet) ≤
      Cardinal.lift.{v₁} (Cardinal.mk H_Y.edgeSet) := by
  obtain ⟨f_iso, hf_eq, hg_weak, _, hhom_surj⟩ :=
    automaton_epi_implies_iso_and_weakEpi hX_eff hX_p hY_eff hX₁_eff hX₁_p hY₁_eff hY₁_p γ hγ hV
  refine ⟨⟨f_iso, hf_eq⟩, Cardinal.lift_mk_eq'.mpr ⟨f_iso.toEquiv⟩,
    Cardinal.lift_mk_eq'.mpr ⟨f_iso.edgeEquiv⟩, hg_weak, ?_, ?_⟩
  · exact Cardinal.lift_mk_le'.mpr ⟨⟨Function.surjInv hg_weak.surjective,
      Function.injective_surjInv hg_weak.surjective⟩⟩
  · exact card_edgeSet_output_le_of_surjective_inducedHom hX₁_eff hX₁_p hY₁_p
      f_iso γ.outputMap hhom_surj

end RepairedProposition4_1

end Papers.arxiv_2606_19394
