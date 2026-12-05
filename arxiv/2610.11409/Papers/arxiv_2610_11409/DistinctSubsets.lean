module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianying Xie, "A linear upper bound for
   Berge saturation numbers", arXiv:2610.11409, https://arxiv.org/abs/2610.11409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric

/-!
# Choosing Distinct Subsets Preserving Incidence Matchings

This module formalizes the subset-family distinctification lemma from
Section 2.1 of Tianying Xie's *A linear upper bound for Berge saturation numbers*
(`arXiv:2610.11409`): given an indexed family `P : Fin r → Finset α` of subsets of `S` with
`#(P i) ≤ t`, `t ≤ #S`, and `r ≤ (#S).choose t`, there exists an injective family
`P' : Fin r → Finset α` of `t`-subsets of `S` preserving all bipartite incidence-graph matchings.

## Main declarations

- `Papers.arxiv_2610_11409.HasSubsetMatching`: existence of an injective assignment
  `ρ : Q ↪ Fin r` with `z.1 ∈ P (ρ z)` for every `z : Q` (a matching saturating `Q` in the
  incidence graph of `P`).
- `Papers.arxiv_2610_11409.hasSubsetMatching_def`,
  `Papers.arxiv_2610_11409.hasSubsetMatching_iff`,
  `Papers.arxiv_2610_11409.HasSubsetMatching.mono_subset`,
  `Papers.arxiv_2610_11409.HasSubsetMatching.mono_sets`,
  `Papers.arxiv_2610_11409.hasSubsetMatching_empty`,
  `Papers.arxiv_2610_11409.HasSubsetMatching.card_le`.
- `Papers.arxiv_2610_11409.exists_distinct_subsets_preserving_matching`: matching-preserving
  distinctification of indexed subsets, proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `A_linear_upper_bound_for_Berge_saturation_numbers.tex`
  (`arXiv:2610.11409`, Section 2.1):
  - `\label{lem:distinct}`: `Papers.arxiv_2610_11409.exists_distinct_subsets_preserving_matching`
    (also allowing `r = 0`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2610_11409

/-! ### 1. Incidence-Graph Matchings for Indexed Subset Families -/

/-- A subset `Q : Finset α` has a matching in the bipartite incidence graph of
`P : Fin r → Finset α` if there is an injection `ρ : Q ↪ Fin r` such that `z.1 ∈ P (ρ z)` for
every `z : Q`. -/
def HasSubsetMatching {α : Type*} {r : ℕ} (P : Fin r → Finset α) (Q : Finset α) : Prop :=
  ∃ ρ : Q ↪ Fin r, ∀ z : Q, z.1 ∈ P (ρ z)

/-- Definitional unfolding of `HasSubsetMatching`. -/
theorem hasSubsetMatching_def {α : Type*} {r : ℕ} (P : Fin r → Finset α) (Q : Finset α) :
    HasSubsetMatching P Q = ∃ ρ : Q ↪ Fin r, ∀ z : Q, z.1 ∈ P (ρ z) := by
  rfl

/-- Characterization of `HasSubsetMatching P Q`. -/
@[grind =]
theorem hasSubsetMatching_iff {α : Type*} {r : ℕ} (P : Fin r → Finset α) (Q : Finset α) :
    HasSubsetMatching P Q ↔ ∃ ρ : Q ↪ Fin r, ∀ z : Q, z.1 ∈ P (ρ z) := by
  rfl

/-- Monotonicity of `HasSubsetMatching` under passing to a subset `Q' ⊆ Q`. -/
theorem HasSubsetMatching.mono_subset {α : Type*} {r : ℕ} {P : Fin r → Finset α}
    {Q Q' : Finset α} (hsub : Q' ⊆ Q) (h : HasSubsetMatching P Q) :
    HasSubsetMatching P Q' := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨⟨fun z ↦ ρ ⟨z.1, hsub z.2⟩, fun a b hab ↦ ?_⟩, fun z ↦ hρ ⟨z.1, hsub z.2⟩⟩
  exact Subtype.ext (Subtype.mk.inj (ρ.injective hab))

/-- Monotonicity of `HasSubsetMatching` under enlarging each set in the family `P`. -/
theorem HasSubsetMatching.mono_sets {α : Type*} {r : ℕ} {P P' : Fin r → Finset α}
    {Q : Finset α} (hsub : ∀ i, P i ⊆ P' i) (h : HasSubsetMatching P Q) :
    HasSubsetMatching P' Q := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, fun z ↦ hsub (ρ z) (hρ z)⟩

/-- The empty subset always admits a matching in any family `P`. -/
@[simp]
theorem hasSubsetMatching_empty {α : Type*} {r : ℕ} (P : Fin r → Finset α) :
    HasSubsetMatching P ∅ := by
  exact ⟨⟨fun z ↦ absurd z.2 (Finset.notMem_empty z.1),
    fun a _ _ ↦ absurd a.2 (Finset.notMem_empty a.1)⟩,
   fun z ↦ absurd z.2 (Finset.notMem_empty z.1)⟩

/-- Any subset admitting a matching in `P : Fin r → Finset α` has cardinality at most `r`. -/
theorem HasSubsetMatching.card_le {α : Type*} {r : ℕ} {P : Fin r → Finset α}
    {Q : Finset α} (h : HasSubsetMatching P Q) : #Q ≤ r := by
  obtain ⟨ρ, -⟩ := h
  simpa using Fintype.card_le_of_embedding ρ

/-! ### 2. Enlargement, Elementary Swap, and Johnson-Graph Geodesic Moves -/

private lemma exists_enlarged_subsets {α : Type*} {S : Finset α} {r t : ℕ}
    (P : Fin r → Finset α) (hsub : ∀ i, P i ⊆ S) (hcard : ∀ i, #(P i) ≤ t)
    (ht : t ≤ #S) :
    ∃ P₀ : Fin r → Finset α,
      (∀ i, P i ⊆ P₀ i) ∧ (∀ i, P₀ i ⊆ S ∧ #(P₀ i) = t) := by
  classical
  have hstep : ∀ i : Fin r, ∃ T : Finset α, P i ⊆ T ∧ T ⊆ S ∧ #T = t := by
    intro i
    have hsdiff_card : t - #(P i) ≤ #(S \ P i) := by
      rw [Finset.card_sdiff_of_subset (hsub i)]
      have := hcard i
      omega
    obtain ⟨E, hES, hEcard⟩ := Finset.exists_subset_card_eq hsdiff_card
    have hdisj : Disjoint (P i) E :=
      disjoint_sdiff_self_right.mono_right hES
    refine ⟨P i ∪ E, Finset.subset_union_left,
      Finset.union_subset (hsub i) (hES.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    have := hcard i
    omega
  choose P₀ hP₀ using hstep
  exact ⟨P₀, fun i ↦ (hP₀ i).1, fun i ↦ ⟨(hP₀ i).2.1, (hP₀ i).2.2⟩⟩

private lemma swap_preserves_matching {α : Type*} {r : ℕ}
    {P P' : Fin r → Finset α} {i j : Fin r} (hne : i ≠ j) (heq : P i = P j)
    {x y : α} (hPi : P' i = by classical exact insert y ((P i).erase x))
    (hPother : ∀ k, k ≠ i → P' k = P k) (Q : Finset α)
    (hmatch : HasSubsetMatching P Q) : HasSubsetMatching P' Q := by
  classical
  obtain ⟨ρ, hρ⟩ := hmatch
  by_cases hxi : ∃ z : Q, ρ z = i ∧ z.1 = x
  · obtain ⟨z₀, hz₀_rho, hz₀_val⟩ := hxi
    refine ⟨ρ.trans (Equiv.swap i j).toEmbedding, fun z ↦ ?_⟩
    by_cases hzi : ρ z = i
    · rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hzi, Equiv.swap_apply_left,
        hPother j hne.symm, ← heq, ← hzi]
      exact hρ z
    · by_cases hzj : ρ z = j
      · have hzz₀ : z ≠ z₀ := fun h ↦ hne (hz₀_rho.symm.trans (h ▸ hzj))
        have hzx : z.1 ≠ x := fun h ↦ hzz₀ (Subtype.ext (h.trans hz₀_val.symm))
        have hzP : z.1 ∈ P i := by rw [heq, ← hzj]; exact hρ z
        rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hzj, Equiv.swap_apply_right,
          hPi]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzP⟩)
      · rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.swap_apply_of_ne_of_ne hzi hzj, hPother (ρ z) hzi]
        exact hρ z
  · refine ⟨ρ, fun z ↦ ?_⟩
    by_cases hzi : ρ z = i
    · have hzx : z.1 ≠ x := fun h ↦ hxi ⟨z, hzi, h⟩
      rw [hzi, hPi]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzi ▸ hρ z⟩)
    · rw [hPother (ρ z) hzi]
      exact hρ z

private def toAlpha {α : Type*} {S : Finset α} {t : ℕ}
    (u : {U : Finset S // U.card = t}) : Finset α :=
  u.1.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma toAlpha_injective {α : Type*} {S : Finset α} {t : ℕ} :
    Function.Injective (toAlpha (S := S) (t := t)) := by
  intro u v huv
  exact Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ huv)

private lemma toAlpha_subset {α : Type*} {S : Finset α} {t : ℕ}
    (u : {U : Finset S // U.card = t}) : toAlpha u ⊆ S := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact a.2

private lemma toAlpha_card {α : Type*} {S : Finset α} {t : ℕ}
    (u : {U : Finset S // U.card = t}) : #(toAlpha u) = t := by
  rw [toAlpha, Finset.card_map, u.2]

private lemma adj_johnsonGraph_toAlpha_eq_insert_erase {α : Type*} [DecidableEq α]
    {S : Finset α} {t : ℕ} {u v : {U : Finset S // U.card = t}}
    (hadj : (SimpleGraph.johnsonGraph S t).Adj u v) :
    ∃ x y : α, x ∈ toAlpha u ∧ y ∈ S \ toAlpha u ∧
      toAlpha v = insert y ((toAlpha u).erase x) := by
  have hinter : (u.1 ∩ v.1).card + 1 = t := by
    convert (SimpleGraph.johnsonGraph_adj t u v).mp hadj
  have hsd_uv : (u.1 \ v.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter u.1 v.1
    rw [u.2] at h
    omega
  have hsd_vu : (v.1 \ u.1).card = 1 := by
    have h := Finset.card_sdiff_add_card_inter v.1 u.1
    rw [v.2, Finset.inter_comm] at h
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hsd_uv
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hsd_vu
  have hx₀_mem : x₀ ∈ u.1 \ v.1 := hx₀ ▸ Finset.mem_singleton_self x₀
  have hy₀_mem : y₀ ∈ v.1 \ u.1 := hy₀ ▸ Finset.mem_singleton_self y₀
  have hx₀u : x₀ ∈ u.1 := (Finset.mem_sdiff.mp hx₀_mem).1
  have hx₀v : x₀ ∉ v.1 := (Finset.mem_sdiff.mp hx₀_mem).2
  have hy₀v : y₀ ∈ v.1 := (Finset.mem_sdiff.mp hy₀_mem).1
  have hy₀u : y₀ ∉ u.1 := (Finset.mem_sdiff.mp hy₀_mem).2
  have hv_eq : v.1 = insert y₀ (u.1.erase x₀) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hzv
      by_cases hzy : z = y₀
      · exact Or.inl hzy
      · refine Or.inr ⟨fun hzx ↦ hx₀v (hzx ▸ hzv), ?_⟩
        by_contra hzu
        have hz_mem : z ∈ v.1 \ u.1 := Finset.mem_sdiff.mpr ⟨hzv, hzu⟩
        rw [hy₀, Finset.mem_singleton] at hz_mem
        exact hzy hz_mem
    · rintro (rfl | ⟨hzx, hzu⟩)
      · exact hy₀v
      · by_contra hzv
        have hz_mem : z ∈ u.1 \ v.1 := Finset.mem_sdiff.mpr ⟨hzu, hzv⟩
        rw [hx₀, Finset.mem_singleton] at hz_mem
        exact hzx hz_mem
  refine ⟨x₀.1, y₀.1, ?_, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨x₀, hx₀u, rfl⟩
  · refine Finset.mem_sdiff.mpr ⟨y₀.2, fun hy_mem ↦ ?_⟩
    obtain ⟨a, hau, ha⟩ := Finset.mem_map.mp hy_mem
    exact hy₀u ((Subtype.ext ha) ▸ hau)
  · rw [toAlpha, hv_eq, Finset.map_insert, Finset.map_erase]
    rfl

private lemma update_adj_preserves_matching {α : Type*} [DecidableEq α] {S : Finset α}
    {r t : ℕ} (f : Fin r → {U : Finset S // U.card = t}) {i j : Fin r}
    (hne : i ≠ j) (heq : f i = f j) {v : {U : Finset S // U.card = t}}
    (hadj : (SimpleGraph.johnsonGraph S t).Adj (f i) v) (Q : Finset α)
    (hmatch : HasSubsetMatching (toAlpha ∘ f) Q) :
    HasSubsetMatching (toAlpha ∘ Function.update f i v) Q := by
  obtain ⟨x, y, _, _, hval⟩ := adj_johnsonGraph_toAlpha_eq_insert_erase hadj
  refine swap_preserves_matching hne (congrArg toAlpha heq) (x := x) (y := y) ?_ ?_ Q hmatch
  · dsimp only [Function.comp_apply]
    rw [Function.update_self]
    convert hval
  · intro k hk
    dsimp only [Function.comp_apply]
    rw [Function.update_of_ne hk]

private lemma image_update_of_eq_target {r : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin r → β) (i j : Fin r) (hne : i ≠ j) (heq : f i = f j) (v : β) :
    Finset.univ.image (Function.update f i v) = insert v (Finset.univ.image f) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne k i with rfl | hki
    · exact Or.inl (Function.update_self k v f)
    · rw [Function.update_of_ne hki]; exact Or.inr ⟨k, rfl⟩
  · rintro (hw | ⟨k, hw⟩)
    · exact ⟨i, by rw [Function.update_self, hw]⟩
    · rcases eq_or_ne k i with rfl | hki
      · exact ⟨j, by rw [Function.update_of_ne hne.symm]; exact heq.symm.trans hw⟩
      · exact ⟨k, by rw [Function.update_of_ne hki, hw]⟩

private lemma image_update_of_mem_image {r : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin r → β) (i j : Fin r) (hne : i ≠ j) (heq : f i = f j) {v : β}
    (hv : v ∈ Finset.univ.image f) :
    Finset.univ.image (Function.update f i v) = Finset.univ.image f := by
  rw [image_update_of_eq_target f i j hne heq v, Finset.insert_eq_of_mem hv]

private lemma move_along_walk {α : Type*} [DecidableEq α] {S : Finset α} {r t : ℕ}
    {u v : {U : Finset S // U.card = t}} (p : (SimpleGraph.johnsonGraph S t).Walk u v)
    (f : Fin r → {U : Finset S // U.card = t}) (i₀ j₀ : Fin r) (hne : i₀ ≠ j₀)
    (hi₀ : f i₀ = u) (hj₀ : f j₀ = u) (hv : v ∉ Finset.univ.image f)
    (hsupp : ∀ w ∈ p.support, w ≠ v → w ∈ Finset.univ.image f) :
    ∃ f' : Fin r → {U : Finset S // U.card = t},
      Finset.univ.image f' = insert v (Finset.univ.image f) ∧
        ∀ Q : Finset α, HasSubsetMatching (toAlpha ∘ f) Q →
          HasSubsetMatching (toAlpha ∘ f') Q := by
  induction p generalizing f i₀ j₀ with
  | @nil u =>
    exact absurd (hi₀ ▸ Finset.mem_image_of_mem f (Finset.mem_univ i₀)) hv
  | @cons u u' v hadj q ih =>
    let f₁ := Function.update f i₀ u'
    have hmatch₁ : ∀ Q : Finset α,
        HasSubsetMatching (toAlpha ∘ f) Q → HasSubsetMatching (toAlpha ∘ f₁) Q :=
      update_adj_preserves_matching f hne (hi₀.trans hj₀.symm) (hi₀ ▸ hadj)
    by_cases huv : u' = v
    · subst huv
      exact ⟨f₁, image_update_of_eq_target f i₀ j₀ hne (hi₀.trans hj₀.symm) u', hmatch₁⟩
    · have hu'_mem : u' ∈ Finset.univ.image f := by
        refine hsupp u' ?_ huv
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem u q.start_mem_support
      obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp hu'_mem
      have hij₁ : i₀ ≠ j₁ := fun h ↦
        hadj.ne (hi₀.symm.trans ((congrArg f h).trans hj₁))
      have himg₁ : Finset.univ.image f₁ = Finset.univ.image f :=
        image_update_of_mem_image f i₀ j₀ hne (hi₀.trans hj₀.symm) hu'_mem
      have hv₁ : v ∉ Finset.univ.image f₁ := by rwa [himg₁]
      have hsupp₁ : ∀ w ∈ q.support, w ≠ v → w ∈ Finset.univ.image f₁ := by
        intro w hw hwv
        rw [himg₁]
        exact hsupp w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u hw) hwv
      obtain ⟨f', hf'_img, hf'_match⟩ := ih f₁ i₀ j₁ hij₁ (Function.update_self i₀ u' f)
        (by dsimp only [f₁]; rw [Function.update_of_ne hij₁.symm, hj₁]) hv₁ hsupp₁
      exact ⟨f', hf'_img.trans (by rw [himg₁]), fun Q hQ ↦ hf'_match Q (hmatch₁ Q hQ)⟩

private lemma step_increase_occupied {α : Type*} {S : Finset α} {r t : ℕ}
    (hr : r ≤ (#S).choose t) (f : Fin r → {U : Finset S // U.card = t})
    (hnot : ¬ Function.Injective f) :
    ∃ f' : Fin r → {U : Finset S // U.card = t},
      by classical exact #(Finset.univ.image f') = #(Finset.univ.image f) + 1 ∧
        ∀ Q : Finset α, HasSubsetMatching (toAlpha ∘ f) Q →
          HasSubsetMatching (toAlpha ∘ f') Q := by
  classical
  have hpair : ∃ i₀ j₀ : Fin r, i₀ ≠ j₀ ∧ f i₀ = f j₀ := by
    by_contra h
    push Not at h
    exact hnot (fun i j hij ↦ by_contra fun hne ↦ h i j hne hij)
  obtain ⟨i₀, j₀, hne, heq⟩ := hpair
  have hlt_r : #(Finset.univ.image f) < r := by
    have hle : #(Finset.univ.image f) ≤ r := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := f)
    have hne_card : #(Finset.univ.image f) ≠ r := by
      intro hcard
      have hinj_on : Set.InjOn f (Finset.univ : Finset (Fin r)) :=
        Finset.card_image_iff.mp (by simpa using hcard)
      exact hnot (fun a b hab ↦ hinj_on (Finset.mem_univ a) (Finset.mem_univ b) hab)
    omega
  let unocc : Finset {U : Finset S // U.card = t} := Finset.univ \ Finset.univ.image f
  have hcard_univ : #(Finset.univ : Finset {U : Finset S // U.card = t}) = (#S).choose t := by
    rw [Finset.card_univ, SimpleGraph.card_finset_card_eq, Fintype.card_coe]
  have hunocc_ne : unocc.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ]
    omega
  obtain ⟨v, hv_mem, hv_min⟩ :=
    unocc.exists_min_image (fun w ↦ (SimpleGraph.johnsonGraph S t).dist (f i₀) w) hunocc_ne
  have hv_not : v ∉ Finset.univ.image f := (Finset.mem_sdiff.mp hv_mem).2
  obtain ⟨p, -, hp_len⟩ := SimpleGraph.exists_path_johnsonGraph_length_eq (f i₀) v
  have hp_dist : p.length = (SimpleGraph.johnsonGraph S t).dist (f i₀) v := by
    rw [hp_len, SimpleGraph.dist_johnsonGraph]
  have hsupp : ∀ w ∈ p.support, w ≠ v → w ∈ Finset.univ.image f := by
    intro w hw hwv
    by_contra hw_not
    have hw_unocc : w ∈ unocc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩
    have hmin_w := hv_min w hw_unocc
    have hdist_w : (SimpleGraph.johnsonGraph S t).dist (f i₀) w ≤ (p.takeUntil w hw).length :=
      SimpleGraph.dist_le (p.takeUntil w hw)
    have hlen_add : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hw]
    have hdrop_pos : 0 < (p.dropUntil w hw).length :=
      Nat.pos_of_ne_zero fun h0 ↦ hwv (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    omega
  obtain ⟨f', hf'_img, hf'_match⟩ := move_along_walk p f i₀ j₀ hne rfl heq.symm hv_not hsupp
  refine ⟨f', ?_, hf'_match⟩
  convert (by rw [hf'_img, Finset.card_insert_of_notMem hv_not] :
    #(Finset.univ.image f') = #(Finset.univ.image f) + 1)

private lemma exists_injective_preserving_matching {α : Type*}
    {S : Finset α} {r t : ℕ} (hr : r ≤ (#S).choose t)
    (f₀ : Fin r → {U : Finset S // U.card = t}) :
    ∃ f' : Fin r → {U : Finset S // U.card = t},
      Function.Injective f' ∧
        ∀ Q : Finset α, HasSubsetMatching (toAlpha ∘ f₀) Q →
          HasSubsetMatching (toAlpha ∘ f') Q := by
  classical
  suffices h : ∀ m (f : Fin r → {U : Finset S // U.card = t}),
      r - #(Finset.univ.image f) = m →
      ∃ f' : Fin r → {U : Finset S // U.card = t},
        Function.Injective f' ∧
          ∀ Q : Finset α, HasSubsetMatching (toAlpha ∘ f) Q →
            HasSubsetMatching (toAlpha ∘ f') Q from
    h _ f₀ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro f hm
    by_cases hinj : Function.Injective f
    · exact ⟨f, hinj, fun _ hQ ↦ hQ⟩
    · have hlt_r : #(Finset.univ.image f) < r := by
        have hle : #(Finset.univ.image f) ≤ r := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := f)
        have hne_card : #(Finset.univ.image f) ≠ r := by
          intro hcard
          have hinj_on : Set.InjOn f (Finset.univ : Finset (Fin r)) :=
            Finset.card_image_iff.mp (by simpa using hcard)
          exact hinj (fun a b hab ↦ hinj_on (Finset.mem_univ a) (Finset.mem_univ b) hab)
        omega
      obtain ⟨f₁, hf₁_card, hf₁_match⟩ := step_increase_occupied hr f hinj
      have hm' : r - #(Finset.univ.image f₁) < m := by
        have hf₁_card' : #(Finset.univ.image f₁) = #(Finset.univ.image f) + 1 := by
          convert hf₁_card
        omega
      obtain ⟨f', hf'_inj, hf'_match⟩ := ih _ hm' f₁ rfl
      exact ⟨f', hf'_inj, fun Q hQ ↦ hf'_match Q (hf₁_match Q hQ)⟩

/-! ### 3. Main Distinct-Subsets Lemma -/

/-- Given an indexed family `P : Fin r → Finset α` of subsets of `S` with `#(P i) ≤ t ≤ #S` and
`r ≤ (#S).choose t`, there exists an injective family `P' : Fin r → Finset α` of `t`-subsets of
`S` preserving every bipartite incidence-graph matching `HasSubsetMatching P Q`. -/
theorem exists_distinct_subsets_preserving_matching {α : Type*}
    {S : Finset α} {r t : ℕ} (P : Fin r → Finset α)
    (hsub : ∀ i, P i ⊆ S) (hcard : ∀ i, #(P i) ≤ t)
    (ht : t ≤ #S) (hr : r ≤ (#S).choose t) :
    ∃ P' : Fin r → Finset α,
      Function.Injective P' ∧ (∀ i, P' i ⊆ S ∧ #(P' i) = t) ∧
        ∀ Q : Finset α, HasSubsetMatching P Q → HasSubsetMatching P' Q := by
  classical
  obtain ⟨P₀, hP₀_sup, hP₀_sub_card⟩ := exists_enlarged_subsets P hsub hcard ht
  have hP₀_match : ∀ Q : Finset α, HasSubsetMatching P Q → HasSubsetMatching P₀ Q :=
    fun Q hQ ↦ hQ.mono_sets hP₀_sup
  by_cases htriv : t = 0 ∨ t = #S
  · have hchoose : (#S).choose t = 1 := by
      rcases htriv with rfl | rfl
      · exact Nat.choose_zero_right #S
      · exact Nat.choose_self #S
    have hr1 : r ≤ 1 := hchoose ▸ hr
    have hinj : Function.Injective P₀ := fun i j _ ↦ Fin.ext (by omega)
    exact ⟨P₀, hinj, hP₀_sub_card, hP₀_match⟩
  · let f₀ : Fin r → {U : Finset S // U.card = t} := fun i ↦
      ⟨(P₀ i).subtype (· ∈ S), by
        rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun x hx ↦ (hP₀_sub_card i).1 hx]
        exact (hP₀_sub_card i).2⟩
    have hf₀_eq : toAlpha ∘ f₀ = P₀ := by
      ext i x
      simp only [Function.comp_apply, toAlpha, f₀, Finset.mem_map, Finset.mem_subtype,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, (hP₀_sub_card i).1 hx⟩, hx, rfl⟩⟩
    obtain ⟨f', hf'_inj, hf'_match⟩ := exists_injective_preserving_matching hr f₀
    refine ⟨toAlpha ∘ f', toAlpha_injective.comp hf'_inj,
      fun i ↦ ⟨toAlpha_subset (f' i), toAlpha_card (f' i)⟩, fun Q hQ ↦ ?_⟩
    exact hf'_match Q (hf₀_eq ▸ hP₀_match Q hQ)

end Papers.arxiv_2610_11409
