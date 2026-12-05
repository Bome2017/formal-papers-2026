module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Foundations of α-Towns, α-Villes, and General Modular Set Families

This module formalizes the core definitions, extremal functions, Partition--Sum Lemma,
and modular generalizations from Dong, Ouyang, and Wei
(`odd_even_town.tex`):

1. **$\alpha$-towns (`IsAlphaTown`, `townMax`)**: set families whose
   $(i + 1)$-wise intersections have cardinality congruent to $\alpha_i \pmod 2$, with
   injective-tuple, empty, subset, embedding-transfer, and prefix-truncation APIs.
2. **Partition--Sum Lemma (`Papers.arxiv_2606_11139.IsAlphaTown.disjointSum`,
   `min_townMax_le_townMax_add`, `inf'_townMax_le_townMax_sum`)**:
   disjoint-sum construction and unconditional Partition--Sum inequalities.
3. **$\alpha$-villes (`IsAlphaVille`, `villeMax`, `villeMask`)**:
   partial parity constraints over $\widetilde{\mathbb{F}}_2 = \mathbb{F}_2 \cup \{*\}$
   (`Option (ZMod 2)`), the agreement-complement parity identity
   (`card_inter_union_compl_mod_two`), and the single-coordinate mask `villeMask`.
4. **General $(m, \mathbf{I})$-towns and $(m, \mathbf{I})$-villes (`IsModTown`,
   `modTownMax`, `IsModVille`, `modVilleMax`)**: Section 6 modular
   framework and equivalences recovering `IsAlphaTown`, `townMax`,
   `Papers.arxiv_2606_11139.IsAlphaVille`, and `Papers.arxiv_2606_11139.villeMax`.
5. **Non-vacuity witnesses**: positive and negative witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `IsAlphaTown`, `isAlphaTown_def`, `isAlphaTown_iff`,
  `isAlphaTown_iff_injective`, `IsAlphaTown.empty`, `IsAlphaTown.subset`,
  `IsAlphaTown.map`, `IsAlphaTown.of_map`, `isAlphaTown_map_iff`,
  `Papers.arxiv_2606_11139.IsAlphaTown.truncate`.
- `townMax`, `townMax_def`, `townMax_bddAbove`,
  `exists_isAlphaTown_card_eq_townMax`, `IsAlphaTown.card_le_townMax`,
  `IsAlphaTown.card_le_townMax_fintype`, `le_townMax_iff`,
  `townMax_le_iff`, `townMax_le_two_pow`, `townMax_mono_ground`,
  `Papers.arxiv_2606_11139.townMax_le_of_truncate`.
- `IsAlphaTown.disjointSum`, `min_townMax_le_townMax_add`,
  `Papers.arxiv_2606_11139.inf'_townMax_le_townMax_sum`.
- `IsAlphaVille`, `isAlphaVille_def`, `isAlphaVille_iff`,
  `isAlphaVille_iff_injective`, `IsAlphaVille.empty`, `IsAlphaVille.subset`,
  `IsAlphaVille.map`, `IsAlphaVille.of_map`, `isAlphaVille_map_iff`,
  `Papers.arxiv_2606_11139.card_inter_union_compl_mod_two`.
- `villeMax`, `villeMax_def`, `villeMax_bddAbove`,
  `exists_isAlphaVille_card_eq_villeMax`, `IsAlphaVille.card_le_villeMax`,
  `IsAlphaVille.card_le_villeMax_fintype`, `le_villeMax_iff`,
  `villeMax_le_iff`, `villeMax_le_two_pow`, `villeMax_mono_ground`,
  `villeMask`, `villeMask_def`, `villeMask_apply`,
  `isAlphaVille_villeMask_iff`, `isAlphaVille_villeMask_iff_of_le`.
- `IsModTown`, `isModTown_def`, `isModTown_iff`, `IsModTown.empty`,
  `IsModTown.subset`, `IsModTown.map`, `isModTown_map_iff`,
  `modTownMax`, `modTownMax_def`, `modTownMax_bddAbove`,
  `exists_isModTown_card_eq_modTownMax`, `IsModTown.card_le_modTownMax`,
  `IsModTown.card_le_modTownMax_fintype`, `le_modTownMax_iff`,
  `Papers.arxiv_2606_11139.modTownMax_le_iff`, `Papers.arxiv_2606_11139.modTownMax_le_two_pow`.
- `IsModVille`, `isModVille_def`, `isModVille_iff`, `IsModVille.empty`,
  `IsModVille.subset`, `IsModVille.map`, `isModVille_map_iff`,
  `modVilleMax`, `modVilleMax_def`, `modVilleMax_bddAbove`,
  `exists_isModVille_card_eq_modVilleMax`, `IsModVille.card_le_modVilleMax`,
  `IsModVille.card_le_modVilleMax_fintype`, `le_modVilleMax_iff`,
  `Papers.arxiv_2606_11139.modVilleMax_le_iff`, `Papers.arxiv_2606_11139.modVilleMax_le_two_pow`.
- `isAlphaTown_iff_isModTown`, `townMax_eq_modTownMax`,
  `isAlphaVille_iff_isModVille`, `villeMax_eq_modVilleMax`.
- `Papers.arxiv_2606_11139.exists_isAlphaTown_oddtown_fin_three`,
  `Papers.arxiv_2606_11139.exists_not_isAlphaTown_oddtown_fin_three`,
  `Papers.arxiv_2606_11139.exists_isAlphaVille_villeMask_fin_four`,
  `Papers.arxiv_2606_11139.exists_not_isAlphaVille_villeMask_fin_four`.

## Source correspondence

From `odd_even_town.tex`:

- Introduction, $\alpha$-town problem (`lines 164–167`): `IsAlphaTown`, `townMax`.
- $\alpha$-ville problem & agreement identity (`lines 278–302`, `\label{thm:ville}` mask):
  `card_inter_union_compl_mod_two`, `IsAlphaVille`, `villeMax`,
  `Papers.arxiv_2606_11139.villeMask`, `Papers.arxiv_2606_11139.isAlphaVille_villeMask_iff`.
- Partition--Sum Lemma (`\label{lem:Partition--Sum}`, `lines 399–420`):
  `IsAlphaTown.disjointSum`, `min_townMax_le_townMax_add`.
- Partition--Sum Corollary (`\label{coro:Partition--Sum}`, `lines 424–429`):
  `Papers.arxiv_2606_11139.inf'_townMax_le_townMax_sum`.
- Concluding remarks (`\label{sec:remark}`, `lines 742–745`):
  `IsModTown`, `modTownMax`, `IsModVille`, `modVilleMax`,
  `isAlphaTown_iff_isModTown`, `townMax_eq_modTownMax`,
  `isAlphaVille_iff_isModVille`, `villeMax_eq_modVilleMax`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma inf'_map_finset {U V ι : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) {s : Finset ι} (hs : s.Nonempty) (g : ι → Finset U) :
    (s.inf' hs fun i ↦ (g i).map f) = (s.inf' hs g).map f :=
  (Finset.apply_inf'_eq_inf'_comp hs (fun A : Finset U ↦ A.map f)
    (fun _ _ ↦ Finset.map_inter _ _)).symm

private lemma sup_map_finset {U V ι : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (s : Finset ι) (g : ι → Finset U) :
    (s.sup fun i ↦ (g i).map f) = (s.sup g).map f :=
  (Finset.apply_sup_eq_sup_comp (fun A : Finset U ↦ A.map f)
    (fun _ _ ↦ Finset.map_union _ _) (by simp)).symm

private lemma inf'_card_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) {s : Finset (Finset U)} (hs : s.Nonempty) :
    ((s.map (Finset.mapEmbedding f).toEmbedding).inf' (Finset.map_nonempty.2 hs) id).card =
      (s.inf' hs id).card := by
  have hmap : (s.inf' hs fun A : Finset U ↦ A.map f) = (s.inf' hs id).map f :=
    inf'_map_finset f hs id
  rw [Finset.inf'_map]
  change (s.inf' hs fun A : Finset U ↦ A.map f).card = (s.inf' hs id).card
  rw [hmap, Finset.card_map]

private lemma sup_card_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (s : Finset (Finset U)) :
    ((s.map (Finset.mapEmbedding f).toEmbedding).sup id).card = (s.sup id).card := by
  have hmap : (s.sup fun A : Finset U ↦ A.map f) = (s.sup id).map f :=
    sup_map_finset f s id
  rw [Finset.sup_map]
  change (s.sup fun A : Finset U ↦ A.map f).card = (s.sup id).card
  rw [hmap, Finset.card_map]

private lemma inf'_disjSum {U V ι : Type*} [DecidableEq U] [DecidableEq V]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Finset U) (g : ι → Finset V) :
    (s.inf' hs fun i ↦ (f i).disjSum (g i)) = (s.inf' hs f).disjSum (s.inf' hs g) := by
  ext z
  rcases z with a | b <;>
    simp [Finset.mem_inf', Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]

private lemma exists_subset_map_eq {α β : Type*} (F : α ↪ β) {ℱ : Finset α}
    {t : Finset β} (ht : t ⊆ ℱ.map F) : ∃ s ⊆ ℱ, s.map F = t := by
  classical
  refine ⟨ℱ.filter fun A ↦ F A ∈ t, Finset.filter_subset _ _, ?_⟩
  ext B
  simp only [Finset.mem_map, Finset.mem_filter]
  refine ⟨fun ⟨A, ⟨_, hFA⟩, heq⟩ ↦ heq ▸ hFA, fun hB ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp (ht hB)
  exact ⟨A, ⟨hA, hB⟩, rfl⟩

private lemma intersection_union_family_iff_injective {U : Type*} [DecidableEq U] {k : ℕ}
    (Q : Fin k → ℕ → ℕ → Prop) (ℱ : Finset (Finset U)) :
    (∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → Q i (s.inf' hs id).card (s.sup id).card) ↔
    (∀ (i : Fin k) (F : Fin (i.1 + 1) → Finset U),
      Function.Injective F → (∀ r, F r ∈ ℱ) →
        Q i (Finset.univ.inf' Finset.univ_nonempty F).card (Finset.univ.sup F).card) := by
  refine ⟨fun h i F hF hmem ↦ ?_, fun h i s hs hsSub hcard ↦ ?_⟩
  · let s : Finset (Finset U) := Finset.univ.image F
    have hs : s.Nonempty := Finset.univ_nonempty.image F
    have hsSub : s ⊆ ℱ := fun A hA ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hA; exact hmem r
    have hscard : s.card = i.1 + 1 := by
      rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_fin]
    have hinf : s.inf' hs id = Finset.univ.inf' Finset.univ_nonempty F := by
      dsimp only [s]; rw [Finset.inf'_image]; rfl
    have hsup : s.sup id = Finset.univ.sup F := by
      change (Finset.univ.image F).sup id = Finset.univ.sup F; rw [Finset.sup_image]; rfl
    rw [← hinf, ← hsup]
    exact h i s hs hsSub hscard
  · let e : Fin (i.1 + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let F : Fin (i.1 + 1) → Finset U := fun r ↦ (e r).1
    have hFinj : Function.Injective F := Subtype.coe_injective.comp e.injective
    have himg : Finset.univ.image F = s := by
      ext A; simp only [Finset.mem_image, Finset.mem_univ, true_and, F]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hA ↦ ⟨e.symm ⟨A, hA⟩, by simp⟩⟩
    have hinf : Finset.univ.inf' Finset.univ_nonempty F = s.inf' hs id :=
      (Finset.inf'_image (Finset.univ_nonempty.image F) id).symm.trans
        (Finset.inf'_congr (Finset.univ_nonempty.image F) himg fun _ _ ↦ rfl)
    have hsup : Finset.univ.sup F = s.sup id := by rw [← himg, Finset.sup_image]; rfl
    rw [← hinf, ← hsup]
    exact h i F hFinj fun r ↦ hsSub (e r).2

private lemma intersection_family_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    (Q : Fin k → ℕ → Prop) (f : U ↪ V) (ℱ : Finset (Finset U)) :
    (∀ (i : Fin k) (t : Finset (Finset V)) (ht : t.Nonempty),
      t ⊆ ℱ.map (Finset.mapEmbedding f).toEmbedding → t.card = i.1 + 1 →
        Q i (t.inf' ht id).card) ↔
    (∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → Q i (s.inf' hs id).card) := by
  let F : Finset U ↪ Finset V := (Finset.mapEmbedding f).toEmbedding
  refine ⟨fun h i s hs hsSub hcard ↦ ?_, fun h i t ht htSub hcard ↦ ?_⟩
  · have hm := h i (s.map F) (Finset.map_nonempty.2 hs)
      (Finset.map_subset_map.2 hsSub) (by rw [Finset.card_map]; exact hcard)
    rwa [inf'_card_map f hs] at hm
  · obtain ⟨s, hsSub, rfl⟩ := exists_subset_map_eq F htSub
    have hs : s.Nonempty := Finset.map_nonempty.1 ht
    rw [inf'_card_map f hs]
    exact h i s hs hsSub (by rwa [Finset.card_map] at hcard)

private lemma intersection_union_family_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V]
    {k : ℕ} (Q : Fin k → ℕ → ℕ → Prop) (f : U ↪ V) (ℱ : Finset (Finset U)) :
    (∀ (i : Fin k) (t : Finset (Finset V)) (ht : t.Nonempty),
      t ⊆ ℱ.map (Finset.mapEmbedding f).toEmbedding → t.card = i.1 + 1 →
        Q i (t.inf' ht id).card (t.sup id).card) ↔
    (∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → Q i (s.inf' hs id).card (s.sup id).card) := by
  let F : Finset U ↪ Finset V := (Finset.mapEmbedding f).toEmbedding
  refine ⟨fun h i s hs hsSub hcard ↦ ?_, fun h i t ht htSub hcard ↦ ?_⟩
  · have hm := h i (s.map F) (Finset.map_nonempty.2 hs)
      (Finset.map_subset_map.2 hsSub) (by rw [Finset.card_map]; exact hcard)
    rwa [inf'_card_map f hs, sup_card_map f s] at hm
  · obtain ⟨s, hsSub, rfl⟩ := exists_subset_map_eq F htSub
    have hs : s.Nonempty := Finset.map_nonempty.1 ht
    rw [inf'_card_map f hs, sup_card_map f s]
    exact h i s hs hsSub (by rwa [Finset.card_map] at hcard)

private lemma card_le_two_pow_fin {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℱ.card ≤ 2 ^ n := by
  have hsub : ℱ ⊆ (Finset.univ : Finset (Fin n)).powerset := fun A _ ↦
    Finset.mem_powerset.mpr (Finset.subset_univ A)
  calc
    ℱ.card ≤ ((Finset.univ : Finset (Fin n)).powerset).card := Finset.card_le_card hsub
    _ = 2 ^ (Finset.univ : Finset (Fin n)).card := Finset.card_powerset _
    _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fin]

private lemma familyMax_bddAbove {n : ℕ} (P : Finset (Finset (Fin n)) → Prop) :
    BddAbove {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), P ℱ ∧ ℱ.card = m} :=
  ⟨2 ^ n, by rintro _ ⟨ℱ, _, rfl⟩; exact card_le_two_pow_fin ℱ⟩

private lemma familyMax_le_two_pow {n : ℕ} {P : Finset (Finset (Fin n)) → Prop} (h0 : P ∅) :
    sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), P ℱ ∧ ℱ.card = m} ≤ 2 ^ n :=
  csSup_le ⟨0, Set.mem_ofPred_eq.mpr ⟨∅, h0, Finset.card_empty⟩⟩
    (by rintro _ ⟨ℱ, _, rfl⟩; exact card_le_two_pow_fin ℱ)

private lemma exists_card_eq_familyMax {n : ℕ} {P : Finset (Finset (Fin n)) → Prop} (h0 : P ∅) :
    ∃ ℱ : Finset (Finset (Fin n)),
      P ℱ ∧ ℱ.card = sSup {m : ℕ | ∃ 𝒢 : Finset (Finset (Fin n)), P 𝒢 ∧ 𝒢.card = m} :=
  Nat.sSup_mem ⟨0, Set.mem_ofPred_eq.mpr ⟨∅, h0, Finset.card_empty⟩⟩ (familyMax_bddAbove P)

private lemma le_familyMax_iff {n m : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h0 : P ∅) (hsub : ∀ {ℱ 𝒢 : Finset (Finset (Fin n))}, P 𝒢 → ℱ ⊆ 𝒢 → P ℱ) :
    m ≤ sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), P ℱ ∧ ℱ.card = r} ↔
      ∃ ℱ : Finset (Finset (Fin n)), P ℱ ∧ ℱ.card = m := by
  refine ⟨fun hm ↦ ?_,
    fun ⟨ℱ, hℱ, hcard⟩ ↦ hcard ▸ le_csSup (familyMax_bddAbove P) ⟨ℱ, hℱ, rfl⟩⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_card_eq_familyMax h0
  obtain ⟨𝒢, h𝒢sub, h𝒢card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hm)
  exact ⟨𝒢, hsub hℱ h𝒢sub, h𝒢card⟩

private lemma familyMax_le_iff {n m : ℕ} {P : Finset (Finset (Fin n)) → Prop} (h0 : P ∅) :
    sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), P ℱ ∧ ℱ.card = r} ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)), P ℱ → ℱ.card ≤ m := by
  refine ⟨fun h ℱ hℱ ↦ (le_csSup (familyMax_bddAbove P) ⟨ℱ, hℱ, rfl⟩).trans h, fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_card_eq_familyMax h0
  exact hcard ▸ h ℱ hℱ

/-! ### α-Towns and Extremal Function `townMax` -/

section AlphaTown

/-- A finite set family `ℱ` on `U` is an `α`-town (for `α : Fin k → ZMod 2`) if for every
`i : Fin k` and every `(i.1 + 1)`-element subfamily `s ⊆ ℱ`, the cardinality of
`s.inf' hs id` is congruent to `α i` modulo `2`. -/
def IsAlphaTown {U : Type*} [DecidableEq U] {k : ℕ} (α : Fin k → ZMod 2)
    (ℱ : Finset (Finset U)) : Prop :=
  ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
    s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod 2) = α i

/-- Definitional unfolding of `Papers.arxiv_2606_11139.IsAlphaTown`. -/
theorem isAlphaTown_def {U : Type*} [DecidableEq U] {k : ℕ} (α : Fin k → ZMod 2)
    (ℱ : Finset (Finset U)) :
    IsAlphaTown α ℱ = ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod 2) = α i := rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsAlphaTown`. -/
@[simp, grind =]
theorem isAlphaTown_iff {U : Type*} [DecidableEq U] {k : ℕ} {α : Fin k → ZMod 2}
    {ℱ : Finset (Finset U)} :
    IsAlphaTown α ℱ ↔ ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod 2) = α i := Iff.rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsAlphaTown` via injective tuples
`Fin (i.1 + 1) → Finset U` taking values in `ℱ`. -/
theorem isAlphaTown_iff_injective {U : Type*} [DecidableEq U] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} :
    IsAlphaTown α ℱ ↔
      ∀ (i : Fin k) (F : Fin (i.1 + 1) → Finset U),
        Function.Injective F → (∀ r, F r ∈ ℱ) →
          ((Finset.univ.inf' Finset.univ_nonempty F).card : ZMod 2) = α i :=
  intersection_union_family_iff_injective (fun i c _ ↦ (c : ZMod 2) = α i) ℱ

/-- The empty family is vacuously an `α`-town for every `α : Fin k → ZMod 2`. -/
theorem IsAlphaTown.empty {U : Type*} [DecidableEq U] {k : ℕ} (α : Fin k → ZMod 2) :
    IsAlphaTown α (∅ : Finset (Finset U)) := fun _ _ hs hsSub _ ↦ by
  obtain ⟨A, hA⟩ := hs; exact False.elim (Finset.notMem_empty A (hsSub hA))

/-- Any subfamily of an `α`-town is again an `α`-town. -/
theorem IsAlphaTown.subset {U : Type*} [DecidableEq U] {k : ℕ} {α : Fin k → ZMod 2}
    {ℱ 𝒢 : Finset (Finset U)} (h𝒢 : IsAlphaTown α 𝒢) (hsub : ℱ ⊆ 𝒢) : IsAlphaTown α ℱ :=
  fun i s hs hsSub hcard ↦ h𝒢 i s hs (hsSub.trans hsub) hcard

/-- Mapping a set family along a ground embedding `f : U ↪ V` preserves and reflects
`Papers.arxiv_2606_11139.IsAlphaTown`. -/
theorem isAlphaTown_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (f : U ↪ V) :
    IsAlphaTown α (ℱ.map (Finset.mapEmbedding f).toEmbedding) ↔ IsAlphaTown α ℱ :=
  intersection_family_map_iff (fun i c ↦ (c : ZMod 2) = α i) f ℱ

/-- Mapping an `α`-town along a ground embedding `f : U ↪ V` produces an `α`-town. -/
theorem IsAlphaTown.map {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (hℱ : IsAlphaTown α ℱ) (f : U ↪ V) :
    IsAlphaTown α (ℱ.map (Finset.mapEmbedding f).toEmbedding) :=
  (isAlphaTown_map_iff f).2 hℱ

/-- Reflecting `Papers.arxiv_2606_11139.IsAlphaTown` back along a ground embedding `f : U ↪ V`. -/
theorem IsAlphaTown.of_map {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} {f : U ↪ V}
    (hℱ : IsAlphaTown α (ℱ.map (Finset.mapEmbedding f).toEmbedding)) : IsAlphaTown α ℱ :=
  (isAlphaTown_map_iff f).1 hℱ

/-- Truncating an `α`-town of length `k₂` to any prefix length `k₁ ≤ k₂` preserves the
`α`-town property on the prefix vector. -/
theorem IsAlphaTown.truncate {U : Type*} [DecidableEq U] {k₁ k₂ : ℕ}
    {α : Fin k₂ → ZMod 2} {ℱ : Finset (Finset U)} (hℱ : IsAlphaTown α ℱ) (hk : k₁ ≤ k₂) :
    IsAlphaTown (fun i : Fin k₁ ↦ α (Fin.castLE hk i)) ℱ :=
  fun i s hs hsSub hcard ↦ hℱ (Fin.castLE hk i) s hs hsSub hcard

/-- The extremal `α`-town cardinality `f_α(n)`: the maximum cardinality of an `α`-town
of subsets of `Fin n`. -/
noncomputable def townMax {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ ∧ ℱ.card = m}

/-- Definitional unfolding of `Papers.arxiv_2606_11139.townMax`. -/
theorem townMax_def {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) :
    townMax α n =
      sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ ∧ ℱ.card = m} := rfl

/-- The set of cardinalities of `α`-towns on `Fin n` is bounded above (by `2 ^ n`). -/
theorem townMax_bddAbove {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) :
    BddAbove {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ ∧ ℱ.card = m} :=
  familyMax_bddAbove _

/-- Every `townMax α n` is attained by some `α`-town on `Fin n`. -/
theorem exists_isAlphaTown_card_eq_townMax {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ ∧ ℱ.card = townMax α n :=
  exists_card_eq_familyMax (IsAlphaTown.empty α)

/-- Every `α`-town on `Fin n` has cardinality at most `townMax α n`. -/
theorem IsAlphaTown.card_le_townMax {k n : ℕ} {α : Fin k → ZMod 2}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsAlphaTown α ℱ) : ℱ.card ≤ townMax α n :=
  le_csSup (townMax_bddAbove α n) ⟨ℱ, hℱ, rfl⟩

/-- Every `α`-town on a finite type `U` has cardinality at most `townMax α (Fintype.card U)`. -/
theorem IsAlphaTown.card_le_townMax_fintype {U : Type*} [DecidableEq U] [Fintype U] {k : ℕ}
    {α : Fin k → ZMod 2} {ℱ : Finset (Finset U)} (hℱ : IsAlphaTown α ℱ) :
    ℱ.card ≤ townMax α (Fintype.card U) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h := (hℱ.map e.toEmbedding).card_le_townMax
  rwa [Finset.card_map] at h

/-- `m ≤ townMax α n` holds iff there exists an `α`-town on `Fin n` of cardinality `m`. -/
theorem le_townMax_iff {k n m : ℕ} {α : Fin k → ZMod 2} :
    m ≤ townMax α n ↔ ∃ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ ∧ ℱ.card = m :=
  le_familyMax_iff (IsAlphaTown.empty α) (fun h𝒢 hsub ↦ h𝒢.subset hsub)

/-- `townMax α n ≤ m` holds iff every `α`-town on `Fin n` has cardinality at most `m`. -/
theorem townMax_le_iff {k n m : ℕ} {α : Fin k → ZMod 2} :
    townMax α n ≤ m ↔ ∀ ℱ : Finset (Finset (Fin n)), IsAlphaTown α ℱ → ℱ.card ≤ m :=
  familyMax_le_iff (IsAlphaTown.empty α)

/-- `townMax α n` is at most `2 ^ n`. -/
theorem townMax_le_two_pow {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) : townMax α n ≤ 2 ^ n :=
  familyMax_le_two_pow (IsAlphaTown.empty α)

/-- `townMax α` is monotone in the ground-set size `n`. -/
theorem townMax_mono_ground {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (α : Fin k → ZMod 2) :
    townMax α n₁ ≤ townMax α n₂ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAlphaTown_card_eq_townMax α n₁
  have h := (hℱ.map (Fin.castLEEmb hn)).card_le_townMax
  rwa [Finset.card_map, hcard] at h

/-- Truncating `α : Fin k₂ → ZMod 2` to a prefix `k₁ ≤ k₂` can only increase `townMax`. -/
theorem townMax_le_of_truncate {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (α : Fin k₂ → ZMod 2) (n : ℕ) :
    townMax α n ≤ townMax (fun i : Fin k₁ ↦ α (Fin.castLE hk i)) n := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAlphaTown_card_eq_townMax α n
  exact hcard ▸ (hℱ.truncate hk).card_le_townMax

end AlphaTown

/-! ### Partition--Sum Lemma -/

section PartitionSum

/-- Disjoint-sum construction for the Partition--Sum Lemma: given an `α`-town `𝒜` on `Fin x`,
a `β`-town `ℬ` on `Fin y`, and `m ≤ min 𝒜.card ℬ.card`, pairing `m` members of `𝒜` with `m`
members of `ℬ` on `Fin (x + y)` yields an `(α + β)`-town of cardinality `m`. -/
theorem IsAlphaTown.disjointSum {k x y : ℕ} {α β : Fin k → ZMod 2}
    {𝒜 : Finset (Finset (Fin x))} (h𝒜 : IsAlphaTown α 𝒜)
    {ℬ : Finset (Finset (Fin y))} (hℬ : IsAlphaTown β ℬ)
    {m : ℕ} (hm : m ≤ min 𝒜.card ℬ.card) :
    ∃ ℱ : Finset (Finset (Fin (x + y))), IsAlphaTown (α + β) ℱ ∧ ℱ.card = m := by
  obtain ⟨𝒜', h𝒜'sub, h𝒜'card⟩ := Finset.exists_subset_card_eq (hm.trans (min_le_left _ _))
  obtain ⟨ℬ', hℬ'sub, hℬ'card⟩ := Finset.exists_subset_card_eq (hm.trans (min_le_right _ _))
  let eA : Fin m ≃ 𝒜' := (Fintype.equivFinOfCardEq (by simp [h𝒜'card])).symm
  let eB : Fin m ≃ ℬ' := (Fintype.equivFinOfCardEq (by simp [hℬ'card])).symm
  let F : Fin m → Finset (Fin (x + y)) := fun r ↦
    ((eA r).1.disjSum (eB r).1).map finSumFinEquiv.toEmbedding
  have hFinj : Function.Injective F := by
    intro r₁ r₂ hEq
    have hdisj : (eA r₁).1.disjSum (eB r₁).1 = (eA r₂).1.disjSum (eB r₂).1 :=
      (Finset.map_injective finSumFinEquiv.toEmbedding).eq_iff.mp hEq
    have hAeq : (eA r₁).1 = (eA r₂).1 := by
      ext a
      have := congrArg (fun S : Finset (Fin x ⊕ Fin y) ↦ Sum.inl a ∈ S) hdisj
      simpa [Finset.inl_mem_disjSum] using this
    exact eA.injective (Subtype.ext hAeq)
  let ℱ : Finset (Finset (Fin (x + y))) := Finset.univ.map ⟨F, hFinj⟩
  refine ⟨ℱ, isAlphaTown_iff_injective.mpr fun i G hGinj hGmem ↦ ?_, by simp [ℱ]⟩
  have hGr : ∀ j : Fin (i.1 + 1), ∃ r : Fin m, F r = G j := fun j ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_map.mp (hGmem j); exact ⟨r, hr⟩
  choose r hr using hGr
  have hr_inj : Function.Injective r := fun j₁ j₂ heq ↦ hGinj (by rw [← hr j₁, ← hr j₂, heq])
  let FA : Fin (i.1 + 1) → Finset (Fin x) := fun j ↦ (eA (r j)).1
  let FB : Fin (i.1 + 1) → Finset (Fin y) := fun j ↦ (eB (r j)).1
  have hFAinj : Function.Injective FA := Subtype.coe_injective.comp (eA.injective.comp hr_inj)
  have hFBinj : Function.Injective FB := Subtype.coe_injective.comp (eB.injective.comp hr_inj)
  have hGeq : G = fun j ↦ ((FA j).disjSum (FB j)).map finSumFinEquiv.toEmbedding := by
    funext j; exact (hr j).symm
  have hinfG : Finset.univ.inf' Finset.univ_nonempty G =
      ((Finset.univ.inf' Finset.univ_nonempty FA).disjSum
        (Finset.univ.inf' Finset.univ_nonempty FB)).map finSumFinEquiv.toEmbedding := by
    rw [hGeq, inf'_map_finset finSumFinEquiv.toEmbedding Finset.univ_nonempty,
      inf'_disjSum Finset.univ_nonempty FA FB]
  rw [hinfG, Finset.card_map, Finset.card_disjSum, Nat.cast_add]
  rw [isAlphaTown_iff_injective.mp h𝒜 i FA hFAinj fun j ↦ h𝒜'sub (eA (r j)).2,
    isAlphaTown_iff_injective.mp hℬ i FB hFBinj fun j ↦ hℬ'sub (eB (r j)).2]
  rfl

/-- Partition--Sum inequality (`\label{lem:Partition--Sum}`): for all `k x y : ℕ` and
`α β : Fin k → ZMod 2`, `min (townMax α x) (townMax β y) ≤ townMax (α + β) (x + y)`. -/
theorem min_townMax_le_townMax_add {k : ℕ} (α β : Fin k → ZMod 2) (x y : ℕ) :
    min (townMax α x) (townMax β y) ≤ townMax (α + β) (x + y) := by
  obtain ⟨𝒜, h𝒜, h𝒜card⟩ := exists_isAlphaTown_card_eq_townMax α x
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isAlphaTown_card_eq_townMax β y
  obtain ⟨ℱ, hℱ, hℱcard⟩ := h𝒜.disjointSum hℬ (m := min 𝒜.card ℬ.card) le_rfl
  have h := hℱ.card_le_townMax
  rwa [hℱcard, h𝒜card, hℬcard] at h

/-- Iterated Partition--Sum inequality (`\label{coro:Partition--Sum}`) over any nonempty finite
index set `s`: `s.inf' hs (fun i ↦ townMax (α i) (x i)) ≤ townMax (∑ i ∈ s, α i) (∑ i ∈ s, x i)`.
-/
theorem inf'_townMax_le_townMax_sum {ι : Type*} {k : ℕ} (s : Finset ι) (hs : s.Nonempty)
    (α : ι → Fin k → ZMod 2) (x : ι → ℕ) :
    s.inf' hs (fun i ↦ townMax (α i) (x i)) ≤ townMax (∑ i ∈ s, α i) (∑ i ∈ s, x i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht, Finset.sum_cons, Finset.sum_cons]
    exact (min_le_min le_rfl ih).trans
      (min_townMax_le_townMax_add (α a) (∑ i ∈ t, α i) (x a) (∑ i ∈ t, x i))

end PartitionSum

/-! ### α-Villes, Agreement Identity, `villeMax`, and `villeMask` -/

section AlphaVille

/-- A finite set family `ℱ` on `U` is an `α`-ville (for `α : Fin k → Option (ZMod 2)`) if for
every `i : Fin k` with `α i = some a` and every `(i.1 + 1)`-element subfamily `s ⊆ ℱ`, the sum
`|⋂₀ s| + |⋃₀ s|` is congruent to `a` modulo `2`. Coordinates with `α i = none` impose no
constraint. -/
def IsAlphaVille {U : Type*} [DecidableEq U] {k : ℕ} (α : Fin k → Option (ZMod 2))
    (ℱ : Finset (Finset U)) : Prop :=
  ∀ (i : Fin k) (a : ZMod 2), α i = some a →
    ∀ (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) = a

/-- Definitional unfolding of `Papers.arxiv_2606_11139.IsAlphaVille`. -/
theorem isAlphaVille_def {U : Type*} [DecidableEq U] {k : ℕ} (α : Fin k → Option (ZMod 2))
    (ℱ : Finset (Finset U)) :
    IsAlphaVille α ℱ = ∀ (i : Fin k) (a : ZMod 2), α i = some a →
      ∀ (s : Finset (Finset U)) (hs : s.Nonempty),
        s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) = a :=
  rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsAlphaVille`. -/
@[simp, grind =]
theorem isAlphaVille_iff {U : Type*} [DecidableEq U] {k : ℕ} {α : Fin k → Option (ZMod 2)}
    {ℱ : Finset (Finset U)} :
    IsAlphaVille α ℱ ↔ ∀ (i : Fin k) (a : ZMod 2), α i = some a →
      ∀ (s : Finset (Finset U)) (hs : s.Nonempty),
        s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) = a :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsAlphaVille` via injective tuples
`Fin (i.1 + 1) → Finset U` taking values in `ℱ`. -/
theorem isAlphaVille_iff_injective {U : Type*} [DecidableEq U] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ : Finset (Finset U)} :
    IsAlphaVille α ℱ ↔
      ∀ (i : Fin k) (a : ZMod 2), α i = some a →
        ∀ (F : Fin (i.1 + 1) → Finset U), Function.Injective F → (∀ r, F r ∈ ℱ) →
          (((Finset.univ.inf' Finset.univ_nonempty F).card +
            (Finset.univ.sup F).card : ℕ) : ZMod 2) = a := by
  have h := intersection_union_family_iff_injective
    (fun i cInf cSup ↦ ∀ a : ZMod 2, α i = some a → ((cInf + cSup : ℕ) : ZMod 2) = a) ℱ
  refine ⟨fun hℱ i a ha F hFinj hFmem ↦
      h.mp (fun j s hs hsSub hcard b hb ↦ hℱ j b hb s hs hsSub hcard) i F hFinj hFmem a ha,
    fun hℱ i a ha s hs hsSub hcard ↦
      h.mpr (fun j F hFinj hFmem b hb ↦ hℱ j b hb F hFinj hFmem) i s hs hsSub hcard a ha⟩

/-- The empty family is vacuously an `α`-ville for every `α : Fin k → Option (ZMod 2)`. -/
theorem IsAlphaVille.empty {U : Type*} [DecidableEq U] {k : ℕ}
    (α : Fin k → Option (ZMod 2)) : IsAlphaVille α (∅ : Finset (Finset U)) := by
  intro _ _ _ _ hs hsSub _
  obtain ⟨A, hA⟩ := hs
  exact False.elim (Finset.notMem_empty A (hsSub hA))

/-- Any subfamily of an `α`-ville is again an `α`-ville. -/
theorem IsAlphaVille.subset {U : Type*} [DecidableEq U] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ 𝒢 : Finset (Finset U)}
    (h𝒢 : IsAlphaVille α 𝒢) (hsub : ℱ ⊆ 𝒢) : IsAlphaVille α ℱ :=
  fun i a ha s hs hsSub hcard ↦ h𝒢 i a ha s hs (hsSub.trans hsub) hcard

/-- Mapping a set family along a ground embedding `f : U ↪ V` preserves and reflects
`Papers.arxiv_2606_11139.IsAlphaVille`. -/
theorem isAlphaVille_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ : Finset (Finset U)} (f : U ↪ V) :
    IsAlphaVille α (ℱ.map (Finset.mapEmbedding f).toEmbedding) ↔ IsAlphaVille α ℱ := by
  have h := intersection_union_family_map_iff
    (fun i cInf cSup ↦ ∀ a : ZMod 2, α i = some a → ((cInf + cSup : ℕ) : ZMod 2) = a) f ℱ
  refine ⟨fun hm i a ha s hs hsSub hcard ↦
      h.mp (fun j t ht htSub hcard b hb ↦ hm j b hb t ht htSub hcard) i s hs hsSub hcard a ha,
    fun hℱ i a ha t ht htSub hcard ↦
      h.mpr (fun j s hs hsSub hcard b hb ↦ hℱ j b hb s hs hsSub hcard) i t ht htSub hcard a ha⟩

/-- Mapping an `α`-ville along a ground embedding `f : U ↪ V` yields an `α`-ville. -/
theorem IsAlphaVille.map {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ : Finset (Finset U)} (hℱ : IsAlphaVille α ℱ) (f : U ↪ V) :
    IsAlphaVille α (ℱ.map (Finset.mapEmbedding f).toEmbedding) :=
  (isAlphaVille_map_iff f).2 hℱ

/-- Reflecting `Papers.arxiv_2606_11139.IsAlphaVille` back along a ground embedding `f : U ↪ V`. -/
theorem IsAlphaVille.of_map {U V : Type*} [DecidableEq U] [DecidableEq V] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ : Finset (Finset U)} {f : U ↪ V}
    (hℱ : IsAlphaVille α (ℱ.map (Finset.mapEmbedding f).toEmbedding)) : IsAlphaVille α ℱ :=
  (isAlphaVille_map_iff f).1 hℱ

/-- Agreement parity identity: on a finite ground type `U`, for any nonempty family
`s : Finset (Finset U)`, the number of elements in `⋂₀ s ∪ (⋃₀ s)ᶜ` satisfies
`|⋂₀ s ∪ (⋃₀ s)ᶜ| ≡ |U| + |⋂₀ s| + |⋃₀ s| (mod 2)`. -/
theorem card_inter_union_compl_mod_two {U : Type*} [Fintype U] [DecidableEq U]
    {s : Finset (Finset U)} (hs : s.Nonempty) :
    (((s.inf' hs id ∪ (s.sup id)ᶜ).card : ℕ) : ZMod 2) =
      ((Fintype.card U + (s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) := by
  have ⟨A, hA⟩ := hs
  have hsub : s.inf' hs id ⊆ s.sup id :=
    (Finset.inf'_le id hA).trans (Finset.le_sup (f := id) hA)
  have hdisj : Disjoint (s.inf' hs id) (s.sup id)ᶜ := by
    rw [← Finset.subset_compl_iff_disjoint_right, compl_compl]; exact hsub
  have hcard : (s.inf' hs id ∪ (s.sup id)ᶜ).card =
      (s.inf' hs id).card + (Fintype.card U - (s.sup id).card) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl]
  have hle : (s.sup id).card ≤ Fintype.card U := Finset.card_le_univ _
  have hnat : (s.inf' hs id ∪ (s.sup id)ᶜ).card +
      ((s.sup id).card + (s.sup id).card) =
      Fintype.card U + (s.inf' hs id).card + (s.sup id).card := by omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) hnat
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  have hdouble : ((s.sup id).card : ZMod 2) + ((s.sup id).card : ZMod 2) = 0 := by
    rw [← one_mul ((s.sup id).card : ZMod 2), ← add_mul, h2, zero_mul]
  rw [Nat.cast_add, Nat.cast_add, hdouble, add_zero] at hcast
  exact hcast

/-- The extremal `α`-ville cardinality `g_α(n)`: the maximum cardinality of an `α`-ville
of subsets of `Fin n`. -/
noncomputable def villeMax {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ ∧ ℱ.card = m}

/-- Definitional unfolding of `Papers.arxiv_2606_11139.villeMax`. -/
theorem villeMax_def {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) :
    villeMax α n =
      sSup {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ ∧ ℱ.card = m} := rfl

/-- The set of cardinalities of `α`-villes on `Fin n` is bounded above (by `2 ^ n`). -/
theorem villeMax_bddAbove {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) :
    BddAbove {m : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ ∧ ℱ.card = m} :=
  familyMax_bddAbove _

/-- Every `villeMax α n` is attained by some `α`-ville on `Fin n`. -/
theorem exists_isAlphaVille_card_eq_villeMax {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ ∧ ℱ.card = villeMax α n :=
  exists_card_eq_familyMax (IsAlphaVille.empty α)

/-- Every `α`-ville on `Fin n` has cardinality at most `villeMax α n`. -/
theorem IsAlphaVille.card_le_villeMax {k n : ℕ} {α : Fin k → Option (ZMod 2)}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsAlphaVille α ℱ) : ℱ.card ≤ villeMax α n :=
  le_csSup (villeMax_bddAbove α n) ⟨ℱ, hℱ, rfl⟩

/-- Every `α`-ville on a finite type `U` has cardinality at most
`villeMax α (Fintype.card U)`. -/
theorem IsAlphaVille.card_le_villeMax_fintype {U : Type*} [DecidableEq U] [Fintype U] {k : ℕ}
    {α : Fin k → Option (ZMod 2)} {ℱ : Finset (Finset U)} (hℱ : IsAlphaVille α ℱ) :
    ℱ.card ≤ villeMax α (Fintype.card U) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h := (hℱ.map e.toEmbedding).card_le_villeMax
  rwa [Finset.card_map] at h

/-- `m ≤ villeMax α n` holds iff there exists an `α`-ville on `Fin n` of cardinality `m`. -/
theorem le_villeMax_iff {k n m : ℕ} {α : Fin k → Option (ZMod 2)} :
    m ≤ villeMax α n ↔ ∃ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ ∧ ℱ.card = m :=
  le_familyMax_iff (IsAlphaVille.empty α) (fun h𝒢 hsub ↦ h𝒢.subset hsub)

/-- `villeMax α n ≤ m` holds iff every `α`-ville on `Fin n` has cardinality at most `m`. -/
theorem villeMax_le_iff {k n m : ℕ} {α : Fin k → Option (ZMod 2)} :
    villeMax α n ≤ m ↔ ∀ ℱ : Finset (Finset (Fin n)), IsAlphaVille α ℱ → ℱ.card ≤ m :=
  familyMax_le_iff (IsAlphaVille.empty α)

/-- `villeMax α n` is at most `2 ^ n`. -/
theorem villeMax_le_two_pow {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) :
    villeMax α n ≤ 2 ^ n :=
  familyMax_le_two_pow (IsAlphaVille.empty α)

/-- `villeMax α` is monotone in the ground-set size `n`. -/
theorem villeMax_mono_ground {k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (α : Fin k → Option (ZMod 2)) :
    villeMax α n₁ ≤ villeMax α n₂ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAlphaVille_card_eq_villeMax α n₁
  have h := (hℱ.map (Fin.castLEEmb hn)).card_le_villeMax
  rwa [Finset.card_map, hcard] at h

/-- The single-coordinate `ville` mask `α_ℓ^k = (*, ..., *, 1, *, ..., *)` with `some 1` at
the `ℓ`-th intersection-union coordinate (`i.1 + 1 = ℓ`) and `none` elsewhere. -/
def villeMask (k ℓ : ℕ) : Fin k → Option (ZMod 2) :=
  fun i ↦ if i.1 + 1 = ℓ then some 1 else none

/-- Definitional unfolding of `Finset.villeMask`. -/
theorem villeMask_def (k ℓ : ℕ) :
    villeMask k ℓ = fun i : Fin k ↦ if i.1 + 1 = ℓ then some 1 else none := rfl

/-- Coordinate evaluation of `Finset.villeMask`. -/
@[simp, grind =]
theorem villeMask_apply (k ℓ : ℕ) (i : Fin k) :
    villeMask k ℓ i = if i.1 + 1 = ℓ then some 1 else none := rfl

/-- Characterization of `IsAlphaVille (villeMask k ℓ)` for arbitrary `k ℓ : ℕ`. -/
theorem isAlphaVille_villeMask_iff {U : Type*} [DecidableEq U] {k ℓ : ℕ}
    {ℱ : Finset (Finset U)} :
    IsAlphaVille (villeMask k ℓ) ℱ ↔
      ℓ ≤ k → ∀ (s : Finset (Finset U)) (hs : s.Nonempty),
        s ⊆ ℱ → s.card = ℓ → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) = 1 := by
  refine ⟨fun h hℓk s hs hsSub hcard ↦ ?_, fun h i a ha s hs hsSub hcard ↦ ?_⟩
  · have hpos : 0 < ℓ := hcard ▸ hs.card_pos
    have hi_eq : (⟨ℓ - 1, by omega⟩ : Fin k).1 + 1 = ℓ := by simp only; omega
    have hi : villeMask k ℓ ⟨ℓ - 1, by omega⟩ = some 1 := by simp [villeMask_apply, hi_eq]
    exact h ⟨ℓ - 1, by omega⟩ 1 hi s hs hsSub (by simp only; omega)
  · simp only [villeMask_apply] at ha
    split_ifs at ha with heq
    have ha1 : a = 1 := Option.some.inj ha.symm
    have hℓk : ℓ ≤ k := heq ▸ i.2
    subst ha1
    exact h hℓk s hs hsSub (hcard.trans heq)

/-- Characterization of `IsAlphaVille (villeMask k ℓ)` when `ℓ ≤ k`. -/
theorem isAlphaVille_villeMask_iff_of_le {U : Type*} [DecidableEq U] {k ℓ : ℕ}
    (hℓk : ℓ ≤ k) {ℱ : Finset (Finset U)} :
    IsAlphaVille (villeMask k ℓ) ℱ ↔
      ∀ (s : Finset (Finset U)) (hs : s.Nonempty),
        s ⊆ ℱ → s.card = ℓ → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod 2) = 1 :=
  ⟨fun h ↦ isAlphaVille_villeMask_iff.mp h hℓk,
    fun h ↦ isAlphaVille_villeMask_iff.mpr (fun _ ↦ h)⟩

end AlphaVille

/-! ### General `(m, I)`-Towns and `(m, I)`-Villes -/

section ModFamilies

/-- A finite set family `ℱ` on `U` is an `(m, I)`-town (for `I : Fin k → Set (ZMod m)`) if
for every `i : Fin k` and every `(i.1 + 1)`-element subfamily `s ⊆ ℱ`, the cardinality of
`s.inf' hs id` modulo `m` lies in `I i`. -/
def IsModTown {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m))
    (ℱ : Finset (Finset U)) : Prop :=
  ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
    s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod m) ∈ I i

/-- Definitional unfolding of `Papers.arxiv_2606_11139.IsModTown`. -/
theorem isModTown_def {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m))
    (ℱ : Finset (Finset U)) :
    IsModTown I ℱ = ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod m) ∈ I i := rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsModTown`. -/
@[simp, grind =]
theorem isModTown_iff {U : Type*} [DecidableEq U] {m k : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ : Finset (Finset U)} :
    IsModTown I ℱ ↔ ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → ((s.inf' hs id).card : ZMod m) ∈ I i := Iff.rfl

/-- The empty family is vacuously an `(m, I)`-town. -/
theorem IsModTown.empty {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m)) :
    IsModTown I (∅ : Finset (Finset U)) := fun _ _ hs hsSub _ ↦ by
  obtain ⟨A, hA⟩ := hs; exact False.elim (Finset.notMem_empty A (hsSub hA))

/-- Any subfamily of an `(m, I)`-town is again an `(m, I)`-town. -/
theorem IsModTown.subset {U : Type*} [DecidableEq U] {m k : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ 𝒢 : Finset (Finset U)} (h𝒢 : IsModTown I 𝒢) (hsub : ℱ ⊆ 𝒢) : IsModTown I ℱ :=
  fun i s hs hsSub hcard ↦ h𝒢 i s hs (hsSub.trans hsub) hcard

/-- Mapping a set family along a ground embedding `f : U ↪ V` preserves and reflects
`Papers.arxiv_2606_11139.IsModTown`. -/
theorem isModTown_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {m k : ℕ}
    {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (f : U ↪ V) :
    IsModTown I (ℱ.map (Finset.mapEmbedding f).toEmbedding) ↔ IsModTown I ℱ :=
  intersection_family_map_iff (fun i c ↦ (c : ZMod m) ∈ I i) f ℱ

/-- Mapping an `(m, I)`-town along a ground embedding `f : U ↪ V` yields an `(m, I)`-town. -/
theorem IsModTown.map {U V : Type*} [DecidableEq U] [DecidableEq V] {m k : ℕ}
    {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (hℱ : IsModTown I ℱ) (f : U ↪ V) :
    IsModTown I (ℱ.map (Finset.mapEmbedding f).toEmbedding) :=
  (isModTown_map_iff f).2 hℱ

/-- The extremal `(m, I)`-town cardinality `f_{m, I}(n)`: the maximum cardinality of an
`(m, I)`-town of subsets of `Fin n`. -/
noncomputable def modTownMax {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ ∧ ℱ.card = r}

/-- Definitional unfolding of `Papers.arxiv_2606_11139.modTownMax`. -/
theorem modTownMax_def {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    modTownMax I n =
      sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ ∧ ℱ.card = r} := rfl

/-- The set of cardinalities of `(m, I)`-towns on `Fin n` is bounded above (by `2 ^ n`). -/
theorem modTownMax_bddAbove {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    BddAbove {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ ∧ ℱ.card = r} :=
  familyMax_bddAbove _

/-- Every `modTownMax I n` is attained by some `(m, I)`-town on `Fin n`. -/
theorem exists_isModTown_card_eq_modTownMax {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ ∧ ℱ.card = modTownMax I n :=
  exists_card_eq_familyMax (IsModTown.empty I)

/-- Every `(m, I)`-town on `Fin n` has cardinality at most `modTownMax I n`. -/
theorem IsModTown.card_le_modTownMax {m k n : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsModTown I ℱ) : ℱ.card ≤ modTownMax I n :=
  le_csSup (modTownMax_bddAbove I n) ⟨ℱ, hℱ, rfl⟩

/-- Every `(m, I)`-town on a finite type `U` has cardinality at most
`modTownMax I (Fintype.card U)`. -/
theorem IsModTown.card_le_modTownMax_fintype {U : Type*} [DecidableEq U] [Fintype U]
    {m k : ℕ} {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (hℱ : IsModTown I ℱ) :
    ℱ.card ≤ modTownMax I (Fintype.card U) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h := (hℱ.map e.toEmbedding).card_le_modTownMax
  rwa [Finset.card_map] at h

/-- `r ≤ modTownMax I n` holds iff there exists an `(m, I)`-town on `Fin n` of card `r`. -/
theorem le_modTownMax_iff {m k n r : ℕ} {I : Fin k → Set (ZMod m)} :
    r ≤ modTownMax I n ↔ ∃ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ ∧ ℱ.card = r :=
  le_familyMax_iff (IsModTown.empty I) (fun h𝒢 hsub ↦ h𝒢.subset hsub)

/-- `modTownMax I n ≤ r` holds iff every `(m, I)`-town on `Fin n` has card at most `r`. -/
theorem modTownMax_le_iff {m k n r : ℕ} {I : Fin k → Set (ZMod m)} :
    modTownMax I n ≤ r ↔ ∀ ℱ : Finset (Finset (Fin n)), IsModTown I ℱ → ℱ.card ≤ r :=
  familyMax_le_iff (IsModTown.empty I)

/-- `modTownMax I n` is at most `2 ^ n`. -/
theorem modTownMax_le_two_pow {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    modTownMax I n ≤ 2 ^ n :=
  familyMax_le_two_pow (IsModTown.empty I)

/-- A finite set family `ℱ` on `U` is an `(m, I)`-ville (for `I : Fin k → Set (ZMod m)`) if
for every `i : Fin k` and every `(i.1 + 1)`-element subfamily `s ⊆ ℱ`, the sum
`|⋂₀ s| + |⋃₀ s|` modulo `m` lies in `I i`. -/
def IsModVille {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m))
    (ℱ : Finset (Finset U)) : Prop :=
  ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
    s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod m) ∈ I i

/-- Definitional unfolding of `Papers.arxiv_2606_11139.IsModVille`. -/
theorem isModVille_def {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m))
    (ℱ : Finset (Finset U)) :
    IsModVille I ℱ = ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod m) ∈ I i :=
  rfl

/-- Characterization of `Papers.arxiv_2606_11139.IsModVille`. -/
@[simp, grind =]
theorem isModVille_iff {U : Type*} [DecidableEq U] {m k : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ : Finset (Finset U)} :
    IsModVille I ℱ ↔ ∀ (i : Fin k) (s : Finset (Finset U)) (hs : s.Nonempty),
      s ⊆ ℱ → s.card = i.1 + 1 → (((s.inf' hs id).card + (s.sup id).card : ℕ) : ZMod m) ∈ I i :=
  Iff.rfl

/-- The empty family is vacuously an `(m, I)`-ville. -/
theorem IsModVille.empty {U : Type*} [DecidableEq U] {m k : ℕ} (I : Fin k → Set (ZMod m)) :
    IsModVille I (∅ : Finset (Finset U)) := fun _ _ hs hsSub _ ↦ by
  obtain ⟨A, hA⟩ := hs; exact False.elim (Finset.notMem_empty A (hsSub hA))

/-- Any subfamily of an `(m, I)`-ville is again an `(m, I)`-ville. -/
theorem IsModVille.subset {U : Type*} [DecidableEq U] {m k : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ 𝒢 : Finset (Finset U)} (h𝒢 : IsModVille I 𝒢) (hsub : ℱ ⊆ 𝒢) : IsModVille I ℱ :=
  fun i s hs hsSub hcard ↦ h𝒢 i s hs (hsSub.trans hsub) hcard

/-- Mapping a set family along a ground embedding `f : U ↪ V` preserves and reflects
`Papers.arxiv_2606_11139.IsModVille`. -/
theorem isModVille_map_iff {U V : Type*} [DecidableEq U] [DecidableEq V] {m k : ℕ}
    {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (f : U ↪ V) :
    IsModVille I (ℱ.map (Finset.mapEmbedding f).toEmbedding) ↔ IsModVille I ℱ :=
  intersection_union_family_map_iff (fun i cInf cSup ↦ ((cInf + cSup : ℕ) : ZMod m) ∈ I i) f ℱ

/-- Mapping an `(m, I)`-ville along a ground embedding `f : U ↪ V` yields an `(m, I)`-ville. -/
theorem IsModVille.map {U V : Type*} [DecidableEq U] [DecidableEq V] {m k : ℕ}
    {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (hℱ : IsModVille I ℱ) (f : U ↪ V) :
    IsModVille I (ℱ.map (Finset.mapEmbedding f).toEmbedding) :=
  (isModVille_map_iff f).2 hℱ

/-- The extremal `(m, I)`-ville cardinality `g_{m, I}(n)`: the maximum cardinality of an
`(m, I)`-ville of subsets of `Fin n`. -/
noncomputable def modVilleMax {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ ∧ ℱ.card = r}

/-- Definitional unfolding of `Papers.arxiv_2606_11139.modVilleMax`. -/
theorem modVilleMax_def {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    modVilleMax I n =
      sSup {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ ∧ ℱ.card = r} := rfl

/-- The set of cardinalities of `(m, I)`-villes on `Fin n` is bounded above (by `2 ^ n`). -/
theorem modVilleMax_bddAbove {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    BddAbove {r : ℕ | ∃ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ ∧ ℱ.card = r} :=
  familyMax_bddAbove _

/-- Every `modVilleMax I n` is attained by some `(m, I)`-ville on `Fin n`. -/
theorem exists_isModVille_card_eq_modVilleMax {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ ∧ ℱ.card = modVilleMax I n :=
  exists_card_eq_familyMax (IsModVille.empty I)

/-- Every `(m, I)`-ville on `Fin n` has cardinality at most `modVilleMax I n`. -/
theorem IsModVille.card_le_modVilleMax {m k n : ℕ} {I : Fin k → Set (ZMod m)}
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsModVille I ℱ) : ℱ.card ≤ modVilleMax I n :=
  le_csSup (modVilleMax_bddAbove I n) ⟨ℱ, hℱ, rfl⟩

/-- Every `(m, I)`-ville on a finite type `U` has cardinality at most
`modVilleMax I (Fintype.card U)`. -/
theorem IsModVille.card_le_modVilleMax_fintype {U : Type*} [DecidableEq U] [Fintype U]
    {m k : ℕ} {I : Fin k → Set (ZMod m)} {ℱ : Finset (Finset U)} (hℱ : IsModVille I ℱ) :
    ℱ.card ≤ modVilleMax I (Fintype.card U) := by
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have h := (hℱ.map e.toEmbedding).card_le_modVilleMax
  rwa [Finset.card_map] at h

/-- `r ≤ modVilleMax I n` holds iff there exists an `(m, I)`-ville on `Fin n` of card `r`. -/
theorem le_modVilleMax_iff {m k n r : ℕ} {I : Fin k → Set (ZMod m)} :
    r ≤ modVilleMax I n ↔ ∃ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ ∧ ℱ.card = r :=
  le_familyMax_iff (IsModVille.empty I) (fun h𝒢 hsub ↦ h𝒢.subset hsub)

/-- `modVilleMax I n ≤ r` holds iff every `(m, I)`-ville on `Fin n` has card at most `r`. -/
theorem modVilleMax_le_iff {m k n r : ℕ} {I : Fin k → Set (ZMod m)} :
    modVilleMax I n ≤ r ↔ ∀ ℱ : Finset (Finset (Fin n)), IsModVille I ℱ → ℱ.card ≤ r :=
  familyMax_le_iff (IsModVille.empty I)

/-- `modVilleMax I n` is at most `2 ^ n`. -/
theorem modVilleMax_le_two_pow {m k : ℕ} (I : Fin k → Set (ZMod m)) (n : ℕ) :
    modVilleMax I n ≤ 2 ^ n :=
  familyMax_le_two_pow (IsModVille.empty I)

/-- `IsAlphaTown α` coincides with `IsModTown` for `m = 2` and singleton targets `{α i}`. -/
theorem isAlphaTown_iff_isModTown {U : Type*} [DecidableEq U] {k : ℕ}
    (α : Fin k → ZMod 2) (ℱ : Finset (Finset U)) :
    IsAlphaTown α ℱ ↔ IsModTown (fun i ↦ {α i}) ℱ := by
  simp only [isAlphaTown_def, isModTown_def, Set.mem_singleton_iff]

/-- `townMax α n` equals `modTownMax` for `m = 2` and singleton targets `{α i}`. -/
theorem townMax_eq_modTownMax {k : ℕ} (α : Fin k → ZMod 2) (n : ℕ) :
    townMax α n = modTownMax (fun i ↦ {α i}) n := by
  simp only [townMax_def, modTownMax_def, isAlphaTown_iff_isModTown]

/-- `IsAlphaVille α` coincides with `IsModVille` for `m = 2` and targets sending `none` to
`Set.univ` and `some a` to `{a}`. -/
theorem isAlphaVille_iff_isModVille {U : Type*} [DecidableEq U] {k : ℕ}
    (α : Fin k → Option (ZMod 2)) (ℱ : Finset (Finset U)) :
    IsAlphaVille α ℱ ↔
      IsModVille (fun i ↦ Option.elim (α i) Set.univ (fun a ↦ {a})) ℱ := by
  refine ⟨fun h i s hs hsSub hcard ↦ ?_, fun h i a ha s hs hsSub hcard ↦ ?_⟩
  · cases hα : α i with
    | none => simp [hα]
    | some a =>
      dsimp only; rw [hα]
      simp only [Option.elim_some, Set.mem_singleton_iff]
      exact h i a hα s hs hsSub hcard
  · have hmem := h i s hs hsSub hcard
    dsimp only at hmem; rw [ha] at hmem
    simpa only [Option.elim_some, Set.mem_singleton_iff] using hmem

/-- `villeMax α n` equals `modVilleMax` for `m = 2` and targets sending `none` to `Set.univ`
and `some a` to `{a}`. -/
theorem villeMax_eq_modVilleMax {k : ℕ} (α : Fin k → Option (ZMod 2)) (n : ℕ) :
    villeMax α n =
      modVilleMax (fun i ↦ Option.elim (α i) Set.univ (fun a ↦ {a})) n := by
  simp only [villeMax_def, modVilleMax_def, isAlphaVille_iff_isModVille]

end ModFamilies

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: the three singletons on `Fin 3` form an oddtown (`![1, 0]`-town) of
cardinality `3`. -/
theorem exists_isAlphaTown_oddtown_fin_three :
    ∃ ℱ : Finset (Finset (Fin 3)), IsAlphaTown ![1, 0] ℱ ∧ ℱ.card = 3 := by
  refine ⟨{({0} : Finset (Fin 3)), {1}, {2}}, ?_, by decide⟩
  have hcheck : ∀ (i : Fin 2),
      ∀ t ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))).powerset,
      ∀ ht : t.Nonempty, t.card = i.1 + 1 →
        ((t.inf' ht id).card : ZMod 2) = (![1, 0] : Fin 2 → ZMod 2) i := by decide
  intro i s hs hsSub hscard
  exact hcheck i s (Finset.mem_powerset.mpr hsSub) hs hscard

/-- Negative witness: `{{0}, {0, 1}}` on `Fin 3` fails `IsAlphaTown ![1, 0]` because the
pairwise intersection `{0}` has odd cardinality. -/
theorem exists_not_isAlphaTown_oddtown_fin_three :
    ∃ ℱ : Finset (Finset (Fin 3)), ¬ IsAlphaTown ![1, 0] ℱ := by
  refine ⟨{({0} : Finset (Fin 3)), {0, 1}}, fun h ↦ ?_⟩
  have hcard := h 1 {({0} : Finset (Fin 3)), {0, 1}} (Finset.insert_nonempty _ _)
    Finset.Subset.rfl (by decide)
  exact absurd hcard (by decide)

/-- Positive nontrivial `α`-ville witness: the four singletons on `Fin 4` form a
`villeMask 3 3`-ville of cardinality `4`. -/
theorem exists_isAlphaVille_villeMask_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)), IsAlphaVille (villeMask 3 3) ℱ ∧ ℱ.card = 4 := by
  refine ⟨{({0} : Finset (Fin 4)), {1}, {2}, {3}},
    (isAlphaVille_villeMask_iff_of_le (by omega)).mpr ?_, by decide⟩
  have hcheck : ∀ t ∈
      ({({0} : Finset (Fin 4)), {1}, {2}, {3}} : Finset (Finset (Fin 4))).powersetCard 3,
      ∀ ht : t.Nonempty, (((t.inf' ht id).card + (t.sup id).card : ℕ) : ZMod 2) = 1 := by
    decide
  intro s hs hsSub hscard
  exact hcheck s (Finset.mem_powersetCard.mpr ⟨hsSub, hscard⟩) hs

/-- Negative `α`-ville witness: the four singletons on `Fin 4` fail `IsAlphaVille (villeMask 4 4)`
because their 4-wise intersection and union have cardinalities `0` and `4` summing to `0` mod `2`.
-/
theorem exists_not_isAlphaVille_villeMask_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)), ¬ IsAlphaVille (villeMask 4 4) ℱ := by
  refine ⟨{({0} : Finset (Fin 4)), {1}, {2}, {3}}, fun h ↦ ?_⟩
  have heq := (isAlphaVille_villeMask_iff_of_le (by omega)).mp h
    {({0} : Finset (Fin 4)), {1}, {2}, {3}} (Finset.insert_nonempty _ _)
    Finset.Subset.rfl (by decide)
  exact absurd heq (by decide)

end Witnesses

end Papers.arxiv_2606_11139
