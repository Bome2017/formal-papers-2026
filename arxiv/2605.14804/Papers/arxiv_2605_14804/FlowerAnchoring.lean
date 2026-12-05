module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14804.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Anchoring Characterizations and the Flower Construction

This module formalizes the anchoring characterizations and the general flower decomposition
construction from Section 3 of the paper:

* Anchor existence (`exists_isAnchored_iff_isWeakDecompColorable`): a decomposition admits an
  order-`k` anchor (`0 < k`) iff it is weakly `k`-colourable.
* Unique colourability via singleton anchors
  (`isUniquelyDecompColorable_iff_isAnchored_singletons` and
  `isUniquelyDecompColorable_two_iff_isAnchored_singleton`).
* Transport and projection API for `IsAnchored`, `IsProtoAnchored`, and disjoint
  `IsHDecomposition` unions.
* The flower decomposition `flowerDecomp` (`fd_r(D, Dhat_1)`) and its lift `flowerDecompIn` into
  an ambient supergraph `G`, its decomposition theorem `isHDecomposition_flowerDecomp`, and Lemma
  `lem: flower form` (`flowerDecomp_isProtoAnchored` together with the `k = 2` specialization
  `flowerDecomp_isProtoAnchored_two`).

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 3 (line 544): `exists_isAnchored_iff_isWeakDecompColorable`.
* Section 3, Remark (lines 546–550): `isUniquelyDecompColorable_iff_isAnchored_singletons`,
  `isUniquelyDecompColorable_two_iff_isAnchored_singleton`.
* Section 3 (lines 552–554): `flowerPetalHom`, `flowerCoreHom`, `flowerDecomp`, `flowerDecompIn`,
  `flowerAnchors`, `isHDecomposition_flowerDecomp`, `isHDecomposition_flowerDecompIn`.
* Section 3, Lemma `lem: flower form` (lines 556–568) and `k = 2` observation (line 571):
  `flowerDecomp_isProtoAnchored`, `flowerDecompIn_isProtoAnchored`,
  `flowerDecomp_isProtoAnchored_two`, `flowerDecompIn_isProtoAnchored_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section AnchoringAPI

variable {V V' ι ι' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

private lemma exists_perm_fin_of_injOn {k : ℕ} (S : Finset (Fin k)) {f : Fin k → Fin k}
    (hf : Set.InjOn f S) : ∃ σ : Equiv.Perm (Fin k), ∀ c ∈ S, σ (f c) = c := by
  classical
  let T : Finset (Fin k) := S.image f
  have hcard : T.card = S.card := Finset.card_image_iff.mpr hf
  have hcomp_card : Fintype.card (↥(Tᶜ : Finset (Fin k))) =
      Fintype.card (↥(Sᶜ : Finset (Fin k))) := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard]
  let eComp : ↥(Tᶜ : Finset (Fin k)) ≃ ↥(Sᶜ : Finset (Fin k)) :=
    Fintype.equivOfCardEq hcomp_card
  let eIm : ↥S ≃ ↥T := Equiv.ofBijective
    (fun x : ↥S ↦ (⟨f x.1, Finset.mem_image_of_mem f x.2⟩ : ↥T))
    ⟨fun a b h ↦ Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let toFun : Fin k → Fin k := fun y ↦
    if hy : y ∈ T then (eIm.symm ⟨y, hy⟩).1
    else (eComp ⟨y, Finset.mem_compl.mpr hy⟩).1
  let invFun : Fin k → Fin k := fun c ↦
    if hc : c ∈ S then f c
    else (eComp.symm ⟨c, Finset.mem_compl.mpr hc⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro y
    by_cases hy : y ∈ T
    · simp only [toFun, hy, ↓reduceDIte]
      have hmem : (eIm.symm ⟨y, hy⟩).1 ∈ S := (eIm.symm ⟨y, hy⟩).2
      simp only [invFun, hmem, ↓reduceDIte]
      exact congrArg Subtype.val (eIm.apply_symm_apply ⟨y, hy⟩)
    · simp only [toFun, hy, ↓reduceDIte]
      have hnot : (eComp ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
        Finset.mem_compl.mp (eComp ⟨y, Finset.mem_compl.mpr hy⟩).2
      simp only [invFun, hnot, ↓reduceDIte]
      exact congrArg Subtype.val (eComp.symm_apply_apply ⟨y, Finset.mem_compl.mpr hy⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro c
    by_cases hc : c ∈ S
    · have hfc : f c ∈ T := Finset.mem_image_of_mem f hc
      simp only [invFun, hc, ↓reduceDIte, toFun, hfc, ↓reduceDIte]
      exact congrArg Subtype.val (eIm.symm_apply_apply ⟨c, hc⟩)
    · have hnot : (eComp.symm ⟨c, Finset.mem_compl.mpr hc⟩).1 ∉ T :=
        Finset.mem_compl.mp (eComp.symm ⟨c, Finset.mem_compl.mpr hc⟩).2
      simp only [invFun, hc, ↓reduceDIte, toFun, hnot, ↓reduceDIte]
      exact congrArg Subtype.val (eComp.apply_symm_apply ⟨c, Finset.mem_compl.mpr hc⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun c hc ↦ ?_⟩
  have hfc : f c ∈ T := Finset.mem_image_of_mem f hc
  simp only [Equiv.coe_fn_mk, toFun, hfc, ↓reduceDIte]
  exact congrArg Subtype.val (eIm.symm_apply_apply ⟨c, hc⟩)

private lemma perm_eq_one_of_card_le_fixed {k : ℕ} {σ : Equiv.Perm (Fin k)}
    {A : Set (Fin k)} (hfix : ∀ c ∈ A, σ c = c) (hcard : k - 1 ≤ A.ncard) :
    σ = 1 := by
  classical
  refine Equiv.Perm.ext fun c ↦ ?_
  by_contra hne
  have hne' : σ c ≠ c := hne
  have hcA : c ∉ A := fun hc ↦ hne' (hfix c hc)
  have hscA : σ c ∉ A := fun hsc ↦ hne' (σ.injective (hfix (σ c) hsc))
  let F : Finset (Fin k) := A.toFinite.toFinset
  have hFcard : F.card = A.ncard := by
    rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
  have hcF : c ∈ Fᶜ := Finset.mem_compl.mpr (by simpa [F] using hcA)
  have hscF : σ c ∈ Fᶜ := Finset.mem_compl.mpr (by simpa [F] using hscA)
  have hgt : 1 < Fᶜ.card := Finset.one_lt_card.mpr ⟨σ c, hscF, c, hcF, hne'⟩
  have hcomp : Fᶜ.card = k - F.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Reindexing `IsProtoAnchored` along an equivalence of decomposition index types. -/
theorem isProtoAnchored_comp_equiv_iff {k r : ℕ} {B : ι → G.Subgraph}
    {S : Fin r → Fin k → Set V} (e : ι' ≃ ι) :
    IsProtoAnchored (B ∘ e) S ↔ IsProtoAnchored B S := by
  have hweak : ∀ ψ : V → Fin k, IsWeakDecompColoring (B ∘ e) ψ ↔ IsWeakDecompColoring B ψ :=
    fun ψ ↦ ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm,
      fun h ↦ h.comp_equiv e⟩
  simp only [isProtoAnchored_iff, hweak]

/-- Uniqueness elimination for `IsProtoAnchored`: any two weak `k`-colourings matching the anchor
family agree identically. -/
theorem IsProtoAnchored.unique {k r : ℕ} {B : ι → G.Subgraph} {S : Fin r → Fin k → Set V}
    (h : IsProtoAnchored B S) {ψ₁ ψ₂ : V → Fin k}
    (hcol₁ : IsWeakDecompColoring B ψ₁) (hhet₁ : ∀ i : Fin r, AreHeterochromatic (S i) ψ₁)
    (h0₁ : ∀ (hr : 0 < r) (c : Fin k) (v : V), v ∈ S ⟨0, hr⟩ c → ψ₁ v = c)
    (hcol₂ : IsWeakDecompColoring B ψ₂) (hhet₂ : ∀ i : Fin r, AreHeterochromatic (S i) ψ₂)
    (h0₂ : ∀ (hr : 0 < r) (c : Fin k) (v : V), v ∈ S ⟨0, hr⟩ c → ψ₂ v = c) :
    ψ₁ = ψ₂ := by
  obtain ⟨_, _, _, _, _, huniq⟩ := (isProtoAnchored_iff).mp h
  exact (huniq ψ₁ ⟨hcol₁, hhet₁, h0₁⟩).trans (huniq ψ₂ ⟨hcol₂, hhet₂, h0₂⟩).symm

/-- Uniqueness elimination for `IsAnchored`: any two weak `k`-colourings matching the anchor
family agree identically. -/
theorem IsAnchored.unique {k : ℕ} {B : ι → G.Subgraph} {T : Fin k → Set V}
    (h : IsAnchored B T) {ψ₁ ψ₂ : V → Fin k}
    (hcol₁ : IsWeakDecompColoring B ψ₁) (hhet₁ : AreHeterochromatic T ψ₁)
    (h0₁ : ∀ (c : Fin k) (v : V), v ∈ T c → ψ₁ v = c)
    (hcol₂ : IsWeakDecompColoring B ψ₂) (hhet₂ : AreHeterochromatic T ψ₂)
    (h0₂ : ∀ (c : Fin k) (v : V), v ∈ T c → ψ₂ v = c) :
    ψ₁ = ψ₂ := by
  obtain ⟨_, _, _, _, huniq⟩ := (isAnchored_iff).mp h
  exact (huniq ψ₁ ⟨hcol₁, hhet₁, h0₁⟩).trans (huniq ψ₂ ⟨hcol₂, hhet₂, h0₂⟩).symm

/-- Reindexing `IsAnchored` along an equivalence of decomposition index types. -/
theorem isAnchored_comp_equiv_iff {k : ℕ} {B : ι → G.Subgraph}
    {T : Fin k → Set V} (e : ι' ≃ ι) :
    IsAnchored (B ∘ e) T ↔ IsAnchored B T := by
  rw [isAnchored_def, isAnchored_def]
  exact isProtoAnchored_comp_equiv_iff e

/-- Eliminating an empty `Sum.inl` component preserves `IsAnchored`. -/
theorem isAnchored_sum_empty_elim_iff {k : ℕ} {B₀ : Empty → G.Subgraph}
    {B₁ : ι → G.Subgraph} {T : Fin k → Set V} :
    IsAnchored (Sum.elim B₀ B₁) T ↔ IsAnchored B₁ T := by
  have hweak : ∀ ψ : V → Fin k,
      IsWeakDecompColoring (Sum.elim B₀ B₁) ψ ↔ IsWeakDecompColoring B₁ ψ := fun ψ ↦ by
    rw [isWeakDecompColoring_sum_elim_iff]
    exact ⟨And.right, fun h ↦ ⟨by rw [isWeakDecompColoring_iff]; exact fun i ↦ i.elim, h⟩⟩
  simp only [isAnchored_iff, hweak]

/-- Restricting or lifting a decomposition along `Hom.ofLE` preserves weak colourings. -/
theorem isWeakDecompColoring_map_ofLE_iff {α : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (B : ι → G₁.Subgraph) (φ : V → α) :
    IsWeakDecompColoring (fun i ↦ (B i).map (Hom.ofLE h)) φ ↔ IsWeakDecompColoring B φ := by
  simp [isWeakDecompColoring_iff]

/-- Transporting `IsProtoAnchored` along `Hom.ofLE` preserves the anchor sets verbatim. -/
theorem isProtoAnchored_map_ofLE_iff {k r : ℕ} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (B : ι → G₁.Subgraph) (S : Fin r → Fin k → Set V) :
    IsProtoAnchored (fun i ↦ (B i).map (Hom.ofLE h)) S ↔ IsProtoAnchored B S := by
  simp only [isProtoAnchored_iff, isWeakDecompColoring_map_ofLE_iff]

/-- Transporting `IsAnchored` along `Hom.ofLE` preserves the anchor sets verbatim. -/
theorem isAnchored_map_ofLE_iff {k : ℕ} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (B : ι → G₁.Subgraph) (T : Fin k → Set V) :
    IsAnchored (fun i ↦ (B i).map (Hom.ofLE h)) T ↔ IsAnchored B T := by
  rw [isAnchored_def, isAnchored_def]
  exact isProtoAnchored_map_ofLE_iff h B (fun _ ↦ T)

/-- Transporting `IsAnchored` along a graph isomorphism `e : G ≃g G'`. -/
theorem isAnchored_map_iso_iff {k : ℕ} (e : G ≃g G') (B : ι → G.Subgraph)
    (T : Fin k → Set V) :
    IsAnchored (fun i ↦ (B i).map e.toHom) (fun c ↦ e '' T c) ↔ IsAnchored B T := by
  have hdisj : Pairwise (fun c₁ c₂ ↦ Disjoint (e '' T c₁) (e '' T c₂)) ↔
      Pairwise (fun c₁ c₂ ↦ Disjoint (T c₁) (T c₂)) := by
    refine ⟨fun h c₁ c₂ hne ↦ ?_,
      fun h c₁ c₂ hne ↦ Set.disjoint_image_of_injective e.injective (h hne)⟩
    dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (h hne) ⟨x, hx₁, rfl⟩ ⟨x, hx₂, rfl⟩
  have hhet : ∀ ψ : V' → Fin k,
      AreHeterochromatic (fun c ↦ e '' T c) ψ ↔ AreHeterochromatic T (ψ ∘ e) := by
    intro ψ
    simp only [areHeterochromatic_iff, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j u v hu hv ↦ h1 j (e u) (e v) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩,
        fun j₁ j₂ hne u v hu hv ↦ h2 j₁ j₂ hne (e u) (e v) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rintro j _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact h1 j u v hu hv,
        by rintro j₁ j₂ hne _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; exact h2 j₁ j₂ hne u v hu hv⟩
  have hpre : ∀ ψ : V' → Fin k,
      (∀ (c : Fin k) (v : V'), v ∈ e '' T c → ψ v = c) ↔
        (∀ (c : Fin k) (u : V), u ∈ T c → (ψ ∘ e) u = c) := by
    intro ψ
    constructor
    · intro h c u hu; exact h c (e u) ⟨u, hu, rfl⟩
    · rintro h c _ ⟨u, hu, rfl⟩; exact h c u hu
  simp only [isAnchored_iff, hdisj]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨ψ, ⟨hcol, hht, hp⟩, huniq⟩
    refine ⟨ψ ∘ e, ⟨(isWeakDecompColoring_map_iff e ψ).mp hcol, (hhet ψ).mp hht,
      (hpre ψ).mp hp⟩, fun φ ⟨hc, hh, hpf⟩ ↦ ?_⟩
    have heq := huniq (φ ∘ e.symm)
      ⟨hc.congr e, (hhet _).mpr (by simpa [Function.comp_def] using hh),
        (hpre _).mpr (by simpa [Function.comp_def] using hpf)⟩
    funext u
    simpa using congrFun heq (e u)
  · rintro ⟨φ, ⟨hcol, hht, hp⟩, huniq⟩
    refine ⟨φ ∘ e.symm, ⟨hcol.congr e, (hhet _).mpr (by simpa [Function.comp_def] using hht),
      (hpre _).mpr (by simpa [Function.comp_def] using hp)⟩, fun ψ ⟨hc, hh, hpf⟩ ↦ ?_⟩
    have heq := huniq (ψ ∘ e) ⟨(isWeakDecompColoring_map_iff e ψ).mp hc, (hhet ψ).mp hh,
      (hpre ψ).mp hpf⟩
    funext v
    obtain ⟨u, rfl⟩ := e.surjective v
    have h := congrFun heq u
    simpa [Function.comp_def] using h

/-- For `0 < k`, a decomposition `B` admits an order-`k` anchor iff `B` is weakly
`k`-colourable. -/
theorem exists_isAnchored_iff_isWeakDecompColorable {k : ℕ} (hk : 0 < k)
    (B : ι → G.Subgraph) :
    (∃ T : Fin k → Set V, IsAnchored B T) ↔ IsWeakDecompColorable B k := by
  constructor
  · rintro ⟨T, hT⟩
    rw [isAnchored_iff] at hT
    obtain ⟨ψ, ⟨hcol, _⟩, _⟩ := hT.2.2
    exact (isWeakDecompColorable_iff).mpr ⟨ψ, hcol⟩
  · intro hcol
    obtain ⟨φ, hφ⟩ := (isWeakDecompColorable_iff).mp hcol
    let T : Fin k → Set V := fun c ↦ φ ⁻¹' {c}
    refine ⟨T, (isAnchored_iff).mpr ⟨hk, ?_, ?_⟩⟩
    · intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
    · refine ⟨φ, ⟨hφ, ?_, fun c v hv ↦ hv⟩, fun ψ ⟨_, _, hψ⟩ ↦ ?_⟩
      · rw [areHeterochromatic_iff]
        refine ⟨fun j u v hu hv ↦ hu.trans hv.symm,
          fun j₁ j₂ hne u v hu hv heq ↦ hne (hu.symm.trans (heq.trans hv))⟩
      · funext v
        exact hψ (φ v) v rfl

/-- Singleton sets `{a i}` are heterochromatic under `φ` iff `φ ∘ a` is injective. -/
theorem areHeterochromatic_singletons_iff {α : Type*} {m : ℕ} (a : Fin m → V) (φ : V → α) :
    AreHeterochromatic (fun i : Fin m ↦ ({a i} : Set V)) φ ↔ Function.Injective (φ ∘ a) := by
  rw [areHeterochromatic_iff]
  constructor
  · rintro ⟨_, h2⟩ i j hij
    by_contra hne
    exact h2 i j hne (a i) (a j) rfl rfl hij
  · intro hinj
    refine ⟨?_, ?_⟩
    · intro j u v hu hv
      rw [Set.mem_singleton_iff] at hu hv
      rw [hu, hv]
    · intro j₁ j₂ hne u v hu hv heq
      rw [Set.mem_singleton_iff] at hu hv
      rw [hu, hv] at heq
      exact hne (hinj heq)

/-- If `0 < k` and `{a 0}, ..., {a (k - 2)}` are heterochromatic under every weak `k`-colouring
of `B`, then `B` is uniquely `k`-colourable iff `fun c ↦ if h : c.val < k - 1 then {a ⟨c.val, h⟩}
else ∅` is an anchor for `B`. -/
theorem isUniquelyDecompColorable_iff_isAnchored_singletons {k : ℕ} (hk : 0 < k)
    (B : ι → G.Subgraph) (a : Fin (k - 1) → V)
    (hhet : ∀ φ : V → Fin k, IsWeakDecompColoring B φ →
      AreHeterochromatic (fun i : Fin (k - 1) ↦ ({a i} : Set V)) φ) :
    IsUniquelyDecompColorable B k ↔
      IsAnchored B (fun c : Fin k ↦ if h : c.val < k - 1 then {a ⟨c.val, h⟩} else ∅) := by
  classical
  let T : Fin k → Set V := fun c ↦ if h : c.val < k - 1 then {a ⟨c.val, h⟩} else ∅
  have hT_mem : ∀ (c : Fin k) (v : V),
      v ∈ T c ↔ ∃ h : c.val < k - 1, v = a ⟨c.val, h⟩ := fun c v ↦ by
    dsimp [T]
    split_ifs with h
    · exact ⟨fun hv ↦ ⟨h, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
    · exact ⟨False.elim, fun ⟨h', _⟩ ↦ absurd h' h⟩
  have hhet_T_of_sub : ∀ (φ : V → Fin k),
      (∀ (c : Fin k) (v : V), v ∈ T c → φ v = c) → AreHeterochromatic T φ := by
    intro φ hφ
    rw [areHeterochromatic_iff]
    exact ⟨fun j u v hu hv ↦ (hφ j u hu).trans (hφ j v hv).symm,
      fun j₁ j₂ hne u v hu hv heq ↦ hne ((hφ j₁ u hu).symm.trans (heq.trans (hφ j₂ v hv)))⟩
  have hperm_of_col : ∀ φ : V → Fin k, IsWeakDecompColoring B φ →
      ∃ τ : Equiv.Perm (Fin k), ∀ (c : Fin k) (v : V), v ∈ T c → (τ ∘ φ) v = c := by
    intro φ hφ
    have hinj : Function.Injective (φ ∘ a) :=
      (areHeterochromatic_singletons_iff a φ).mp (hhet φ hφ)
    let S : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ c.val < k - 1
    let f : Fin k → Fin k := fun c ↦ if h : c.val < k - 1 then φ (a ⟨c.val, h⟩) else c
    have hf_inj : Set.InjOn f S := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h₁ : c₁.val < k - 1 := (Finset.mem_filter.mp hc₁).2
      have h₂ : c₂.val < k - 1 := (Finset.mem_filter.mp hc₂).2
      simp only [f, h₁, h₂, ↓reduceDIte] at heq
      have hfin := hinj heq
      exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) hfin)
    obtain ⟨τ, hτ⟩ := exists_perm_fin_of_injOn S hf_inj
    refine ⟨τ, fun c v hv ↦ ?_⟩
    obtain ⟨hc, rfl⟩ := (hT_mem c v).mp hv
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    have hfc : f c = φ (a ⟨c.val, hc⟩) := by simp [f, hc]
    simpa [Function.comp_def, hfc] using hτ c hcS
  constructor
  · intro huniq_dec
    obtain ⟨hcol, huniq⟩ := (isUniquelyDecompColorable_iff).mp huniq_dec
    obtain ⟨φ, hφ⟩ := (isWeakDecompColorable_iff).mp hcol
    have hinj : Function.Injective (φ ∘ a) :=
      (areHeterochromatic_singletons_iff a φ).mp (hhet φ hφ)
    have ha_inj : Function.Injective a := fun i j hij ↦ hinj (congrArg φ hij)
    have hdisj : Pairwise (fun c₁ c₂ ↦ Disjoint (T c₁) (T c₂)) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨h₁, rfl⟩ := (hT_mem c₁ v).mp hv₁
      obtain ⟨h₂, heq⟩ := (hT_mem c₂ _).mp hv₂
      have hind := ha_inj heq
      exact hne (Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) hind))
    obtain ⟨τ, hτ⟩ := hperm_of_col φ hφ
    let ψ : V → Fin k := τ ∘ φ
    have hψ_col : IsWeakDecompColoring B ψ := hφ.comp_injective τ.injective
    refine (isAnchored_iff).mpr ⟨hk, hdisj, ψ, ⟨hψ_col, hhet_T_of_sub ψ hτ, hτ⟩, ?_⟩
    intro ψ' ⟨hψ'_col, _, hψ'_T⟩
    obtain ⟨σ, hσ⟩ := huniq ψ' ψ hψ'_col hψ_col
    have hfix : ∀ c ∈ ({c : Fin k | c.val < k - 1} : Set (Fin k)), σ c = c := by
      intro c hc
      have hmem : a ⟨c.val, hc⟩ ∈ T c := (hT_mem c _).mpr ⟨hc, rfl⟩
      have h1 := hψ'_T c _ hmem
      have h2 := hτ c _ hmem
      have h3 := congrFun hσ (a ⟨c.val, hc⟩)
      dsimp [ψ, Function.comp_def] at h2 h3
      rw [h1, h2] at h3
      exact h3.symm
    have hcard : k - 1 ≤ ({c : Fin k | c.val < k - 1} : Set (Fin k)).ncard := by
      let g : Fin (k - 1) → Fin k := fun i ↦ ⟨i.val, by omega⟩
      have hg_inj : Function.Injective g := fun i j hij ↦
        Fin.ext (congrArg (Fin.val : Fin k → ℕ) hij)
      have hsub : Set.range g ⊆ {c : Fin k | c.val < k - 1} := by
        rintro _ ⟨i, rfl⟩
        exact i.isLt
      have hnc : (Set.range g).ncard = k - 1 := by
        rw [Set.ncard_range_of_injective hg_inj, Nat.card_fin]
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [hnc] at hle
    have hσ1 : σ = 1 := perm_eq_one_of_card_le_fixed hfix hcard
    rw [hσ, hσ1]
    rfl
  · intro hanch
    rw [isAnchored_iff] at hanch
    obtain ⟨_, _, ψ, ⟨hψ_col, _⟩, huniq⟩ := hanch
    rw [isUniquelyDecompColorable_iff]
    refine ⟨(isWeakDecompColorable_iff).mpr ⟨ψ, hψ_col⟩, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
    obtain ⟨τ₁, hτ₁⟩ := hperm_of_col φ₁ hφ₁
    obtain ⟨τ₂, hτ₂⟩ := hperm_of_col φ₂ hφ₂
    have heq₁ : τ₁ ∘ φ₁ = ψ := huniq (τ₁ ∘ φ₁)
      ⟨hφ₁.comp_injective τ₁.injective, hhet_T_of_sub _ hτ₁, hτ₁⟩
    have heq₂ : τ₂ ∘ φ₂ = ψ := huniq (τ₂ ∘ φ₂)
      ⟨hφ₂.comp_injective τ₂.injective, hhet_T_of_sub _ hτ₂, hτ₂⟩
    refine ⟨τ₂.trans τ₁.symm, funext fun v ↦ ?_⟩
    have h1 := congrFun heq₁ v
    have h2 := congrFun heq₂ v
    dsimp [Function.comp_def] at h1 h2 ⊢
    rw [h2, ← h1, τ₁.symm_apply_apply]

/-- A decomposition `B` is uniquely `2`-colourable iff `![{v}, ∅]` is an anchor for `B`
(for any vertex `v : V`). -/
theorem isUniquelyDecompColorable_two_iff_isAnchored_singleton
    (B : ι → G.Subgraph) (v : V) :
    IsUniquelyDecompColorable B 2 ↔ IsAnchored B ![{v}, ∅] := by
  let a : Fin (2 - 1) → V := fun _ ↦ v
  have hhet : ∀ φ : V → Fin 2, IsWeakDecompColoring B φ →
      AreHeterochromatic (fun i : Fin (2 - 1) ↦ ({a i} : Set V)) φ := by
    intro φ _
    rw [areHeterochromatic_singletons_iff]
    intro i j _
    exact Fin.ext (by omega)
  have heq : (fun c : Fin 2 ↦ if h : c.val < 2 - 1 then ({a ⟨c.val, h⟩} : Set V) else ∅) =
      ![{v}, ∅] := by
    funext c
    fin_cases c <;> simp [a]
  rw [← heq]
  exact isUniquelyDecompColorable_iff_isAnchored_singletons (by decide) B a hhet

end AnchoringAPI

section FlowerConstruction

variable {V W ιS ιDiff : Type*} {G : SimpleGraph V}

/-- Canonical graph homomorphism from a petal `(H i).coe` into the flower union
`⨆ j, (H j).spanningCoe`. -/
def flowerPetalHom {r : ℕ} (H : Fin r → G.Subgraph) (i : Fin r) :
    (H i).coe →g ⨆ j, (H j).spanningCoe where
  toFun v := v.1
  map_rel' h := iSup_adj.mpr ⟨i, h⟩

@[simp]
theorem flowerPetalHom_apply {r : ℕ} (H : Fin r → G.Subgraph) (i : Fin r)
    (v : (H i).verts) : flowerPetalHom H i v = v.1 := by rfl

/-- Injectivity of `flowerPetalHom`. -/
theorem flowerPetalHom_injective {r : ℕ} (H : Fin r → G.Subgraph) (i : Fin r) :
    Function.Injective (flowerPetalHom H i) :=
  Subtype.val_injective

/-- Canonical graph homomorphism from the core `S.coe` (where `S ≤ H ⟨0, hr⟩`) into the flower
union `⨆ j, (H j).spanningCoe`. -/
def flowerCoreHom {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (hS : S ≤ H ⟨0, hr⟩) : S.coe →g ⨆ j, (H j).spanningCoe where
  toFun v := v.1
  map_rel' h := iSup_adj.mpr ⟨⟨0, hr⟩, hS.2 h⟩

@[simp]
theorem flowerCoreHom_apply {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (hS : S ≤ H ⟨0, hr⟩) (v : S.verts) : flowerCoreHom hr H hS v = v.1 := by rfl

/-- Injectivity of `flowerCoreHom`. -/
theorem flowerCoreHom_injective {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩) :
    Function.Injective (flowerCoreHom hr H hS) :=
  Subtype.val_injective

/-- The flower decomposition `fd_r(B_S, B_1)` as a subgraph family inside
`⨆ j, (H j).spanningCoe`. -/
def flowerDecomp {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (hS : S ≤ H ⟨0, hr⟩) (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph) :
    ιS ⊕ (Fin r × ιDiff) → (⨆ j, (H j).spanningCoe).Subgraph
  | .inl s => (B_S s).map (flowerCoreHom hr H hS)
  | .inr (i, d) => (B_diff d).map ((flowerPetalHom H i).comp (θ i).toHom)

/-- Definitional expansion of `flowerDecomp` on core pieces. -/
theorem flowerDecomp_inl {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (hS : S ≤ H ⟨0, hr⟩) (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph) (s : ιS) :
    flowerDecomp hr H hS θ B_S B_diff (.inl s) =
      (B_S s).map (flowerCoreHom hr H hS) := by rfl

/-- Definitional expansion of `flowerDecomp` on petal difference pieces. -/
theorem flowerDecomp_inr {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (hS : S ≤ H ⟨0, hr⟩) (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (i : Fin r) (d : ιDiff) :
    flowerDecomp hr H hS θ B_S B_diff (.inr (i, d)) =
      (B_diff d).map ((flowerPetalHom H i).comp (θ i).toHom) := by rfl

@[simp]
theorem mem_verts_flowerDecomp_inl {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩) (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (s : ιS) (v : V) :
    v ∈ (flowerDecomp hr H hS θ B_S B_diff (.inl s)).verts ↔
      ∃ hv : v ∈ S.verts, (⟨v, hv⟩ : S.verts) ∈ (B_S s).verts := by
  rw [flowerDecomp_inl, Subgraph.map_verts]
  constructor
  · rintro ⟨x, hx, hxv⟩
    have hxv' : x.1 = v := hxv
    subst hxv'
    exact ⟨x.2, hx⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨⟨v, hv⟩, hmem, rfl⟩

@[simp]
theorem mem_verts_flowerDecomp_inr {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩) (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (i : Fin r) (d : ιDiff) (v : V) :
    v ∈ (flowerDecomp hr H hS θ B_S B_diff (.inr (i, d))).verts ↔
      ∃ u ∈ (B_diff d).verts, (θ i u).1 = v := by
  rw [flowerDecomp_inr, Subgraph.map_verts]
  rfl

/-- Lift `flowerDecomp` into the ambient supergraph `G` as a family `G.Subgraph`. -/
def flowerDecompIn {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph) :
    ιS ⊕ (Fin r × ιDiff) → G.Subgraph
  | .inl s => (B_S s).map S.hom
  | .inr (i, d) => (B_diff d).map ((H i).hom.comp (θ i).toHom)

/-- Definitional expansion of `flowerDecompIn` on core pieces. -/
theorem flowerDecompIn_inl {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph) (s : ιS) :
    flowerDecompIn hr H θ B_S B_diff (.inl s) = (B_S s).map S.hom := by rfl

/-- Definitional expansion of `flowerDecompIn` on petal difference pieces. -/
theorem flowerDecompIn_inr {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (i : Fin r) (d : ιDiff) :
    flowerDecompIn hr H θ B_S B_diff (.inr (i, d)) =
      (B_diff d).map ((H i).hom.comp (θ i).toHom) := by rfl

@[simp]
theorem mem_verts_flowerDecompIn_inl {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (s : ιS) (v : V) :
    v ∈ (flowerDecompIn hr H θ B_S B_diff (.inl s)).verts ↔
      ∃ hv : v ∈ S.verts, (⟨v, hv⟩ : S.verts) ∈ (B_S s).verts := by
  rw [flowerDecompIn_inl, Subgraph.map_verts]
  constructor
  · rintro ⟨x, hx, hxv⟩
    have hxv' : x.1 = v := hxv
    subst hxv'
    exact ⟨x.2, hx⟩
  · rintro ⟨hv, hmem⟩
    exact ⟨⟨v, hv⟩, hmem, rfl⟩

@[simp]
theorem mem_verts_flowerDecompIn_inr {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (i : Fin r) (d : ιDiff) (v : V) :
    v ∈ (flowerDecompIn hr H θ B_S B_diff (.inr (i, d))).verts ↔
      ∃ u ∈ (B_diff d).verts, (θ i u).1 = v := by
  rw [flowerDecompIn_inr, Subgraph.map_verts]
  rfl

/-- The flower union `⨆ i, (H i).spanningCoe` is a subgraph of `G`. -/
theorem iSup_spanningCoe_le {r : ℕ} (H : Fin r → G.Subgraph) :
    (⨆ i : Fin r, (H i).spanningCoe) ≤ G :=
  iSup_le fun i ↦ (H i).spanningCoe_le

/-- `flowerDecompIn` coincides with pushing `flowerDecomp` forward along any `Hom.ofLE hFG`. -/
theorem flowerDecompIn_eq_map_ofLE {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (hFG : (⨆ i : Fin r, (H i).spanningCoe) ≤ G) :
    flowerDecompIn hr H θ B_S B_diff =
      fun x ↦ (flowerDecomp hr H hS θ B_S B_diff x).map (Hom.ofLE hFG) := by
  funext x
  cases x with
  | inl s =>
    rw [flowerDecompIn_inl, flowerDecomp_inl, ← Subgraph.map_comp]
    rfl
  | inr p =>
    rw [flowerDecompIn_inr, flowerDecomp_inr, ← Subgraph.map_comp]
    rfl

/-- `flowerDecompIn` coincides with pushing `flowerDecomp` forward along `Hom.ofLE`. -/
theorem flowerDecompIn_eq_map {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph) :
    flowerDecompIn hr H θ B_S B_diff =
      fun x ↦ (flowerDecomp hr H hS θ B_S B_diff x).map (Hom.ofLE (iSup_spanningCoe_le H)) :=
  flowerDecompIn_eq_map_ofLE hr H hS θ B_S B_diff (iSup_spanningCoe_le H)

/-- Characterization of weak colourings of `flowerDecomp` via `B_S` and `B_diff` along `θ`. -/
theorem isWeakDecompColoring_flowerDecomp_iff {α : Type*} {r : ℕ} (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph} (hS : S ≤ H ⟨0, hr⟩)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (φ : V → α) :
    IsWeakDecompColoring (flowerDecomp hr H hS θ B_S B_diff) φ ↔
      IsWeakDecompColoring B_S (fun s : S.verts ↦ φ s.1) ∧
        ∀ i : Fin r, IsWeakDecompColoring B_diff (fun u : (H ⟨0, hr⟩).verts ↦ φ (θ i u).1) := by
  simp only [isWeakDecompColoring_iff]
  constructor
  · intro h
    refine ⟨fun s ↦ ?_, fun i d ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := h (.inl s)
      obtain ⟨huS, hu'⟩ := (mem_verts_flowerDecomp_inl hr H hS θ B_S B_diff s u).mp hu
      obtain ⟨hvS, hv'⟩ := (mem_verts_flowerDecomp_inl hr H hS θ B_S B_diff s v).mp hv
      exact ⟨⟨u, huS⟩, hu', ⟨v, hvS⟩, hv', huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := h (.inr (i, d))
      obtain ⟨u', hu', rfl⟩ := (mem_verts_flowerDecomp_inr hr H hS θ B_S B_diff i d u).mp hu
      obtain ⟨v', hv', rfl⟩ := (mem_verts_flowerDecomp_inr hr H hS θ B_S B_diff i d v).mp hv
      exact ⟨u', hu', v', hv', huv⟩
  · rintro ⟨hS_col, hdiff_col⟩ (s | ⟨i, d⟩)
    · obtain ⟨u, hu, v, hv, huv⟩ := hS_col s
      exact ⟨u.1, (mem_verts_flowerDecomp_inl hr H hS θ B_S B_diff s u.1).mpr ⟨u.2, hu⟩,
        v.1, (mem_verts_flowerDecomp_inl hr H hS θ B_S B_diff s v.1).mpr ⟨v.2, hv⟩, huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hdiff_col i d
      exact ⟨(θ i u).1,
        (mem_verts_flowerDecomp_inr hr H hS θ B_S B_diff i d _).mpr ⟨u, hu, rfl⟩,
        (θ i v).1,
        (mem_verts_flowerDecomp_inr hr H hS θ B_S B_diff i d _).mpr ⟨v, hv, rfl⟩, huv⟩

/-- Characterization of weak colourings of `flowerDecompIn` via `B_S` and `B_diff` along `θ`. -/
theorem isWeakDecompColoring_flowerDecompIn_iff {α : Type*} {r : ℕ} (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph}
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (φ : V → α) :
    IsWeakDecompColoring (flowerDecompIn hr H θ B_S B_diff) φ ↔
      IsWeakDecompColoring B_S (fun s : S.verts ↦ φ s.1) ∧
        ∀ i : Fin r, IsWeakDecompColoring B_diff (fun u : (H ⟨0, hr⟩).verts ↦ φ (θ i u).1) := by
  simp only [isWeakDecompColoring_iff]
  constructor
  · intro h
    refine ⟨fun s ↦ ?_, fun i d ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := h (.inl s)
      obtain ⟨huS, hu'⟩ := (mem_verts_flowerDecompIn_inl hr H θ B_S B_diff s u).mp hu
      obtain ⟨hvS, hv'⟩ := (mem_verts_flowerDecompIn_inl hr H θ B_S B_diff s v).mp hv
      exact ⟨⟨u, huS⟩, hu', ⟨v, hvS⟩, hv', huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := h (.inr (i, d))
      obtain ⟨u', hu', rfl⟩ := (mem_verts_flowerDecompIn_inr hr H θ B_S B_diff i d u).mp hu
      obtain ⟨v', hv', rfl⟩ := (mem_verts_flowerDecompIn_inr hr H θ B_S B_diff i d v).mp hv
      exact ⟨u', hu', v', hv', huv⟩
  · rintro ⟨hS_col, hdiff_col⟩ (s | ⟨i, d⟩)
    · obtain ⟨u, hu, v, hv, huv⟩ := hS_col s
      exact ⟨u.1, (mem_verts_flowerDecompIn_inl hr H θ B_S B_diff s u.1).mpr ⟨u.2, hu⟩,
        v.1, (mem_verts_flowerDecompIn_inl hr H θ B_S B_diff s v.1).mpr ⟨v.2, hv⟩, huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hdiff_col i d
      exact ⟨(θ i u).1,
        (mem_verts_flowerDecompIn_inr hr H θ B_S B_diff i d _).mpr ⟨u, hu, rfl⟩,
        (θ i v).1,
        (mem_verts_flowerDecompIn_inr hr H θ B_S B_diff i d _).mpr ⟨v, hv, rfl⟩, huv⟩

/-- Push anchor sets `P₀ : Fin k → Set V` in `H ⟨0, hr⟩` to all petals `i : Fin r` along `θ`. -/
def flowerAnchors {r k : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (P₀ : Fin k → Set V) (i : Fin r) (c : Fin k) : Set V :=
  {v : V | ∃ hv : v ∈ (H i).verts, ((θ i).symm ⟨v, hv⟩).1 ∈ P₀ c}

/-- Definitional expansion of `flowerAnchors`. -/
theorem flowerAnchors_def {r k : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (P₀ : Fin k → Set V) (i : Fin r) (c : Fin k) :
    flowerAnchors hr H θ P₀ i c =
      {v : V | ∃ hv : v ∈ (H i).verts, ((θ i).symm ⟨v, hv⟩).1 ∈ P₀ c} := by rfl

@[simp]
theorem mem_flowerAnchors {r k : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (P₀ : Fin k → Set V) (i : Fin r) (c : Fin k) (v : V) :
    v ∈ flowerAnchors hr H θ P₀ i c ↔
      ∃ hv : v ∈ (H i).verts, ((θ i).symm ⟨v, hv⟩).1 ∈ P₀ c := by rfl

/-- Membership of a transported vertex `(θ i u).1` in `flowerAnchors`. -/
theorem coe_mem_flowerAnchors_iff {r k : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (P₀ : Fin k → Set V) (i : Fin r) (c : Fin k) (u : (H ⟨0, hr⟩).verts) :
    (θ i u).1 ∈ flowerAnchors hr H θ P₀ i c ↔ u.1 ∈ P₀ c := by
  rw [mem_flowerAnchors]
  constructor
  · rintro ⟨hv, hu⟩
    have heq : (⟨(θ i u).1, hv⟩ : (H i).verts) = θ i u := Subtype.eta _ _
    rwa [heq, (θ i).symm_apply_apply] at hu
  · intro hu
    refine ⟨(θ i u).2, ?_⟩
    have heq : (⟨(θ i u).1, (θ i u).2⟩ : (H i).verts) = θ i u := Subtype.eta _ _
    rwa [heq, (θ i).symm_apply_apply]

@[simp]
theorem flowerAnchors_zero {r k : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe) (hθ0 : θ ⟨0, hr⟩ = Iso.refl)
    (P₀ : Fin k → Set V) (hP₀ : ∀ c, P₀ c ⊆ (H ⟨0, hr⟩).verts) (c : Fin k) :
    flowerAnchors hr H θ P₀ ⟨0, hr⟩ c = P₀ c := by
  ext v
  rw [mem_flowerAnchors]
  constructor
  · rintro ⟨hv, hmem⟩
    simpa [hθ0] using hmem
  · intro hv
    refine ⟨hP₀ c hv, ?_⟩
    simpa [hθ0] using hv

private lemma flower_edge_dichotomy {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (hS_ind : ∀ ⦃u v : V⦄, u ∈ S.verts → v ∈ S.verts → (H ⟨0, hr⟩).Adj u v → S.Adj u v)
    {C : SimpleGraph W} {B_S : ιS → S.coe.Subgraph} {B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph}
    (hB_S : S.coe.IsHDecomposition C B_S)
    (hB_0 : (H ⟨0, hr⟩).coe.IsHDecomposition C
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff))
    (d : ιDiff) {u v : (H ⟨0, hr⟩).verts} (huv : (B_diff d).Adj u v) :
    u.1 ∉ S.verts ∨ v.1 ∉ S.verts := by
  by_contra hboth
  push Not at hboth
  obtain ⟨huS, hvS⟩ := hboth
  have hadj0 : (H ⟨0, hr⟩).Adj u.1 v.1 := (B_diff d).adj_sub huv
  have hadjS : S.coe.Adj ⟨u.1, huS⟩ ⟨v.1, hvS⟩ := hS_ind huS hvS hadj0
  have hcov : (⨆ s, (B_S s).spanningCoe).Adj ⟨u.1, huS⟩ ⟨v.1, hvS⟩ := by
    rw [hB_S.iSup_eq]
    exact hadjS
  rw [iSup_adj] at hcov
  obtain ⟨s, hs⟩ := hcov
  have hsl : ((B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))).spanningCoe.Adj u v :=
    ⟨⟨u.1, huS⟩, ⟨v.1, hvS⟩, hs, Subtype.eta u u.2, Subtype.eta v v.2⟩
  have hdisj := hB_0.pairwise_disjoint (Sum.inl_ne_inr (a := s) (b := d))
  exact SimpleGraph.disjoint_left.mp hdisj u v hsl huv

private lemma flower_iso_preimage_mem_S {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    (i : Fin r) {u : (H ⟨0, hr⟩).verts} (hmem : (θ i u).1 ∈ S.verts) :
    u.1 = (θ i u).1 ∧ u.1 ∈ S.verts := by
  have heq : θ i ⟨(θ i u).1, (hS_le ⟨0, hr⟩).1 hmem⟩ = θ i u := by
    ext
    exact hθ_fix i (θ i u).1 hmem
  have hu : ⟨(θ i u).1, (hS_le ⟨0, hr⟩).1 hmem⟩ = u := (θ i).injective heq
  have hv : (θ i u).1 = u.1 := congrArg Subtype.val hu
  exact ⟨hv.symm, hv ▸ hmem⟩

/-- The flower decomposition `flowerDecomp` is an edge-disjoint `C`-decomposition of
`⨆ i, (H i).spanningCoe`. -/
theorem isHDecomposition_flowerDecomp {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (hS_ind : ∀ ⦃u v : V⦄, u ∈ S.verts → v ∈ S.verts → (H ⟨0, hr⟩).Adj u v → S.Adj u v)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    {C : SimpleGraph W} {B_S : ιS → S.coe.Subgraph} {B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph}
    (hB_S : S.coe.IsHDecomposition C B_S)
    (hB_0 : (H ⟨0, hr⟩).coe.IsHDecomposition C
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)) :
    (⨆ i : Fin r, (H i).spanningCoe).IsHDecomposition C
      (flowerDecomp hr H (hS_le ⟨0, hr⟩) θ B_S B_diff) := by
  let F := ⨆ i : Fin r, (H i).spanningCoe
  let cCore : Copy S.coe F :=
    (flowerCoreHom hr H (hS_le ⟨0, hr⟩)).toCopy (flowerCoreHom_injective hr H (hS_le ⟨0, hr⟩))
  let cPetal : ∀ i : Fin r, Copy (H ⟨0, hr⟩).coe F := fun i ↦
    ((flowerPetalHom H i).comp (θ i).toHom).toCopy
      ((flowerPetalHom_injective H i).comp (θ i).injective)
  refine (isHDecomposition_iff).mpr ⟨?_, ?_, ?_⟩
  · rintro (s | ⟨i, d⟩)
    · obtain ⟨eS⟩ := hB_S.iso s
      rw [flowerDecomp_inl]
      exact ⟨(cCore.isoSubgraphMap (B_S s)).symm.trans eS⟩
    · obtain ⟨eD⟩ := hB_0.iso (.inr d)
      rw [flowerDecomp_inr]
      exact ⟨((cPetal i).isoSubgraphMap (B_diff d)).symm.trans eD⟩
  · intro x y hxy
    rw [SimpleGraph.disjoint_left]
    intro a b ha hb
    rcases x with s₁ | ⟨i₁, d₁⟩ <;> rcases y with s₂ | ⟨i₂, d₂⟩
    · simp only [flowerDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        flowerCoreHom_apply] at ha hb
      obtain ⟨u₁, v₁, h1, rfl, rfl⟩ := ha
      obtain ⟨u₂, v₂, h2, hu, hv⟩ := hb
      have hu' : u₂ = u₁ := Subtype.ext hu
      have hv' : v₂ = v₁ := Subtype.ext hv
      rw [hu', hv'] at h2
      have hne : s₁ ≠ s₂ := fun h ↦ hxy (congrArg Sum.inl h)
      exact SimpleGraph.disjoint_left.mp (hB_S.pairwise_disjoint hne) u₁ v₁ h1 h2
    · simp only [flowerDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        flowerCoreHom_apply] at ha
      simp only [flowerDecomp_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        Hom.coe_comp, flowerPetalHom_apply, Function.comp_apply] at hb
      obtain ⟨u₁, v₁, _, rfl, rfl⟩ := ha
      obtain ⟨u₂, v₂, h2, hu, hv⟩ := hb
      have h1S : (θ i₂ u₂).1 ∈ S.verts := hu ▸ u₁.2
      have h2S : (θ i₂ v₂).1 ∈ S.verts := hv ▸ v₁.2
      have huS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₂ h1S).2
      have hvS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₂ h2S).2
      rcases flower_edge_dichotomy hr H hS_le hS_ind hB_S hB_0 d₂ h2 with h | h
      · exact h huS
      · exact h hvS
    · simp only [flowerDecomp_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        Hom.coe_comp, flowerPetalHom_apply, Function.comp_apply] at ha
      simp only [flowerDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        flowerCoreHom_apply] at hb
      obtain ⟨u₁, v₁, h1, ha1, hb1⟩ := ha
      obtain ⟨u₂, v₂, _, ha2, hb2⟩ := hb
      have h1S : (θ i₁ u₁).1 ∈ S.verts := ha1 ▸ ha2 ▸ u₂.2
      have h2S : (θ i₁ v₁).1 ∈ S.verts := hb1 ▸ hb2 ▸ v₂.2
      have huS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₁ h1S).2
      have hvS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₁ h2S).2
      rcases flower_edge_dichotomy hr H hS_le hS_ind hB_S hB_0 d₁ h1 with h | h
      · exact h huS
      · exact h hvS
    · simp only [flowerDecomp_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        Hom.coe_comp, flowerPetalHom_apply, Function.comp_apply] at ha hb
      obtain ⟨u₁, v₁, h1, ha1, hb1⟩ := ha
      obtain ⟨u₂, v₂, h2, ha2, hb2⟩ := hb
      by_cases hi : i₁ = i₂
      · subst hi
        have hd : d₁ ≠ d₂ := fun h ↦ hxy (by rw [h])
        have hu : u₁ = u₂ := (θ i₁).injective (Subtype.ext (ha1.trans ha2.symm))
        have hv : v₁ = v₂ := (θ i₁).injective (Subtype.ext (hb1.trans hb2.symm))
        subst hu hv
        have hdisj := hB_0.pairwise_disjoint (by
          intro heq
          exact hd (Sum.inr.inj heq))
        exact SimpleGraph.disjoint_left.mp hdisj u₁ v₁ h1 h2
      · have haS : a ∈ S.verts := by
          rw [← hInter i₁ i₂ hi]
          exact ⟨ha1 ▸ (θ i₁ u₁).2, ha2 ▸ (θ i₂ u₂).2⟩
        have hbS : b ∈ S.verts := by
          rw [← hInter i₁ i₂ hi]
          exact ⟨hb1 ▸ (θ i₁ v₁).2, hb2 ▸ (θ i₂ v₂).2⟩
        have huS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₁ (ha1 ▸ haS)).2
        have hvS := (flower_iso_preimage_mem_S hr H hS_le θ hθ_fix i₁ (hb1 ▸ hbS)).2
        rcases flower_edge_dichotomy hr H hS_le hS_ind hB_S hB_0 d₁ h1 with h | h
        · exact h huS
        · exact h hvS
  · refine le_antisymm (iSup_le fun x ↦ ?_) fun a b hab ↦ ?_
    · rcases x with s | ⟨i, d⟩
      · intro a b hab
        simp only [flowerDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          flowerCoreHom_apply] at hab
        obtain ⟨u, v, huv, rfl, rfl⟩ := hab
        exact iSup_adj.mpr ⟨⟨0, hr⟩, (hS_le ⟨0, hr⟩).2 ((B_S s).adj_sub huv)⟩
      · intro a b hab
        simp only [flowerDecomp_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          Hom.coe_comp, flowerPetalHom_apply, Function.comp_apply] at hab
        obtain ⟨u, v, huv, rfl, rfl⟩ := hab
        exact iSup_adj.mpr ⟨i, (θ i).map_adj_iff.mpr ((B_diff d).adj_sub huv)⟩
    · rw [iSup_adj] at hab ⊢
      obtain ⟨i, hi⟩ := hab
      have ha : a ∈ (H i).verts := (H i).edge_vert hi
      have hb : b ∈ (H i).verts := (H i).edge_vert hi.symm
      let u := (θ i).symm ⟨a, ha⟩
      let v := (θ i).symm ⟨b, hb⟩
      have hadj0 : (H ⟨0, hr⟩).coe.Adj u v := (θ i).symm.map_adj_iff.mpr hi
      have hcov0 : (⨆ y, (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩)))
          B_diff y).spanningCoe).Adj u v := by
        rw [hB_0.iSup_eq]
        exact hadj0
      rw [iSup_adj] at hcov0
      obtain ⟨y, hy⟩ := hcov0
      rcases y with s | d
      · refine ⟨.inl s, ?_⟩
        simp only [flowerDecomp_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          flowerCoreHom_apply]
        simp only [Sum.elim_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map] at hy
        obtain ⟨u', v', huv', hu', hv'⟩ := hy
        have huS : u'.1 ∈ S.verts := u'.2
        have hvS : v'.1 ∈ S.verts := v'.2
        have hθu : (θ i ⟨u'.1, (hS_le ⟨0, hr⟩).1 huS⟩).1 = u'.1 := hθ_fix i u'.1 huS
        have hθv : (θ i ⟨v'.1, (hS_le ⟨0, hr⟩).1 hvS⟩).1 = v'.1 := hθ_fix i v'.1 hvS
        have hu_eq : (⟨u'.1, (hS_le ⟨0, hr⟩).1 huS⟩ : (H ⟨0, hr⟩).verts) = u := hu'
        have hv_eq : (⟨v'.1, (hS_le ⟨0, hr⟩).1 hvS⟩ : (H ⟨0, hr⟩).verts) = v := hv'
        have ha' : u'.1 = a := by
          have := congrArg (fun x ↦ (θ i x).1) hu_eq
          dsimp [u] at this
          rw [hθu, (θ i).apply_symm_apply] at this
          exact this
        have hb' : v'.1 = b := by
          have := congrArg (fun x ↦ (θ i x).1) hv_eq
          dsimp [v] at this
          rw [hθv, (θ i).apply_symm_apply] at this
          exact this
        exact ⟨u', v', huv', ha', hb'⟩
      · refine ⟨.inr (i, d), ?_⟩
        simp only [flowerDecomp_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          Hom.coe_comp, flowerPetalHom_apply, Function.comp_apply]
        refine ⟨u, v, hy, ?_, ?_⟩
        · exact congrArg Subtype.val ((θ i).apply_symm_apply ⟨a, ha⟩)
        · exact congrArg Subtype.val ((θ i).apply_symm_apply ⟨b, hb⟩)

/-- Combining two edge-disjoint `C`-decompositions of `G₁` and `G₂` with `Disjoint G₁ G₂` and
`G₁ ⊔ G₂ = G` yields a `C`-decomposition of `G`. -/
theorem isHDecomposition_sum_elim_of_disjoint {ι₁ ι₂ : Type*}
    {G₁ G₂ G : SimpleGraph V} {C : SimpleGraph W}
    {B₁ : ι₁ → G₁.Subgraph} {B₂ : ι₂ → G₂.Subgraph}
    (h₁ : G₁.IsHDecomposition C B₁) (h₂ : G₂.IsHDecomposition C B₂)
    (hdisj : Disjoint G₁ G₂) (hsup : G₁ ⊔ G₂ = G) :
    G.IsHDecomposition C (Sum.elim
      (fun i ↦ (B₁ i).map (Hom.ofLE (hsup ▸ le_sup_left)))
      (fun j ↦ (B₂ j).map (Hom.ofLE (hsup ▸ le_sup_right)))) := by
  let e₁ : Copy G₁ G := (Hom.ofLE (hsup ▸ le_sup_left)).toCopy Function.injective_id
  let e₂ : Copy G₂ G := (Hom.ofLE (hsup ▸ le_sup_right)).toCopy Function.injective_id
  refine (isHDecomposition_iff).mpr ⟨?_, ?_, ?_⟩
  · rintro (i | j)
    · obtain ⟨ei⟩ := h₁.iso i
      exact ⟨(e₁.isoSubgraphMap (B₁ i)).symm.trans ei⟩
    · obtain ⟨ej⟩ := h₂.iso j
      exact ⟨(e₂.isoSubgraphMap (B₂ j)).symm.trans ej⟩
  · intro x y hxy
    rw [SimpleGraph.disjoint_left]
    intro a b ha hb
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
    · simp only [Sum.elim_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at ha hb
      exact SimpleGraph.disjoint_left.mp (h₁.pairwise_disjoint fun h ↦ hxy (congrArg Sum.inl h))
        a b ha hb
    · simp only [Sum.elim_inl, Sum.elim_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj,
        Relation.Map, Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at ha hb
      exact SimpleGraph.disjoint_left.mp hdisj a b ((B₁ i₁).adj_sub ha) ((B₂ j₂).adj_sub hb)
    · simp only [Sum.elim_inl, Sum.elim_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj,
        Relation.Map, Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at ha hb
      exact SimpleGraph.disjoint_left.mp hdisj a b ((B₁ i₂).adj_sub hb) ((B₂ j₁).adj_sub ha)
    · simp only [Sum.elim_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
        Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at ha hb
      exact SimpleGraph.disjoint_left.mp (h₂.pairwise_disjoint fun h ↦ hxy (congrArg Sum.inr h))
        a b ha hb
  · refine le_antisymm (iSup_le fun x a b hab ↦ ?_) fun a b hab ↦ ?_
    · rcases x with i | j
      · simp only [Sum.elim_inl, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at hab
        exact hsup ▸ Or.inl ((B₁ i).adj_sub hab)
      · simp only [Sum.elim_inr, Subgraph.spanningCoe_adj, Subgraph.map_adj, Relation.Map,
          Hom.coe_ofLE, id_eq, exists_eq_right_right, exists_eq_right] at hab
        exact hsup ▸ Or.inr ((B₂ j).adj_sub hab)
    · rw [← hsup, sup_adj] at hab
      rw [iSup_adj]
      rcases hab with h1 | h2
      · have hc : (⨆ i, (B₁ i).spanningCoe).Adj a b := by rw [h₁.iSup_eq]; exact h1
        obtain ⟨i, hi⟩ := iSup_adj.mp hc
        exact ⟨.inl i, a, b, hi, rfl, rfl⟩
      · have hc : (⨆ j, (B₂ j).spanningCoe).Adj a b := by rw [h₂.iSup_eq]; exact h2
        obtain ⟨j, hj⟩ := iSup_adj.mp hc
        exact ⟨.inr j, a, b, hj, rfl, rfl⟩

/-- `flowerDecompIn` is an edge-disjoint `C`-decomposition of `G` whenever the petals span `G`. -/
theorem isHDecomposition_flowerDecompIn {r : ℕ} (hr : 0 < r) (H : Fin r → G.Subgraph)
    {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (hS_ind : ∀ ⦃u v : V⦄, u ∈ S.verts → v ∈ S.verts → (H ⟨0, hr⟩).Adj u v → S.Adj u v)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (hG : (⨆ i : Fin r, (H i).spanningCoe) = G)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    {C : SimpleGraph W} {B_S : ιS → S.coe.Subgraph} {B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph}
    (hB_S : S.coe.IsHDecomposition C B_S)
    (hB_0 : (H ⟨0, hr⟩).coe.IsHDecomposition C
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)) :
    G.IsHDecomposition C (flowerDecompIn hr H θ B_S B_diff) := by
  have hdec := isHDecomposition_flowerDecomp hr H hS_le hS_ind hInter θ hθ_fix hB_S hB_0
  have heq : (fun x ↦ (flowerDecomp hr H (hS_le ⟨0, hr⟩) θ B_S B_diff x).map
      (Hom.ofLE (iSup_spanningCoe_le H))) = flowerDecompIn hr H θ B_S B_diff :=
    (flowerDecompIn_eq_map hr H (hS_le ⟨0, hr⟩) θ B_S B_diff).symm
  let e : (⨆ i : Fin r, (H i).spanningCoe) ≃g G :=
    { toFun := id, invFun := id, map_rel_iff' := by rw [hG]; simp }
  have hdec' := hdec.congr e Iso.refl
  have he : (fun x ↦ (flowerDecomp hr H (hS_le ⟨0, hr⟩) θ B_S B_diff x).map e.toHom) =
      flowerDecompIn hr H θ B_S B_diff := by
    rw [← heq]
    rfl
  rwa [he] at hdec'

/-- If `B₀` is anchored to `P₀` on `(H ⟨0, hr⟩).coe` and the resulting unique `k`-colouring
produces at least `k - 1` distinct colours on `S.verts`, then `flowerDecomp` is proto-anchored to
`flowerAnchors hr H θ P₀`. -/
theorem flowerDecomp_isProtoAnchored {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (hcover : ∀ v : V, ∃ i : Fin r, v ∈ (H i).verts)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ0 : θ ⟨0, hr⟩ = Iso.refl)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (P₀ : Fin k → Set V) (hP₀_sub : ∀ c : Fin k, P₀ c ⊆ (H ⟨0, hr⟩).verts)
    (hanch : IsAnchored
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)
      (fun c : Fin k ↦ Subtype.val ⁻¹' P₀ c))
    (hS_cols : ∀ ψ₀ : (H ⟨0, hr⟩).verts → Fin k,
      IsWeakDecompColoring
        (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff) ψ₀ →
      AreHeterochromatic (fun c : Fin k ↦ Subtype.val ⁻¹' P₀ c) ψ₀ →
      (∀ (c : Fin k) (u : (H ⟨0, hr⟩).verts), u.1 ∈ P₀ c → ψ₀ u = c) →
      k - 1 ≤ (ψ₀ '' {u : (H ⟨0, hr⟩).verts | u.1 ∈ S.verts}).ncard) :
    IsProtoAnchored (flowerDecomp hr H (hS_le ⟨0, hr⟩) θ B_S B_diff)
      (flowerAnchors hr H θ P₀) := by
  classical
  let i0 : Fin r := ⟨0, hr⟩
  let B₀ := Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le i0))) B_diff
  let P₀_coe : Fin k → Set (H i0).verts := fun c ↦ Subtype.val ⁻¹' P₀ c
  obtain ⟨_, hP₀_disj, ψ₀, ⟨hψ₀_col, hψ₀_het, hψ₀_sub⟩, hψ₀_uniq⟩ := (isAnchored_iff).mp hanch
  have hS_cols_ψ₀ : k - 1 ≤ (ψ₀ '' {u : (H i0).verts | u.1 ∈ S.verts}).ncard :=
    hS_cols ψ₀ hψ₀_col hψ₀_het hψ₀_sub
  have hP_disj : ∀ i : Fin r,
      Pairwise (fun c₁ c₂ ↦ Disjoint (flowerAnchors hr H θ P₀ i c₁)
        (flowerAnchors hr H θ P₀ i c₂)) := by
    intro i c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro v ⟨hv₁, hm₁⟩ ⟨hv₂, hm₂⟩
    have hv_eq : (⟨v, hv₁⟩ : (H i).verts) = ⟨v, hv₂⟩ := rfl
    have heq : (θ i).symm ⟨v, hv₁⟩ = (θ i).symm ⟨v, hv₂⟩ := congrArg (θ i).symm hv_eq
    rw [heq] at hm₁
    exact Set.disjoint_left.mp (hP₀_disj hne) (Set.mem_preimage.mpr hm₁)
      (Set.mem_preimage.mpr hm₂)
  have hθ_symm_eq : ∀ (i₁ i₂ : Fin r) (v : V) (h₁ : v ∈ (H i₁).verts) (h₂ : v ∈ (H i₂).verts),
      (θ i₁).symm ⟨v, h₁⟩ = (θ i₂).symm ⟨v, h₂⟩ := by
    intro i₁ i₂ v h₁ h₂
    by_cases hi : i₁ = i₂
    · subst hi; rfl
    · have hvS : v ∈ S.verts := by rw [← hInter i₁ i₂ hi]; exact ⟨h₁, h₂⟩
      have heq1 : (θ i₁) ⟨v, (hS_le i0).1 hvS⟩ = ⟨v, h₁⟩ :=
        Subtype.ext (hθ_fix i₁ v hvS)
      have heq2 : (θ i₂) ⟨v, (hS_le i0).1 hvS⟩ = ⟨v, h₂⟩ :=
        Subtype.ext (hθ_fix i₂ v hvS)
      calc (θ i₁).symm ⟨v, h₁⟩ = ⟨v, (hS_le i0).1 hvS⟩ := (θ i₁).symm_apply_eq.mpr heq1.symm
        _ = (θ i₂).symm ⟨v, h₂⟩ := ((θ i₂).symm_apply_eq.mpr heq2.symm).symm
  let ψ : V → Fin k := fun v ↦ ψ₀ ((θ (hcover v).choose).symm ⟨v, (hcover v).choose_spec⟩)
  have hψ_at : ∀ (i : Fin r) (v : V) (hv : v ∈ (H i).verts),
      ψ v = ψ₀ ((θ i).symm ⟨v, hv⟩) := fun i v hv ↦
    congrArg ψ₀ (hθ_symm_eq (hcover v).choose i v (hcover v).choose_spec hv)
  have hψ_at_coe : ∀ (i : Fin r) (u : (H i0).verts), ψ (θ i u).1 = ψ₀ u := fun i u ↦ by
    rw [hψ_at i (θ i u).1 (θ i u).2]
    have heq : (⟨(θ i u).1, (θ i u).2⟩ : (H i).verts) = θ i u := Subtype.eta _ _
    rw [heq, (θ i).symm_apply_apply]
  have hψ_at_S : ∀ (s : V) (hs : s ∈ S.verts), ψ s = ψ₀ ⟨s, (hS_le i0).1 hs⟩ := fun s hs ↦ by
    rw [hψ_at i0 s ((hS_le i0).1 hs)]
    simp [i0, hθ0]
  have hψ_col : IsWeakDecompColoring (flowerDecomp hr H (hS_le i0) θ B_S B_diff) ψ := by
    rw [isWeakDecompColoring_iff]
    have hψ₀_col' := (isWeakDecompColoring_iff).mp hψ₀_col
    rintro (s | ⟨i, d⟩)
    · obtain ⟨u, hu, v, hv, huv⟩ := hψ₀_col' (.inl s)
      simp only [Sum.elim_inl, Subgraph.map_verts, Set.mem_image] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      refine ⟨u'.1, ?_, v'.1, ?_, ?_⟩
      · exact (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s u'.1).mpr ⟨u'.2, hu'⟩
      · exact (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s v'.1).mpr ⟨v'.2, hv'⟩
      · rwa [hψ_at_S u'.1 u'.2, hψ_at_S v'.1 v'.2]
    · obtain ⟨u, hu, v, hv, huv⟩ := hψ₀_col' (.inr d)
      refine ⟨(θ i u).1, ?_, (θ i v).1, ?_, ?_⟩
      · exact (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i d _).mpr ⟨u, hu, rfl⟩
      · exact (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i d _).mpr ⟨v, hv, rfl⟩
      · rwa [hψ_at_coe i u, hψ_at_coe i v]
  have hψ_het : ∀ i : Fin r, AreHeterochromatic (flowerAnchors hr H θ P₀ i) ψ := by
    intro i
    rw [areHeterochromatic_iff]
    rw [areHeterochromatic_iff] at hψ₀_het
    refine ⟨fun c u v hu hv ↦ ?_, fun c₁ c₂ hne u v hu hv ↦ ?_⟩
    · rw [mem_flowerAnchors] at hu hv
      obtain ⟨hu_mem, hu'⟩ := hu
      obtain ⟨hv_mem, hv'⟩ := hv
      rw [hψ_at i u hu_mem, hψ_at i v hv_mem]
      exact hψ₀_het.1 c _ _ hu' hv'
    · rw [mem_flowerAnchors] at hu hv
      obtain ⟨hu_mem, hu'⟩ := hu
      obtain ⟨hv_mem, hv'⟩ := hv
      rw [hψ_at i u hu_mem, hψ_at i v hv_mem]
      exact hψ₀_het.2 c₁ c₂ hne _ _ hu' hv'
  have hψ_0 : ∀ (hr' : 0 < r) (c : Fin k) (v : V),
      v ∈ flowerAnchors hr H θ P₀ ⟨0, hr'⟩ c → ψ v = c := by
    intro hr' c v hv
    have h0' : (⟨0, hr'⟩ : Fin r) = i0 := rfl
    rw [h0', flowerAnchors_zero hr H θ hθ0 P₀ hP₀_sub c] at hv
    rw [hψ_at i0 v (hP₀_sub c hv)]
    have heq : (θ i0).symm ⟨v, hP₀_sub c hv⟩ = ⟨v, hP₀_sub c hv⟩ := by simp [i0, hθ0]
    rw [heq]
    exact hψ₀_sub c ⟨v, hP₀_sub c hv⟩ hv
  refine (isProtoAnchored_iff).mpr ⟨hk, hr, hP_disj, ψ, ⟨hψ_col, hψ_het, hψ_0⟩, ?_⟩
  intro ψ' ⟨hψ'_col, hψ'_het, hψ'_0⟩
  have hψ'_col' := (isWeakDecompColoring_iff).mp hψ'_col
  have hψ'_res : ∀ u : (H i0).verts, ψ' u.1 = ψ₀ u := by
    let φ₀ : (H i0).verts → Fin k := fun u ↦ ψ' u.1
    have hφ₀_col : IsWeakDecompColoring B₀ φ₀ := by
      rw [isWeakDecompColoring_iff]
      rintro (s | d)
      · obtain ⟨u, hu, v, hv, huv⟩ := hψ'_col' (.inl s)
        obtain ⟨huS, hu'⟩ := (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s u).mp hu
        obtain ⟨hvS, hv'⟩ := (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s v).mp hv
        refine ⟨⟨u, (hS_le i0).1 huS⟩, ?_, ⟨v, (hS_le i0).1 hvS⟩, ?_, huv⟩
        · exact ⟨⟨u, huS⟩, hu', rfl⟩
        · exact ⟨⟨v, hvS⟩, hv', rfl⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hψ'_col' (.inr (i0, d))
        obtain ⟨u', hu', hu_eq⟩ :=
          (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i0 d u).mp hu
        obtain ⟨v', hv', hv_eq⟩ :=
          (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i0 d v).mp hv
        have hu_val : u'.1 = u := by simpa [i0, hθ0] using hu_eq
        have hv_val : v'.1 = v := by simpa [i0, hθ0] using hv_eq
        refine ⟨u', hu', v', hv', ?_⟩
        dsimp [φ₀]
        rwa [hu_val, hv_val]
    have hφ₀_het : AreHeterochromatic P₀_coe φ₀ := by
      have hhet0 := hψ'_het i0
      have h0eq : flowerAnchors hr H θ P₀ i0 = P₀ :=
        funext fun c ↦ flowerAnchors_zero hr H θ hθ0 P₀ hP₀_sub c
      rw [h0eq] at hhet0
      rw [areHeterochromatic_iff] at hhet0 ⊢
      exact ⟨fun c u v hu hv ↦ hhet0.1 c u.1 v.1 hu hv,
        fun c₁ c₂ hne u v hu hv ↦ hhet0.2 c₁ c₂ hne u.1 v.1 hu hv⟩
    have hφ₀_sub : ∀ (c : Fin k) (u : (H i0).verts), u ∈ P₀_coe c → φ₀ u = c := by
      intro c u hu
      have h0' : u.1 ∈ flowerAnchors hr H θ P₀ ⟨0, hr⟩ c := by
        rw [show (⟨0, hr⟩ : Fin r) = i0 from rfl,
          flowerAnchors_zero hr H θ hθ0 P₀ hP₀_sub c]
        exact hu
      exact hψ'_0 hr c u.1 h0'
    have heq := hψ₀_uniq φ₀ ⟨hφ₀_col, hφ₀_het, hφ₀_sub⟩
    exact fun u ↦ congrFun heq u
  have hψ'_petal : ∀ (i : Fin r) (u : (H i0).verts), ψ' (θ i u).1 = ψ₀ u := by
    intro i u
    let φi : (H i0).verts → Fin k := fun x ↦ ψ' (θ i x).1
    have hφi_col : IsWeakDecompColoring B₀ φi := by
      rw [isWeakDecompColoring_iff]
      rintro (s | d)
      · obtain ⟨a, ha, b, hb, hab⟩ := hψ'_col' (.inl s)
        obtain ⟨haS, ha'⟩ := (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s a).mp ha
        obtain ⟨hbS, hb'⟩ := (mem_verts_flowerDecomp_inl hr H (hS_le i0) θ B_S B_diff s b).mp hb
        refine ⟨⟨a, (hS_le i0).1 haS⟩, ⟨⟨a, haS⟩, ha', rfl⟩,
          ⟨b, (hS_le i0).1 hbS⟩, ⟨⟨b, hbS⟩, hb', rfl⟩, ?_⟩
        dsimp [φi]
        rwa [hθ_fix i a haS, hθ_fix i b hbS]
      · obtain ⟨a, ha, b, hb, hab⟩ := hψ'_col' (.inr (i, d))
        obtain ⟨a', ha', rfl⟩ :=
          (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i d a).mp ha
        obtain ⟨b', hb', rfl⟩ :=
          (mem_verts_flowerDecomp_inr hr H (hS_le i0) θ B_S B_diff i d b).mp hb
        exact ⟨a', ha', b', hb', hab⟩
    have hφi_het : AreHeterochromatic P₀_coe φi := by
      have hheti := hψ'_het i
      rw [areHeterochromatic_iff] at hheti ⊢
      refine ⟨fun c x y hx hy ↦ ?_, fun c₁ c₂ hne x y hx hy ↦ ?_⟩
      · exact hheti.1 c _ _ ((coe_mem_flowerAnchors_iff hr H θ P₀ i c x).mpr hx)
          ((coe_mem_flowerAnchors_iff hr H θ P₀ i c y).mpr hy)
      · exact hheti.2 c₁ c₂ hne _ _ ((coe_mem_flowerAnchors_iff hr H θ P₀ i c₁ x).mpr hx)
          ((coe_mem_flowerAnchors_iff hr H θ P₀ i c₂ y).mpr hy)
    let Cpos : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦ (P₀_coe c).Nonempty
    let colRep : Fin k → Fin k := fun c ↦
      if hc : (P₀_coe c).Nonempty then φi hc.some else c
    have hcolRep_inj : Set.InjOn colRep Cpos := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 : (P₀_coe c₁).Nonempty := (Finset.mem_filter.mp hc₁).2
      have h2 : (P₀_coe c₂).Nonempty := (Finset.mem_filter.mp hc₂).2
      simp only [colRep, h1, h2, ↓reduceDIte] at heq
      by_contra hne
      exact (areHeterochromatic_iff.mp hφi_het).2 c₁ c₂ hne _ _ h1.some_mem h2.some_mem heq
    obtain ⟨τ, hτ⟩ := exists_perm_fin_of_injOn Cpos hcolRep_inj
    have hτ_sub : ∀ (c : Fin k) (x : (H i0).verts), x ∈ P₀_coe c → (τ ∘ φi) x = c := by
      intro c x hx
      have hne : (P₀_coe c).Nonempty := ⟨x, hx⟩
      have hcC : c ∈ Cpos := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
      have hx_eq : φi x = φi hne.some :=
        (areHeterochromatic_iff.mp hφi_het).1 c x hne.some hx hne.some_mem
      have hcol : colRep c = φi hne.some := by simp [colRep, hne]
      dsimp [Function.comp_def]
      rw [hx_eq, ← hcol]
      exact hτ c hcC
    have hτ_het : AreHeterochromatic P₀_coe (τ ∘ φi) := by
      rw [areHeterochromatic_iff]
      exact ⟨fun c x y hx hy ↦ (hτ_sub c x hx).trans (hτ_sub c y hy).symm,
        fun c₁ c₂ hne x y hx hy heq ↦
          hne ((hτ_sub c₁ x hx).symm.trans (heq.trans (hτ_sub c₂ y hy)))⟩
    have hτ_eq : τ ∘ φi = ψ₀ :=
      hψ₀_uniq (τ ∘ φi) ⟨hφi_col.comp_injective τ.injective, hτ_het, hτ_sub⟩
    let σ : Equiv.Perm (Fin k) := τ.symm
    have hφi_eq : φi = σ ∘ ψ₀ := by
      funext x
      have h := congrFun hτ_eq x
      dsimp [Function.comp_def] at h ⊢
      rw [← h, τ.symm_apply_apply]
    have hfix : ∀ c ∈ ψ₀ '' {x : (H i0).verts | x.1 ∈ S.verts}, σ c = c := by
      rintro c ⟨x, hxS, rfl⟩
      have h1 : φi x = ψ' x.1 := by
        dsimp [φi]
        rw [hθ_fix i x.1 hxS]
      have h2 : ψ' x.1 = ψ₀ x := hψ'_res x
      have h3 := congrFun hφi_eq x
      dsimp [Function.comp_def] at h3
      rw [h1, h2] at h3
      exact h3.symm
    have hσ1 : σ = 1 := perm_eq_one_of_card_le_fixed hfix hS_cols_ψ₀
    have heq_u := congrFun hφi_eq u
    dsimp [φi, Function.comp_def] at heq_u
    rw [hσ1, Equiv.Perm.coe_one, id_eq] at heq_u
    exact heq_u
  funext v
  obtain ⟨i, hv⟩ := hcover v
  let u := (θ i).symm ⟨v, hv⟩
  have huv : (θ i u).1 = v := congrArg Subtype.val ((θ i).apply_symm_apply ⟨v, hv⟩)
  calc ψ' v = ψ' (θ i u).1 := by rw [huv]
    _ = ψ₀ u := hψ'_petal i u
    _ = ψ v := (hψ_at i v hv).symm

/-- Lifting `flowerDecomp_isProtoAnchored` to `flowerDecompIn` inside `G`. -/
theorem flowerDecompIn_isProtoAnchored {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph} (hS_le : ∀ i : Fin r, S ≤ H i)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (hcover : ∀ v : V, ∃ i : Fin r, v ∈ (H i).verts)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ0 : θ ⟨0, hr⟩ = Iso.refl)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (P₀ : Fin k → Set V) (hP₀_sub : ∀ c : Fin k, P₀ c ⊆ (H ⟨0, hr⟩).verts)
    (hanch : IsAnchored
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)
      (fun c : Fin k ↦ Subtype.val ⁻¹' P₀ c))
    (hS_cols : ∀ ψ₀ : (H ⟨0, hr⟩).verts → Fin k,
      IsWeakDecompColoring
        (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff) ψ₀ →
      AreHeterochromatic (fun c : Fin k ↦ Subtype.val ⁻¹' P₀ c) ψ₀ →
      (∀ (c : Fin k) (u : (H ⟨0, hr⟩).verts), u.1 ∈ P₀ c → ψ₀ u = c) →
      k - 1 ≤ (ψ₀ '' {u : (H ⟨0, hr⟩).verts | u.1 ∈ S.verts}).ncard) :
    IsProtoAnchored (flowerDecompIn hr H θ B_S B_diff) (flowerAnchors hr H θ P₀) := by
  have hproto := flowerDecomp_isProtoAnchored hk hr H hS_le hInter hcover θ hθ0 hθ_fix
    B_S B_diff P₀ hP₀_sub hanch hS_cols
  rw [← isProtoAnchored_map_ofLE_iff (iSup_spanningCoe_le H),
    ← flowerDecompIn_eq_map hr H (hS_le ⟨0, hr⟩) θ B_S B_diff] at hproto
  exact hproto

/-- `k = 2` specialization of `flowerDecomp_isProtoAnchored`: whenever `S.verts.Nonempty`, any
anchored decomposition of `H ⟨0, hr⟩` automatically produces at least `1 = 2 - 1` colour on
`S.verts`, so `flowerDecomp` is proto-anchored to `flowerAnchors hr H θ P₀`. -/
theorem flowerDecomp_isProtoAnchored_two {r : ℕ} (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph} (hS_ne : S.verts.Nonempty)
    (hS_le : ∀ i : Fin r, S ≤ H i)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (hcover : ∀ v : V, ∃ i : Fin r, v ∈ (H i).verts)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ0 : θ ⟨0, hr⟩ = Iso.refl)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (P₀ : Fin 2 → Set V) (hP₀_sub : ∀ c : Fin 2, P₀ c ⊆ (H ⟨0, hr⟩).verts)
    (hanch : IsAnchored
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)
      (fun c : Fin 2 ↦ Subtype.val ⁻¹' P₀ c)) :
    IsProtoAnchored (flowerDecomp hr H (hS_le ⟨0, hr⟩) θ B_S B_diff)
      (flowerAnchors hr H θ P₀) := by
  refine flowerDecomp_isProtoAnchored (by decide) hr H hS_le hInter hcover θ hθ0 hθ_fix
    B_S B_diff P₀ hP₀_sub hanch fun ψ₀ _ _ _ ↦ ?_
  obtain ⟨s, hs⟩ := hS_ne
  have hne : (ψ₀ '' {u : (H ⟨0, hr⟩).verts | u.1 ∈ S.verts}).Nonempty :=
    ⟨ψ₀ ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩, ⟨⟨s, (hS_le ⟨0, hr⟩).1 hs⟩, hs, rfl⟩⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)

/-- Lifting `flowerDecomp_isProtoAnchored_two` to `flowerDecompIn` inside `G`. -/
theorem flowerDecompIn_isProtoAnchored_two {r : ℕ} (hr : 0 < r)
    (H : Fin r → G.Subgraph) {S : G.Subgraph} (hS_ne : S.verts.Nonempty)
    (hS_le : ∀ i : Fin r, S ≤ H i)
    (hInter : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → (H i₁).verts ∩ (H i₂).verts = S.verts)
    (hcover : ∀ v : V, ∃ i : Fin r, v ∈ (H i).verts)
    (θ : ∀ i : Fin r, (H ⟨0, hr⟩).coe ≃g (H i).coe)
    (hθ0 : θ ⟨0, hr⟩ = Iso.refl)
    (hθ_fix : ∀ (i : Fin r) (s : V) (hs : s ∈ S.verts),
      (θ i ⟨s, (hS_le ⟨0, hr⟩).1 hs⟩).1 = s)
    (B_S : ιS → S.coe.Subgraph) (B_diff : ιDiff → (H ⟨0, hr⟩).coe.Subgraph)
    (P₀ : Fin 2 → Set V) (hP₀_sub : ∀ c : Fin 2, P₀ c ⊆ (H ⟨0, hr⟩).verts)
    (hanch : IsAnchored
      (Sum.elim (fun s ↦ (B_S s).map (Subgraph.inclusion (hS_le ⟨0, hr⟩))) B_diff)
      (fun c : Fin 2 ↦ Subtype.val ⁻¹' P₀ c)) :
    IsProtoAnchored (flowerDecompIn hr H θ B_S B_diff) (flowerAnchors hr H θ P₀) := by
  have hproto := flowerDecomp_isProtoAnchored_two hr H hS_ne hS_le hInter hcover θ hθ0 hθ_fix
    B_S B_diff P₀ hP₀_sub hanch
  rw [← isProtoAnchored_map_ofLE_iff (iSup_spanningCoe_le H),
    ← flowerDecompIn_eq_map hr H (hS_le ⟨0, hr⟩) θ B_S B_diff] at hproto
  exact hproto

end FlowerConstruction

end Papers.arxiv_2605_14804
