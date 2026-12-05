module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.OptVietoris
public import Papers.arxiv_2608_13086.Basic

/-!
# Continuous Extensions of Separation Maps

This module formalizes Lemmas `extension` and `extension-4` of Yang and Wu ("Axioms of Continuous
Separation", §2): the continuous extensions $\widetilde{\phi}$ of $CT_3$- and $CT_4$-maps to
$\widetilde{\mathcal{T}_3}(X)$ and $\widetilde{\mathcal{T}_4}(X)$ taking values in
$\mathrm{Cld}^*(X)^2$.

## Main declarations

- `Papers.arxiv_2608_13086.ExtT3Pairs`, `extT3PairsHomeomorphSum`, `extendCT3Map`,
  `continuous_extendCT3Map`: Lemma `extension`.
- `Papers.arxiv_2608_13086.ExtT4Pairs`, `extT4PairsHomeomorphSum`, `extendCT4Map`,
  `continuous_extendCT4Map`: Lemma `extension-4`.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Lemma `extension` (L250–263): `ExtT3Pairs`, `extT3PairsHomeomorphSum`, `extendCT3Map`,
    `continuous_extendCT3Map`.
  - Lemma `extension-4` (L265–276): `ExtT4Pairs`, `extT4PairsHomeomorphSum`, `extendCT4Map`,
    `continuous_extendCT4Map`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology

/-! ### Continuous Extensions to Empty Sets (`extension` and `extension-4`) -/

section Extensions

/-- The extended $T_3$ domain $\widetilde{\mathcal{T}_3}(X) = \{(x, B) \in X \times
\mathrm{Cld}^*(X) \mid x \notin B\}$. -/
def ExtT3Pairs (X : Type*) [TopologicalSpace X] : Set (X × OptVietorisCloseds X) :=
  {p | p.1 ∉ (p.2 : Set X)}

/-- Definitional unfolding of `ExtT3Pairs`. -/
theorem extT3Pairs_def (X : Type*) [TopologicalSpace X] :
    ExtT3Pairs X = {p : X × OptVietorisCloseds X | p.1 ∉ (p.2 : Set X)} := by
  rfl

@[simp]
theorem mem_extT3Pairs_iff {X : Type*} [TopologicalSpace X] {p : X × OptVietorisCloseds X} :
    p ∈ ExtT3Pairs X ↔ p.1 ∉ (p.2 : Set X) :=
  Iff.rfl

private def extT3ToSum {X : Type*} [TopologicalSpace X] (p : ExtT3Pairs X) :
    pointClosed X ⊕ X :=
  match hp : p.1.2 with
  | ⟨some B⟩ => Sum.inl ⟨(p.1.1, B), by
      have h := mem_extT3Pairs_iff.mp p.2
      rw [hp, ← OptVietorisCloseds.ofCloseds_def, OptVietorisCloseds.coe_ofCloseds] at h
      exact mem_pointClosed_iff.mpr h⟩
  | ⟨none⟩ => Sum.inr p.1.1

private def sumToExtT3 {X : Type*} [TopologicalSpace X] :
    pointClosed X ⊕ X → ExtT3Pairs X
  | Sum.inl q => ⟨(q.1.1, OptVietorisCloseds.ofCloseds q.1.2), by
      simpa [OptVietorisCloseds.coe_ofCloseds] using mem_pointClosed_iff.mp q.2⟩
  | Sum.inr x => ⟨(x, OptVietorisCloseds.empty), by simp⟩

/-- Topological identification $\widetilde{\mathcal{T}_3}(X) \simeqₜ \mathcal{T}_3(X) \oplus
(X \times \{\emptyset\})$. -/
noncomputable def extT3PairsHomeomorphSum (X : Type*) [TopologicalSpace X] :
    ExtT3Pairs X ≃ₜ pointClosed X ⊕ X where
  toFun := extT3ToSum
  invFun := sumToExtT3
  left_inv p := by
    rcases p with ⟨⟨x, ⟨_ | B⟩⟩, hp⟩
    · rfl
    · rfl
  right_inv s := by
    rcases s with ⟨⟨x, B⟩, hq⟩ | x
    · rfl
    · rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rcases hp₀ : p₀.1.2 with ⟨_ | B₀⟩
    · let S : Set (ExtT3Pairs X) :=
        {p | p.1.2 = OptVietorisCloseds.empty}
      have hSopen : IsOpen S := OptVietorisCloseds.isOpen_singleton_empty.preimage
        (continuous_snd.comp continuous_subtype_val)
      have hp₀S : p₀ ∈ S := by
        change p₀.1.2 = OptVietorisCloseds.empty
        rw [hp₀, OptVietorisCloseds.empty_def]
      have hcont : Continuous (fun p : ExtT3Pairs X ↦ (Sum.inr p.1.1 : pointClosed X ⊕ X)) :=
        continuous_inr.comp (continuous_fst.comp continuous_subtype_val)
      refine hcont.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hSopen.mem_nhds hp₀S] with p hp
      change p.1.2 = OptVietorisCloseds.empty at hp
      rw [extT3ToSum]
      split
      next B hB =>
        rw [hp, OptVietorisCloseds.empty_def] at hB
        cases hB
      next => rfl
    · let S : Set (ExtT3Pairs X) :=
        {p | p.1.2 ∈ ({OptVietorisCloseds.empty} : Set (OptVietorisCloseds X))ᶜ}
      have hSopen : IsOpen S := OptVietorisCloseds.isOpen_compl_singleton_empty.preimage
        (continuous_snd.comp continuous_subtype_val)
      have hp₀S : p₀ ∈ S := by
        change p₀.1.2 ≠ OptVietorisCloseds.empty
        intro heq
        rw [hp₀, OptVietorisCloseds.empty_def] at heq
        cases heq
      let extr : S → VietorisCloseds X :=
        extractCloseds (fun p : S ↦ p.1.1.2) fun p ↦ by
          rw [← OptVietorisCloseds.ne_empty_iff]
          exact p.2
      have hextr_cont : Continuous extr := continuous_extractCloseds
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
      let g : S → pointClosed X ⊕ X := fun p ↦ Sum.inl ⟨(p.1.1.1, extr p),
        mem_pointClosed_iff.mpr (by simpa [extr] using mem_extT3Pairs_iff.mp p.1.2)⟩
      have hg_cont : Continuous g := continuous_inl.comp (Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          hextr_cont) _)
      have hOn : ContinuousOn extT3ToSum S := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hg_cont.congr fun p ↦ ?_
        rcases hp : p.1.1.2 with ⟨_ | B⟩
        · exact absurd (hp.trans OptVietorisCloseds.empty_def.symm) p.2
        · simp only [Set.domRestrict_apply, extT3ToSum, g]
          split
          next B' hB' =>
            rw [hp] at hB'
            have hBB' : B = B' := Option.some.inj (OptVietorisCloseds.mk.inj hB')
            subst hBB'
            have hBex : B = extr p := SetLike.coe_injective (by
              dsimp [extr]; rw [coe_extractCloseds, hp]; rfl)
            congr 1; exact Subtype.ext (Prod.ext rfl hBex.symm)
          next hB' =>
            rw [hp] at hB'
            cases hB'
      exact hOn.continuousAt (hSopen.mem_nhds hp₀S)
  continuous_invFun := by
    refine continuous_sum_dom.mpr ⟨?_, ?_⟩
    · exact Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (OptVietorisCloseds.continuous_ofCloseds.comp
            (continuous_snd.comp continuous_subtype_val))) _
    · exact Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

/-- Continuous extension $\widetilde{\phi} : \widetilde{\mathcal{T}_3}(X) \to
\mathrm{Cld}^*(X)^2$ from Lemma `extension`. -/
noncomputable def extendCT3Map (X : Type*) [TopologicalSpace X] [T1Space X] [Nonempty X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) (p : ExtT3Pairs X) :
    OptVietorisCloseds X × OptVietorisCloseds X :=
  match extT3PairsHomeomorphSum X p with
  | Sum.inl q =>
      let res := φ ((t3PairsHomeomorphPointClosed X).symm q)
      (OptVietorisCloseds.ofCloseds res.1, OptVietorisCloseds.ofCloseds res.2)
  | Sum.inr _ => (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤)

/-- Lemma `extension`: if $\phi$ is a $CT_3$-map, its extension $\widetilde{\phi}$ to
$\widetilde{\mathcal{T}_3}(X)$ is continuous. -/
theorem continuous_extendCT3Map {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    {φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X} (hφ : IsCT3Map X φ) :
    Continuous (extendCT3Map X φ) := by
  let f : pointClosed X ⊕ X → OptVietorisCloseds X × OptVietorisCloseds X :=
    Sum.elim
      (fun q ↦
        let res := φ ((t3PairsHomeomorphPointClosed X).symm q)
        (OptVietorisCloseds.ofCloseds res.1, OptVietorisCloseds.ofCloseds res.2))
      (fun _ ↦ (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤))
  have hf_cont : Continuous f := by
    refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
    exact (OptVietorisCloseds.continuous_ofCloseds.prodMap
      OptVietorisCloseds.continuous_ofCloseds).comp
      ((isCT3Map_iff.mp hφ).1.comp (t3PairsHomeomorphPointClosed X).symm.continuous)
  have hcomp : extendCT3Map X φ = f ∘ extT3PairsHomeomorphSum X := by
    ext1 p
    dsimp only [extendCT3Map, Function.comp_apply, f]
    cases extT3PairsHomeomorphSum X p <;> rfl
  rw [hcomp]
  exact hf_cont.comp (extT3PairsHomeomorphSum X).continuous

@[simp]
theorem extendCT3Map_ofCloseds {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) (x : X) (B : VietorisCloseds X)
    (hx : x ∉ (B : Set X)) :
    extendCT3Map X φ ⟨(x, OptVietorisCloseds.ofCloseds B), by
        simpa [OptVietorisCloseds.coe_ofCloseds] using hx⟩ =
      (OptVietorisCloseds.ofCloseds
        (φ ⟨(VietorisCloseds.singleton x, B), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx, x, VietorisCloseds.coe_singleton x⟩⟩).1,
       OptVietorisCloseds.ofCloseds
        (φ ⟨(VietorisCloseds.singleton x, B), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx, x, VietorisCloseds.coe_singleton x⟩⟩).2) := by
  have heval : extT3PairsHomeomorphSum X ⟨(x, OptVietorisCloseds.ofCloseds B), by
      simpa [OptVietorisCloseds.coe_ofCloseds] using hx⟩ =
      Sum.inl ⟨(x, B), mem_pointClosed_iff.mpr hx⟩ := rfl
  dsimp only [extendCT3Map]
  rw [heval]
  dsimp only
  have hsymm :
      (t3PairsHomeomorphPointClosed X).symm ⟨(x, B), mem_pointClosed_iff.mpr hx⟩ =
        ⟨(VietorisCloseds.singleton x, B), mem_t3Pairs_iff.mpr
          ⟨by simpa using hx, x, VietorisCloseds.coe_singleton x⟩⟩ :=
    Subtype.ext (t3PairsHomeomorphPointClosed_symm_apply _)
  rw [hsymm]

@[simp]
theorem extendCT3Map_empty {X : Type*} [TopologicalSpace X] [T1Space X] [Nonempty X]
    (φ : T3Pairs X → VietorisCloseds X × VietorisCloseds X) (x : X) :
    extendCT3Map X φ ⟨(x, OptVietorisCloseds.empty), by simp⟩ =
      (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤) := by
  rfl

/-- The extended $T_4$ domain $\widetilde{\mathcal{T}_4}(X) = \{(A, B) \in
\mathrm{Cld}^*(X)^2 \mid A \cap B = \emptyset\}$. -/
def ExtT4Pairs (X : Type*) [TopologicalSpace X] :
    Set (OptVietorisCloseds X × OptVietorisCloseds X) :=
  {p | Disjoint (p.1 : Set X) p.2}

/-- Definitional unfolding of `ExtT4Pairs`. -/
theorem extT4Pairs_def (X : Type*) [TopologicalSpace X] :
    ExtT4Pairs X =
      {p : OptVietorisCloseds X × OptVietorisCloseds X | Disjoint (p.1 : Set X) p.2} := by
  rfl

@[simp]
theorem mem_extT4Pairs_iff {X : Type*} [TopologicalSpace X]
    {p : OptVietorisCloseds X × OptVietorisCloseds X} :
    p ∈ ExtT4Pairs X ↔ Disjoint (p.1 : Set X) p.2 :=
  Iff.rfl

private def extT4ToSum {X : Type*} [TopologicalSpace X] (p : ExtT4Pairs X) :
    (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit) :=
  match hp1 : p.1.1, hp2 : p.1.2 with
  | ⟨some A⟩, ⟨some B⟩ => Sum.inl (Sum.inl ⟨(A, B), by
      have h := mem_extT4Pairs_iff.mp p.2
      rw [hp1, hp2, ← OptVietorisCloseds.ofCloseds_def,
        ← OptVietorisCloseds.ofCloseds_def, OptVietorisCloseds.coe_ofCloseds,
        OptVietorisCloseds.coe_ofCloseds] at h
      exact mem_t4Pairs_iff.mpr h⟩)
  | ⟨none⟩, ⟨some B⟩ => Sum.inl (Sum.inr B)
  | ⟨some A⟩, ⟨none⟩ => Sum.inr (Sum.inl A)
  | ⟨none⟩, ⟨none⟩ => Sum.inr (Sum.inr ())

private def sumToExtT4 {X : Type*} [TopologicalSpace X] :
    (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit) → ExtT4Pairs X
  | Sum.inl (Sum.inl q) =>
      ⟨(OptVietorisCloseds.ofCloseds q.1.1, OptVietorisCloseds.ofCloseds q.1.2), by
        simpa [OptVietorisCloseds.coe_ofCloseds] using mem_t4Pairs_iff.mp q.2⟩
  | Sum.inl (Sum.inr B) =>
      ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds B), by simp⟩
  | Sum.inr (Sum.inl A) =>
      ⟨(OptVietorisCloseds.ofCloseds A, OptVietorisCloseds.empty), by simp⟩
  | Sum.inr (Sum.inr ()) =>
      ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.empty), by simp⟩

/-- Topological identification $\widetilde{\mathcal{T}_4}(X) \simeqₜ \mathcal{T}_4(X) \oplus
(\{\emptyset\} \times \mathrm{Cld}(X)) \oplus (\mathrm{Cld}(X) \times \{\emptyset\}) \oplus
\{(\emptyset, \emptyset)\}$. -/
noncomputable def extT4PairsHomeomorphSum (X : Type*) [TopologicalSpace X] :
    ExtT4Pairs X ≃ₜ (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit) where
  toFun := extT4ToSum
  invFun := sumToExtT4
  left_inv p := by
    rcases p with ⟨⟨⟨_ | A⟩, ⟨_ | B⟩⟩, hp⟩ <;> rfl
  right_inv s := by
    rcases s with (q | B) | (A | ⟨⟩) <;> rfl
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let E : Set (OptVietorisCloseds X) := {OptVietorisCloseds.empty}
    have hE : IsOpen E := OptVietorisCloseds.isOpen_singleton_empty
    have hC : IsOpen Eᶜ := OptVietorisCloseds.isOpen_compl_singleton_empty
    have hfst : Continuous (fun p : ExtT4Pairs X ↦ p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous (fun p : ExtT4Pairs X ↦ p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    rcases hp1 : p₀.1.1 with ⟨_ | A₀⟩ <;> rcases hp2 : p₀.1.2 with ⟨_ | B₀⟩
    · let S : Set (ExtT4Pairs X) := {p | p.1.1 ∈ E ∧ p.1.2 ∈ E}
      have hSopen : IsOpen S := (hE.preimage hfst).inter (hE.preimage hsnd)
      have hp₀S : p₀ ∈ S := ⟨hp1.trans OptVietorisCloseds.empty_def.symm,
        hp2.trans OptVietorisCloseds.empty_def.symm⟩
      refine (continuous_const (y := Sum.inr (Sum.inr ()))).continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hSopen.mem_nhds hp₀S] with p ⟨h1, h2⟩
      rcases p with ⟨⟨⟨_ | A⟩, ⟨_ | B⟩⟩, hp⟩
      · rfl
      · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h2)
      · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h1)
      · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h1)
    · let S : Set (ExtT4Pairs X) := {p | p.1.1 ∈ E ∧ p.1.2 ∈ Eᶜ}
      have hSopen : IsOpen S := (hE.preimage hfst).inter (hC.preimage hsnd)
      have hp₀S : p₀ ∈ S :=
        ⟨hp1.trans OptVietorisCloseds.empty_def.symm,
         (fun h ↦ by cases OptVietorisCloseds.mk.inj (hp2.symm.trans h))⟩
      let extr : S → VietorisCloseds X := extractCloseds (fun p : S ↦ p.1.1.2) fun p ↦
        OptVietorisCloseds.ne_empty_iff.mp p.2.2
      have hcont : Continuous (fun p : S ↦ (Sum.inl (Sum.inr (extr p)) :
          (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit))) :=
        continuous_inl.comp (continuous_inr.comp
          (continuous_extractCloseds (hsnd.comp continuous_subtype_val) _))
      have hOn : ContinuousOn extT4ToSum S := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont.congr fun p ↦ ?_
        rcases p with ⟨⟨⟨⟨_ | A⟩, ⟨_ | B⟩⟩, hp⟩, h1, h2⟩
        · exact absurd rfl h2
        · simp only [Set.domRestrict_apply, extT4ToSum]
          congr 2; exact SetLike.coe_injective (by dsimp [extr]; rw [coe_extractCloseds]; rfl)
        · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h1)
        · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h1)
      exact hOn.continuousAt (hSopen.mem_nhds hp₀S)
    · let S : Set (ExtT4Pairs X) := {p | p.1.1 ∈ Eᶜ ∧ p.1.2 ∈ E}
      have hSopen : IsOpen S := (hC.preimage hfst).inter (hE.preimage hsnd)
      have hp₀S : p₀ ∈ S :=
        ⟨(fun h ↦ by cases OptVietorisCloseds.mk.inj (hp1.symm.trans h)),
         hp2.trans OptVietorisCloseds.empty_def.symm⟩
      let extr : S → VietorisCloseds X := extractCloseds (fun p : S ↦ p.1.1.1) fun p ↦
        OptVietorisCloseds.ne_empty_iff.mp p.2.1
      have hcont : Continuous (fun p : S ↦ (Sum.inr (Sum.inl (extr p)) :
          (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit))) :=
        continuous_inr.comp (continuous_inl.comp
          (continuous_extractCloseds (hfst.comp continuous_subtype_val) _))
      have hOn : ContinuousOn extT4ToSum S := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont.congr fun p ↦ ?_
        rcases p with ⟨⟨⟨⟨_ | A⟩, ⟨_ | B⟩⟩, hp⟩, h1, h2⟩
        · exact absurd rfl h1
        · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h2)
        · simp only [Set.domRestrict_apply, extT4ToSum]
          congr 2; exact SetLike.coe_injective (by dsimp [extr]; rw [coe_extractCloseds]; rfl)
        · cases OptVietorisCloseds.mk.inj (Set.mem_singleton_iff.mp h2)
      exact hOn.continuousAt (hSopen.mem_nhds hp₀S)
    · let S : Set (ExtT4Pairs X) := {p | p.1.1 ∈ Eᶜ ∧ p.1.2 ∈ Eᶜ}
      have hSopen : IsOpen S := (hC.preimage hfst).inter (hC.preimage hsnd)
      have hp₀S : p₀ ∈ S :=
        ⟨(fun h ↦ by cases OptVietorisCloseds.mk.inj (hp1.symm.trans h)),
         (fun h ↦ by cases OptVietorisCloseds.mk.inj (hp2.symm.trans h))⟩
      let extr₁ : S → VietorisCloseds X := extractCloseds (fun p : S ↦ p.1.1.1) fun p ↦
        OptVietorisCloseds.ne_empty_iff.mp p.2.1
      let extr₂ : S → VietorisCloseds X := extractCloseds (fun p : S ↦ p.1.1.2) fun p ↦
        OptVietorisCloseds.ne_empty_iff.mp p.2.2
      let g : S → (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit) := fun p ↦
        Sum.inl (Sum.inl ⟨(extr₁ p, extr₂ p),
          mem_t4Pairs_iff.mpr (by simpa [extr₁, extr₂] using mem_extT4Pairs_iff.mp p.1.2)⟩)
      have hcont : Continuous g := continuous_inl.comp (continuous_inl.comp (Continuous.subtype_mk
        ((continuous_extractCloseds (hfst.comp continuous_subtype_val) _).prodMk
          (continuous_extractCloseds (hsnd.comp continuous_subtype_val) _)) _))
      have hOn : ContinuousOn extT4ToSum S := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont.congr fun p ↦ ?_
        rcases p with ⟨⟨⟨⟨_ | A⟩, ⟨_ | B⟩⟩, hp⟩, h1, h2⟩
        · exact absurd rfl h1
        · exact absurd rfl h1
        · exact absurd rfl h2
        · simp only [Set.domRestrict_apply, extT4ToSum, g]
          congr 2; apply Subtype.ext; ext1
          · exact SetLike.coe_injective (by dsimp [extr₁]; rw [coe_extractCloseds]; rfl)
          · exact SetLike.coe_injective (by dsimp [extr₂]; rw [coe_extractCloseds]; rfl)
      exact hOn.continuousAt (hSopen.mem_nhds hp₀S)
  continuous_invFun := by
    refine continuous_sum_dom.mpr ⟨continuous_sum_dom.mpr ⟨?_, ?_⟩, continuous_sum_dom.mpr ⟨?_, ?_⟩⟩
    · exact Continuous.subtype_mk
        ((OptVietorisCloseds.continuous_ofCloseds.prodMap
          OptVietorisCloseds.continuous_ofCloseds).comp continuous_subtype_val) _
    · exact Continuous.subtype_mk
        (continuous_const.prodMk OptVietorisCloseds.continuous_ofCloseds) _
    · exact Continuous.subtype_mk
        (OptVietorisCloseds.continuous_ofCloseds.prodMk continuous_const) _
    · exact continuous_const

/-- Continuous extension $\widetilde{\phi} : \widetilde{\mathcal{T}_4}(X) \to
\mathrm{Cld}^*(X)^2$ from Lemma `extension-4`. -/
noncomputable def extendCT4Map (X : Type*) [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) (p : ExtT4Pairs X) :
    OptVietorisCloseds X × OptVietorisCloseds X :=
  match extT4PairsHomeomorphSum X p with
  | Sum.inl (Sum.inl q) =>
      (OptVietorisCloseds.ofCloseds (φ q).1, OptVietorisCloseds.ofCloseds (φ q).2)
  | Sum.inl (Sum.inr _) => (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.empty)
  | Sum.inr (Sum.inl _) => (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤)
  | Sum.inr (Sum.inr ()) => (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.ofCloseds ⊤)

/-- Lemma `extension-4`: if $\phi$ is a $CT_4$-map, its extension $\widetilde{\phi}$ to
$\widetilde{\mathcal{T}_4}(X)$ is continuous. -/
theorem continuous_extendCT4Map {X : Type*} [TopologicalSpace X] [Nonempty X]
    {φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X} (hφ : IsCT4Map X φ) :
    Continuous (extendCT4Map X φ) := by
  let f : (T4Pairs X ⊕ VietorisCloseds X) ⊕ (VietorisCloseds X ⊕ Unit) →
      OptVietorisCloseds X × OptVietorisCloseds X :=
    Sum.elim
      (Sum.elim
        (fun q ↦ (OptVietorisCloseds.ofCloseds (φ q).1, OptVietorisCloseds.ofCloseds (φ q).2))
        (fun _ ↦ (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.empty)))
      (Sum.elim
        (fun _ ↦ (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤))
        (fun _ ↦ (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.ofCloseds ⊤)))
  have hf_cont : Continuous f := by
    refine continuous_sum_dom.mpr ⟨continuous_sum_dom.mpr ⟨?_, continuous_const⟩,
      continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩⟩
    exact (OptVietorisCloseds.continuous_ofCloseds.prodMap
      OptVietorisCloseds.continuous_ofCloseds).comp (isCT4Map_iff.mp hφ).1
  have hcomp : extendCT4Map X φ = f ∘ extT4PairsHomeomorphSum X := by
    ext1 p
    dsimp only [extendCT4Map, Function.comp_apply, f]
    cases extT4PairsHomeomorphSum X p with
    | inl s => cases s <;> rfl
    | inr s => cases s <;> rfl
  rw [hcomp]
  exact hf_cont.comp (extT4PairsHomeomorphSum X).continuous

@[simp]
theorem extendCT4Map_ofCloseds {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) (A B : VietorisCloseds X)
    (h : Disjoint (A : Set X) B) :
    extendCT4Map X φ ⟨(OptVietorisCloseds.ofCloseds A, OptVietorisCloseds.ofCloseds B), by
        simpa [OptVietorisCloseds.coe_ofCloseds] using h⟩ =
      (OptVietorisCloseds.ofCloseds (φ ⟨(A, B), mem_t4Pairs_iff.mpr h⟩).1,
       OptVietorisCloseds.ofCloseds (φ ⟨(A, B), mem_t4Pairs_iff.mpr h⟩).2) := by
  rfl

@[simp]
theorem extendCT4Map_empty_left {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) (B : VietorisCloseds X) :
    extendCT4Map X φ ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds B), by simp⟩ =
      (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.empty) := by
  rfl

@[simp]
theorem extendCT4Map_empty_right {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) (A : VietorisCloseds X) :
    extendCT4Map X φ ⟨(OptVietorisCloseds.ofCloseds A, OptVietorisCloseds.empty), by simp⟩ =
      (OptVietorisCloseds.empty, OptVietorisCloseds.ofCloseds ⊤) := by
  rfl

@[simp]
theorem extendCT4Map_empty_both {X : Type*} [TopologicalSpace X] [Nonempty X]
    (φ : T4Pairs X → VietorisCloseds X × VietorisCloseds X) :
    extendCT4Map X φ ⟨(OptVietorisCloseds.empty, OptVietorisCloseds.empty), by simp⟩ =
      (OptVietorisCloseds.ofCloseds ⊤, OptVietorisCloseds.ofCloseds ⊤) := by
  rfl

end Extensions

end Papers.arxiv_2608_13086
