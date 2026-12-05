module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.Network
public import Papers.arxiv_2609_13336.SetSystemDefs

/-!
# Canonical Separated Network Realization (`arXiv:2609.13336`)

This module constructs the canonical semi-regular, phylogenetic, and separated phylogenetic network
`separatedNetwork hℭ` realizing any clustering system `ℭ`, proving the existence part of Hellmuth
et al. (2023), Theorem 6 cited in Section 4 (Corollary 9) of Anna Lindeberg
and Marc Hellmuth, *"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`).

## Main declarations

* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.SeparatedVertex`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.lowVertex`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.topVertex`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.separatedDigraph`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.separatedNetwork`:
  the canonical separated network realizing any clustering system `ℭ`.
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.cluster_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.clusteringSystem_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.realizes_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isShortcutFree_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.satisfiesPCC_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isSemiRegular_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isPhylogenetic_separatedNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isSeparated_separatedNetwork`:
  verification that `separatedNetwork hℭ` realizes `ℭ` and is semi-regular, phylogenetic, and
  separated.

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 4 (Corollary 9, lines 506–556, invoking Hellmuth
  et al. 2023, Theorem 6): `SeparatedVertex`, `lowVertex`, `topVertex`, `separatedDigraph`,
  `separatedNetwork`, `cluster_separatedNetwork`, `clusteringSystem_separatedNetwork`,
  `realizes_separatedNetwork`, `isShortcutFree_separatedNetwork`, `satisfiesPCC_separatedNetwork`,
  `isSemiRegular_separatedNetwork`, `isPhylogenetic_separatedNetwork`,
  `isSeparated_separatedNetwork`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

namespace PhylogeneticNetwork

/-! ### 1. Cover-relation helpers -/

section CoverHelpers

variable {X : Type u}

private lemma exists_coversIn_top_of_ssubset {ℭ : Finset (Finset X)} {A B : Finset X}
    (hB : B ∈ ℭ) (hBA : B ⊂ A) : ∃ C ∈ ℭ, B ⊆ C ∧ CoversIn ℭ A C := by
  classical
  let S : Finset (Finset X) := ℭ.filter (fun C ↦ B ⊆ C ∧ C ⊂ A)
  have hS : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hB, Subset.rfl, hBA⟩⟩
  obtain ⟨C, hCS, hCmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨hC, hBC, hCA⟩ := Finset.mem_filter.mp hCS
  refine ⟨C, hC, hBC, hCA, ?_⟩
  rintro ⟨D, hD, hCD, hDA⟩
  have hDS : D ∈ S := Finset.mem_filter.mpr ⟨hD, hBC.trans hCD.subset, hDA⟩
  have hlt : C.card < D.card := Finset.card_lt_card hCD
  exact absurd (hCmax D hDS) (Nat.not_le_of_lt hlt)

private lemma exists_coversIn_bot_of_ssubset {ℭ : Finset (Finset X)} {A B : Finset X}
    (hA : A ∈ ℭ) (hBA : B ⊂ A) : ∃ C ∈ ℭ, C ⊆ A ∧ CoversIn ℭ C B := by
  classical
  let S : Finset (Finset X) := ℭ.filter (fun C ↦ B ⊂ C ∧ C ⊆ A)
  have hS : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, hBA, Subset.rfl⟩⟩
  obtain ⟨C, hCS, hCmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨hC, hBC, hCA⟩ := Finset.mem_filter.mp hCS
  refine ⟨C, hC, hCA, hBC, ?_⟩
  rintro ⟨D, hD, hBD, hDC⟩
  have hDS : D ∈ S := Finset.mem_filter.mpr ⟨hD, hBD, hDC.subset.trans hCA⟩
  have hlt : D.card < C.card := Finset.card_lt_card hDC
  exact absurd (hCmin D hDS) (Nat.not_le_of_lt hlt)

private lemma ssubset_iff_transGen_coversIn {ℭ : Finset (Finset X)}
    (A B : {C : Finset X // C ∈ ℭ}) :
    B.1 ⊂ A.1 ↔ TransGen (fun D E : {C : Finset X // C ∈ ℭ} ↦ CoversIn ℭ D.1 E.1) A B := by
  constructor
  · intro hBA
    have hind : ∀ n : ℕ, ∀ A B : {C : Finset X // C ∈ ℭ},
        A.1.card - B.1.card = n → B.1 ⊂ A.1 →
          TransGen (fun D E : {C : Finset X // C ∈ ℭ} ↦ CoversIn ℭ D.1 E.1) A B := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro A B hn hBA
        obtain ⟨C, hC, hCA, hcovCB⟩ := exists_coversIn_bot_of_ssubset A.2 hBA
        rcases eq_or_ssubset_of_subset hCA with rfl | hCA_ss
        · exact TransGen.single hcovCB
        · have hlt : A.1.card - C.card < n := by
            have h1 : B.1.card < C.card := Finset.card_lt_card hcovCB.1
            have h2 : C.card < A.1.card := Finset.card_lt_card hCA_ss
            omega
          exact (ih (A.1.card - C.card) hlt A ⟨C, hC⟩ rfl hCA_ss).tail hcovCB
    exact hind _ A B rfl hBA
  · intro h
    induction h with
    | single hadj => exact hadj.1
    | tail _ hadj ih => exact hadj.1.trans ih

private lemma coverParents_nonempty_of_ne_univ [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) {A : Finset X} (hne : A ≠ Finset.univ) :
    (coverParents ℭ A).Nonempty := by
  have hss : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
  obtain ⟨P, hP, -, hcov⟩ := exists_coversIn_bot_of_ssubset hℭ.univ_mem hss
  exact ⟨P, mem_coverParents.mpr ⟨hP, hcov⟩⟩

private lemma exists_two_coversIn_of_not_singleton [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) {A : Finset X} (hA : A ∈ ℭ) (hns : ¬ ∃ x : X, A = {x}) :
    ∃ B₁ ∈ ℭ, ∃ B₂ ∈ ℭ, B₁ ≠ B₂ ∧ CoversIn ℭ A B₁ ∧ CoversIn ℭ A B₂ := by
  obtain ⟨x, hxA⟩ := hℭ.nonempty_of_mem hA
  have hx_ne : ({x} : Finset X) ≠ A := fun h ↦ hns ⟨x, h.symm⟩
  have hx_ss : ({x} : Finset X) ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hxA, hx_ne⟩
  obtain ⟨B₁, hB₁, hxB₁, hcov₁⟩ := exists_coversIn_top_of_ssubset (hℭ.singleton_mem x) hx_ss
  obtain ⟨y, hyA, hyB₁⟩ := Finset.exists_of_ssubset hcov₁.1
  have hyx : y ≠ x := fun h ↦ hyB₁ (hxB₁ (h ▸ Finset.mem_singleton_self x))
  have hy_ss : ({y} : Finset X) ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hyA, ?_⟩
    intro heq
    have hx_sing : x ∈ ({y} : Finset X) := heq ▸ hxA
    exact hyx (Finset.mem_singleton.mp hx_sing).symm
  obtain ⟨B₂, hB₂, hyB₂, hcov₂⟩ := exists_coversIn_top_of_ssubset (hℭ.singleton_mem y) hy_ss
  have hne : B₁ ≠ B₂ := fun h ↦ hyB₁ (h ▸ hyB₂ (Finset.mem_singleton_self y))
  exact ⟨B₁, hB₁, B₂, hB₂, hne, hcov₁, hcov₂⟩

private lemma not_exists_coversIn_singleton [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (x : X) : ¬ ∃ B ∈ ℭ, CoversIn ℭ {x} B := by
  rintro ⟨B, hB, hss, -⟩
  obtain ⟨y, hyB⟩ := hℭ.nonempty_of_mem hB
  have hyx : y = x := Finset.mem_singleton.mp (hss.subset hyB)
  exact hss.2 (Finset.singleton_subset_iff.mpr (hyx ▸ hyB))

end CoverHelpers

/-! ### 2. Canonical separated network realization -/

section CanonicalNetwork

variable {X : Type u}

/-- The vertex type of the canonical separated network for a cluster family `ℭ`: one lower vertex
`(C, false)` for each cluster `C ∈ ℭ`, plus an upper vertex `(C, true)` whenever `C` is a cluster
reticulation in `ℭ`. -/
def SeparatedVertex (ℭ : Finset (Finset X)) : Type u :=
  {p : {C : Finset X // C ∈ ℭ} × Bool // p.2 = false ∨ IsClusterReticulation ℭ p.1.1}

/-- Fintype instance on `PhylogeneticNetwork.SeparatedVertex`. -/
noncomputable instance instFintypeSeparatedVertex (ℭ : Finset (Finset X)) :
    Fintype (SeparatedVertex ℭ) := by
  classical
  exact Subtype.fintype (fun p : {C : Finset X // C ∈ ℭ} × Bool ↦
    p.2 = false ∨ IsClusterReticulation ℭ p.1.1)

/-- Extensionality for `PhylogeneticNetwork.SeparatedVertex`. -/
@[ext] theorem SeparatedVertex.ext {ℭ : Finset (Finset X)} {u v : SeparatedVertex ℭ}
    (h1 : u.1.1 = v.1.1) (h2 : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h1 h2)

/-- If a `SeparatedVertex` has Boolean flag `true`, its cluster is a cluster reticulation. -/
theorem isClusterReticulation_of_snd_eq_true {ℭ : Finset (Finset X)}
    {v : SeparatedVertex ℭ} (hv : v.1.2 = true) : IsClusterReticulation ℭ v.1.1.1 :=
  v.2.elim (fun hf ↦ Bool.noConfusion (hv.symm.trans hf)) id

/-- The lower vertex of cluster `C`'s fiber in `SeparatedVertex ℭ`. -/
def lowVertex {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) : SeparatedVertex ℭ :=
  ⟨(C, false), Or.inl rfl⟩

/-- Definitional unfolding of `PhylogeneticNetwork.lowVertex`. -/
lemma lowVertex_def {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    lowVertex C = ⟨(C, false), Or.inl rfl⟩ := rfl

/-- The upper vertex of cluster `C`'s fiber in `SeparatedVertex ℭ`: equal to `⟨(C, true), _⟩` when
`C` is a cluster reticulation and to `lowVertex C` otherwise. -/
noncomputable def topVertex {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    SeparatedVertex ℭ := by
  classical
  exact if h : IsClusterReticulation ℭ C.1 then ⟨(C, true), Or.inr h⟩ else lowVertex C

/-- Definitional unfolding of `PhylogeneticNetwork.topVertex`. -/
lemma topVertex_def {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    topVertex C = by
      classical exact if h : IsClusterReticulation ℭ C.1 then ⟨(C, true), Or.inr h⟩
        else lowVertex C := rfl

/-- The cluster component of `lowVertex C` is `C`. -/
@[simp] theorem lowVertex_fst_fst {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    (lowVertex C).1.1 = C := rfl

/-- The Boolean flag of `lowVertex C` is `false`. -/
@[simp] theorem lowVertex_fst_snd {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    (lowVertex C).1.2 = false := rfl

/-- The cluster component of `topVertex C` is `C`. -/
@[simp] theorem topVertex_fst_fst {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    (topVertex C).1.1 = C := by
  classical
  by_cases h : IsClusterReticulation ℭ C.1 <;> simp [topVertex, lowVertex, h]

/-- `topVertex C` has Boolean flag `true` if and only if `C` is a cluster reticulation. -/
theorem topVertex_fst_snd_eq_true_iff {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    (topVertex C).1.2 = true ↔ IsClusterReticulation ℭ C.1 := by
  classical
  by_cases h : IsClusterReticulation ℭ C.1 <;> simp [topVertex, lowVertex, h]

/-- `topVertex C` coincides with `lowVertex C` if and only if `C` is not a cluster reticulation.
-/
theorem topVertex_eq_lowVertex_iff {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    topVertex C = lowVertex C ↔ ¬ IsClusterReticulation ℭ C.1 := by
  classical
  refine ⟨fun heq hret ↦ ?_, fun hnot ↦ by simp [topVertex, hnot]⟩
  have htrue := (topVertex_fst_snd_eq_true_iff C).mpr hret
  rw [heq] at htrue
  exact Bool.noConfusion htrue

/-- `topVertex C` is distinct from `lowVertex C` if and only if `C` is a cluster reticulation. -/
theorem topVertex_ne_lowVertex_iff {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    topVertex C ≠ lowVertex C ↔ IsClusterReticulation ℭ C.1 :=
  (topVertex_eq_lowVertex_iff C).not_left

/-- `lowVertex` is injective on clusters in `ℭ`. -/
theorem lowVertex_injective {ℭ : Finset (Finset X)} :
    Function.Injective (lowVertex (ℭ := ℭ)) := by
  intro C₁ C₂ h
  exact congrArg (fun v : SeparatedVertex ℭ ↦ v.1.1) h

/-- `topVertex` is injective on clusters in `ℭ`. -/
theorem topVertex_injective {ℭ : Finset (Finset X)} :
    Function.Injective (topVertex (ℭ := ℭ)) := by
  intro C₁ C₂ h
  have h' := congrArg (fun v : SeparatedVertex ℭ ↦ v.1.1) h
  simpa only [topVertex_fst_fst] using h'

/-- Characterization of when a vertex in `SeparatedVertex ℭ` equals `lowVertex v.1.1`. -/
theorem eq_lowVertex_iff {ℭ : Finset (Finset X)} (v : SeparatedVertex ℭ) :
    v = lowVertex v.1.1 ↔ v.1.2 = false := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    exact SeparatedVertex.ext rfl h

/-- Characterization of when a vertex in `SeparatedVertex ℭ` equals `topVertex v.1.1`. -/
theorem eq_topVertex_iff {ℭ : Finset (Finset X)} (v : SeparatedVertex ℭ) :
    v = topVertex v.1.1 ↔ v.1.2 = true ∨ ¬ IsClusterReticulation ℭ v.1.1.1 := by
  classical
  by_cases hret : IsClusterReticulation ℭ v.1.1.1
  · constructor
    · intro h
      left
      rw [h]
      exact (topVertex_fst_snd_eq_true_iff v.1.1).mpr hret
    · rintro (htrue | hnot)
      · exact SeparatedVertex.ext (topVertex_fst_fst v.1.1).symm
          (htrue.trans ((topVertex_fst_snd_eq_true_iff v.1.1).mpr hret).symm)
      · exact False.elim (hnot hret)
  · have hv_false : v.1.2 = false := v.2.resolve_right hret
    have hlow : v = lowVertex v.1.1 := (eq_lowVertex_iff v).mpr hv_false
    have htop : topVertex v.1.1 = lowVertex v.1.1 := (topVertex_eq_lowVertex_iff v.1.1).mpr hret
    exact ⟨fun _ ↦ Or.inr hret, fun _ ↦ hlow.trans htop.symm⟩

/-- The digraph on `SeparatedVertex ℭ` with internal fiber arcs `(C, true) → (C, false)` at
cluster reticulations and cover arcs `lowVertex A → topVertex B` whenever `CoversIn ℭ A.1 B.1`. -/
noncomputable def separatedDigraph (ℭ : Finset (Finset X)) : Digraph (SeparatedVertex ℭ) where
  Adj u v :=
    (u.1.1 = v.1.1 ∧ u.1.2 = true ∧ v.1.2 = false) ∨
      (u.1.2 = false ∧ v = topVertex v.1.1 ∧ CoversIn ℭ u.1.1.1 v.1.1.1)

/-- Definitional unfolding of `PhylogeneticNetwork.separatedDigraph`. -/
lemma separatedDigraph_def (ℭ : Finset (Finset X)) :
    separatedDigraph ℭ =
      ⟨fun u v ↦
        (u.1.1 = v.1.1 ∧ u.1.2 = true ∧ v.1.2 = false) ∨
          (u.1.2 = false ∧ v = topVertex v.1.1 ∧ CoversIn ℭ u.1.1.1 v.1.1.1)⟩ := rfl

/-- Adjacency characterization for `PhylogeneticNetwork.separatedDigraph`. -/
@[simp, grind =] theorem separatedDigraph_adj (ℭ : Finset (Finset X)) (u v : SeparatedVertex ℭ) :
    (separatedDigraph ℭ).Adj u v ↔
      (u.1.1 = v.1.1 ∧ u.1.2 = true ∧ v.1.2 = false) ∨
        (u.1.2 = false ∧ v = topVertex v.1.1 ∧ CoversIn ℭ u.1.1.1 v.1.1.1) := .rfl

private lemma separatedDigraph_adj_lowVertex_topVertex {ℭ : Finset (Finset X)}
    {A B : {C : Finset X // C ∈ ℭ}} (hcov : CoversIn ℭ A.1 B.1) :
    (separatedDigraph ℭ).Adj (lowVertex A) (topVertex B) :=
  Or.inr ⟨rfl, congrArg topVertex (topVertex_fst_fst B).symm,
    by simpa only [lowVertex_fst_fst, topVertex_fst_fst] using hcov⟩

private lemma separatedDigraph_adj_topVertex_lowVertex {ℭ : Finset (Finset X)}
    {C : {C : Finset X // C ∈ ℭ}} (hret : IsClusterReticulation ℭ C.1) :
    (separatedDigraph ℭ).Adj (topVertex C) (lowVertex C) :=
  Or.inl ⟨topVertex_fst_fst C, (topVertex_fst_snd_eq_true_iff C).mpr hret, rfl⟩

private lemma reflTransGen_separatedDigraph_iff {ℭ : Finset (Finset X)}
    {u v : SeparatedVertex ℭ} :
    ReflTransGen (separatedDigraph ℭ).Adj u v ↔
      u = v ∨ (u.1.1 = v.1.1 ∧ u.1.2 = true ∧ v.1.2 = false) ∨ v.1.1.1 ⊂ u.1.1.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail w v _ hwv ih =>
      rcases hwv with ⟨h1, h2, h3⟩ | ⟨-, -, hcov⟩
      · rcases ih with rfl | ⟨huw1, huw2, huw3⟩ | hwu
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        · exact absurd (huw3.symm.trans h2) Bool.false_ne_true
        · exact Or.inr (Or.inr (h1 ▸ hwu))
      · rcases ih with rfl | ⟨huw1, -, -⟩ | hwu
        · exact Or.inr (Or.inr hcov.1)
        · exact Or.inr (Or.inr (huw1 ▸ hcov.1))
        · exact Or.inr (Or.inr (hcov.1.trans hwu))
  · rintro (rfl | ⟨h1, h2, h3⟩ | hvu)
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (Or.inl ⟨h1, h2, h3⟩)
    · have hu_low : ReflTransGen (separatedDigraph ℭ).Adj u (lowVertex u.1.1) := by
        cases hbool : u.1.2
        · exact ((eq_lowVertex_iff u).mpr hbool) ▸ ReflTransGen.refl
        · exact ReflTransGen.single (Or.inl ⟨rfl, hbool, rfl⟩)
      have hv_from_top : ReflTransGen (separatedDigraph ℭ).Adj (topVertex v.1.1) v := by
        by_cases hret : IsClusterReticulation ℭ v.1.1.1
        · cases hbool : v.1.2
          · have hv_low : v = lowVertex v.1.1 := (eq_lowVertex_iff v).mpr hbool
            rw [hv_low]
            exact ReflTransGen.single (separatedDigraph_adj_topVertex_lowVertex hret)
          · have hv_top : topVertex v.1.1 = v := ((eq_topVertex_iff v).mpr (Or.inl hbool)).symm
            rw [hv_top]
        · have hv_top : topVertex v.1.1 = v := ((eq_topVertex_iff v).mpr (Or.inr hret)).symm
          rw [hv_top]
      have htr := (ssubset_iff_transGen_coversIn u.1.1 v.1.1).mp hvu
      have hmid : ∀ {A B : {C : Finset X // C ∈ ℭ}},
          TransGen (fun D E : {C : Finset X // C ∈ ℭ} ↦ CoversIn ℭ D.1 E.1) A B →
            ReflTransGen (separatedDigraph ℭ).Adj (lowVertex A) (topVertex B) := by
        intro A B hAB
        induction hAB with
        | single hcov => exact ReflTransGen.single (separatedDigraph_adj_lowVertex_topVertex hcov)
        | @tail C B _ hcov ih =>
          have hC_step : ReflTransGen (separatedDigraph ℭ).Adj (topVertex C) (lowVertex C) := by
            by_cases hretC : IsClusterReticulation ℭ C.1
            · exact ReflTransGen.single (separatedDigraph_adj_topVertex_lowVertex hretC)
            · exact ((topVertex_eq_lowVertex_iff C).mpr hretC).symm ▸ ReflTransGen.refl
          exact (ih.trans hC_step).tail (separatedDigraph_adj_lowVertex_topVertex hcov)
      exact (hu_low.trans (hmid htr)).trans hv_from_top

/-- `PhylogeneticNetwork.separatedDigraph ℭ` is acyclic. -/
theorem isAcyclic_separatedDigraph (ℭ : Finset (Finset X)) :
    (separatedDigraph ℭ).IsAcyclic := by
  intro v hv
  obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hv
  have hreach := reflTransGen_separatedDigraph_iff.mp hwv
  rcases hvw with ⟨h1, h2, h3⟩ | ⟨-, -, hcov⟩
  · rcases hreach with rfl | ⟨_, _, h3'⟩ | hss
    · exact Bool.noConfusion (h2.symm.trans h3)
    · exact Bool.noConfusion (h2.symm.trans h3')
    · exact hss.ne (congrArg Subtype.val h1)
  · rcases hreach with rfl | ⟨hw1, -, -⟩ | hss
    · exact hcov.1.ne rfl
    · exact hcov.1.ne (congrArg Subtype.val hw1)
    · exact (hcov.1.trans hss).ne rfl

/-- The canonical semi-regular, phylogenetic, and separated phylogenetic network realizing a
clustering system `ℭ` on `X`. -/
noncomputable def separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : PhylogeneticNetwork X where
  V := SeparatedVertex ℭ
  instFintypeV := inferInstance
  digraph := separatedDigraph ℭ
  isAcyclic := isAcyclic_separatedDigraph ℭ
  existsUnique_root := by
    let ρ : SeparatedVertex ℭ := lowVertex ⟨Finset.univ, hℭ.univ_mem⟩
    refine ⟨ρ, ?_, ?_⟩
    · intro u hu
      rcases hu with ⟨h1, h2, -⟩ | ⟨-, -, hcov⟩
      · have hret := isClusterReticulation_of_snd_eq_true h2
        have huniv : u.1.1.1 = Finset.univ := congrArg Subtype.val h1
        exact not_isClusterReticulation_univ ℭ (huniv ▸ hret)
      · exact hcov.1.2 (Finset.subset_univ u.1.1.1)
    · intro v hv
      have hv_top : v = topVertex v.1.1 := by
        rw [eq_topVertex_iff]
        by_contra hnot
        push Not at hnot
        let u : SeparatedVertex ℭ := ⟨(v.1.1, true), Or.inr hnot.2⟩
        have hadj : (separatedDigraph ℭ).Adj u v := by
          refine Or.inl ⟨rfl, rfl, ?_⟩
          cases hb : v.1.2
          · rfl
          · exact False.elim (hnot.1 hb)
        exact hv u hadj
      have hv_univ : v.1.1.1 = Finset.univ := by
        by_contra hne
        obtain ⟨P, hP⟩ := coverParents_nonempty_of_ne_univ hℭ hne
        obtain ⟨hPℭ, hcov⟩ := mem_coverParents.mp hP
        exact hv (lowVertex ⟨P, hPℭ⟩) (Or.inr ⟨rfl, hv_top, hcov⟩)
      have hnot_ret : ¬ IsClusterReticulation ℭ v.1.1.1 := by
        rw [hv_univ]
        exact not_isClusterReticulation_univ ℭ
      rw [hv_top, (topVertex_eq_lowVertex_iff v.1.1).mpr hnot_ret]
      exact congrArg lowVertex (Subtype.ext hv_univ)
  leaf := ⟨fun x ↦ lowVertex ⟨{x}, hℭ.singleton_mem x⟩, fun x y h ↦ by
    have hset : ({x} : Finset X) = {y} := congrArg (fun v : SeparatedVertex ℭ ↦ v.1.1.1) h
    exact Finset.singleton_injective hset⟩
  range_leaf := by
    ext v
    simp only [Set.mem_range, Digraph.mem_leafSet_iff, Digraph.isSink_iff, separatedDigraph_adj]
    constructor
    · rintro ⟨x, rfl⟩ w hw
      rcases hw with ⟨-, h2, -⟩ | ⟨-, -, hcov⟩
      · exact Bool.noConfusion h2
      · exact not_exists_coversIn_singleton hℭ x ⟨w.1.1.1, w.1.1.2, hcov⟩
    · intro hv
      have hv_false : v.1.2 = false := by
        cases hb : v.1.2
        · rfl
        · exact False.elim (hv (lowVertex v.1.1) (Or.inl ⟨rfl, hb, rfl⟩))
      have hns : ∃ x : X, v.1.1.1 = {x} := by
        by_contra hnot
        obtain ⟨B, hB, -, -, -, hcov, -⟩ :=
          exists_two_coversIn_of_not_singleton hℭ v.1.1.2 hnot
        have hv_low : v = lowVertex v.1.1 := (eq_lowVertex_iff v).mpr hv_false
        rw [hv_low] at hv
        exact hv (topVertex ⟨B, hB⟩) (separatedDigraph_adj_lowVertex_topVertex hcov)
      obtain ⟨x, hx⟩ := hns
      refine ⟨x, ?_⟩
      rw [(eq_lowVertex_iff v).mpr hv_false]
      exact congrArg lowVertex (Subtype.ext hx.symm)

/-- The cluster of a vertex `v` in `separatedNetwork hℭ` is `v.1.1.1`. -/
@[simp] theorem cluster_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (v : (separatedNetwork hℭ).V) :
    (separatedNetwork hℭ).cluster v = v.1.1.1 := by
  let v' : SeparatedVertex ℭ := v
  change (separatedNetwork hℭ).cluster v' = v'.1.1.1
  ext x
  rw [mem_cluster, reachLe_iff]
  change ReflTransGen (separatedDigraph ℭ).Adj v' (lowVertex ⟨{x}, hℭ.singleton_mem x⟩) ↔
    x ∈ v'.1.1.1
  rw [reflTransGen_separatedDigraph_iff]
  constructor
  · rintro (rfl | ⟨h1, -, -⟩ | hss)
    · exact Finset.mem_singleton_self x
    · have heq : ({x} : Finset X) = v'.1.1.1 := congrArg Subtype.val h1.symm
      rw [← heq]
      exact Finset.mem_singleton_self x
    · exact hss.subset (Finset.mem_singleton_self x)
  · intro hx
    have hsub : ({x} : Finset X) ⊆ v'.1.1.1 := Finset.singleton_subset_iff.mpr hx
    rcases eq_or_ssubset_of_subset hsub with heq | hss
    · have hC_eq : v'.1.1 = ⟨{x}, hℭ.singleton_mem x⟩ := Subtype.ext heq.symm
      cases hb : v'.1.2
      · left
        rw [(eq_lowVertex_iff v').mpr hb, hC_eq]
      · right; left
        exact ⟨hC_eq, rfl, rfl⟩
    · exact Or.inr (Or.inr hss)

/-- The clustering system of `separatedNetwork hℭ` is `ℭ`. -/
@[simp] theorem clusteringSystem_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).clusteringSystem = ℭ := by
  ext C
  simp only [mem_clusteringSystem, cluster_separatedNetwork]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.1.1.2, fun hC ↦ ⟨lowVertex ⟨C, hC⟩, rfl⟩⟩

/-- `separatedNetwork hℭ` realizes `ℭ`. -/
theorem realizes_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).Realizes ℭ :=
  clusteringSystem_separatedNetwork hℭ

/-- `separatedNetwork hℭ` is shortcut-free. -/
theorem isShortcutFree_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).IsShortcutFree := by
  rw [isShortcutFree_iff_forall_adj_reachLe]
  intro (u : SeparatedVertex ℭ) (v : SeparatedVertex ℭ) (w : SeparatedVertex ℭ) hadj hvw hwu
  change (separatedDigraph ℭ).Adj u v at hadj
  change ReflTransGen (separatedDigraph ℭ).Adj w v at hvw
  change ReflTransGen (separatedDigraph ℭ).Adj u w at hwu
  rw [reflTransGen_separatedDigraph_iff] at hvw hwu
  rcases hadj with ⟨huv1, _, huv3⟩ | ⟨hu_false, hv_top, hcov⟩
  · have hw_sub : v.1.1.1 ⊆ w.1.1.1 := by
      rcases hvw with rfl | ⟨hwv1, -, -⟩ | hss
      · exact Subset.rfl
      · exact (congrArg Subtype.val hwv1).symm.subset
      · exact hss.subset
    rcases hwu with rfl | ⟨huw1, -, hw_false⟩ | hss
    · exact Or.inl rfl
    · right
      exact SeparatedVertex.ext (huw1.symm.trans huv1) (hw_false.trans huv3.symm)
    · exact False.elim ((hss.trans_subset (congrArg Subtype.val huv1 ▸ hw_sub)).ne rfl)
  · have hvw_sub : v.1.1.1 ⊆ w.1.1.1 := by
      rcases hvw with rfl | ⟨hwv1, -, -⟩ | hss
      · exact Subset.rfl
      · exact (congrArg Subtype.val hwv1).symm.subset
      · exact hss.subset
    have hwu_sub : w.1.1.1 ⊆ u.1.1.1 := by
      rcases hwu with rfl | ⟨huw1, -, -⟩ | hss
      · exact Subset.rfl
      · exact (congrArg Subtype.val huw1.symm).subset
      · exact hss.subset
    rcases eq_or_ssubset_of_subset hvw_sub with hvw_eq | hvw_ss
    · rcases hvw with rfl | ⟨hwv1, hw_true, hv_false⟩ | hss
      · exact Or.inr rfl
      · have hret : IsClusterReticulation ℭ v.1.1.1 :=
          (congrArg Subtype.val hwv1) ▸ isClusterReticulation_of_snd_eq_true hw_true
        have hv_true : v.1.2 = true := by
          rw [hv_top]
          exact (topVertex_fst_snd_eq_true_iff v.1.1).mpr hret
        exact Bool.noConfusion (hv_true.symm.trans hv_false)
      · exact False.elim (hss.ne hvw_eq)
    · rcases eq_or_ssubset_of_subset hwu_sub with hwu_eq | hwu_ss
      · rcases hwu with rfl | ⟨-, hu_true, -⟩ | hss
        · exact Or.inl rfl
        · exact Bool.noConfusion (hu_false.symm.trans hu_true)
        · exact False.elim (hss.ne hwu_eq)
      · exact False.elim (hcov.2 ⟨w.1.1.1, w.1.1.2, hvw_ss, hwu_ss⟩)

/-- `separatedNetwork hℭ` satisfies the path-comparability condition (PCC). -/
theorem satisfiesPCC_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).SatisfiesPCC := by
  intro u v
  refine ⟨AreComparable.cluster_subset_or_subset, fun hsub ↦ ?_⟩
  simp only [cluster_separatedNetwork] at hsub
  have hle : ∀ a b : SeparatedVertex ℭ,
      a.1.1.1 ⊆ b.1.1.1 → (separatedNetwork hℭ).AreComparable a b := by
    intro a b hab
    rcases eq_or_ssubset_of_subset hab with heq | hss
    · have hC : a.1.1 = b.1.1 := Subtype.ext heq
      cases ha : a.1.2 <;> cases hb : b.1.2
      · have heq_ab : a = b := SeparatedVertex.ext hC (ha.trans hb.symm)
        exact Or.inl (heq_ab ▸ (separatedNetwork hℭ).reachLe_refl a)
      · exact Or.inl (reachLe_iff.mpr (reflTransGen_separatedDigraph_iff.mpr
          (Or.inr (Or.inl ⟨hC.symm, hb, ha⟩))))
      · exact Or.inr (reachLe_iff.mpr (reflTransGen_separatedDigraph_iff.mpr
          (Or.inr (Or.inl ⟨hC, ha, hb⟩))))
      · have heq_ab : a = b := SeparatedVertex.ext hC (ha.trans hb.symm)
        exact Or.inl (heq_ab ▸ (separatedNetwork hℭ).reachLe_refl a)
    · exact Or.inl (reachLe_iff.mpr (reflTransGen_separatedDigraph_iff.mpr (Or.inr (Or.inr hss))))
  rcases hsub with huv | hvu
  · exact hle u v huv
  · exact (hle v u hvu).symm

/-- `separatedNetwork hℭ` is semi-regular. -/
theorem isSemiRegular_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).IsSemiRegular :=
  ⟨isShortcutFree_separatedNetwork hℭ, satisfiesPCC_separatedNetwork hℭ⟩

/-- At a cluster reticulation `C`, `topVertex C` has outdegree `1` in `separatedDigraph ℭ`. -/
theorem outDegree_topVertex_of_isClusterReticulation {ℭ : Finset (Finset X)}
    {C : {C : Finset X // C ∈ ℭ}} (hret : IsClusterReticulation ℭ C.1) :
    (separatedDigraph ℭ).outDegree (topVertex C) = 1 := by
  rw [Digraph.outDegree_def]
  have hset : (separatedDigraph ℭ).outNeighborSet (topVertex C) = {lowVertex C} := by
    ext w
    rw [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff, separatedDigraph_adj]
    have htrue : (topVertex C).1.2 = true := (topVertex_fst_snd_eq_true_iff C).mpr hret
    constructor
    · rintro (⟨h1, -, h3⟩ | ⟨hf, -⟩)
      · rw [topVertex_fst_fst] at h1
        exact (eq_lowVertex_iff w).mpr h3 |>.trans (congrArg lowVertex h1.symm)
      · exact Bool.noConfusion (htrue.symm.trans hf)
    · intro hw
      rw [hw]
      exact separatedDigraph_adj_topVertex_lowVertex hret
  rw [hset, Set.ncard_singleton]

private lemma inDegree_topVertex_eq {ℭ : Finset (Finset X)} (C : {C : Finset X // C ∈ ℭ}) :
    (separatedDigraph ℭ).inDegree (topVertex C) = (coverParents ℭ C.1).card := by
  classical
  rw [@Digraph.inDegree_eq_card_filter _ _ (separatedDigraph ℭ) (Classical.decRel _)]
  have hnot_internal : ∀ u : SeparatedVertex ℭ,
      ¬ (u.1.1 = (topVertex C).1.1 ∧ u.1.2 = true ∧ (topVertex C).1.2 = false) := by
    intro u ⟨h1, h2, h3⟩
    by_cases hret : IsClusterReticulation ℭ C.1
    · exact Bool.noConfusion (((topVertex_fst_snd_eq_true_iff C).mpr hret).symm.trans h3)
    · have hret' := isClusterReticulation_of_snd_eq_true h2
      rw [topVertex_fst_fst] at h1
      exact hret (congrArg Subtype.val h1 ▸ hret')
  refine Finset.card_bij (fun u _ ↦ u.1.1.1) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with hint | ⟨-, -, hcov⟩
    · exact False.elim (hnot_internal u hint)
    · rw [topVertex_fst_fst] at hcov
      exact mem_coverParents.mpr ⟨u.1.1.2, hcov⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    rw [Finset.mem_filter] at hu₁ hu₂
    have h₁_false : u₁.1.2 = false := by
      rcases hu₁.2 with hint | ⟨hf, -⟩
      · exact False.elim (hnot_internal u₁ hint)
      · exact hf
    have h₂_false : u₂.1.2 = false := by
      rcases hu₂.2 with hint | ⟨hf, -⟩
      · exact False.elim (hnot_internal u₂ hint)
      · exact hf
    rw [(eq_lowVertex_iff u₁).mpr h₁_false, (eq_lowVertex_iff u₂).mpr h₂_false]
    exact congrArg lowVertex (Subtype.ext hEq)
  · intro A hA
    obtain ⟨hAℭ, hcov⟩ := mem_coverParents.mp hA
    refine ⟨lowVertex ⟨A, hAℭ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact separatedDigraph_adj_lowVertex_topVertex hcov

private lemma inDegree_lowVertex_of_isClusterReticulation {ℭ : Finset (Finset X)}
    {C : {C : Finset X // C ∈ ℭ}} (hret : IsClusterReticulation ℭ C.1) :
    (separatedDigraph ℭ).inDegree (lowVertex C) = 1 := by
  rw [Digraph.inDegree_def]
  have hset : (separatedDigraph ℭ).inNeighborSet (lowVertex C) = {topVertex C} := by
    ext u
    rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff, separatedDigraph_adj]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨-, htop, -⟩)
      · rw [lowVertex_fst_fst] at h1
        exact ((eq_topVertex_iff u).mpr (Or.inl h2)).trans (congrArg topVertex h1)
      · have hne : lowVertex C ≠ topVertex C := (topVertex_ne_lowVertex_iff C).mpr hret |>.symm
        exact False.elim (hne (htop.trans (congrArg topVertex (lowVertex_fst_fst C))))
    · intro hu
      rw [hu]
      exact separatedDigraph_adj_topVertex_lowVertex hret
  rw [hset, Set.ncard_singleton]

private lemma outDegree_lowVertex_ne_one [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (C : {C : Finset X // C ∈ ℭ}) :
    (separatedDigraph ℭ).outDegree (lowVertex C) ≠ 1 := by
  by_cases hs : ∃ x : X, C.1 = {x}
  · obtain ⟨x, hx⟩ := hs
    have hzero : (separatedDigraph ℭ).outDegree (lowVertex C) = 0 := by
      rw [Digraph.outDegree_eq_zero_iff]
      intro w hw
      rcases hw with ⟨-, h2, -⟩ | ⟨-, -, hcov⟩
      · exact Bool.noConfusion h2
      · exact not_exists_coversIn_singleton hℭ x ⟨w.1.1.1, w.1.1.2, hx ▸ hcov⟩
    omega
  · obtain ⟨B₁, hB₁, B₂, hB₂, hne, hcov₁, hcov₂⟩ :=
      exists_two_coversIn_of_not_singleton hℭ C.2 hs
    let v₁ : SeparatedVertex ℭ := topVertex ⟨B₁, hB₁⟩
    let v₂ : SeparatedVertex ℭ := topVertex ⟨B₂, hB₂⟩
    have hv₁ : v₁ ∈ (separatedDigraph ℭ).outNeighborSet (lowVertex C) :=
      separatedDigraph_adj_lowVertex_topVertex hcov₁
    have hv₂ : v₂ ∈ (separatedDigraph ℭ).outNeighborSet (lowVertex C) :=
      separatedDigraph_adj_lowVertex_topVertex hcov₂
    have hv_ne : v₁ ≠ v₂ := fun h ↦ by
      have h1 : v₁.1.1.1 = v₂.1.1.1 := congrArg (fun v : SeparatedVertex ℭ ↦ v.1.1.1) h
      simp only [v₁, v₂, topVertex_fst_fst] at h1
      exact hne h1
    have hle : 2 ≤ (separatedDigraph ℭ).outDegree (lowVertex C) := by
      rw [Digraph.outDegree_def, ← Set.ncard_pair hv_ne]
      exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hv₁, Set.singleton_subset_iff.mpr hv₂⟩)
        (Set.toFinite _)
    omega

/-- `separatedNetwork hℭ` is phylogenetic. -/
theorem isPhylogenetic_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).IsPhylogenetic := by
  intro (v : SeparatedVertex ℭ) ⟨hout, hin⟩
  change (separatedDigraph ℭ).outDegree v = 1 at hout
  change (separatedDigraph ℭ).inDegree v ≤ 1 at hin
  by_cases hret : IsClusterReticulation ℭ v.1.1.1
  · cases hb : v.1.2
    · have hv : v = lowVertex v.1.1 := (eq_lowVertex_iff v).mpr hb
      rw [hv] at hout
      exact outDegree_lowVertex_ne_one hℭ v.1.1 hout
    · have hv : v = topVertex v.1.1 := (eq_topVertex_iff v).mpr (Or.inl hb)
      rw [hv, inDegree_topVertex_eq v.1.1] at hin
      exact Nat.not_lt_of_le hin hret
  · have hv : v = lowVertex v.1.1 :=
      (eq_lowVertex_iff v).mpr (v.2.resolve_right hret)
    rw [hv] at hout
    exact outDegree_lowVertex_ne_one hℭ v.1.1 hout

/-- `separatedNetwork hℭ` is separated. -/
theorem isSeparated_separatedNetwork [Fintype X] {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) : (separatedNetwork hℭ).IsSeparated := by
  intro (v : SeparatedVertex ℭ) hin
  change 1 < (separatedDigraph ℭ).inDegree v at hin
  change (separatedDigraph ℭ).outDegree v = 1
  by_cases hret : IsClusterReticulation ℭ v.1.1.1
  · cases hb : v.1.2
    · have hv : v = lowVertex v.1.1 := (eq_lowVertex_iff v).mpr hb
      rw [hv, inDegree_lowVertex_of_isClusterReticulation hret] at hin
      exact False.elim (lt_irrefl 1 hin)
    · have hv : v = topVertex v.1.1 := (eq_topVertex_iff v).mpr (Or.inl hb)
      rw [hv]
      exact outDegree_topVertex_of_isClusterReticulation hret
  · have hv : v = topVertex v.1.1 := (eq_topVertex_iff v).mpr (Or.inr hret)
    rw [hv, inDegree_topVertex_eq v.1.1] at hin
    exact False.elim (hret hin)

end CanonicalNetwork

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
