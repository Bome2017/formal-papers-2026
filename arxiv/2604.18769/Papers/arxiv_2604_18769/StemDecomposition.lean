module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Papers.arxiv_2604_18769.OptimalDomains
public import Papers.arxiv_2604_18769.StemDiagram

/-!
# Canonical Decomposition and the Stem of a Domain

Sections 7.1, 7.2, and Remark `\label{rem.boundontaum}` of Marc Troyanov, *The Isoperimetric
Problem in Regular Trees* (`arXiv:2604.18769`, `RegularTrees.tex:1187-1345` and `1521-1533`),
proved under standard Lean axioms on canonical `SimpleGraph` carriers.

## Main declarations

- **Canonical decomposition (§7.1)**: `nonResidualSet`, `CompIdx`, `compSet`, `fullComp`,
  `pureResidualSet`, `compSet_isDomain`, `compSet_pairwiseDisjoint`,
  `iUnion_compSet_eq_nonResidualSet`, `neighborSet_inter_fullComp_eq`, `degIn_fullComp_eq`,
  `fullComp_isFullDomain`, `pureResidualSet_eq_sdiff_iUnion_fullComp`,
  `domain_eq_residual_union_compSet`, `domain_eq_pureResidual_union_fullComp`,
  `fullComp_inter_residualBoundary`, `mem_leafBoundary_fullComp_of_mem_residual`.
- **The stem of a domain (§7.2)**: `stemSetoid`, `stemVertex`, `stemProj`, `stemGraph`,
  `stemRed`, `stemBlue`, `stemRedEmb`, `stemBlueEmb`, `stemVertexEquiv`,
  `stemGraph_adj_red_red`, `stemGraph_adj_red_blue`, `stemGraph_not_adj_blue_blue`,
  `stemGraph_isIndepSet_blue`, `stemGraph_isTree`, `stemGraph_degree_red`,
  `stemGraph_degree_blue`.
- **Bridge to abstract stem diagrams and bounds**:
  `stemGraph_isStemDiagram`, `two_le_card_compIdx`, `tauStar_stemGraph_eq_tau`,
  `tau_le_card_stem_sub_two`, `ncard_fullComp_le_tau_add_one`,
  `ncard_fullComp_le_of_isOptimalDomain`.

## Source correspondence

Corresponds to Sections 7.1–7.2 and Remark `\label{rem.boundontaum}` of `RegularTrees.tex`:
- Full components (`\label{eq:def-Fi}`, `RegularTrees.tex:1187-1193`): `nonResidualSet`,
  `CompIdx`, `compSet`, `fullComp`, `two_le_card_compIdx`.
- Theorem (`\label{th.dec}`, `RegularTrees.tex:1198-1210`): `fullComp_isFullDomain`,
  `pureResidualSet`, `pureResidualSet_eq_sdiff_iUnion_fullComp`,
  `domain_eq_residual_union_compSet`, `domain_eq_pureResidual_union_fullComp`.
- Lemma (`\label{lem:neighbors-Ci}`, `RegularTrees.tex:1215-1240`):
  `neighborSet_inter_fullComp_eq`, `degIn_fullComp_eq`.
- Definition (`\label{def.stem}`, `RegularTrees.tex:1279-1291`):
  `stemSetoid`, `stemVertex`, `stemProj`, `stemGraph`, `stemRed`, `stemBlue`,
  `stemVertexEquiv`, `stemGraph_adj_red_red`, `stemGraph_adj_red_blue`,
  `stemGraph_not_adj_blue_blue`.
- Proposition (`\label{prop.stemproperties}`, `RegularTrees.tex:1297-1340`):
  `stemGraph_isTree`, `stemGraph_degree_red`, `stemGraph_degree_blue`.
- Remark (`\label{rem.boundontaum}`, `RegularTrees.tex:1521-1533`): `stemGraph_isStemDiagram`,
  `tauStar_stemGraph_eq_tau`, `tau_le_card_stem_sub_two`, `ncard_fullComp_le_tau_add_one`,
  `ncard_fullComp_le_of_isOptimalDomain`.

## Formalization Notes

None for Sections 7.1–7.2 and Remark `\label{rem.boundontaum}`.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Canonical Decomposition (§7.1) -/

section CanonicalDecomposition

variable {V : Type*}

/-- The complement `D \ R(D)` of the residual boundary inside a vertex subset `D`. -/
def nonResidualSet (G : SimpleGraph V) (D : Set V) : Set V :=
  D \ residualBoundary G D

/-- Definitional expansion of `nonResidualSet`. -/
theorem nonResidualSet_def (G : SimpleGraph V) (D : Set V) :
    nonResidualSet G D = D \ residualBoundary G D := by
  rfl

@[simp, grind =]
theorem mem_nonResidualSet_iff {G : SimpleGraph V} {D : Set V} {x : V} :
    x ∈ nonResidualSet G D ↔ x ∈ D ∧ x ∉ residualBoundary G D := by
  rfl

theorem nonResidualSet_subset (G : SimpleGraph V) (D : Set V) : nonResidualSet G D ⊆ D :=
  Set.sdiff_subset

theorem disjoint_nonResidualSet_residualBoundary (G : SimpleGraph V) (D : Set V) :
    Disjoint (nonResidualSet G D) (residualBoundary G D) :=
  Set.disjoint_sdiff_left

/-- Index type of the connected components `B_1, ..., B_m` of `D \ R(D)`. -/
abbrev CompIdx (G : SimpleGraph V) (D : Set V) :=
  (G.induce (nonResidualSet G D)).ConnectedComponent

/-- The connected component `B_c ⊆ D \ R(D)` indexed by `c : CompIdx G D`. -/
def compSet (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) : Set V :=
  {x : V | ∃ hx : x ∈ nonResidualSet G D,
    (G.induce (nonResidualSet G D)).connectedComponentMk ⟨x, hx⟩ = c}

/-- Definitional expansion of `compSet`. -/
theorem compSet_def (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    compSet G D c =
      {x : V | ∃ hx : x ∈ nonResidualSet G D,
        (G.induce (nonResidualSet G D)).connectedComponentMk ⟨x, hx⟩ = c} := by
  rfl

@[simp]
theorem mem_compSet_iff {G : SimpleGraph V} {D : Set V} {c : CompIdx G D} {x : V} :
    x ∈ compSet G D c ↔
      ∃ hx : x ∈ nonResidualSet G D,
        (G.induce (nonResidualSet G D)).connectedComponentMk ⟨x, hx⟩ = c := by
  rfl

/-- The full component `F_c = B_c ∪ (R(D) ∩ ∂' B_c)` (`\label{eq:def-Fi}`,
`RegularTrees.tex:1189-1191`). -/
def fullComp (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) : Set V :=
  compSet G D c ∪ (residualBoundary G D ∩ G.outerBoundary (compSet G D c))

/-- Definitional expansion of `fullComp`. -/
theorem fullComp_def (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    fullComp G D c =
      compSet G D c ∪ (residualBoundary G D ∩ G.outerBoundary (compSet G D c)) := by
  rfl

@[simp]
theorem mem_fullComp_iff {G : SimpleGraph V} {D : Set V} {c : CompIdx G D} {x : V} :
    x ∈ fullComp G D c ↔
      x ∈ compSet G D c ∨ (x ∈ residualBoundary G D ∧ x ∈ G.outerBoundary (compSet G D c)) := by
  rfl

/-- The set `R_0 = {x ∈ R(D) | deg_{R(D)}(x) = deg_D(x)}` of residual boundary vertices whose
neighbors in `D` all lie in `R(D)` (`RegularTrees.tex:1202`). -/
def pureResidualSet (G : SimpleGraph V) (D : Set V) : Set V :=
  {x ∈ residualBoundary G D | degIn G (residualBoundary G D) x = degIn G D x}

/-- Definitional expansion of `pureResidualSet`. -/
theorem pureResidualSet_def (G : SimpleGraph V) (D : Set V) :
    pureResidualSet G D =
      {x ∈ residualBoundary G D | degIn G (residualBoundary G D) x = degIn G D x} := by
  rfl

@[simp]
theorem mem_pureResidualSet_iff {G : SimpleGraph V} {D : Set V} {x : V} :
    x ∈ pureResidualSet G D ↔
      x ∈ residualBoundary G D ∧ degIn G (residualBoundary G D) x = degIn G D x := by
  rfl

theorem compSet_subset_nonResidualSet (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    compSet G D c ⊆ nonResidualSet G D :=
  fun _ ⟨hx, _⟩ ↦ hx

theorem compSet_subset (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    compSet G D c ⊆ D :=
  (compSet_subset_nonResidualSet G D c).trans (nonResidualSet_subset G D)

theorem compSet_disjoint_residualBoundary (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    Disjoint (compSet G D c) (residualBoundary G D) :=
  (disjoint_nonResidualSet_residualBoundary G D).mono_left (compSet_subset_nonResidualSet G D c)

theorem fullComp_subset (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    fullComp G D c ⊆ D := by
  intro x hx
  rcases mem_fullComp_iff.mp hx with hxB | ⟨hxR, _⟩
  · exact compSet_subset G D c hxB
  · exact residualBoundary_subset G D hxR

theorem compSet_finite {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) (c : CompIdx G D) :
    (compSet G D c).Finite :=
  hD.finite.subset (compSet_subset G D c)

theorem compSet_nonempty (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    (compSet G D c).Nonempty := by
  induction c using ConnectedComponent.ind with
  | h a => exact ⟨a.1, a.2, rfl⟩

/-- Each connected component `B_c` of `D \ R(D)` is a domain in `G`. -/
theorem compSet_isDomain {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) (c : CompIdx G D) :
    IsDomain G (compSet G D c) := by
  rw [isDomain_iff]
  refine ⟨compSet_finite hD c, ?_⟩
  have _ : Nonempty (compSet G D c) := (compSet_nonempty G D c).to_subtype
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨hu, hcu⟩ := mem_compSet_iff.mp u.2
  obtain ⟨hv, hcv⟩ := mem_compSet_iff.mp v.2
  have hreach : (G.induce (nonResidualSet G D)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ :=
    ConnectedComponent.eq.mp (hcu.trans hcv.symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : nonResidualSet G D} (q : (G.induce (nonResidualSet G D)).Walk a b),
      (G.induce (nonResidualSet G D)).connectedComponentMk a = c →
      ∃ ha : a.1 ∈ compSet G D c, ∃ hb : b.1 ∈ compSet G D c,
        (G.induce (compSet G D c)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q
    induction q with
    | @nil a =>
      intro hca
      exact ⟨⟨a.2, hca⟩, ⟨a.2, hca⟩, Reachable.refl _⟩
    | @cons x y z hxy q ih =>
      intro hcx
      have hcy : (G.induce (nonResidualSet G D)).connectedComponentMk y = c :=
        (ConnectedComponent.eq.mpr hxy.symm.reachable).trans hcx
      obtain ⟨hy, hz, hr⟩ := ih hcy
      have hx : x.1 ∈ compSet G D c := ⟨x.2, hcx⟩
      have hadj : (G.induce (compSet G D c)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hxy
      exact ⟨hx, hz, hadj.reachable.trans hr⟩
  obtain ⟨_, _, hr⟩ := hwalk p hcu
  exact hr

/-- Distinct components `B_{c₁}` and `B_{c₂}` of `D \ R(D)` are disjoint. -/
theorem compSet_pairwiseDisjoint (G : SimpleGraph V) (D : Set V) :
    Pairwise fun c₁ c₂ : CompIdx G D ↦ Disjoint (compSet G D c₁) (compSet G D c₂) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_compSet_iff.mp hx₁ with ⟨hx, rfl⟩
  rcases mem_compSet_iff.mp hx₂ with ⟨_, h2⟩
  exact hne h2

/-- The components `B_c` partition `D \ R(D)`. -/
theorem iUnion_compSet_eq_nonResidualSet (G : SimpleGraph V) (D : Set V) :
    (⋃ c : CompIdx G D, compSet G D c) = nonResidualSet G D := by
  ext x
  simp only [Set.mem_iUnion, mem_compSet_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

theorem finite_compIdx {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    Finite (CompIdx G D) := by
  have _ : Finite (nonResidualSet G D) := (hD.finite.subset (nonResidualSet_subset G D)).to_subtype
  exact Finite.of_surjective
    (G.induce (nonResidualSet G D)).connectedComponentMk
    (fun c ↦ by induction c using ConnectedComponent.ind with | h a => exact ⟨a, rfl⟩)

/-- **Lemma (`\label{lem:neighbors-Ci}`, `RegularTrees.tex:1215-1240`)**:
Every vertex `x ∈ B_c` has the exact same neighbors in `F_c` as in `D`. -/
theorem neighborSet_inter_fullComp_eq {G : SimpleGraph V} {D : Set V} (c : CompIdx G D)
    {x : V} (hx : x ∈ compSet G D c) :
    G.neighborSet x ∩ fullComp G D c = G.neighborSet x ∩ D := by
  refine Set.Subset.antisymm (Set.inter_subset_inter_right _ (fullComp_subset G D c)) ?_
  intro z ⟨hxz, hzD⟩
  refine ⟨hxz, ?_⟩
  by_cases hzR : z ∈ residualBoundary G D
  · refine mem_fullComp_iff.mpr (Or.inr ⟨hzR, ?_⟩)
    rw [mem_outerBoundary_iff]
    exact ⟨fun hzB ↦ Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hzB hzR,
      x, hx, hxz⟩
  · refine mem_fullComp_iff.mpr (Or.inl ?_)
    rcases mem_compSet_iff.mp hx with ⟨hxNR, hcx⟩
    have hzNR : z ∈ nonResidualSet G D := mem_nonResidualSet_iff.mpr ⟨hzD, hzR⟩
    refine ⟨hzNR, ?_⟩
    have hadj : (G.induce (nonResidualSet G D)).Adj ⟨z, hzNR⟩ ⟨x, hxNR⟩ := hxz.symm
    exact (ConnectedComponent.eq.mpr hadj.reachable).trans hcx

/-- Corollary of `\label{lem:neighbors-Ci}`: for `x ∈ B_c`, `deg_{F_c}(x) = deg_D(x)`. -/
theorem degIn_fullComp_eq {G : SimpleGraph V} {D : Set V} (c : CompIdx G D)
    {x : V} (hx : x ∈ compSet G D c) :
    degIn G (fullComp G D c) x = degIn G D x := by
  rw [degIn_def, degIn_def, neighborSet_inter_fullComp_eq c hx]

/-- The intersection of `F_c` with `R(D)` is precisely `R(D) ∩ ∂' B_c`. -/
theorem fullComp_inter_residualBoundary (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    fullComp G D c ∩ residualBoundary G D =
      residualBoundary G D ∩ G.outerBoundary (compSet G D c) := by
  ext x
  simp only [Set.mem_inter_iff, mem_fullComp_iff]
  constructor
  · rintro ⟨hxB | ⟨hxR, hxOut⟩, hxR'⟩
    · exact absurd hxR' (Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hxB)
    · exact ⟨hxR, hxOut⟩
  · rintro ⟨hxR, hxOut⟩
    exact ⟨Or.inr ⟨hxR, hxOut⟩, hxR⟩

/-- Every full component `F_c` is a domain in `G`. -/
theorem fullComp_isDomain {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) (c : CompIdx G D) :
    IsDomain G (fullComp G D c) := by
  have hB : IsDomain G (compSet G D c) := compSet_isDomain hD c
  rw [isDomain_iff]
  refine ⟨hD.finite.subset (fullComp_subset G D c), ?_⟩
  obtain ⟨u₀, hu₀⟩ := compSet_nonempty G D c
  have hu₀F : u₀ ∈ fullComp G D c := mem_fullComp_iff.mpr (Or.inl hu₀)
  have _ : Nonempty (fullComp G D c) := ⟨⟨u₀, hu₀F⟩⟩
  have hreach_B : ∀ a b : compSet G D c,
      (G.induce (fullComp G D c)).Reachable
        ⟨a.1, mem_fullComp_iff.mpr (Or.inl a.2)⟩
        ⟨b.1, mem_fullComp_iff.mpr (Or.inl b.2)⟩ := by
    intro a b
    obtain ⟨p⟩ := hB.connected a b
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (show (G.induce (fullComp G D c)).Adj
        ⟨x.1, mem_fullComp_iff.mpr (Or.inl x.2)⟩
        ⟨y.1, mem_fullComp_iff.mpr (Or.inl y.2)⟩ from hxy).reachable.trans ih
  have hto_u0 : ∀ v : fullComp G D c,
      (G.induce (fullComp G D c)).Reachable v ⟨u₀, hu₀F⟩ := by
    intro v
    rcases mem_fullComp_iff.mp v.2 with hvB | ⟨_, hvOut⟩
    · exact hreach_B ⟨v.1, hvB⟩ ⟨u₀, hu₀⟩
    · obtain ⟨_, w, hwB, hwv⟩ := mem_outerBoundary_iff.mp hvOut
      have hadj : (G.induce (fullComp G D c)).Adj v ⟨w, mem_fullComp_iff.mpr (Or.inl hwB)⟩ :=
        hwv.symm
      exact hadj.reachable.trans (hreach_B ⟨w, hwB⟩ ⟨u₀, hu₀⟩)
  exact ⟨fun a b ↦ (hto_u0 a).trans (hto_u0 b).symm⟩

/-- In a tree `T`, every vertex `x ∈ R(D) ∩ ∂' B_c` has internal degree `1` in `F_c`. -/
theorem degIn_fullComp_of_mem_residual_inter_outerBoundary {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hD : IsDomain T D) (c : CompIdx T D) {x : V}
    (hx : x ∈ residualBoundary T D ∩ T.outerBoundary (compSet T D c)) :
    degIn T (fullComp T D c) x = 1 := by
  have hB : IsDomain T (compSet T D c) := compSet_isDomain hD c
  obtain ⟨y, ⟨hyB, hxy⟩, huniq⟩ := outerBoundary_existsUnique_adj hT hB hx.2
  have hindep := isIndepSet_outerBoundary hT hB
  have hset : T.neighborSet x ∩ fullComp T D c = {y} := by
    ext z
    simp only [Set.mem_inter_iff, mem_neighborSet, mem_fullComp_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxz, hzB | ⟨_, hzOut⟩⟩
      · exact huniq z ⟨hzB, hxz⟩
      · exact absurd hxz (hindep hx.2 hzOut (T.ne_of_adj hxz))
    · rintro rfl
      exact ⟨hxy, Or.inl hyB⟩
  rw [degIn_def, hset, Set.ncard_singleton]

/-- In a locally finite `d`-regular tree (`2 ≤ d`), every vertex `x ∈ R(D) ∩ ∂' B_c` lies in the
leaf boundary `L(F_c)` of the full component `F_c`. -/
theorem mem_leafBoundary_fullComp_of_mem_residual {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (c : CompIdx T D) {x : V}
    (hx : x ∈ residualBoundary T D ∩ T.outerBoundary (compSet T D c)) :
    x ∈ leafBoundary T (fullComp T D c) := by
  have hxF : x ∈ fullComp T D c := mem_fullComp_iff.mpr (Or.inr hx)
  have hdeg1 := degIn_fullComp_of_mem_residual_inter_outerBoundary hT hD c hx
  rw [mem_leafBoundary_iff]
  refine ⟨(mem_innerBoundary_iff_degIn_lt T hxF).mpr ?_, hdeg1⟩
  rw [hdeg1, hreg x]
  omega

/-- Every full component `F_c` of a domain `D` (`|D| ≥ 2`) has cardinality at least `2`. -/
theorem two_le_ncard_fullComp {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D)
    (h2 : 2 ≤ D.ncard) (c : CompIdx G D) :
    2 ≤ (fullComp G D c).ncard := by
  by_cases hR : residualBoundary G D = ∅
  · have hNR : nonResidualSet G D = D := by
      rw [nonResidualSet_def, hR, Set.sdiff_empty]
    have hBeq : compSet G D c = D := by
      refine Set.Subset.antisymm (compSet_subset G D c) fun y hyD ↦ ?_
      obtain ⟨u, huNR, hcu⟩ := compSet_nonempty G D c
      have hwalk : ∀ {a b : D}, (G.induce D).Walk a b →
          (G.induce (nonResidualSet G D)).Reachable
            ⟨a.1, hNR.symm ▸ a.2⟩ ⟨b.1, hNR.symm ▸ b.2⟩ := by
        intro a b q
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ a₂ z hab _ ih =>
          have hadj : (G.induce (nonResidualSet G D)).Adj
              ⟨a₁.1, hNR.symm ▸ a₁.2⟩ ⟨a₂.1, hNR.symm ▸ a₂.2⟩ := hab
          exact hadj.reachable.trans ih
      obtain ⟨p⟩ := hD.connected ⟨y, hyD⟩ ⟨u, nonResidualSet_subset G D huNR⟩
      have hreach := hwalk p
      exact ⟨hNR.symm ▸ hyD, (ConnectedComponent.eq.mpr hreach).trans hcu⟩
    have hFeq : fullComp G D c = D := by
      rw [fullComp_def, hR, Set.empty_inter, Set.union_empty, hBeq]
    rwa [hFeq]
  · obtain ⟨r, hrR⟩ := Set.nonempty_iff_ne_empty.mpr hR
    obtain ⟨u, huB⟩ := compSet_nonempty G D c
    let S : Set D := {v : D | v.1 ∈ compSet G D c}
    have hSne : S.Nonempty := ⟨⟨u, compSet_subset G D c huB⟩, huB⟩
    have hScne : Sᶜ.Nonempty := by
      refine ⟨⟨r, residualBoundary_subset G D hrR⟩, fun hrB ↦ ?_⟩
      exact Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hrB hrR
    obtain ⟨e, he⟩ := (G.induce D).edgeBoundarySet_nonempty_of_connected hD.connected hSne hScne
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep e
    have hab' : s(a, b) = e := hab
    have hmem := (mem_edgeBoundarySet_mk (G.induce D) S a b).mp (hab' ▸ he)
    have hpair : ∃ x ∈ compSet G D c, ∃ y ∈ D, y ∉ compSet G D c ∧ G.Adj x y := by
      rcases hmem with ⟨hadj, ⟨haS, hbS⟩ | ⟨hbS, haS⟩⟩
      · exact ⟨a.1, haS, b.1, b.2, hbS, hadj⟩
      · exact ⟨b.1, hbS, a.1, a.2, haS, hadj.symm⟩
    obtain ⟨x, hxB, y, hyD, hyNotB, hxy⟩ := hpair
    have hyR : y ∈ residualBoundary G D := by
      by_contra hyNotR
      have hyNR : y ∈ nonResidualSet G D := mem_nonResidualSet_iff.mpr ⟨hyD, hyNotR⟩
      rcases mem_compSet_iff.mp hxB with ⟨hxNR, hcx⟩
      have hadj : (G.induce (nonResidualSet G D)).Adj ⟨y, hyNR⟩ ⟨x, hxNR⟩ := hxy.symm
      exact hyNotB ⟨hyNR, (ConnectedComponent.eq.mpr hadj.reachable).trans hcx⟩
    have hyF : y ∈ fullComp G D c :=
      mem_fullComp_iff.mpr (Or.inr ⟨hyR, mem_outerBoundary_iff.mpr ⟨hyNotB, x, hxB, hxy⟩⟩)
    have hxF : x ∈ fullComp G D c := mem_fullComp_iff.mpr (Or.inl hxB)
    have hsub : ({x, y} : Set V) ⊆ fullComp G D c := by rintro z (rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (fullComp_isDomain hD c).finite
    rwa [Set.ncard_pair (G.ne_of_adj hxy)] at hle

/-- **Theorem (`\label{th.dec}`, `RegularTrees.tex:1198-1210`) — part 1**:
In a locally finite tree `T`, every full component `F_c` of a domain `D` (`|D| ≥ 2`) is a full
domain. -/
theorem fullComp_isFullDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) (c : CompIdx T D) :
    IsFullDomain T (fullComp T D c) := by
  rw [isFullDomain_iff_residualBoundary_empty]
  refine ⟨fullComp_isDomain hD c, two_le_ncard_fullComp hD h2 c, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hxRF
  obtain ⟨hxBdF, hdeg2⟩ := mem_residualBoundary_iff.mp hxRF
  rcases mem_fullComp_iff.mp hxBdF.1 with hxB | hxROut
  · have hdeg_eq : degIn T (fullComp T D c) x = degIn T D x := degIn_fullComp_eq c hxB
    have hlt : degIn T (fullComp T D c) x < T.degree x :=
      (mem_innerBoundary_iff_degIn_lt T hxBdF.1).mp hxBdF
    have hxBdD : x ∈ T.innerBoundary D :=
      (mem_innerBoundary_iff_degIn_lt T (compSet_subset T D c hxB)).mpr (hdeg_eq ▸ hlt)
    have hxRD : x ∈ residualBoundary T D := mem_residualBoundary_iff.mpr ⟨hxBdD, hdeg_eq ▸ hdeg2⟩
    exact Set.disjoint_left.mp (compSet_disjoint_residualBoundary T D c) hxB hxRD
  · have hdeg1 := degIn_fullComp_of_mem_residual_inter_outerBoundary hT hD c hxROut
    omega

/-- **Theorem (`\label{th.dec}` (i), `RegularTrees.tex:1206`)**:
`R_0 = D \ ⋃_c F_c`. -/
theorem pureResidualSet_eq_sdiff_iUnion_fullComp {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) :
    pureResidualSet G D = D \ ⋃ c : CompIdx G D, fullComp G D c := by
  ext x
  simp only [mem_pureResidualSet_iff, Set.mem_sdiff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨hxR, hdeg_eq⟩
    refine ⟨residualBoundary_subset G D hxR, fun c hxF ↦ ?_⟩
    rcases mem_fullComp_iff.mp hxF with hxB | ⟨_, hxOut⟩
    · exact Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hxB hxR
    · obtain ⟨_, y, hyB, hyx⟩ := mem_outerBoundary_iff.mp hxOut
      have hsub : G.neighborSet x ∩ residualBoundary G D ⊆ G.neighborSet x ∩ D :=
        Set.inter_subset_inter_right _ (residualBoundary_subset G D)
      have hy_in : y ∈ G.neighborSet x ∩ D := ⟨hyx.symm, compSet_subset G D c hyB⟩
      have hy_not : y ∉ G.neighborSet x ∩ residualBoundary G D := fun h ↦
        Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hyB h.2
      have hssub : G.neighborSet x ∩ residualBoundary G D ⊂ G.neighborSet x ∩ D :=
        Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hy_not (heq ▸ hy_in)⟩
      have hlt : degIn G (residualBoundary G D) x < degIn G D x := by
        rw [degIn_def, degIn_def]
        exact Set.ncard_lt_ncard hssub (hD.finite.subset Set.inter_subset_right)
      omega
  · rintro ⟨hxD, hnotF⟩
    have hxR : x ∈ residualBoundary G D := by
      by_contra hxNotR
      have hxNR : x ∈ nonResidualSet G D := mem_nonResidualSet_iff.mpr ⟨hxD, hxNotR⟩
      exact hnotF _ (mem_fullComp_iff.mpr (Or.inl ⟨hxNR, rfl⟩))
    refine ⟨hxR, ?_⟩
    rw [degIn_def, degIn_def]
    congr 1
    refine Set.Subset.antisymm (Set.inter_subset_inter_right _ (residualBoundary_subset G D)) ?_
    intro y ⟨hxy, hyD⟩
    refine ⟨hxy, ?_⟩
    by_contra hyNotR
    have hyNR : y ∈ nonResidualSet G D := mem_nonResidualSet_iff.mpr ⟨hyD, hyNotR⟩
    let c : CompIdx G D := (G.induce (nonResidualSet G D)).connectedComponentMk ⟨y, hyNR⟩
    have hyB : y ∈ compSet G D c := ⟨hyNR, rfl⟩
    have hxNotB : x ∉ compSet G D c := fun hxB ↦
      Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hxB hxR
    have hxF : x ∈ fullComp G D c :=
      mem_fullComp_iff.mpr (Or.inr ⟨hxR, mem_outerBoundary_iff.mpr ⟨hxNotB, y, hyB, hxy.symm⟩⟩)
    exact hnotF c hxF

/-- **Theorem (`\label{th.dec}` (ii), first equality, `RegularTrees.tex:1207`)**:
`D = R(D) ∪ ⋃_c B_c`. -/
theorem domain_eq_residual_union_compSet (G : SimpleGraph V) (D : Set V) :
    D = residualBoundary G D ∪ ⋃ c : CompIdx G D, compSet G D c := by
  rw [iUnion_compSet_eq_nonResidualSet, nonResidualSet_def]
  exact (Set.union_sdiff_cancel (residualBoundary_subset G D)).symm

/-- **Theorem (`\label{th.dec}` (ii), second equality, `RegularTrees.tex:1208`)**:
`D = R_0 ∪ ⋃_c F_c`. -/
theorem domain_eq_pureResidual_union_fullComp {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) :
    D = pureResidualSet G D ∪ ⋃ c : CompIdx G D, fullComp G D c := by
  rw [pureResidualSet_eq_sdiff_iUnion_fullComp hD]
  have hsub : (⋃ c : CompIdx G D, fullComp G D c) ⊆ D :=
    Set.iUnion_subset fun c ↦ fullComp_subset G D c
  exact (Set.sdiff_union_of_subset hsub).symm

end CanonicalDecomposition

/-! ### 2. The Stem of a Domain (§7.2) -/

section DomainStem

variable {V : Type*}

/-- The equivalence relation on `D` contracting each connected component `B_c` of `D \ R(D)` to
a single point while keeping all vertices of `R(D)` distinct. -/
def stemSetoid (G : SimpleGraph V) (D : Set V) : Setoid D where
  r u v :=
    u = v ∨
      ∃ (hu : u.1 ∈ nonResidualSet G D) (hv : v.1 ∈ nonResidualSet G D),
        (G.induce (nonResidualSet G D)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ by
       rcases h with rfl | ⟨hu, hv, hr⟩
       · exact Or.inl rfl
       · exact Or.inr ⟨hv, hu, hr.symm⟩,
     fun h₁ h₂ ↦ by
       rcases h₁ with rfl | ⟨hu, hv, hr₁⟩
       · exact h₂
       · rcases h₂ with rfl | ⟨_, hw, hr₂⟩
         · exact Or.inr ⟨hu, hv, hr₁⟩
         · exact Or.inr ⟨hu, hw, hr₁.trans hr₂⟩⟩

theorem stemSetoid_rel_iff {G : SimpleGraph V} {D : Set V} {u v : D} :
    (stemSetoid G D).r u v ↔
      u = v ∨
        ∃ (hu : u.1 ∈ nonResidualSet G D) (hv : v.1 ∈ nonResidualSet G D),
          (G.induce (nonResidualSet G D)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rfl

/-- The vertex type `V(D*)` of the stem of `D`, defined as the quotient of `D` by
`stemSetoid G D`. -/
abbrev stemVertex (G : SimpleGraph V) (D : Set V) :=
  Quotient (stemSetoid G D)

/-- The canonical contraction projection `ρ : D → V(D*)`. -/
def stemProj (G : SimpleGraph V) (D : Set V) : D → stemVertex G D :=
  Quotient.mk (stemSetoid G D)

/-- Definitional expansion of `stemProj`. -/
theorem stemProj_def (G : SimpleGraph V) (D : Set V) :
    stemProj G D = Quotient.mk (stemSetoid G D) := by
  rfl

theorem stemProj_surjective (G : SimpleGraph V) (D : Set V) :
    Function.Surjective (stemProj G D) :=
  Quotient.mk_surjective

theorem stemProj_eq_iff {G : SimpleGraph V} {D : Set V} {u v : D} :
    stemProj G D u = stemProj G D v ↔
      u = v ∨
        ∃ (hu : u.1 ∈ nonResidualSet G D) (hv : v.1 ∈ nonResidualSet G D),
          (G.induce (nonResidualSet G D)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rw [stemProj_def, Quotient.eq]
  exact stemSetoid_rel_iff

/-- The **stem** `D*` of a domain `D` (`\label{def.stem}`, `RegularTrees.tex:1279-1291`),
defined as the quotient graph `(G.induce D).quotientGraph (stemSetoid G D)`. -/
def stemGraph (G : SimpleGraph V) (D : Set V) : SimpleGraph (stemVertex G D) :=
  (G.induce D).quotientGraph (stemSetoid G D)

/-- Definitional expansion of `stemGraph`. -/
theorem stemGraph_def (G : SimpleGraph V) (D : Set V) :
    stemGraph G D = (G.induce D).quotientGraph (stemSetoid G D) := by
  rfl

theorem stemGraph_adj_iff {G : SimpleGraph V} {D : Set V} {w₁ w₂ : stemVertex G D} :
    (stemGraph G D).Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ u v : D, G.Adj u.1 v.1 ∧ stemProj G D u = w₁ ∧ stemProj G D v = w₂ := by
  rw [stemGraph_def, quotientGraph_adj_iff]
  rfl

/-- The set of red vertices of the stem `D*` (images of `R(D)`). -/
def stemRed (G : SimpleGraph V) (D : Set V) : Set (stemVertex G D) :=
  {w | ∃ x : D, x.1 ∈ residualBoundary G D ∧ stemProj G D x = w}

/-- Definitional expansion of `stemRed`. -/
theorem stemRed_def (G : SimpleGraph V) (D : Set V) :
    stemRed G D = {w | ∃ x : D, x.1 ∈ residualBoundary G D ∧ stemProj G D x = w} := by
  rfl

@[simp]
theorem mem_stemRed_iff {G : SimpleGraph V} {D : Set V} {w : stemVertex G D} :
    w ∈ stemRed G D ↔ ∃ x : D, x.1 ∈ residualBoundary G D ∧ stemProj G D x = w := by
  rfl

/-- The set of blue vertices of the stem `D*` (contracted components `b_c` of `D \ R(D)`). -/
def stemBlue (G : SimpleGraph V) (D : Set V) : Set (stemVertex G D) :=
  {w | ∃ x : D, x.1 ∈ nonResidualSet G D ∧ stemProj G D x = w}

/-- Definitional expansion of `stemBlue`. -/
theorem stemBlue_def (G : SimpleGraph V) (D : Set V) :
    stemBlue G D = {w | ∃ x : D, x.1 ∈ nonResidualSet G D ∧ stemProj G D x = w} := by
  rfl

@[simp]
theorem mem_stemBlue_iff {G : SimpleGraph V} {D : Set V} {w : stemVertex G D} :
    w ∈ stemBlue G D ↔ ∃ x : D, x.1 ∈ nonResidualSet G D ∧ stemProj G D x = w := by
  rfl

/-- Canonical embedding of `R(D)` into the red vertices of `D*`. -/
def stemRedEmb (G : SimpleGraph V) (D : Set V) : residualBoundary G D → stemVertex G D :=
  fun x ↦ stemProj G D ⟨x.1, residualBoundary_subset G D x.2⟩

theorem stemRedEmb_apply (G : SimpleGraph V) (D : Set V) (x : residualBoundary G D) :
    stemRedEmb G D x = stemProj G D ⟨x.1, residualBoundary_subset G D x.2⟩ := by
  rfl

/-- Canonical embedding of the component index `c : CompIdx G D` as the blue vertex `b_c` of
`D*`. -/
def stemBlueEmb (G : SimpleGraph V) (D : Set V) : CompIdx G D → stemVertex G D :=
  Quot.lift
    (fun x : nonResidualSet G D ↦ stemProj G D ⟨x.1, nonResidualSet_subset G D x.2⟩)
    (fun u v hr ↦ Quotient.sound (Or.inr ⟨u.2, v.2, hr⟩))

@[simp]
theorem stemBlueEmb_mk (G : SimpleGraph V) (D : Set V) (x : nonResidualSet G D) :
    stemBlueEmb G D ((G.induce (nonResidualSet G D)).connectedComponentMk x) =
      stemProj G D ⟨x.1, nonResidualSet_subset G D x.2⟩ := by
  rfl

theorem stemProj_eq_stemRedEmb_iff {G : SimpleGraph V} {D : Set V} {u : D}
    {x : residualBoundary G D} :
    stemProj G D u = stemRedEmb G D x ↔ u.1 = x.1 := by
  rw [stemRedEmb_apply, stemProj_eq_iff]
  constructor
  · rintro (heq | ⟨_, hxNR, _⟩)
    · exact congrArg Subtype.val heq
    · exact absurd x.2 (mem_nonResidualSet_iff.mp hxNR).2
  · intro heq
    exact Or.inl (Subtype.ext heq)

theorem stemProj_eq_stemBlueEmb_iff {G : SimpleGraph V} {D : Set V} {u : D} {c : CompIdx G D} :
    stemProj G D u = stemBlueEmb G D c ↔ u.1 ∈ compSet G D c := by
  induction c using ConnectedComponent.ind with
  | h y =>
    rw [stemBlueEmb_mk, stemProj_eq_iff, mem_compSet_iff]
    constructor
    · rintro (heq | ⟨huNR, _, hr⟩)
      · have hu : u.1 = y.1 := congrArg Subtype.val heq
        exact ⟨hu ▸ y.2, by
          have hsub : (⟨u.1, hu ▸ y.2⟩ : nonResidualSet G D) = y := Subtype.ext hu
          rw [hsub]⟩
      · exact ⟨huNR, ConnectedComponent.eq.mpr hr⟩
    · rintro ⟨huNR, hmk⟩
      exact Or.inr ⟨huNR, y.2, ConnectedComponent.eq.mp hmk⟩

theorem stemRedEmb_injective (G : SimpleGraph V) (D : Set V) :
    Function.Injective (stemRedEmb G D) := by
  intro x y hxy
  exact Subtype.ext (stemProj_eq_stemRedEmb_iff.mp hxy)

theorem stemBlueEmb_injective (G : SimpleGraph V) (D : Set V) :
    Function.Injective (stemBlueEmb G D) := by
  intro c₁ c₂ heq
  induction c₁ using ConnectedComponent.ind with
  | h x =>
    rw [stemBlueEmb_mk] at heq
    rcases mem_compSet_iff.mp (stemProj_eq_stemBlueEmb_iff.mp heq) with ⟨_, hmk⟩
    exact hmk

theorem stemRedEmb_mem_stemRed (G : SimpleGraph V) (D : Set V) (x : residualBoundary G D) :
    stemRedEmb G D x ∈ stemRed G D :=
  ⟨⟨x.1, residualBoundary_subset G D x.2⟩, x.2, rfl⟩

theorem stemBlueEmb_mem_stemBlue (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    stemBlueEmb G D c ∈ stemBlue G D := by
  induction c using ConnectedComponent.ind with
  | h x => exact ⟨⟨x.1, nonResidualSet_subset G D x.2⟩, x.2, rfl⟩

theorem range_stemRedEmb_eq_stemRed (G : SimpleGraph V) (D : Set V) :
    Set.range (stemRedEmb G D) = stemRed G D := by
  ext w
  simp only [Set.mem_range, mem_stemRed_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.1, residualBoundary_subset G D x.2⟩, x.2, rfl⟩
  · rintro ⟨x, hxR, rfl⟩
    exact ⟨⟨x.1, hxR⟩, rfl⟩

theorem range_stemBlueEmb_eq_stemBlue (G : SimpleGraph V) (D : Set V) :
    Set.range (stemBlueEmb G D) = stemBlue G D := by
  ext w
  simp only [Set.mem_range, mem_stemBlue_iff]
  constructor
  · rintro ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with
    | h x => exact ⟨⟨x.1, nonResidualSet_subset G D x.2⟩, x.2, rfl⟩
  · rintro ⟨x, hxNR, rfl⟩
    exact ⟨(G.induce (nonResidualSet G D)).connectedComponentMk ⟨x.1, hxNR⟩, rfl⟩

theorem stemRed_union_stemBlue (G : SimpleGraph V) (D : Set V) :
    stemRed G D ∪ stemBlue G D = Set.univ := by
  ext w
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_stemRed_iff, mem_stemBlue_iff]
  obtain ⟨x, rfl⟩ := stemProj_surjective G D w
  by_cases hxR : x.1 ∈ residualBoundary G D
  · exact Or.inl ⟨x, hxR, rfl⟩
  · exact Or.inr ⟨x, mem_nonResidualSet_iff.mpr ⟨x.2, hxR⟩, rfl⟩

theorem disjoint_stemRed_stemBlue (G : SimpleGraph V) (D : Set V) :
    Disjoint (stemRed G D) (stemBlue G D) := by
  rw [Set.disjoint_left]
  rintro w ⟨x, hxR, rfl⟩ ⟨y, hyNR, hy⟩
  have hxy : y.1 = x.1 := (stemProj_eq_stemRedEmb_iff (x := ⟨x.1, hxR⟩)).mp hy
  exact (mem_nonResidualSet_iff.mp hyNR).2 (hxy ▸ hxR)

theorem stemRedEmb_ne_stemBlueEmb (G : SimpleGraph V) (D : Set V) (x : residualBoundary G D)
    (c : CompIdx G D) : stemRedEmb G D x ≠ stemBlueEmb G D c :=
  fun h ↦ Set.disjoint_left.mp (disjoint_stemRed_stemBlue G D)
    (stemRedEmb_mem_stemRed G D x) (h ▸ stemBlueEmb_mem_stemBlue G D c)

/-- Canonical partition equivalence `V(D*) ≃ R(D) ⊕ CompIdx G D` (`\label{stempartition}`,
`RegularTrees.tex:1281-1283`). -/
noncomputable def stemVertexEquiv (G : SimpleGraph V) (D : Set V) :
    stemVertex G D ≃ (residualBoundary G D) ⊕ (CompIdx G D) :=
  (Equiv.ofBijective (Sum.elim (stemRedEmb G D) (stemBlueEmb G D)) <| by
    constructor
    · intro a b hab
      cases a <;> cases b
      · exact congrArg Sum.inl (stemRedEmb_injective G D hab)
      · exact absurd hab (stemRedEmb_ne_stemBlueEmb G D _ _)
      · exact absurd hab.symm (stemRedEmb_ne_stemBlueEmb G D _ _)
      · exact congrArg Sum.inr (stemBlueEmb_injective G D hab)
    · intro w
      have hu : w ∈ stemRed G D ∪ stemBlue G D :=
        (stemRed_union_stemBlue G D).symm ▸ Set.mem_univ w
      rcases hu with hwR | hwB
      · rw [← range_stemRedEmb_eq_stemRed] at hwR
        rcases hwR with ⟨x, rfl⟩
        exact ⟨Sum.inl x, rfl⟩
      · rw [← range_stemBlueEmb_eq_stemBlue] at hwB
        rcases hwB with ⟨c, rfl⟩
        exact ⟨Sum.inr c, rfl⟩).symm

@[simp]
theorem stemVertexEquiv_symm_inl (G : SimpleGraph V) (D : Set V) (x : residualBoundary G D) :
    (stemVertexEquiv G D).symm (Sum.inl x) = stemRedEmb G D x := by
  rfl

@[simp]
theorem stemVertexEquiv_symm_inr (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    (stemVertexEquiv G D).symm (Sum.inr c) = stemBlueEmb G D c := by
  rfl

@[simp]
theorem stemVertexEquiv_red (G : SimpleGraph V) (D : Set V) (x : residualBoundary G D) :
    stemVertexEquiv G D (stemRedEmb G D x) = Sum.inl x := by
  rw [← stemVertexEquiv_symm_inl G D x, Equiv.apply_symm_apply]

@[simp]
theorem stemVertexEquiv_blue (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    stemVertexEquiv G D (stemBlueEmb G D c) = Sum.inr c := by
  rw [← stemVertexEquiv_symm_inr G D c, Equiv.apply_symm_apply]

theorem ncard_stemRed_eq (G : SimpleGraph V) (D : Set V) :
    (stemRed G D).ncard = (residualBoundary G D).ncard := by
  rw [← range_stemRedEmb_eq_stemRed, ← Set.image_univ,
    Set.ncard_image_of_injective _ (stemRedEmb_injective G D), Set.ncard_univ, Nat.card_coe_set_eq]

theorem ncard_stemBlue_eq (G : SimpleGraph V) (D : Set V) :
    (stemBlue G D).ncard = Nat.card (CompIdx G D) := by
  rw [← range_stemBlueEmb_eq_stemBlue, ← Set.image_univ,
    Set.ncard_image_of_injective _ (stemBlueEmb_injective G D), Set.ncard_univ]

/-- Red--red edges in `D*` coincide with edges of `G` between vertices of `R(D)`
(`\label{def.stem}`, bullet 1). -/
theorem stemGraph_adj_red_red {G : SimpleGraph V} {D : Set V}
    (x y : residualBoundary G D) :
    (stemGraph G D).Adj (stemRedEmb G D x) (stemRedEmb G D y) ↔ G.Adj x.1 y.1 := by
  rw [stemGraph_adj_iff]
  constructor
  · rintro ⟨_, u, v, huv, hu, hv⟩
    rw [stemProj_eq_stemRedEmb_iff] at hu hv
    rwa [← hu, ← hv]
  · intro hxy
    refine ⟨fun heq ↦ G.ne_of_adj hxy (congrArg Subtype.val (stemRedEmb_injective G D heq)),
      ⟨x.1, residualBoundary_subset G D x.2⟩, ⟨y.1, residualBoundary_subset G D y.2⟩,
      hxy, rfl, rfl⟩

/-- Red--blue edges in `D*` coincide with edges between `x ∈ R(D)` and `B_c`
(`\label{def.stem}`, bullet 2). -/
theorem stemGraph_adj_red_blue {G : SimpleGraph V} {D : Set V}
    (x : residualBoundary G D) (c : CompIdx G D) :
    (stemGraph G D).Adj (stemRedEmb G D x) (stemBlueEmb G D c) ↔
      ∃ y ∈ compSet G D c, G.Adj x.1 y := by
  rw [stemGraph_adj_iff]
  constructor
  · rintro ⟨_, u, v, huv, hu, hv⟩
    rw [stemProj_eq_stemRedEmb_iff] at hu
    rw [stemProj_eq_stemBlueEmb_iff] at hv
    exact ⟨v.1, hv, hu ▸ huv⟩
  · rintro ⟨y, hyB, hxy⟩
    refine ⟨stemRedEmb_ne_stemBlueEmb G D x c,
      ⟨x.1, residualBoundary_subset G D x.2⟩, ⟨y, compSet_subset G D c hyB⟩, hxy, rfl, ?_⟩
    exact stemProj_eq_stemBlueEmb_iff.mpr hyB

/-- Equivalent outer-boundary characterization of red--blue edges in `D*`. -/
theorem stemGraph_adj_red_blue_iff_mem_outerBoundary {G : SimpleGraph V} {D : Set V}
    (x : residualBoundary G D) (c : CompIdx G D) :
    (stemGraph G D).Adj (stemRedEmb G D x) (stemBlueEmb G D c) ↔
      x.1 ∈ G.outerBoundary (compSet G D c) := by
  rw [stemGraph_adj_red_blue, mem_outerBoundary_iff]
  have hxNotB : x.1 ∉ compSet G D c := fun hxB ↦
    Set.disjoint_left.mp (compSet_disjoint_residualBoundary G D c) hxB x.2
  simp only [hxNotB, not_false_eq_true, true_and]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, hxy.symm⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx.symm⟩⟩

/-- There are no blue--blue edges in `D*` (`\label{def.stem}`, bullet 3). -/
theorem stemGraph_not_adj_blue_blue (G : SimpleGraph V) (D : Set V)
    (c₁ c₂ : CompIdx G D) :
    ¬ (stemGraph G D).Adj (stemBlueEmb G D c₁) (stemBlueEmb G D c₂) := by
  rw [stemGraph_adj_iff]
  rintro ⟨hne, u, v, huv, hu, hv⟩
  rw [stemProj_eq_stemBlueEmb_iff] at hu hv
  rcases mem_compSet_iff.mp hu with ⟨huNR, hcu⟩
  rcases mem_compSet_iff.mp hv with ⟨hvNR, hcv⟩
  have hadj : (G.induce (nonResidualSet G D)).Adj ⟨u.1, huNR⟩ ⟨v.1, hvNR⟩ := huv
  have hc : c₁ = c₂ := hcu.symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans hcv)
  exact hne (congrArg (stemBlueEmb G D) hc)

/-- The blue vertices of `D*` form an independent set. -/
theorem stemGraph_isIndepSet_blue (G : SimpleGraph V) (D : Set V) :
    (stemGraph G D).IsIndepSet (stemBlue G D) := by
  intro w₁ hw₁ w₂ hw₂ _ hadj
  rw [← range_stemBlueEmb_eq_stemBlue] at hw₁ hw₂
  rcases hw₁ with ⟨c₁, rfl⟩
  rcases hw₂ with ⟨c₂, rfl⟩
  exact stemGraph_not_adj_blue_blue G D c₁ c₂ hadj

/-- Every equivalence class of `stemSetoid G D` induces a connected subgraph of `G.induce D`. -/
theorem isConnectedSetoid_stemSetoid {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (G.induce D).IsConnectedSetoid (stemSetoid G D) := by
  rw [isConnectedSetoid_iff]
  intro v
  by_cases hvR : v.1 ∈ residualBoundary G D
  · have hset : {x : D | (stemSetoid G D).r x v} = {v} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, stemSetoid_rel_iff]
      exact ⟨fun h ↦ h.elim id (fun ⟨_, hvNR, _⟩ ↦ absurd hvR (mem_nonResidualSet_iff.mp hvNR).2),
        fun h ↦ Or.inl h⟩
    have _ : Nonempty {x : D | (stemSetoid G D).r x v} := ⟨⟨v, Or.inl rfl⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : a.1 = v := by
      have : a.1 ∈ ({v} : Set D) := hset ▸ a.2
      exact this
    have hb : b.1 = v := by
      have : b.1 ∈ ({v} : Set D) := hset ▸ b.2
      exact this
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact Reachable.refl _
  · have hvNR : v.1 ∈ nonResidualSet G D := mem_nonResidualSet_iff.mpr ⟨v.2, hvR⟩
    let c : CompIdx G D := (G.induce (nonResidualSet G D)).connectedComponentMk ⟨v.1, hvNR⟩
    have hB : IsDomain G (compSet G D c) := compSet_isDomain hD c
    have hmem : ∀ x : D, (stemSetoid G D).r x v ↔ x.1 ∈ compSet G D c := by
      intro x
      rw [← Quotient.eq, ← stemProj_def, ← stemBlueEmb_mk G D ⟨v.1, hvNR⟩]
      exact stemProj_eq_stemBlueEmb_iff
    let e : (G.induce D).induce {x : D | (stemSetoid G D).r x v} ≃g G.induce (compSet G D c) :=
      { toEquiv :=
          { toFun := fun a ↦ ⟨a.1.1, (hmem a.1).mp a.2⟩
            invFun := fun a ↦ ⟨⟨a.1, compSet_subset G D c a.2⟩, (hmem _).mpr a.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mpr hB.connected

/-- The stem `D*` of any domain `D` is connected. -/
theorem stemGraph_connected {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    (stemGraph G D).Connected := by
  have _ : Nonempty (stemVertex G D) := Nonempty.map (stemProj G D) hD.connected.nonempty
  refine ⟨fun w₁ w₂ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := stemProj_surjective G D w₁
  obtain ⟨v, rfl⟩ := stemProj_surjective G D w₂
  obtain ⟨p⟩ := hD.connected u v
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b z hab _ ih =>
    by_cases hEq : stemProj G D a = stemProj G D b
    · rwa [hEq]
    · exact (stemGraph_adj_iff.mpr ⟨hEq, a, b, hab, rfl, rfl⟩).reachable.trans ih

/-- **Proposition (`\label{prop.stemproperties}` (i), `RegularTrees.tex:1300`)**:
The stem `D*` of any domain `D` in a tree `T` is a finite tree. -/
theorem stemGraph_isTree {T : SimpleGraph V} (hT : T.IsTree) {D : Set V} (hD : IsDomain T D) :
    (stemGraph T D).IsTree := by
  classical
  have _ : Finite D := hD.finite.to_subtype
  let _ : Fintype D := hD.finite.fintype
  have _ : Finite (stemVertex T D) := Quotient.finite _
  let _ : Fintype (stemVertex T D) := Fintype.ofFinite _
  have hconn : (stemGraph T D).Connected := stemGraph_connected hD
  have hcs : (T.induce D).IsConnectedSetoid (stemSetoid T D) := isConnectedSetoid_stemSetoid hD
  have hmodel := hcs.isMinorModel_preimage
  have hbound :
      (stemGraph T D).edgeSet.ncard +
        ∑ w : stemVertex T D,
          ((Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard - 1) ≤
      (T.induce D).edgeSet.ncard := hmodel.ncard_edgeSet_add_sum_branch_excess_le
  have hfib_pos : ∀ w : stemVertex T D,
      1 ≤ (Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard := by
    intro w
    obtain ⟨x, hx⟩ := stemProj_surjective T D w
    have hx' : x ∈ Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D)) := hx
    have hne : (Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).Nonempty :=
      ⟨x, hx'⟩
    exact hne.ncard_pos (Set.toFinite _)
  have hsum_fib :
      ∑ w : stemVertex T D,
          (Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard =
        Fintype.card D := by
    have hcard_eq :
        ∀ w : stemVertex T D,
          (Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard =
            (Finset.univ.filter fun x : D ↦ Quotient.mk (stemSetoid T D) x = w).card := by
      intro w
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    simp_rw [hcard_eq]
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (stemSetoid T D)) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) |>.symm
  have hsum_excess :
      ∑ w : stemVertex T D,
          ((Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard - 1) +
        Fintype.card (stemVertex T D) = Fintype.card D := by
    rw [← hsum_fib]
    calc
      ∑ w : stemVertex T D,
          ((Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard - 1) +
        Fintype.card (stemVertex T D)
          = ∑ w : stemVertex T D,
              (((Quotient.mk (stemSetoid T D) ⁻¹'
                ({w} : Set (stemVertex T D))).ncard - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ w : stemVertex T D,
            (Quotient.mk (stemSetoid T D) ⁻¹' ({w} : Set (stemVertex T D))).ncard := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have h1 := hfib_pos w
          omega
  have htreeD : (T.induce D).edgeSet.ncard + 1 = Fintype.card D := by
    have hcard := (isTree_iff_connected_and_card.mp (hD.isTree hT)).2
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
  have hle : (stemGraph T D).edgeSet.ncard + 1 ≤ Fintype.card (stemVertex T D) := by omega
  obtain ⟨S, hSle, hStree⟩ := hconn.exists_isTree_le
  have hge : Fintype.card (stemVertex T D) ≤ (stemGraph T D).edgeSet.ncard + 1 := by
    have hScard : S.edgeSet.ncard + 1 = Fintype.card (stemVertex T D) := by
      have hcard := (isTree_iff_connected_and_card.mp hStree).2
      rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
    have hsub : S.edgeSet ⊆ (stemGraph T D).edgeSet := SimpleGraph.edgeSet_mono hSle
    have hle' := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  omega

/-- Neighbor-set cardinality of a red vertex in `D*`: `|N_{D*}(x)| = deg_D(x)`. -/
theorem stemGraph_ncard_neighborSet_red {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hD : IsDomain T D) {x : V} (hx : x ∈ residualBoundary T D) :
    ((stemGraph T D).neighborSet (stemRedEmb T D ⟨x, hx⟩)).ncard = degIn T D x := by
  let f : ↑(T.neighborSet x ∩ D) → (stemGraph T D).neighborSet (stemRedEmb T D ⟨x, hx⟩) :=
    fun u ↦ ⟨stemProj T D ⟨u.1, u.2.2⟩,
      stemGraph_adj_iff.mpr
        ⟨fun heq ↦ T.ne_of_adj u.2.1 (stemProj_eq_stemRedEmb_iff.mp heq.symm).symm,
          ⟨x, residualBoundary_subset T D hx⟩, ⟨u.1, u.2.2⟩, u.2.1, rfl, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u₁ u₂ heq
      have hproj : stemProj T D ⟨u₁.1, u₁.2.2⟩ = stemProj T D ⟨u₂.1, u₂.2.2⟩ :=
        congrArg Subtype.val heq
      rcases stemProj_eq_iff.mp hproj with hsub | ⟨hu₁NR, hu₂NR, hr⟩
      · exact Subtype.ext (congrArg (Subtype.val : D → V) hsub)
      · let c : CompIdx T D :=
          (T.induce (nonResidualSet T D)).connectedComponentMk ⟨u₁.1, hu₁NR⟩
        have hu₁B : u₁.1 ∈ compSet T D c := ⟨hu₁NR, rfl⟩
        have hu₂B : u₂.1 ∈ compSet T D c := ⟨hu₂NR, ConnectedComponent.eq.mpr hr.symm⟩
        have hxNotB : x ∉ compSet T D c := fun hxB ↦
          Set.disjoint_left.mp (compSet_disjoint_residualBoundary T D c) hxB hx
        have hxOut : x ∈ T.outerBoundary (compSet T D c) :=
          mem_outerBoundary_iff.mpr ⟨hxNotB, u₁.1, hu₁B, u₁.2.1.symm⟩
        obtain ⟨y, _, huniq⟩ := outerBoundary_existsUnique_adj hT (compSet_isDomain hD c) hxOut
        exact Subtype.ext ((huniq u₁.1 ⟨hu₁B, u₁.2.1⟩).trans (huniq u₂.1 ⟨hu₂B, u₂.2.1⟩).symm)
    · rintro ⟨w, hw⟩
      obtain ⟨_, a, b, hab, ha, rfl⟩ := stemGraph_adj_iff.mp hw
      have hax : a.1 = x := stemProj_eq_stemRedEmb_iff.mp ha
      exact ⟨⟨b.1, hax ▸ hab, b.2⟩, Subtype.ext rfl⟩
  rw [degIn_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij).symm

/-- **Proposition (`\label{prop.stemproperties}` (ii), `RegularTrees.tex:1301-1304`)**:
For every red vertex `x ∈ R(D)` of the stem `D*` of a domain `D` in a locally finite `d`-regular
tree `T`, `2 ≤ deg_{D*}(x) = deg_D(x) ≤ d - 1`. -/
theorem stemGraph_degree_red {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d)
    {D : Set V} (hD : IsDomain T D) {x : V} (hx : x ∈ residualBoundary T D)
    [Fintype ((stemGraph T D).neighborSet (stemRedEmb T D ⟨x, hx⟩))] :
    2 ≤ (stemGraph T D).degree (stemRedEmb T D ⟨x, hx⟩) ∧
      (stemGraph T D).degree (stemRedEmb T D ⟨x, hx⟩) = degIn T D x ∧
      (stemGraph T D).degree (stemRedEmb T D ⟨x, hx⟩) ≤ d - 1 := by
  have hdeg : (stemGraph T D).degree (stemRedEmb T D ⟨x, hx⟩) = degIn T D x := by
    rw [← ncard_neighborSet]
    exact stemGraph_ncard_neighborSet_red hT hD hx
  have h2 : 2 ≤ degIn T D x := (mem_residualBoundary_iff.mp hx).2
  have hlt : degIn T D x < d :=
    degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg
      (residualBoundary_subset_innerBoundary T D hx)
  exact ⟨by omega, hdeg, by omega⟩

/-- Neighbor-set cardinality of a blue vertex `b_c` in `D*`:
`|N_{D*}(b_c)| = |R(D) ∩ ∂' B_c|`. -/
theorem stemGraph_ncard_neighborSet_blue (G : SimpleGraph V) (D : Set V) (c : CompIdx G D) :
    ((stemGraph G D).neighborSet (stemBlueEmb G D c)).ncard =
      (residualBoundary G D ∩ G.outerBoundary (compSet G D c)).ncard := by
  let f : ↑(residualBoundary G D ∩ G.outerBoundary (compSet G D c)) →
      (stemGraph G D).neighborSet (stemBlueEmb G D c) :=
    fun x ↦ ⟨stemRedEmb G D ⟨x.1, x.2.1⟩,
      ((stemGraph_adj_red_blue_iff_mem_outerBoundary ⟨x.1, x.2.1⟩ c).mpr x.2.2).symm⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ heq
      have hred : stemRedEmb G D ⟨x₁.1, x₁.2.1⟩ = stemRedEmb G D ⟨x₂.1, x₂.2.1⟩ :=
        congrArg Subtype.val heq
      exact Subtype.ext
        (congrArg (Subtype.val : residualBoundary G D → V) (stemRedEmb_injective G D hred))
    · rintro ⟨w, hw⟩
      have hwNotB : w ∉ stemBlue G D := fun hwB ↦
        stemGraph_isIndepSet_blue G D (stemBlueEmb_mem_stemBlue G D c) hwB
          ((stemGraph G D).ne_of_adj hw) hw
      have hwR : w ∈ stemRed G D := by
        have hu : w ∈ stemRed G D ∪ stemBlue G D :=
          (stemRed_union_stemBlue G D).symm ▸ Set.mem_univ w
        exact hu.resolve_right hwNotB
      rw [← range_stemRedEmb_eq_stemRed] at hwR
      rcases hwR with ⟨x, rfl⟩
      have hxOut : x.1 ∈ G.outerBoundary (compSet G D c) :=
        (stemGraph_adj_red_blue_iff_mem_outerBoundary x c).mp hw.symm
      exact ⟨⟨x.1, x.2, hxOut⟩, Subtype.ext rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij).symm

/-- **Proposition (`\label{prop.stemproperties}` (iii), `RegularTrees.tex:1305-1309`)**:
For each contracted component vertex `b_c` of `D*`, `deg_{D*}(b_c) = |R(D) ∩ ∂' B_c|`. -/
theorem stemGraph_degree_blue (G : SimpleGraph V) (D : Set V) (c : CompIdx G D)
    [Fintype ((stemGraph G D).neighborSet (stemBlueEmb G D c))] :
    (stemGraph G D).degree (stemBlueEmb G D c) =
      (residualBoundary G D ∩ G.outerBoundary (compSet G D c)).ncard := by
  rw [← ncard_neighborSet]
  exact stemGraph_ncard_neighborSet_blue G D c

end DomainStem

/-! ### 3. Bridge to Abstract Stem Diagrams and Remark `\label{rem.boundontaum}` -/

section StemBridge

variable {V : Type*}

/-- The stem `D*` of any domain `D` (`|D| ≥ 2`) in a locally finite `d`-regular tree (`2 ≤ d`),
equipped with its red/blue partition, is an abstract stem diagram (`IsStemDiagram`). -/
theorem stemGraph_isStemDiagram {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    IsStemDiagram (stemGraph T D) (stemRed T D) (stemBlue T D) := by
  have _ : Finite D := hD.finite.to_subtype
  have hfin : Finite (stemVertex T D) := Quotient.finite _
  have hleaf : ∀ w, (stemGraph T D).IsLeaf w → w ∈ stemBlue T D := by
    intro w hw
    by_contra hwNotB
    have hu : w ∈ stemRed T D ∪ stemBlue T D :=
      (stemRed_union_stemBlue T D).symm ▸ Set.mem_univ w
    have hwR : w ∈ stemRed T D := hu.resolve_right hwNotB
    rw [← range_stemRedEmb_eq_stemRed] at hwR
    rcases hwR with ⟨x, rfl⟩
    have h2deg : 2 ≤ ((stemGraph T D).neighborSet (stemRedEmb T D x)).ncard := by
      rw [stemGraph_ncard_neighborSet_red hT hD x.2]
      exact (mem_residualBoundary_iff.mp x.2).2
    have h1deg : ((stemGraph T D).neighborSet (stemRedEmb T D x)).ncard = 1 := by
      classical
      let _ : Fintype (stemVertex T D) := Fintype.ofFinite _
      rw [ncard_neighborSet]
      exact isLeaf_iff_degree_eq_one.mp hw
    omega
  have hBne : (stemBlue T D).Nonempty := by
    have hL2 : 2 ≤ (leafBoundary T D).ncard := two_le_ncard_leafBoundary hT hreg hd hD h2
    have hLne : (leafBoundary T D).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, hxL⟩ := hLne
    have hxNR : x ∈ nonResidualSet T D :=
      mem_nonResidualSet_iff.mpr
        ⟨leafBoundary_subset T D hxL,
          Set.disjoint_left.mp (disjoint_leafBoundary_residualBoundary T D) hxL⟩
    exact ⟨stemProj T D ⟨x, nonResidualSet_subset T D hxNR⟩,
      ⟨x, nonResidualSet_subset T D hxNR⟩, hxNR, rfl⟩
  exact (isStemDiagram_iff).mpr
    ⟨hfin, stemRed_union_stemBlue T D, disjoint_stemRed_stemBlue T D, stemGraph_isTree hT hD,
      stemGraph_isIndepSet_blue T D, hleaf, hBne⟩

/-- Every non-full domain `D` (`|D| ≥ 2`, `R(D)` nonempty) has at least `2` full components
(`RegularTrees.tex:1188`). -/
theorem two_le_card_compIdx {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard)
    (hR : (residualBoundary T D).Nonempty) :
    2 ≤ Nat.card (CompIdx T D) := by
  have hstem := stemGraph_isStemDiagram hT hreg hd hD h2
  obtain ⟨x, hxR⟩ := hR
  have hRne : (stemRed T D).Nonempty :=
    ⟨stemRedEmb T D ⟨x, hxR⟩, stemRedEmb_mem_stemRed T D ⟨x, hxR⟩⟩
  have h2B := hstem.two_le_ncard_blue hRne
  rwa [ncard_stemBlue_eq] at h2B

/-- The branching excess `τ*(D*)` of the stem diagram equals the boundary branching excess `τ(D)`
of the domain (`RegularTrees.tex:1524`). -/
theorem tauStar_stemGraph_eq_tau {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    tauStar (stemGraph T D) (stemRed T D) = tau T D := by
  classical
  have _ : Finite D := hD.finite.to_subtype
  have _ : Finite (stemVertex T D) := Quotient.finite _
  have hRfin : (stemRed T D).Finite := Set.toFinite _
  rw [tauStar_eq_sum_ncard (stemGraph T D) hRfin, tau_eq_sum_residualBoundaryFinset hD h2]
  let g : {x // x ∈ residualBoundaryFinset T hD} → stemVertex T D :=
    fun x ↦ stemRedEmb T D ⟨x.1, (mem_residualBoundaryFinset hD).mp x.2⟩
  have hg_inj : Set.InjOn g (residualBoundaryFinset T hD).attach := by
    intro x _ y _ hxy
    have hval := congrArg (Subtype.val : residualBoundary T D → V) (stemRedEmb_injective T D hxy)
    exact Subtype.ext hval
  have hmap : hRfin.toFinset = (residualBoundaryFinset T hD).attach.image g := by
    ext w
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, mem_residualBoundaryFinset, g]
    rw [← range_stemRedEmb_eq_stemRed]
    simp only [Set.mem_range, Subtype.exists]
  rw [hmap, Finset.sum_image hg_inj]
  calc
    ∑ x ∈ (residualBoundaryFinset T hD).attach,
        (((stemGraph T D).neighborSet (g x)).ncard - 1)
      = ∑ x ∈ (residualBoundaryFinset T hD).attach, (degIn T D x.1 - 1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [stemGraph_ncard_neighborSet_red hT hD ((mem_residualBoundaryFinset hD).mp x.2)]
    _ = ∑ x ∈ residualBoundaryFinset T hD, (degIn T D x - 1) :=
        Finset.sum_attach (residualBoundaryFinset T hD) (fun x ↦ degIn T D x - 1)

/-- **Remark (`\label{rem.boundontaum}`, `RegularTrees.tex:1524`)**:
For any non-full domain `D` (`|D| ≥ 2`, `R(D)` nonempty) in a locally finite `d`-regular tree
(`2 ≤ d`), `τ(D) ≤ |V(D*)| - 2`. -/
theorem tau_le_card_stem_sub_two {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard)
    (hR : (residualBoundary T D).Nonempty) :
    tau T D ≤ Nat.card (stemVertex T D) - 2 := by
  have hstem := stemGraph_isStemDiagram hT hreg hd hD h2
  have _ : Finite (stemVertex T D) := hstem.finite
  obtain ⟨x, hxR⟩ := hR
  have hRne : (stemRed T D).Nonempty :=
    ⟨stemRedEmb T D ⟨x, hxR⟩, stemRedEmb_mem_stemRed T D ⟨x, hxR⟩⟩
  have hle := (cor_stem_bounds hstem hRne).2.2.2.1
  rwa [tauStar_stemGraph_eq_tau hT hD h2] at hle

/-- **Remark (`\label{rem.boundontaum}`, `RegularTrees.tex:1529`)**:
For any domain `D` (`|D| ≥ 2`) in a locally finite `d`-regular tree (`2 ≤ d`), the number `m` of
full components of `D` satisfies `m ≤ τ(D) + 1`. -/
theorem ncard_fullComp_le_tau_add_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    Nat.card (CompIdx T D) ≤ tau T D + 1 := by
  have hstem := stemGraph_isStemDiagram hT hreg hd hD h2
  have hgc := lem_graphcount hstem
  rw [ncard_stemBlue_eq, tauStar_stemGraph_eq_tau hT hD h2] at hgc
  omega

/-- **Remark (`\label{rem.boundontaum}`, `RegularTrees.tex:1531`)**:
If `D` (`|D| ≥ 2`) is an optimal domain in a locally finite `d`-regular tree (`2 ≤ d`), then the
number of full components of `D` satisfies `m ≤ d - 1`. -/
theorem ncard_fullComp_le_of_isOptimalDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hopt : IsOptimalDomain T D) (h2 : 2 ≤ D.ncard) :
    Nat.card (CompIdx T D) ≤ d - 1 := by
  have h1 := ncard_fullComp_le_tau_add_one hT hreg hd hopt.isDomain h2
  have h2' := (isOptimalDomain_iff_tau_le hT hreg hd hopt.isDomain h2).mp hopt
  omega

end StemBridge

end Papers.arxiv_2604_18769
