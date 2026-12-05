module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Rinaldo, Francesco Romeo,
   "Diagonal F-threshold of binomial edge ideals", arXiv:2608.28083,
   https://arxiv.org/abs/2608.28083. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28083/README.md.
-/

public import Papers.arxiv_2608_28083.IndepAndMatching

/-!
# CI-Matchings, Clique Matchings, and General Bounds on $c_G(\mathfrak{m})$

Formalization of `Bounds.tex` (`\label{sec:bounds}`, lines 1–73):
- Clique matchings `IsCliqueMatching`, `cliqueMatchingVerts`, `cliqueMatchingSize`,
  `cliqueMatchingNumber` ($b(G)$), `cliqueMatchingNumber_sum`, and
  `cliqueMatchingNumber_induce_sdiff_whisker`.
- `$CI$-matchings` `CIMatching` (`\label{def:CI}`), `disjoint_A_cliqueMatchingVerts`, `aVal`,
  `bVal`, `verts`, `empty`, `ofIndepSet`, `ofCliqueMatching`.
- General lower and upper bounds (`\label{pro:lowupbound}`, `\label{eq:ci-bound}`):
  `two_mul_aVal_add_bVal_mul_pred_le_diagNu`, `two_mul_aVal_add_bVal_le_diagFThreshold`,
  `diagNu_le_two_mul_card_sub_bVal`, `diagFThreshold_le_two_mul_card_sub_bVal`, and the remarks
  at `Bounds.tex:33–39` (`max_card_two_mul_aVal_add_bVal_le_diagFThreshold`,
  `max_two_mul_aVal_add_bVal_le_diagFThreshold_le_two_mul_card_sub_max`).
- Maximality, equivalence, and reducedness predicates (`Bounds.tex:41–73`):
  `CIMatching.IsLMaximal`, `CIMatching.IsRMaximal`, `CIMatching.Equiv`, and
  `CIMatching.IsReduced`. (Their further theory, examples, and verified discrepancies are
  developed in `Papers.arxiv_2608_28083.CIMatchingMaximality`.)
-/

public section

namespace Papers.arxiv_2608_28083

/-! ### 1. Clique Matchings and the Clique Matching Number `b(G)` -/

section CliqueMatchings

/-- A *clique matching* of `G` is a finite collection `B` of pairwise disjoint cliques of
cardinality at least `2`. -/
@[expose] def IsCliqueMatching {V : Type*} (G : SimpleGraph V) (B : Finset (Finset V)) : Prop :=
  (∀ C ∈ B, G.IsClique (C : Set V) ∧ 2 ≤ C.card) ∧ (B : Set (Finset V)).Pairwise Disjoint

/-- Characterization of `IsCliqueMatching G B`. -/
@[simp, grind =]
theorem isCliqueMatching_iff {V : Type*} {G : SimpleGraph V} {B : Finset (Finset V)} :
    IsCliqueMatching G B ↔
      (∀ C ∈ B, G.IsClique (C : Set V) ∧ 2 ≤ C.card) ∧ (B : Set (Finset V)).Pairwise Disjoint :=
  Iff.rfl

theorem IsCliqueMatching.isClique {V : Type*} {G : SimpleGraph V} {B : Finset (Finset V)}
    (hB : IsCliqueMatching G B) {C : Finset V} (hC : C ∈ B) : G.IsClique (C : Set V) :=
  (hB.1 C hC).1

theorem IsCliqueMatching.two_le_card {V : Type*} {G : SimpleGraph V} {B : Finset (Finset V)}
    (hB : IsCliqueMatching G B) {C : Finset V} (hC : C ∈ B) : 2 ≤ C.card :=
  (hB.1 C hC).2

theorem isCliqueMatching_empty {V : Type*} (G : SimpleGraph V) :
    IsCliqueMatching G (∅ : Finset (Finset V)) := by simp [isCliqueMatching_iff]

theorem IsCliqueMatching.subset {V : Type*} {G : SimpleGraph V} {B₁ B₂ : Finset (Finset V)}
    (hB₂ : IsCliqueMatching G B₂) (hsub : B₁ ⊆ B₂) : IsCliqueMatching G B₁ :=
  ⟨fun C hC ↦ hB₂.1 C (hsub hC), hB₂.2.mono hsub⟩

theorem IsCliqueMatching.mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) : IsCliqueMatching H B :=
  ⟨fun _ hC ↦ ⟨(hB.isClique hC).mono hGH, hB.two_le_card hC⟩, hB.2⟩

theorem IsCliqueMatching.erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) (C : Finset V) :
    IsCliqueMatching G (B.erase C) := hB.subset (Finset.erase_subset C B)

/-- The union of vertices covered by a collection of cliques `B`. -/
@[expose] noncomputable def cliqueMatchingVerts {V : Type*} (B : Finset (Finset V)) : Finset V :=
  @Finset.biUnion _ _ (Classical.decEq V) B id

@[simp, grind =]
theorem mem_cliqueMatchingVerts {V : Type*} {B : Finset (Finset V)} {v : V} :
    v ∈ cliqueMatchingVerts B ↔ ∃ C ∈ B, v ∈ C := by
  let _ := Classical.decEq V
  change v ∈ B.biUnion id ↔ _; simp

@[simp, grind =]
theorem cliqueMatchingVerts_empty {V : Type*} :
    cliqueMatchingVerts (∅ : Finset (Finset V)) = ∅ := by ext v; simp

theorem cliqueMatchingVerts_insert {V : Type*} [DecidableEq V] (C : Finset V)
    (B : Finset (Finset V)) :
    cliqueMatchingVerts (insert C B) = C ∪ cliqueMatchingVerts B := by ext v; simp

theorem cliqueMatchingVerts_mono {V : Type*} {B₁ B₂ : Finset (Finset V)} (hsub : B₁ ⊆ B₂) :
    cliqueMatchingVerts B₁ ⊆ cliqueMatchingVerts B₂ := fun _ hv ↦ by
  obtain ⟨C, hC, hvC⟩ := mem_cliqueMatchingVerts.mp hv
  exact mem_cliqueMatchingVerts.mpr ⟨C, hsub hC, hvC⟩

/-- Inserting a clique `C` disjoint from `cliqueMatchingVerts B` preserves `IsCliqueMatching`. -/
theorem IsCliqueMatching.insert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) {C : Finset V}
    (hC : G.IsClique (C : Set V)) (hcard : 2 ≤ C.card)
    (hdisj : Disjoint C (cliqueMatchingVerts B)) : IsCliqueMatching G (insert C B) := by
  refine ⟨fun C' hC' ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
  · rcases Finset.mem_insert.mp hC' with rfl | hC'; exacts [⟨hC, hcard⟩, hB.1 C' hC']
  · rcases Finset.mem_insert.mp hC₁ with rfl | h₁ <;>
      rcases Finset.mem_insert.mp hC₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Finset.disjoint_left.mp hdisj hv₁ (mem_cliqueMatchingVerts.mpr ⟨C₂, h₂, hv₂⟩)
    · exact (Finset.disjoint_left.mpr fun v hv₂ hv₁ ↦
        Finset.disjoint_left.mp hdisj hv₂ (mem_cliqueMatchingVerts.mpr ⟨C₁, h₁, hv₁⟩)).symm
    · exact hB.2 h₁ h₂ hne

theorem mem_cliqueMatchingVerts_unique {V : Type*} {B : Finset (Finset V)}
    (hdisj : (B : Set (Finset V)).Pairwise Disjoint) {v : V} {C₁ C₂ : Finset V}
    (hC₁ : C₁ ∈ B) (hv₁ : v ∈ C₁) (hC₂ : C₂ ∈ B) (hv₂ : v ∈ C₂) : C₁ = C₂ := by
  by_contra hne; exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) hv₁ hv₂

theorem IsCliqueMatching.exists_adj_of_mem_cliqueMatchingVerts {V : Type*} {G : SimpleGraph V}
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) {v : V}
    (hv : v ∈ cliqueMatchingVerts B) : ∃ w ∈ cliqueMatchingVerts B, G.Adj v w := by
  obtain ⟨C, hC, hvC⟩ := mem_cliqueMatchingVerts.mp hv
  obtain ⟨w, hwC, hwv⟩ :=
    Finset.exists_mem_ne (lt_of_lt_of_le (by decide) (hB.two_le_card hC)) v
  exact ⟨w, mem_cliqueMatchingVerts.mpr ⟨C, hC, hwC⟩, (hB.isClique hC) hvC hwC hwv.symm⟩

/-- Number of vertices covered by a collection of cliques `B`. -/
@[expose] noncomputable def cliqueMatchingSize {V : Type*} (B : Finset (Finset V)) : ℕ :=
  (cliqueMatchingVerts B).card

@[simp, grind =]
theorem cliqueMatchingSize_empty {V : Type*} :
    cliqueMatchingSize (∅ : Finset (Finset V)) = 0 := by simp [cliqueMatchingSize]

theorem cliqueMatchingSize_le_card {V : Type*} [Fintype V] (B : Finset (Finset V)) :
    cliqueMatchingSize B ≤ Fintype.card V := Finset.card_le_univ _

theorem cliqueMatchingSize_eq_sum {V : Type*} {B : Finset (Finset V)}
    (hdisj : (B : Set (Finset V)).Pairwise Disjoint) :
    cliqueMatchingSize B = ∑ C ∈ B, C.card := by
  let _ := Classical.decEq V
  have hbi : cliqueMatchingVerts B = B.biUnion id := by ext v; simp
  rw [cliqueMatchingSize, hbi]
  exact Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne ↦ hdisj hC₁ hC₂ hne)

theorem cliqueMatchingSize_insert {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {C : Finset V} (hdisj : Disjoint C (cliqueMatchingVerts B)) :
    cliqueMatchingSize (insert C B) = C.card + cliqueMatchingSize B := by
  rw [cliqueMatchingSize, cliqueMatchingVerts_insert, Finset.card_union_of_disjoint hdisj,
    cliqueMatchingSize]

theorem cliqueMatchingSize_erase {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (hdisj : (B : Set (Finset V)).Pairwise Disjoint) {C : Finset V} (hC : C ∈ B) :
    cliqueMatchingSize (B.erase C) + C.card = cliqueMatchingSize B := by
  rw [cliqueMatchingSize_eq_sum (hdisj.mono (Finset.erase_subset C B)),
    cliqueMatchingSize_eq_sum hdisj, Finset.sum_erase_add _ _ hC]

/-- Map a clique matching along an injective graph homomorphism `f : G →g H`. -/
theorem IsCliqueMatching.map {V W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {B : Finset (Finset V)}
    (hB : IsCliqueMatching G B) : IsCliqueMatching H (B.image (Finset.map ⟨f, hf⟩)) := by
  refine ⟨fun C' hC' ↦ ?_, fun C₁' hC₁' C₂' hC₂' hne ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    refine ⟨fun x hx y hy hxy ↦ ?_, by simpa using hB.two_le_card hC⟩
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact f.map_rel ((hB.isClique hC) hu hv (fun huv ↦ hxy (congrArg f huv)))
  · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hC₁'
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hC₂'
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp hw₂
    have heq : u = v := hf huv.symm; subst heq
    exact Finset.disjoint_left.mp (hB.2 hC₁ hC₂ (fun h ↦ hne (congrArg _ h))) hu hv

theorem cliqueMatchingSize_image_map {V W : Type*} [DecidableEq W] {f : V ↪ W}
    {B : Finset (Finset V)} (hdisj : (B : Set (Finset V)).Pairwise Disjoint) :
    cliqueMatchingSize (B.image (Finset.map f)) = cliqueMatchingSize B := by
  have hdisj' :
      ((B.image (Finset.map f) : Finset (Finset W)) : Set (Finset W)).Pairwise Disjoint := by
    intro C₁' hC₁' C₂' hC₂' hne
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hC₁'
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hC₂'
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp hw₂
    have heq : u = v := f.injective huv.symm; subst heq
    exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ (fun h ↦ hne (congrArg _ h))) hu hv
  rw [cliqueMatchingSize_eq_sum hdisj', cliqueMatchingSize_eq_sum hdisj,
    Finset.sum_image (fun _ _ _ _ heq ↦ Finset.map_injective f heq)]
  exact Finset.sum_congr rfl fun C _ ↦ Finset.card_map f

/-- The clique matching number $b(G) = \max \{|V(B)| : B \text{ clique matching of } G\}$. -/
@[expose] noncomputable def cliqueMatchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset (Finset V), IsCliqueMatching G B ∧ cliqueMatchingSize B = m}

theorem cliqueMatchingNumberSet_nonempty {V : Type*} (G : SimpleGraph V) :
    {m : ℕ | ∃ B : Finset (Finset V), IsCliqueMatching G B ∧ cliqueMatchingSize B = m}.Nonempty :=
  ⟨0, ∅, isCliqueMatching_empty G, cliqueMatchingSize_empty⟩

theorem cliqueMatchingNumberSet_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove
      {m : ℕ | ∃ B : Finset (Finset V), IsCliqueMatching G B ∧ cliqueMatchingSize B = m} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨B, _, hB⟩ ↦ hB ▸ cliqueMatchingSize_le_card B⟩

theorem cliqueMatchingSize_le_cliqueMatchingNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) :
    cliqueMatchingSize B ≤ cliqueMatchingNumber G :=
  le_csSup (cliqueMatchingNumberSet_bddAbove G) ⟨B, hB, rfl⟩

/-- Attainment of `cliqueMatchingNumber G` by a clique matching `B`. -/
theorem exists_isCliqueMatching_cliqueMatchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ B : Finset (Finset V), IsCliqueMatching G B ∧ cliqueMatchingSize B = cliqueMatchingNumber G :=
  Nat.sSup_mem (cliqueMatchingNumberSet_nonempty G) (cliqueMatchingNumberSet_bddAbove G)

theorem cliqueMatchingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cliqueMatchingNumber G ≤ Fintype.card V := by
  obtain ⟨B, _, hB⟩ := exists_isCliqueMatching_cliqueMatchingNumber G
  exact hB ▸ cliqueMatchingSize_le_card B

/-- Any matching `M : G.Subgraph` yields `2 * M.edgeSet.ncard ≤ cliqueMatchingNumber G`. -/
theorem two_mul_edgeSet_ncard_le_cliqueMatchingNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard ≤ cliqueMatchingNumber G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : Sym2 V → Finset V := Sym2.toFinset
  let B : Finset (Finset V) := M.edgeSet.toFinset.image f
  have hfp : ∀ u v : V, f s(u, v) = {u, v} := fun u v ↦ by ext z; simp [f, Sym2.mem_iff]
  have hB : IsCliqueMatching G B := by
    refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hC
      rw [Set.mem_toFinset] at he; rcases e with ⟨u, v⟩
      have hadj : G.Adj u v := M.adj_sub he
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [hfp, Finset.card_pair hadj.ne]⟩
      simp only [hfp, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), hadj, hadj.symm, False.elim (hxy rfl)]
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hC₂
      rw [Set.mem_toFinset] at he₁ he₂
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      rw [Sym2.mem_toFinset] at hw₁ hw₂
      have hex : ∀ e ∈ M.edgeSet, w ∈ e → ∃ z, M.Adj w z ∧ e = s(w, z) := fun e he hw ↦ by
        rcases e with ⟨a, b⟩; rcases Sym2.mem_iff.mp hw with rfl | rfl
        exacts [⟨b, he, rfl⟩, ⟨a, he.symm, Sym2.eq_swap⟩]
      obtain ⟨z₁, hz₁, rfl⟩ := hex e₁ he₁ hw₁; obtain ⟨z₂, hz₂, rfl⟩ := hex e₂ he₂ hw₂
      exact hne (congrArg (fun z ↦ f s(w, z)) (hM.eq_of_adj_left hz₁ hz₂))
  have hinj : ∀ e ∈ M.edgeSet.toFinset, ∀ e' ∈ M.edgeSet.toFinset, f e = f e' → e = e' :=
    fun e _ e' _ heq ↦ by
      rcases e with ⟨u, v⟩; rcases e' with ⟨u', v'⟩
      ext w; simpa [f] using Finset.ext_iff.mp heq w
  have hsum : cliqueMatchingSize B = 2 * M.edgeSet.ncard := by
    rw [cliqueMatchingSize_eq_sum hB.2, Finset.sum_image hinj]
    have hconst : ∀ e ∈ M.edgeSet.toFinset, (f e).card = 2 := fun e he ↦ by
      rcases e with ⟨u, v⟩; rw [Set.mem_toFinset] at he
      rw [hfp, Finset.card_pair (G.ne_of_adj (M.adj_sub he))]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      ← Set.ncard_eq_toFinset_card' M.edgeSet]
  exact hsum ▸ cliqueMatchingSize_le_cliqueMatchingNumber hB

/-- Lower bound `2 * matchingNum G ≤ cliqueMatchingNumber G`. -/
theorem two_mul_matchingNum_le_cliqueMatchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * matchingNum G ≤ cliqueMatchingNumber G := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, hcard, -⟩ := exists_isMatching_matchingNum G
  exact hcard ▸ two_mul_edgeSet_ncard_le_cliqueMatchingNumber hM

/-- Additivity of `cliqueMatchingNumber` across disjoint sums `G₁ ⊕g G₂`. -/
theorem cliqueMatchingNumber_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    cliqueMatchingNumber (G₁ ⊕g G₂) = cliqueMatchingNumber G₁ + cliqueMatchingNumber G₂ := by
  classical
  let f₁ : G₁ →g G₁ ⊕g G₂ := ⟨Sum.inl, fun h ↦ SimpleGraph.sum_adj_inl.mpr h⟩
  let f₂ : G₂ →g G₁ ⊕g G₂ := ⟨Sum.inr, fun h ↦ SimpleGraph.sum_adj_inr.mpr h⟩
  let e₁ : V₁ ↪ V₁ ⊕ V₂ := ⟨f₁, Sum.inl_injective⟩
  let e₂ : V₂ ↪ V₁ ⊕ V₂ := ⟨f₂, Sum.inr_injective⟩
  have hdisj_LR : ∀ (A₁ : Finset (Finset V₁)) (A₂ : Finset (Finset V₂)),
      (∀ C ∈ A₁, 2 ≤ C.card) →
      Disjoint (A₁.image (Finset.map e₁)) (A₂.image (Finset.map e₂)) := fun A₁ A₂ hA₁ ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨C₂, _, heq⟩ := Finset.mem_image.mp h2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hA₁ C₁ hC₁))
      obtain ⟨_, _, hv⟩ := Finset.mem_map.mp (heq ▸ Finset.mem_map.mpr ⟨u, hu, rfl⟩); cases hv
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber (G₁ ⊕g G₂)
    have hsplit : ∀ C ∈ B, (∃ C₁ : Finset V₁, C = C₁.map e₁) ∨
        (∃ C₂ : Finset V₂, C = C₂.map e₂) := fun C hC ↦ by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hB.two_le_card hC))
      rcases x₀ with u₀ | v₀
      · refine Or.inl ⟨C.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
        ext (u | v)
        · simp [e₁, f₁]
        · constructor
          · intro hv; cases (hB.isClique hC hx₀ hv (by simp))
          · intro hv; obtain ⟨a, _, h⟩ := Finset.mem_map.mp hv; cases h
      · refine Or.inr ⟨C.preimage Sum.inr Sum.inr_injective.injOn, ?_⟩
        ext (u | v)
        · constructor
          · intro hu; cases (hB.isClique hC hx₀ hu (by simp))
          · intro hu; obtain ⟨a, _, h⟩ := Finset.mem_map.mp hu; cases h
        · simp [e₂, f₂]
    let B₁ : Finset (Finset V₁) := B.preimage (Finset.map e₁) (Finset.map_injective e₁).injOn
    let B₂ : Finset (Finset V₂) := B.preimage (Finset.map e₂) (Finset.map_injective e₂).injOn
    have hB₁ : IsCliqueMatching G₁ B₁ :=
      ⟨fun C₁ hC₁ ↦ let hCB := Finset.mem_preimage.mp hC₁
        ⟨fun u hu v hv huv ↦ SimpleGraph.sum_adj_inl.mp ((hB.isClique hCB)
          (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
          (fun h ↦ huv (e₁.injective h))), by simpa using hB.two_le_card hCB⟩,
       fun C₁ h₁ C₁' h₁' hne ↦ Finset.disjoint_left.mpr fun u hu hu' ↦ Finset.disjoint_left.mp
        (hB.2 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₁')
          (fun h ↦ hne (Finset.map_injective e₁ h)))
        (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (Finset.mem_map.mpr ⟨u, hu', rfl⟩)⟩
    have hB₂ : IsCliqueMatching G₂ B₂ :=
      ⟨fun C₂ hC₂ ↦ let hCB := Finset.mem_preimage.mp hC₂
        ⟨fun u hu v hv huv ↦ SimpleGraph.sum_adj_inr.mp ((hB.isClique hCB)
          (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
          (fun h ↦ huv (e₂.injective h))), by simpa using hB.two_le_card hCB⟩,
       fun C₂ h₂ C₂' h₂' hne ↦ Finset.disjoint_left.mpr fun v hv hv' ↦ Finset.disjoint_left.mp
        (hB.2 (Finset.mem_preimage.mp h₂) (Finset.mem_preimage.mp h₂')
          (fun h ↦ hne (Finset.map_injective e₂ h)))
        (Finset.mem_map.mpr ⟨v, hv, rfl⟩) (Finset.mem_map.mpr ⟨v, hv', rfl⟩)⟩
    have hsub : B ⊆ B₁.image (Finset.map e₁) ∪ B₂.image (Finset.map e₂) := fun C hC ↦ by
      rcases hsplit C hC with ⟨C₁, rfl⟩ | ⟨C₂, rfl⟩
      exacts [Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C₁, Finset.mem_preimage.mpr hC, rfl⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C₂, Finset.mem_preimage.mpr hC, rfl⟩)]
    have hle : cliqueMatchingSize B ≤ cliqueMatchingSize B₁ + cliqueMatchingSize B₂ := by
      calc cliqueMatchingSize B = ∑ C ∈ B, C.card := cliqueMatchingSize_eq_sum hB.2
        _ ≤ ∑ C ∈ B₁.image (Finset.map e₁) ∪ B₂.image (Finset.map e₂), C.card :=
          Finset.sum_le_sum_of_subset hsub
        _ = (∑ C ∈ B₁.image (Finset.map e₁), C.card) +
              ∑ C ∈ B₂.image (Finset.map e₂), C.card :=
          Finset.sum_union (hdisj_LR B₁ B₂ (fun C hC ↦ hB₁.two_le_card hC))
        _ = cliqueMatchingSize B₁ + cliqueMatchingSize B₂ := by
          rw [← cliqueMatchingSize_eq_sum (hB₁.map f₁ Sum.inl_injective).2,
            ← cliqueMatchingSize_eq_sum (hB₂.map f₂ Sum.inr_injective).2,
            cliqueMatchingSize_image_map hB₁.2, cliqueMatchingSize_image_map hB₂.2]
    exact hcard ▸ hle.trans (Nat.add_le_add
      (cliqueMatchingSize_le_cliqueMatchingNumber hB₁)
      (cliqueMatchingSize_le_cliqueMatchingNumber hB₂))
  · obtain ⟨B₁, hB₁, hc₁⟩ := exists_isCliqueMatching_cliqueMatchingNumber G₁
    obtain ⟨B₂, hB₂, hc₂⟩ := exists_isCliqueMatching_cliqueMatchingNumber G₂
    have h₁ := hB₁.map f₁ Sum.inl_injective; have h₂ := hB₂.map f₂ Sum.inr_injective
    let B := B₁.image (Finset.map e₁) ∪ B₂.image (Finset.map e₂)
    have hdisj_elem : ∀ C₁ ∈ B₁.image (Finset.map e₁), ∀ C₂ ∈ B₂.image (Finset.map e₂),
        Disjoint C₁ C₂ := fun C₁ h₁' C₂ h₂' ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₂'
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hw₁; obtain ⟨_, _, hv⟩ := Finset.mem_map.mp hw₂
      cases hv
    have hB : IsCliqueMatching (G₁ ⊕g G₂) B :=
      ⟨fun C hC ↦ (Finset.mem_union.mp hC).elim (h₁.1 C) (h₂.1 C),
       fun C₁ h₁' C₂ h₂' hne ↦ by
        rcases Finset.mem_union.mp h₁' with ha | ha <;> rcases Finset.mem_union.mp h₂' with hb | hb
        exacts [h₁.2 ha hb hne, hdisj_elem C₁ ha C₂ hb,
          (hdisj_elem C₂ hb C₁ ha).symm, h₂.2 ha hb hne]⟩
    have hsum : cliqueMatchingSize B = cliqueMatchingNumber G₁ + cliqueMatchingNumber G₂ := by
      rw [cliqueMatchingSize_eq_sum hB.2,
        Finset.sum_union (hdisj_LR B₁ B₂ (fun C hC ↦ hB₁.two_le_card hC)),
        ← cliqueMatchingSize_eq_sum h₁.2, ← cliqueMatchingSize_eq_sum h₂.2,
        cliqueMatchingSize_image_map hB₁.2, cliqueMatchingSize_image_map hB₂.2, hc₁, hc₂]
    exact hsum ▸ cliqueMatchingSize_le_cliqueMatchingNumber hB

/-- Deleting a whisker `{u, v}` (`G.Adj u v`, `G.degree u = 1`) lowers `cliqueMatchingNumber` by
exactly `2`: `b(G) = b(G.induce {u, v}ᶜ) + 2`. -/
theorem cliqueMatchingNumber_induce_sdiff_whisker {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} [Fintype (G.neighborSet u)] (huv : G.Adj u v) (hdeg : G.degree u = 1) :
    cliqueMatchingNumber G = cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V)) + 2 := by
  classical
  have huniq : ∀ w : V, G.Adj u w → w = v := fun w hw ↦ by
    have hcard : (G.neighborFinset u).card = 1 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hv_m : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hw_m : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hw
    rw [ha, Finset.mem_singleton] at hv_m hw_m; exact hw_m.trans hv_m.symm
  let _ : DecidablePred (· ∈ ({u, v}ᶜ : Set V)) := Classical.decPred _
  have hlift : ∀ B₁ : Finset (Finset V), IsCliqueMatching G B₁ →
      u ∉ cliqueMatchingVerts B₁ → v ∉ cliqueMatchingVerts B₁ →
      cliqueMatchingSize B₁ ≤ cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V)) := by
    intro B₁ hB₁ hu₁ hv₁
    let B' := B₁.image fun C ↦ C.subtype (· ∈ ({u, v}ᶜ : Set V))
    have hsubS : ∀ C ∈ B₁, ∀ x ∈ C, x ∈ ({u, v}ᶜ : Set V) := fun C hC x hx ↦ by
      have hxu : x ≠ u := fun h ↦ hu₁ (mem_cliqueMatchingVerts.mpr ⟨C, hC, h ▸ hx⟩)
      have hxv : x ≠ v := fun h ↦ hv₁ (mem_cliqueMatchingVerts.mpr ⟨C, hC, h ▸ hx⟩)
      simp [hxu, hxv]
    have hcard_eq : ∀ C ∈ B₁, (C.subtype (· ∈ ({u, v}ᶜ : Set V))).card = C.card := fun C hC ↦ by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (hsubS C hC)]
    have hB' : IsCliqueMatching (G.induce ({u, v}ᶜ : Set V)) B' := by
      refine ⟨fun C' hC' ↦ ?_, fun C₁' h₁ C₂' h₂ hne ↦ ?_⟩
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
        exact ⟨fun a ha b hb hab ↦ (hB₁.isClique hC) (Finset.mem_subtype.mp ha)
          (Finset.mem_subtype.mp hb) (fun h ↦ hab (Subtype.ext h)),
          (hcard_eq C hC).symm ▸ hB₁.two_le_card hC⟩
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h₂
        exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ Finset.disjoint_left.mp
          (hB₁.2 hC₁ hC₂ (fun h ↦ hne (by subst h; rfl)))
          (Finset.mem_subtype.mp ha₁) (Finset.mem_subtype.mp ha₂)
    have hinj : ∀ C₁ ∈ B₁, ∀ C₂ ∈ B₁,
        C₁.subtype (· ∈ ({u, v}ᶜ : Set V)) = C₂.subtype (· ∈ ({u, v}ᶜ : Set V)) →
        C₁ = C₂ := fun C₁ h₁ C₂ h₂ heq ↦ Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_subtype.mp (heq ▸ Finset.mem_subtype.mpr hx :
          (⟨x, hsubS C₁ h₁ x hx⟩ : ({u, v}ᶜ : Set V)) ∈ _),
       fun hx ↦ Finset.mem_subtype.mp (heq.symm ▸ Finset.mem_subtype.mpr hx :
          (⟨x, hsubS C₂ h₂ x hx⟩ : ({u, v}ᶜ : Set V)) ∈ _)⟩
    have hsz : cliqueMatchingSize B' = cliqueMatchingSize B₁ := by
      rw [cliqueMatchingSize_eq_sum hB'.2, cliqueMatchingSize_eq_sum hB₁.2, Finset.sum_image hinj]
      exact Finset.sum_congr rfl hcard_eq
    exact hsz ▸ cliqueMatchingSize_le_cliqueMatchingNumber hB'
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := exists_isCliqueMatching_cliqueMatchingNumber G; rw [← hcard]
    by_cases huB : u ∈ cliqueMatchingVerts B
    · obtain ⟨C, hCB, huC⟩ := mem_cliqueMatchingVerts.mp huB
      obtain ⟨w, hwC, hwu⟩ :=
        Finset.exists_mem_ne (lt_of_lt_of_le (by decide) (hB.two_le_card hCB)) u
      have hwv : w = v := huniq w ((hB.isClique hCB) huC hwC hwu.symm)
      have hCeq : C = {u, v} := Finset.ext fun z ↦
        ⟨fun hz ↦ by
          by_cases hzu : z = u; · simp [hzu]
          simp [huniq z ((hB.isClique hCB) huC hz (Ne.symm hzu))],
         fun hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ huC)
          fun h ↦ (Finset.mem_singleton.mp h) ▸ hwv ▸ hwC⟩
      have hdisj : ∀ x ∈ ({u, v} : Finset V), x ∉ cliqueMatchingVerts (B.erase C) :=
        fun x hx hmem ↦ let ⟨C', hC', hxC'⟩ := mem_cliqueMatchingVerts.mp hmem
        (Finset.ne_of_mem_erase hC').symm
          (mem_cliqueMatchingVerts_unique hB.2 hCB (hCeq ▸ hx) (Finset.mem_of_mem_erase hC') hxC')
      have hle := hlift (B.erase C) (hB.erase C) (hdisj u (by simp)) (hdisj v (by simp))
      have hsz := cliqueMatchingSize_erase hB.2 hCB
      have hcardC : C.card = 2 := by rw [hCeq, Finset.card_pair huv.ne]
      rw [hcardC] at hsz; omega
    · by_cases hvB : v ∈ cliqueMatchingVerts B
      · obtain ⟨C, hCB, hvC⟩ := mem_cliqueMatchingVerts.mp hvB
        have hu_er : u ∉ cliqueMatchingVerts (B.erase C) := fun h ↦
          huB (cliqueMatchingVerts_mono (Finset.erase_subset C B) h)
        have hv_er : v ∉ cliqueMatchingVerts (B.erase C) := fun h ↦
          let ⟨C', hC', hvC'⟩ := mem_cliqueMatchingVerts.mp h
          (Finset.ne_of_mem_erase hC').symm
            (mem_cliqueMatchingVerts_unique hB.2 hCB hvC (Finset.mem_of_mem_erase hC') hvC')
        by_cases h2 : C.card = 2
        · have hle := hlift (B.erase C) (hB.erase C) hu_er hv_er
          have hsz := cliqueMatchingSize_erase hB.2 hCB; rw [h2] at hsz; omega
        · have h3 : 3 ≤ C.card := by have := hB.two_le_card hCB; omega
          have hdisj_er : Disjoint (C.erase v) (cliqueMatchingVerts (B.erase C)) :=
            Finset.disjoint_left.mpr fun x hx hmem ↦
              let ⟨C', hC', hxC'⟩ := mem_cliqueMatchingVerts.mp hmem
              (Finset.ne_of_mem_erase hC').symm (mem_cliqueMatchingVerts_unique hB.2 hCB
                (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hC') hxC')
          have hB' := (hB.erase C).insert ((hB.isClique hCB).subset (Finset.erase_subset v C))
            (by rw [Finset.card_erase_of_mem hvC]; omega) hdisj_er
          have hu' : u ∉ cliqueMatchingVerts (insert (C.erase v) (B.erase C)) := fun h ↦ by
            rw [cliqueMatchingVerts_insert, Finset.mem_union] at h
            rcases h with h | h
            exacts [huB (mem_cliqueMatchingVerts.mpr ⟨C, hCB, Finset.mem_of_mem_erase h⟩), hu_er h]
          have hv' : v ∉ cliqueMatchingVerts (insert (C.erase v) (B.erase C)) := fun h ↦ by
            rw [cliqueMatchingVerts_insert, Finset.mem_union] at h
            rcases h with h | h; exacts [Finset.notMem_erase v C h, hv_er h]
          have hle := hlift _ hB' hu' hv'
          have hsz1 := cliqueMatchingSize_insert hdisj_er
          have hsz2 := cliqueMatchingSize_erase hB.2 hCB
          rw [Finset.card_erase_of_mem hvC] at hsz1; omega
      · exact (hlift B hB huB hvB).trans (Nat.le_add_right _ 2)
  · obtain ⟨B', hB', hc'⟩ :=
      exists_isCliqueMatching_cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V))
    let f : G.induce ({u, v}ᶜ : Set V) →g G := (SimpleGraph.Embedding.induce _).toHom
    let B₀ := B'.image (Finset.map ⟨f, Subtype.val_injective⟩)
    have hB₀ := hB'.map f Subtype.val_injective
    have hdisj : Disjoint ({u, v} : Finset V) (cliqueMatchingVerts B₀) :=
      Finset.disjoint_left.mpr fun x hx hmem ↦ by
        obtain ⟨C, hC, hxC⟩ := mem_cliqueMatchingVerts.mp hmem
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hxC
        exact hy (by simpa [f] using hx)
    have hpair : G.IsClique (({u, v} : Finset V) : Set V) := fun x hx y hy hxy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [False.elim (hxy rfl), huv, huv.symm, False.elim (hxy rfl)]
    have hB := hB₀.insert hpair (by rw [Finset.card_pair huv.ne]) hdisj
    have hsz : cliqueMatchingSize (insert {u, v} B₀) =
        cliqueMatchingNumber (G.induce ({u, v}ᶜ : Set V)) + 2 := by
      rw [cliqueMatchingSize_insert hdisj, Finset.card_pair huv.ne,
        cliqueMatchingSize_image_map hB'.2, hc', add_comm]
    exact hsz ▸ cliqueMatchingSize_le_cliqueMatchingNumber hB

end CliqueMatchings

/-! ### 2. `CI`-Matchings (`\label{def:CI}`) -/

section CIMatchings

/-- A *$CI$-matching* (`\label{def:CI}`) of `G` is `(A, B)` where `A` is an independent set, `B`
is a clique matching, and no edge joins `A` to `cliqueMatchingVerts B`. -/
@[ext]
structure CIMatching {V : Type*} (G : SimpleGraph V) where
  /-- The independent vertex set $A$ of the $CI$-matching. -/
  A : Finset V
  /-- The clique matching $B$ of the $CI$-matching. -/
  B : Finset (Finset V)
  indep : G.IsIndepSet (A : Set V)
  cliqueMatching : IsCliqueMatching G B
  no_edge : ∀ a ∈ A, ∀ b ∈ cliqueMatchingVerts B, ¬ G.Adj a b

theorem CIMatching.disjoint_A_cliqueMatchingVerts {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) : Disjoint P.A (cliqueMatchingVerts P.B) :=
  Finset.disjoint_left.mpr fun a haA haB ↦
    let ⟨w, hwB, haw⟩ := P.cliqueMatching.exists_adj_of_mem_cliqueMatchingVerts haB
    P.no_edge a haA w hwB haw

/-- The cardinality $a_P = |A|$ of the independent set of a $CI$-matching `P`. -/
@[expose] def CIMatching.aVal {V : Type*} {G : SimpleGraph V} (P : CIMatching G) : ℕ := P.A.card

/-- The number of clique-covered vertices $b_P = |V(B)|$ of a $CI$-matching `P`. -/
@[expose] noncomputable def CIMatching.bVal {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    ℕ := cliqueMatchingSize P.B

/-- The vertex support $V(P) = A \cup V(B)$ of a $CI$-matching `P`. -/
@[expose] noncomputable def CIMatching.verts {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    Finset V :=
  let _ := Classical.decEq V
  P.A ∪ cliqueMatchingVerts P.B

@[simp, grind =]
theorem CIMatching.mem_verts {V : Type*} {G : SimpleGraph V} {P : CIMatching G} {v : V} :
    v ∈ P.verts ↔ v ∈ P.A ∨ v ∈ cliqueMatchingVerts P.B := by
  let _ := Classical.decEq V
  change v ∈ P.A ∪ cliqueMatchingVerts P.B ↔ _; simp

theorem CIMatching.A_subset_verts {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    P.A ⊆ P.verts := fun _ hv ↦ CIMatching.mem_verts.mpr (Or.inl hv)

theorem CIMatching.cliqueMatchingVerts_subset_verts {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) : cliqueMatchingVerts P.B ⊆ P.verts :=
  fun _ hv ↦ CIMatching.mem_verts.mpr (Or.inr hv)

theorem CIMatching.verts_card {V : Type*} {G : SimpleGraph V} (P : CIMatching G) :
    P.verts.card = P.aVal + P.bVal := by
  classical
  have heq : P.verts = P.A ∪ cliqueMatchingVerts P.B := by ext v; simp
  rw [heq, Finset.card_union_of_disjoint P.disjoint_A_cliqueMatchingVerts,
    CIMatching.aVal, CIMatching.bVal, cliqueMatchingSize]

theorem CIMatching.aVal_add_bVal_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : CIMatching G) : P.aVal + P.bVal ≤ Fintype.card V := by
  rw [← P.verts_card]; exact Finset.card_le_univ _

/-- The empty $CI$-matching $(\varnothing, \varnothing)$ on `G`. -/
@[expose] def CIMatching.empty {V : Type*} (G : SimpleGraph V) : CIMatching G where
  A := ∅
  B := ∅
  indep := by simp
  cliqueMatching := isCliqueMatching_empty G
  no_edge := by simp

/-- The $CI$-matching $(A, \varnothing)$ induced by an independent set `A` of `G`. -/
@[expose] def CIMatching.ofIndepSet {V : Type*} (G : SimpleGraph V) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) : CIMatching G where
  A := A
  B := ∅
  indep := hA
  cliqueMatching := isCliqueMatching_empty G
  no_edge := by simp

/-- The $CI$-matching $(\varnothing, B)$ induced by a clique matching `B` of `G`. -/
@[expose] def CIMatching.ofCliqueMatching {V : Type*} (G : SimpleGraph V) {B : Finset (Finset V)}
    (hB : IsCliqueMatching G B) : CIMatching G where
  A := ∅
  B := B
  indep := by simp
  cliqueMatching := hB
  no_edge := by simp

@[simp] theorem CIMatching.aVal_ofIndepSet {V : Type*} (G : SimpleGraph V) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) : (CIMatching.ofIndepSet G hA).aVal = A.card := rfl

@[simp] theorem CIMatching.bVal_ofIndepSet {V : Type*} (G : SimpleGraph V) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) : (CIMatching.ofIndepSet G hA).bVal = 0 :=
  cliqueMatchingSize_empty

@[simp] theorem CIMatching.aVal_ofCliqueMatching {V : Type*} (G : SimpleGraph V)
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) :
    (CIMatching.ofCliqueMatching G hB).aVal = 0 := rfl

@[simp] theorem CIMatching.bVal_ofCliqueMatching {V : Type*} (G : SimpleGraph V)
    {B : Finset (Finset V)} (hB : IsCliqueMatching G B) :
    (CIMatching.ofCliqueMatching G hB).bVal = cliqueMatchingSize B := rfl

end CIMatchings

/-! ### 3. General Lower and Upper Bounds (`\label{pro:lowupbound}`) -/

section LowUpBounds

private theorem binomEquiv_eq_on_A {V : Type*} {G : SimpleGraph V} (P : CIMatching G)
    {d₁ d₂ : (V ⊕ V) →₀ ℕ} (h : BinomEquiv G d₁ d₂)
    (hsupp : monomialVerts d₁ ⊆ (P.verts : Set V)) :
    ∀ a ∈ P.A, d₂ (Sum.inl a) = d₁ (Sum.inl a) ∧ d₂ (Sum.inr a) = d₁ (Sum.inr a) := by
  induction h with
  | rel _ _ hab =>
    obtain ⟨i, j, m, hadj, rfl, rfl⟩ := hab
    have hip : i ∈ P.verts := Finset.mem_coe.mp (hsupp (by rw [mem_monomialVerts_iff]; left; simp))
    have hjp : j ∈ P.verts := Finset.mem_coe.mp (hsupp (by rw [mem_monomialVerts_iff]; right; simp))
    have hiA : i ∉ P.A := fun hi ↦ by
      rcases CIMatching.mem_verts.mp hjp with hjA | hjB
      exacts [P.indep hi hjA (G.ne_of_adj hadj) hadj, P.no_edge i hi j hjB hadj]
    have hjA : j ∉ P.A := fun hj ↦ by
      rcases CIMatching.mem_verts.mp hip with hiA | hiB
      exacts [P.indep hj hiA (G.ne_of_adj hadj.symm) hadj.symm, P.no_edge j hj i hiB hadj.symm]
    intro a ha
    have hai : a ≠ i := fun heq ↦ hiA (heq ▸ ha)
    have haj : a ≠ j := fun heq ↦ hjA (heq ▸ ha)
    simp [hai.symm, haj.symm]
  | refl _ => intro _ _; exact ⟨rfl, rfl⟩
  | symm a _ hab ih =>
    intro v hv; have h := ih ((BinomEquiv.monomialVerts_eq hab) ▸ hsupp) v hv
    exact ⟨h.1.symm, h.2.symm⟩
  | trans _ b _ hab _ ih₁ ih₂ =>
    intro v hv
    have h₁ := ih₁ hsupp v hv; have h₂ := ih₂ ((BinomEquiv.monomialVerts_eq hab) ▸ hsupp) v hv
    exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

/-- Lower bound of Proposition `\label{pro:lowupbound}` on `diagNu`:
`(2 * P.aVal + P.bVal) * (k - 1) ≤ diagNu G K k` for every `1 ≤ k`. -/
theorem two_mul_aVal_add_bVal_mul_pred_le_diagNu {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    (2 * P.aVal + P.bVal) * (k - 1) ≤ diagNu G K k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [le_diagNu_iff G K hk, varsMaximalIdeal_pow_le_iff]; push Not
  let d : (V ⊕ V) →₀ ℕ := exponentOfMatrix (Matrix.of
    ![fun v ↦ if v ∈ P.verts then k - 1 else 0, fun v ↦ if v ∈ P.A then k - 1 else 0])
  have hd_inl : ∀ v, d (Sum.inl v) = if v ∈ P.verts then k - 1 else 0 := fun _ ↦ rfl
  have hd_inr : ∀ v, d (Sum.inr v) = if v ∈ P.A then k - 1 else 0 := fun _ ↦ rfl
  have hdeg : d.degree = (2 * P.aVal + P.bVal) * (k - 1) := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    simp only [hd_inl, hd_inr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, P.verts_card]
    change (P.aVal + P.bVal) * (k - 1) + P.aVal * (k - 1) = (2 * P.aVal + P.bVal) * (k - 1)
    ring
  have hsupp : monomialVerts d ⊆ (P.verts : Set V) := fun v hv ↦ by
    rw [mem_monomialVerts_iff, hd_inl, hd_inr] at hv
    rcases hv with h | h <;> split_ifs at h with hmem
    exacts [hmem, by omega, P.A_subset_verts hmem, by omega]
  refine ⟨d, hdeg.ge, ?_⟩
  rw [monomial_mem_sup_binomialEdgeIdeal_iff]
  rintro ⟨d', hdd', z, hz⟩
  have hlt : ∀ z : V ⊕ V, d' z < k := fun z ↦ by
    rcases z with v | v <;> by_cases hv : v ∈ P.A
    · rw [(binomEquiv_eq_on_A P hdd' hsupp v hv).1, hd_inl]; simp [P.A_subset_verts hv]; omega
    · have hcol := hdd'.colSum_eq v; rw [hd_inl, hd_inr] at hcol; simp [hv] at hcol
      split_ifs at hcol <;> omega
    · rw [(binomEquiv_eq_on_A P hdd' hsupp v hv).2, hd_inr]; simp [hv]; omega
    · have hcol := hdd'.colSum_eq v; rw [hd_inl, hd_inr] at hcol; simp [hv] at hcol
      split_ifs at hcol <;> omega
  exact absurd hz (not_le_of_gt (hlt z))

/-- Lower bound of Proposition `\label{pro:lowupbound}` on `diagFThreshold`:
`((2 * P.aVal + P.bVal : ℕ) : ℝ) ≤ diagFThreshold G K`. -/
theorem two_mul_aVal_add_bVal_le_diagFThreshold {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] :
    ((2 * P.aVal + P.bVal : ℕ) : ℝ) ≤ diagFThreshold G K :=
  le_diagFThreshold_of_le_diagNu G K (fun hk ↦ two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk)

private theorem exists_pair_sum_ge_of_clique {V : Type*} (C : Finset V) (h2 : 2 ≤ C.card)
    (col : V → ℕ) {k : ℕ} (hsum : C.card * (k - 1) + 1 ≤ ∑ v ∈ C, col v) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ 2 * (k - 1) + 1 ≤ col u + col v := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨u₀, hu₀, hmax₀⟩ := Finset.exists_max_image C col (Finset.card_pos.mp (by omega))
  have hEne : (C.erase u₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu₀]; omega
  obtain ⟨u₁, hu₁, hmax₁⟩ := Finset.exists_max_image (C.erase u₀) col hEne
  have hu₁C : u₁ ∈ C := Finset.mem_of_mem_erase hu₁
  have hpair : col u₀ + col u₁ ≤ 2 * (k - 1) :=
    Nat.le_of_lt_succ (hno u₀ hu₀ u₁ hu₁C (Finset.ne_of_mem_erase hu₁).symm)
  have hu₁_le : col u₁ ≤ k - 1 := by have := hmax₀ u₁ hu₁C; omega
  let R := (C.erase u₀).erase u₁
  have hRcard : R.card = C.card - 2 := by
    rw [Finset.card_erase_of_mem hu₁, Finset.card_erase_of_mem hu₀]; omega
  have hRsum : ∑ w ∈ R, col w ≤ (C.card - 2) * (k - 1) :=
    (Finset.sum_le_sum fun w hw ↦ (hmax₁ w (Finset.mem_of_mem_erase hw)).trans hu₁_le).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hRcard])
  have hsplit : ∑ v ∈ C, col v = col u₀ + col u₁ + ∑ w ∈ R, col w := by
    rw [← Finset.add_sum_erase C col hu₀, ← Finset.add_sum_erase (C.erase u₀) col hu₁, add_assoc]
  have htot : C.card * (k - 1) = 2 * (k - 1) + (C.card - 2) * (k - 1) := by
    rw [← add_mul, Nat.add_sub_of_le h2]
  omega

/-- The subgraph $H$ of `G` with vertex set $V(P) = A_P \cup V(B_P)$ and edge set $E(B_P)$. -/
noncomputable def CIMatching.disjointCliqueSubgraph {V : Type*} {G : SimpleGraph V}
    (P : CIMatching G) : G.Subgraph where
  verts := (P.verts : Set V)
  Adj u v := ∃ C ∈ P.B, u ∈ C ∧ v ∈ C ∧ u ≠ v
  adj_sub := fun ⟨_, hC, hu, hv, huv⟩ ↦ (P.cliqueMatching.isClique hC) hu hv huv
  edge_vert := fun ⟨_, hC, hu, _, _⟩ ↦
    Finset.mem_coe.mpr
      (P.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr ⟨_, hC, hu⟩))
  symm := ⟨fun _ _ ⟨C, hC, hu, hv, huv⟩ ↦ ⟨C, hC, hv, hu, huv.symm⟩⟩

private theorem diagNu_disjointCliqueSubgraph_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu P.disjointCliqueSubgraph.coe K k ≤ (2 * P.aVal + P.bVal) * (k - 1) := by
  classical
  let H := P.disjointCliqueSubgraph
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  rw [diagNu_le_iff H.coe K hk, varsMaximalIdeal_pow_le_iff]; intro d hd
  let col : V → ℕ := fun v ↦
    if hv : v ∈ H.verts then d (Sum.inl ⟨v, hv⟩) + d (Sum.inr ⟨v, hv⟩) else 0
  have hsum_V : (∑ a ∈ P.A, col a) + ∑ C ∈ P.B, ∑ v ∈ C, col v = d.degree := by
    have hbi : cliqueMatchingVerts P.B = P.B.biUnion id := by ext v; simp
    have hBV : (∑ C ∈ P.B, ∑ v ∈ C, col v) = ∑ v ∈ cliqueMatchingVerts P.B, col v := by
      rw [hbi]; exact (Finset.sum_biUnion (fun C₁ h₁ C₂ h₂ hne ↦ P.cliqueMatching.2 h₁ h₂ hne)).symm
    have hp : P.verts = P.A ∪ cliqueMatchingVerts P.B := by ext v; simp
    rw [hBV, ← Finset.sum_union P.disjoint_A_cliqueMatchingVerts, ← hp, Finsupp.degree_eq_sum,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.mem_coe.mpr hv⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_coe.mp hv, rfl⟩) fun v hv ↦ ?_
    have hvH : v ∈ H.verts := Finset.mem_coe.mpr hv; simp [col, hvH]
  by_cases hA : ∃ a ∈ P.A, 2 * (k - 1) + 1 ≤ col a
  · obtain ⟨a, ha, hca⟩ := hA
    have haH : a ∈ H.verts := Finset.mem_coe.mpr (P.A_subset_verts ha)
    have hcol : col a = d (Sum.inl ⟨a, haH⟩) + d (Sum.inr ⟨a, haH⟩) := by simp [col, haH]
    rw [hcol] at hca
    rcases show k ≤ d (Sum.inl ⟨a, haH⟩) ∨ k ≤ d (Sum.inr ⟨a, haH⟩) by omega with h | h
    exacts [Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le h),
      Ideal.mem_sup_left (monomial_mem_varsBracketPow_of_le h)]
  · push Not at hA
    have hAsum : ∑ a ∈ P.A, col a ≤ 2 * P.aVal * (k - 1) :=
      (Finset.sum_le_sum fun a ha ↦ Nat.le_of_lt_succ (hA a ha)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, CIMatching.aVal]; ring)
    have hBexists : ∃ C ∈ P.B, C.card * (k - 1) + 1 ≤ ∑ v ∈ C, col v := by
      by_contra hno; push Not at hno
      have hBsum : ∑ C ∈ P.B, ∑ v ∈ C, col v ≤ P.bVal * (k - 1) :=
        (Finset.sum_le_sum fun C hC ↦ Nat.le_of_lt_succ (hno C hC)).trans_eq
          (by rw [← Finset.sum_mul, CIMatching.bVal, cliqueMatchingSize_eq_sum P.cliqueMatching.2])
      have hdeg : (2 * P.aVal + P.bVal) * (k - 1) + 1 ≤ d.degree := hd
      rw [← hsum_V, add_mul] at *; omega
    obtain ⟨C, hCB, hCsum⟩ := hBexists
    obtain ⟨u, hu, v, hv, huv, hpair⟩ :=
      exists_pair_sum_ge_of_clique C (P.cliqueMatching.two_le_card hCB) col hCsum
    have huH : u ∈ H.verts := Finset.mem_coe.mpr
      (P.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hu⟩))
    have hvH : v ∈ H.verts := Finset.mem_coe.mpr
      (P.cliqueMatchingVerts_subset_verts (mem_cliqueMatchingVerts.mpr ⟨C, hCB, hv⟩))
    have hcu : col u = d (Sum.inl ⟨u, huH⟩) + d (Sum.inr ⟨u, huH⟩) := by simp [col, huH]
    have hcv : col v = d (Sum.inl ⟨v, hvH⟩) + d (Sum.inr ⟨v, hvH⟩) := by simp [col, hvH]
    rw [hcu, hcv] at hpair
    exact monomial_mem_of_edge_sum_ge K (⟨C, hCB, hu, hv, huv⟩ : H.coe.Adj ⟨u, huH⟩ ⟨v, hvH⟩)
      d k (by omega)

/-- Upper bound of Proposition `\label{pro:lowupbound}` on `diagNu`:
`diagNu G K k ≤ (2 * Fintype.card V - P.bVal) * (k - 1)` for every `1 ≤ k`. -/
theorem diagNu_le_two_mul_card_sub_bVal {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ} (hk : 1 ≤ k) :
    diagNu G K k ≤ (2 * Fintype.card V - P.bVal) * (k - 1) := by
  classical
  let H := P.disjointCliqueSubgraph; let _ : Fintype H.verts := Fintype.ofFinite H.verts
  have hcard : Fintype.card H.verts = P.aVal + P.bVal := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change Set.ncard (P.verts : Set V) = P.aVal + P.bVal
    rw [Set.ncard_coe_finset, P.verts_card]
  have hsub := (diagNu_le_subgraph_card H K hk).trans
    (Nat.add_le_add_right (diagNu_disjointCliqueSubgraph_le P K hk) _)
  rw [hcard] at hsub
  have hle := P.aVal_add_bVal_le_card
  have harith : (2 * P.aVal + P.bVal) + 2 * (Fintype.card V - (P.aVal + P.bVal)) =
      2 * Fintype.card V - P.bVal := by omega
  exact hsub.trans_eq (by rw [← add_mul, harith])

/-- Upper bound of Proposition `\label{pro:lowupbound}` on `diagFThreshold`:
$c_G(\mathfrak{m}) \le 2 |V| - b_P$. -/
theorem diagFThreshold_le_two_mul_card_sub_bVal {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] :
    diagFThreshold G K ≤ 2 * (Fintype.card V : ℝ) - (P.bVal : ℝ) := by
  have h := diagFThreshold_le_of_diagNu_le G K (fun hk ↦ diagNu_le_two_mul_card_sub_bVal P K hk)
  have hle : P.bVal ≤ 2 * Fintype.card V := by have := P.aVal_add_bVal_le_card; omega
  rwa [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at h

/-- Remark (`Bounds.tex:33`): `max (Fintype.card V) (2 * P.aVal + P.bVal) * (k - 1) ≤ diagNu G K k`
for `1 ≤ k`. -/
theorem max_card_two_mul_aVal_add_bVal_mul_pred_le_diagNu {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    max (Fintype.card V) (2 * P.aVal + P.bVal) * (k - 1) ≤ diagNu G K k := by
  rcases max_choice (Fintype.card V) (2 * P.aVal + P.bVal) with h | h <;> rw [h]
  exacts [card_mul_pred_le_diagNu G K hk, two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk]

/-- Remark (`Bounds.tex:33`): `max (Fintype.card V : ℝ) (2 * P.aVal + P.bVal) ≤ diagFThreshold G K`.
-/
theorem max_card_two_mul_aVal_add_bVal_le_diagFThreshold {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] :
    max (Fintype.card V : ℝ) ((2 * P.aVal + P.bVal : ℕ) : ℝ) ≤ diagFThreshold G K :=
  max_le (card_le_diagFThreshold G K) (two_mul_aVal_add_bVal_le_diagFThreshold P K)

/-- Remark (`Bounds.tex:36-39`) on `diagNu`. -/
theorem max_two_mul_aVal_add_bVal_le_diagNu_le_two_mul_card_sub_max {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P P' : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}
    (hk : 1 ≤ k) :
    max (2 * P.aVal + P.bVal) (2 * P'.aVal + P'.bVal) * (k - 1) ≤ diagNu G K k ∧
      diagNu G K k ≤ (2 * Fintype.card V - max P.bVal P'.bVal) * (k - 1) := by
  refine ⟨?_, ?_⟩
  · rcases max_choice (2 * P.aVal + P.bVal) (2 * P'.aVal + P'.bVal) with h | h <;> rw [h]
    exacts [two_mul_aVal_add_bVal_mul_pred_le_diagNu P K hk,
      two_mul_aVal_add_bVal_mul_pred_le_diagNu P' K hk]
  · rcases max_choice P.bVal P'.bVal with h | h <;> rw [h]
    exacts [diagNu_le_two_mul_card_sub_bVal P K hk, diagNu_le_two_mul_card_sub_bVal P' K hk]

/-- Remark (`Bounds.tex:36-39`) on `diagFThreshold`. -/
theorem max_two_mul_aVal_add_bVal_le_diagFThreshold_le_two_mul_card_sub_max {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P P' : CIMatching G) (K : Type*) [CommRing K] [Nontrivial K] :
    max ((2 * P.aVal + P.bVal : ℕ) : ℝ) ((2 * P'.aVal + P'.bVal : ℕ) : ℝ) ≤
        diagFThreshold G K ∧
      diagFThreshold G K ≤ 2 * (Fintype.card V : ℝ) - max (P.bVal : ℝ) (P'.bVal : ℝ) := by
  refine ⟨max_le (two_mul_aVal_add_bVal_le_diagFThreshold P K)
      (two_mul_aVal_add_bVal_le_diagFThreshold P' K), ?_⟩
  rcases max_choice (P.bVal : ℝ) (P'.bVal : ℝ) with h | h <;> rw [h]
  exacts [diagFThreshold_le_two_mul_card_sub_bVal P K,
    diagFThreshold_le_two_mul_card_sub_bVal P' K]

end LowUpBounds

/-! ### 4. Maximality, Equivalence, and Reduced `CI`-Matchings (`Bounds.tex:41-73`) -/

section MaximalityDefs

/-- A `CI`-matching `P` of `G` is *Left-maximal* (`L`-maximal, `Bounds.tex:44`) if
`2 * P'.aVal + P'.bVal ≤ 2 * P.aVal + P.bVal` for every `CI`-matching `P'` of `G`. -/
def CIMatching.IsLMaximal {V : Type*} {G : SimpleGraph V} (P : CIMatching G) : Prop :=
  ∀ P' : CIMatching G, 2 * P'.aVal + P'.bVal ≤ 2 * P.aVal + P.bVal

theorem CIMatching.isLMaximal_iff {V : Type*} {G : SimpleGraph V} {P : CIMatching G} :
    P.IsLMaximal ↔ ∀ P' : CIMatching G, 2 * P'.aVal + P'.bVal ≤ 2 * P.aVal + P.bVal :=
  Iff.rfl

/-- A `CI`-matching `P` of `G` is *Right-maximal* (`R`-maximal, `Bounds.tex:45`) if
`P'.bVal ≤ P.bVal` for every `CI`-matching `P'` of `G`. -/
def CIMatching.IsRMaximal {V : Type*} {G : SimpleGraph V} (P : CIMatching G) : Prop :=
  ∀ P' : CIMatching G, P'.bVal ≤ P.bVal

theorem CIMatching.isRMaximal_iff {V : Type*} {G : SimpleGraph V} {P : CIMatching G} :
    P.IsRMaximal ↔ ∀ P' : CIMatching G, P'.bVal ≤ P.bVal :=
  Iff.rfl

/-- Two `CI`-matchings `P, P'` of `G` are *equivalent* (`Bounds.tex:72`) if
`2 * P.aVal + P.bVal = 2 * P'.aVal + P'.bVal`. -/
def CIMatching.Equiv {V : Type*} {G : SimpleGraph V} (P P' : CIMatching G) : Prop :=
  2 * P.aVal + P.bVal = 2 * P'.aVal + P'.bVal

theorem CIMatching.equiv_iff {V : Type*} {G : SimpleGraph V} {P P' : CIMatching G} :
    P.Equiv P' ↔ 2 * P.aVal + P.bVal = 2 * P'.aVal + P'.bVal :=
  Iff.rfl

/-- A `CI`-matching `P` of `G` is *reduced* (`Bounds.tex:72`) if there is no equivalent
`CI`-matching `P'` with strictly larger `bVal` (equivalently `P'.bVal ≤ P.bVal` for all
equivalent `P'`). -/
def CIMatching.IsReduced {V : Type*} {G : SimpleGraph V} (P : CIMatching G) : Prop :=
  ∀ P' : CIMatching G, P.Equiv P' → P'.bVal ≤ P.bVal

theorem CIMatching.isReduced_iff {V : Type*} {G : SimpleGraph V} {P : CIMatching G} :
    P.IsReduced ↔ ∀ P' : CIMatching G, P.Equiv P' → P'.bVal ≤ P.bVal :=
  Iff.rfl

end MaximalityDefs

end Papers.arxiv_2608_28083
