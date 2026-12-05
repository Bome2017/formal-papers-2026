module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Group.Subgroup.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Structural Dichotomy and Type Descriptions for Chromatic Villainy

Formalizes Sections 5.1 and 5.2 of Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`):
the matching lower bound on weak villainy, the structural dichotomy forcing a small vertex cover
in either $G$ or $\overline{G}$, vertex-type descriptions relative to a vertex set $U$ whose
complement is independent or a clique, orbit equivalence under type-preserving automorphisms, and
the exact minimum Hamming distance formula between type descriptions.

## Main declarations

- `Papers.arxiv_2610_13556.pairTokens`,
  `Papers.arxiv_2610_13556.min_pairTokens_matchingNumber_le_weakVillainy`:
  matching lower bound $B(G) \ge B_{\mathrm w}(G) \ge \min\{p(\mathbf m), \nu(G)\}$ stated on
  canonical `SimpleGraph.maxMatchingSize`.
- `Papers.arxiv_2610_13556.structural_dichotomy_of_weakVillainy_le`,
  `Papers.arxiv_2610_13556.structural_dichotomy_of_villainy_le`:
  dichotomy $\nu(G) \le t$ or $\chi(G) \ge n - 2t$ with vertex-cover bounds $2t$ and $4t$.
- `Papers.arxiv_2610_13556.vertexType`, `Papers.arxiv_2610_13556.typeClass`,
  `Papers.arxiv_2610_13556.typeSize`, `Papers.arxiv_2610_13556.nonemptyTypes`,
  `Papers.arxiv_2610_13556.typeAutomorphisms`, `Papers.arxiv_2610_13556.WordDescription`,
  `Papers.arxiv_2610_13556.descriptionOf`,
  `Papers.arxiv_2610_13556.descriptionOf_eq_iff_exists_typeAutomorphism`,
  `Papers.arxiv_2610_13556.descriptionDist`, `Papers.arxiv_2610_13556.descriptionDist_eq_inf`:
  vertex-type descriptions, orbit equivalence, and exact minimum realization distance.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  - : `pairTokens`, `min_pairTokens_matchingNumber_le_weakVillainy`.
  - : `structural_dichotomy_of_weakVillainy_le`,
    `structural_dichotomy_of_villainy_le`.
  - : `vertexType`, `typeClass`, `typeSize`, `nonemptyTypes`,
    `typeAutomorphisms`, `WordDescription`, `descriptionOf`,
    `descriptionOf_eq_iff_exists_typeAutomorphism`.
  - : `descriptionDist`, `descriptionDist_le_hammingDist`,
    `exists_realization_hammingDist_eq_descriptionDist`, `descriptionDist_eq_inf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section Matchings

lemma isMatchingSet_finset_iff {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    G.IsMatchingSet (M : Set (Sym2 V)) ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂ := by
  rw [SimpleGraph.isMatchingSet_iff]
  refine ⟨fun ⟨hsub, hpair⟩ ↦ ⟨fun e he ↦ hsub he, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦
    Set.disjoint_left.mp (hpair he₁ he₂ hne) hv₁ hv₂⟩, fun ⟨hsub, hdisj⟩ ↦ ⟨fun e he ↦ hsub e he,
    fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hdisj he₁ he₂ hne v hv₁ hv₂⟩⟩

lemma isMatchingSet_eq_of_mem {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact (isMatchingSet_finset_iff.mp hM).2 he₁ he₂ hne v hv₁ hv₂

/-- Weak duality: every matching `M` and vertex cover `K` satisfy `#M ≤ #K`. -/
theorem isMatchingSet_card_le_card_of_isVertexCover {V : Type*}
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    {K : Finset V} (hK : G.IsVertexCover (K : Set V)) :
    #M ≤ #K := by
  classical
  by_cases hM0 : M = ∅
  · simp [hM0]
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM0
    have hV : Nonempty V := by
      induction e₀ using Sym2.ind with | _ u _ => exact ⟨u⟩
    have hex : ∀ e ∈ M, ∃ v ∈ K, v ∈ e := by
      intro e he
      have hadj : e ∈ G.edgeSet := hM.1 he
      induction e using Sym2.ind with | _ u v =>
      rcases hK hadj with hu | hv
      · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
    choose f hfK hfe using hex
    refine Finset.card_le_card_of_injOn (fun e ↦ if he : e ∈ M then f e he else hV.some)
      (fun e he ↦ ?_) ?_
    · rw [mem_coe] at he ⊢
      simp only [he, ↓reduceDIte]
      exact hfK e he
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_coe] at he₁ he₂
      simp only [he₁, he₂, ↓reduceDIte] at heq
      exact isMatchingSet_eq_of_mem hM he₁ he₂ (hfe e₁ he₁) (heq ▸ hfe e₂ he₂)

/-- The endpoints of a maximum matching form a vertex cover of `G`. -/
theorem isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hcard : #M = G.maxMatchingSize) :
    G.IsVertexCover (SimpleGraph.edgeMatchingVerts M : Set V) :=
  SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp
    (SimpleGraph.isIndepSet_compl_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hcard)

/-- Every finite simple graph has a vertex cover of size at most `2 * G.maxMatchingSize`. -/
theorem exists_isVertexCover_card_le_two_mul_maxMatchingSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ U : Finset V, G.IsVertexCover (U : Set V) ∧ #U ≤ 2 * G.maxMatchingSize := by
  classical
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  exact ⟨SimpleGraph.edgeMatchingVerts M,
    isVertexCover_edgeMatchingVerts_of_card_eq_maxMatchingSize hM hcard,
    by rw [hM.card_edgeMatchingVerts, hcard]⟩

end Matchings

section Dichotomy

/-- Number of disjoint pairs of equal-colored tokens
$p(\mathbf m) = \sum_{i=1}^k \lfloor m_i/2 \rfloor$ available in a profile `m : Fin k → ℕ`. -/
def pairTokens {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, m i / 2

private lemma exists_word_with_matching_monochromatic {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {m : Fin k → ℕ} (hm : m ∈ allProfiles G k)
    {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hq : #M ≤ pairTokens m) :
    ∃ w : V → Fin k, profile w = m ∧ ∀ e ∈ M, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ w u = w v := by
  classical
  let Pairs := Σ i : Fin k, Fin (m i / 2)
  have hcard_pairs : Fintype.card Pairs = pairTokens m := by
    simp [Pairs, pairTokens, Fintype.card_sigma]
  have hle_pairs : Fintype.card M ≤ Fintype.card Pairs := by
    rw [Fintype.card_coe, hcard_pairs]; exact hq
  obtain ⟨emb_pairs⟩ := Function.Embedding.nonempty_of_card_le hle_pairs
  let PM : Finset Pairs := univ.image emb_pairs
  have hcard_PM : #PM = #M := by
    rw [Finset.card_image_of_injective _ emb_pairs.injective, Finset.card_univ, Fintype.card_coe]
  let ePM : M ≃ PM := (Equiv.ofInjective emb_pairs emb_pairs.injective).trans
    (Equiv.subtypeEquivRight fun x ↦ by simp [PM])
  have hex_endpts : ∀ e : M, ∃ uv : V × V, uv.1 ∈ e.1 ∧ uv.2 ∈ e.1 ∧ G.Adj uv.1 uv.2 := by
    intro ⟨e, he⟩
    have hadj := hM.1 he
    induction e using Sym2.ind with | _ u v =>
    exact ⟨(u, v), Sym2.mem_mk_left u v, Sym2.mem_mk_right u v, hadj⟩
  choose endpts hend1 hend2 hadj_e using hex_endpts
  let ι : PM ⊕ PM → V := fun s ↦ match s with
    | .inl p => (endpts (ePM.symm p)).1
    | .inr p => (endpts (ePM.symm p)).2
  have hι_inj : Function.Injective ι := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl p₁ =>
      cases s₂ with
      | inl p₂ =>
        dsimp [ι] at heq
        have he_eq : (ePM.symm p₁).1 = (ePM.symm p₂).1 :=
          isMatchingSet_eq_of_mem hM (ePM.symm p₁).2 (ePM.symm p₂).2 (hend1 _) (heq ▸ hend1 _)
        exact congrArg Sum.inl (ePM.symm.injective (Subtype.ext he_eq))
      | inr p₂ =>
        dsimp [ι] at heq
        have he_eq : (ePM.symm p₁).1 = (ePM.symm p₂).1 :=
          isMatchingSet_eq_of_mem hM (ePM.symm p₁).2 (ePM.symm p₂).2 (hend1 _) (heq ▸ hend2 _)
        have hp_eq : p₁ = p₂ := ePM.symm.injective (Subtype.ext he_eq)
        subst hp_eq
        exact ((hadj_e (ePM.symm p₁)).ne heq).elim
    | inr p₁ =>
      cases s₂ with
      | inl p₂ =>
        dsimp [ι] at heq
        have he_eq : (ePM.symm p₁).1 = (ePM.symm p₂).1 :=
          isMatchingSet_eq_of_mem hM (ePM.symm p₁).2 (ePM.symm p₂).2 (hend2 _) (heq ▸ hend1 _)
        have hp_eq : p₁ = p₂ := ePM.symm.injective (Subtype.ext he_eq)
        subst hp_eq
        exact ((hadj_e (ePM.symm p₁)).ne heq.symm).elim
      | inr p₂ =>
        dsimp [ι] at heq
        have he_eq : (ePM.symm p₁).1 = (ePM.symm p₂).1 :=
          isMatchingSet_eq_of_mem hM (ePM.symm p₁).2 (ePM.symm p₂).2 (hend2 _) (heq ▸ hend2 _)
        exact congrArg Sum.inr (ePM.symm.injective (Subtype.ext he_eq))
  let Tokens := Σ i : Fin k, Fin (m i)
  let κ : PM ⊕ PM → Tokens := fun s ↦ match s with
    | .inl p => ⟨p.1.1, ⟨2 * p.1.2.1, by have := p.1.2.2; omega⟩⟩
    | .inr p => ⟨p.1.1, ⟨2 * p.1.2.1 + 1, by have := p.1.2.2; omega⟩⟩
  have hκ_inj : Function.Injective κ := by
    intro s₁ s₂ heq
    cases s₁ with
    | inl p₁ =>
      cases s₂ with
      | inl p₂ =>
        dsimp [κ] at heq
        have hi : p₁.1.1 = p₂.1.1 := congrArg (fun t : Tokens ↦ t.1) heq
        rcases p₁ with ⟨⟨i₁, r₁⟩, hp1⟩
        rcases p₂ with ⟨⟨i₂, r₂⟩, hp2⟩
        dsimp at hi
        subst hi
        have hv : 2 * r₁.1 = 2 * r₂.1 := congrArg (fun t : Tokens ↦ t.2.1) heq
        have hr : r₁ = r₂ := Fin.ext (by omega)
        subst hr
        rfl
      | inr p₂ =>
        dsimp [κ] at heq
        have hi : p₁.1.1 = p₂.1.1 := congrArg (fun t : Tokens ↦ t.1) heq
        rcases p₁ with ⟨⟨i₁, r₁⟩, hp1⟩
        rcases p₂ with ⟨⟨i₂, r₂⟩, hp2⟩
        dsimp at hi
        subst hi
        have hv : 2 * r₁.1 = 2 * r₂.1 + 1 := congrArg (fun t : Tokens ↦ t.2.1) heq
        omega
    | inr p₁ =>
      cases s₂ with
      | inl p₂ =>
        dsimp [κ] at heq
        have hi : p₁.1.1 = p₂.1.1 := congrArg (fun t : Tokens ↦ t.1) heq
        rcases p₁ with ⟨⟨i₁, r₁⟩, hp1⟩
        rcases p₂ with ⟨⟨i₂, r₂⟩, hp2⟩
        dsimp at hi
        subst hi
        have hv : 2 * r₁.1 + 1 = 2 * r₂.1 := congrArg (fun t : Tokens ↦ t.2.1) heq
        omega
      | inr p₂ =>
        dsimp [κ] at heq
        have hi : p₁.1.1 = p₂.1.1 := congrArg (fun t : Tokens ↦ t.1) heq
        rcases p₁ with ⟨⟨i₁, r₁⟩, hp1⟩
        rcases p₂ with ⟨⟨i₂, r₂⟩, hp2⟩
        dsimp at hi
        subst hi
        have hv : 2 * r₁.1 + 1 = 2 * r₂.1 + 1 := congrArg (fun t : Tokens ↦ t.2.1) heq
        have hr : r₁ = r₂ := Fin.ext (by omega)
        subst hr
        rfl
  let S_tok : Finset Tokens := univ.image κ
  let S_vert : Finset V := univ.image ι
  have hcard_tok_eq : #S_tok = #S_vert := by
    rw [Finset.card_image_of_injective _ hκ_inj, Finset.card_image_of_injective _ hι_inj]
  have hcard_tot : Fintype.card Tokens = Fintype.card V := by
    dsimp only [Tokens]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_eq_card_of_mem_allProfiles hm
  have hcard_compl :
      Fintype.card {t : Tokens // t ∉ S_tok} = Fintype.card {v : V // v ∉ S_vert} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_tot, hcard_tok_eq]
  let e_compl : {t : Tokens // t ∉ S_tok} ≃ {v : V // v ∉ S_vert} :=
    Fintype.equivOfCardEq hcard_compl
  let e_tok : (PM ⊕ PM) ≃ {t : Tokens // t ∈ S_tok} :=
    (Equiv.ofInjective κ hκ_inj).trans (Equiv.subtypeEquivRight fun x ↦ by simp [S_tok])
  let e_vert : (PM ⊕ PM) ≃ {v : V // v ∈ S_vert} :=
    (Equiv.ofInjective ι hι_inj).trans (Equiv.subtypeEquivRight fun x ↦ by simp [S_vert])
  let e_img : {t : Tokens // t ∈ S_tok} ≃ {v : V // v ∈ S_vert} := e_tok.symm.trans e_vert
  let φ : Tokens ≃ V :=
    (Equiv.sumCompl (· ∈ S_tok)).symm.trans
      ((Equiv.sumCongr e_img e_compl).trans (Equiv.sumCompl (· ∈ S_vert)))
  have hφ_κ : ∀ s : PM ⊕ PM, φ (κ s) = ι s := by
    intro s
    have hmem : κ s ∈ S_tok := mem_image.mpr ⟨s, mem_univ _, rfl⟩
    have hz : (Equiv.sumCompl (· ∈ S_tok)).symm (κ s) = .inl ⟨κ s, hmem⟩ :=
      (Equiv.sumCompl (· ∈ S_tok)).injective (by simp)
    have htok : e_tok.symm ⟨κ s, hmem⟩ = s := e_tok.symm_apply_apply s
    simp [φ, hz, e_img, htok, e_vert]
  let w : V → Fin k := fun v ↦ (φ.symm v).1
  refine ⟨w, ?_, ?_⟩
  · ext i
    rw [profile_def]
    rw [Finset.card_bij (t := (univ : Finset (Fin (m i)))) (fun v hv ↦ ⟨(φ.symm v).2.1, by
      have hi : (φ.symm v).1 = i := (mem_filter.mp hv).2
      simpa [hi] using (φ.symm v).2.2⟩) ?_ ?_ ?_]
    · simp
    · intro v _; exact mem_univ _
    · intro v₁ hv₁ v₂ hv₂ h
      have h1 : (φ.symm v₁).1 = i := (mem_filter.mp hv₁).2
      have h2 : (φ.symm v₂).1 = i := (mem_filter.mp hv₂).2
      have hval : (φ.symm v₁).2.1 = (φ.symm v₂).2.1 := by
        have := congrArg Fin.val h
        dsimp only at this
        exact this
      apply φ.symm.injective
      rcases hv₁_eq : φ.symm v₁ with ⟨i₁, j₁⟩
      rcases hv₂_eq : φ.symm v₂ with ⟨i₂, j₂⟩
      rw [hv₁_eq] at h1 hval
      rw [hv₂_eq] at h2 hval
      subst h1 h2
      congr 1; ext; exact hval
    · intro j _
      refine ⟨φ ⟨i, j⟩, mem_filter.mpr ⟨mem_univ _, by simp [w]⟩, ?_⟩
      ext
      exact congrArg (fun t : Tokens ↦ t.2.1) (φ.symm_apply_apply ⟨i, j⟩)
  · intro e he
    let p : PM := ePM ⟨e, he⟩
    have hp : ePM.symm p = ⟨e, he⟩ := ePM.symm_apply_apply ⟨e, he⟩
    refine ⟨(endpts ⟨e, he⟩).1, hend1 ⟨e, he⟩, (endpts ⟨e, he⟩).2, hend2 ⟨e, he⟩,
      (hadj_e ⟨e, he⟩).ne, ?_⟩
    have hu : (endpts ⟨e, he⟩).1 = φ (κ (.inl p)) :=
      (by dsimp [ι]; rw [hp] : (endpts ⟨e, he⟩).1 = ι (.inl p)).trans (hφ_κ (.inl p)).symm
    have hv : (endpts ⟨e, he⟩).2 = φ (κ (.inr p)) :=
      (by dsimp [ι]; rw [hp] : (endpts ⟨e, he⟩).2 = ι (.inr p)).trans (hφ_κ (.inr p)).symm
    simp [w, hu, hv, κ]

/-- **Lemma 5.2**: For every optimal coloring profile
`m ∈ feasibleProfilesOf G k` (where `k = G.chromaticNumber.toNat` and `G.Colorable k`),
`min (pairTokens m) G.maxMatchingSize ≤ weakVillainy G ≤ villainy G`. -/
theorem min_pairTokens_matchingNumber_le_weakVillainy {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : G.chromaticNumber.toNat = k)
    (hc : G.Colorable k) {m : Fin k → ℕ} (hm : m ∈ feasibleProfilesOf G k) :
    min (pairTokens m) G.maxMatchingSize ≤ weakVillainy G ∧ weakVillainy G ≤ villainy G := by
  classical
  refine ⟨?_, weakVillainy_le_villainy G⟩
  by_cases hV : IsEmpty V
  · have hnu : G.maxMatchingSize = 0 := by
      rw [← Nat.le_zero, SimpleGraph.maxMatchingSize_le_iff]
      intro M hM
      have := isMatchingSet_card_le_card_of_isVertexCover hM (K := ∅) (by simp [IsVertexCover])
      simpa using this
    simp [hnu]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    let q := min (pairTokens m) G.maxMatchingSize
    obtain ⟨M₀, hM₀, hcard₀⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨M, hMM₀, hcardM⟩ := Finset.exists_subset_card_eq (n := q)
      ((Nat.min_le_right _ _).trans_eq hcard₀.symm)
    have hM : G.IsMatchingSet (M : Set (Sym2 V)) := hM₀.mono (Finset.coe_subset.mpr hMM₀)
    obtain ⟨w, hw_prof, hw_mono⟩ := exists_word_with_matching_monochromatic
      (feasibleProfilesOf_subset_allProfiles G k hm) hM (hcardM.symm ▸ Nat.min_le_left _ _)
    rw [weakVillainy_eq_sup_of_chromaticNumber_toNat G hk]
    have hdist_le : q ≤ minProperDist G k w := by
      obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist hc w
      rw [← hy, hammingDist]
      have hsub : M.biUnion (fun e ↦ e.toFinset.filter fun v ↦ w v ≠ y v) ⊆
          univ.filter fun v ↦ w v ≠ y v := by
        intro v hv
        rcases mem_biUnion.mp hv with ⟨e, _, hve⟩
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hve).2⟩
      have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint
          (fun e ↦ e.toFinset.filter fun v ↦ w v ≠ y v) := by
        intro e₁ he₁ e₂ he₂ hne
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          (isMatchingSet_finset_iff.mp hM).2 he₁ he₂ hne v
            (Sym2.mem_toFinset.mp (mem_filter.mp hv₁).1)
            (Sym2.mem_toFinset.mp (mem_filter.mp hv₂).1)
      calc q = #M := hcardM.symm
        _ = ∑ _e ∈ M, 1 := by simp
        _ ≤ ∑ e ∈ M, #(e.toFinset.filter fun v ↦ w v ≠ y v) := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            obtain ⟨u, hue, v, hve, huv, hw_eq⟩ := hw_mono e he
            have hadj : G.Adj u v := by
              have hedge : e ∈ G.edgeSet := hM.1 he
              induction e using Sym2.ind with | _ a b =>
              rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact (huv rfl).elim
              · exact hedge
              · exact hedge.symm
              · exact (huv rfl).elim
            have hy_ne : y u ≠ y v := y.valid hadj
            have hne_or : w u ≠ y u ∨ w v ≠ y v := by
              by_contra hboth
              push Not at hboth
              exact hy_ne (hboth.1.symm.trans (hw_eq.trans hboth.2))
            refine Finset.card_pos.mpr ?_
            rcases hne_or with hu | hv
            · exact ⟨u, mem_filter.mpr ⟨Sym2.mem_toFinset.mpr hue, hu⟩⟩
            · exact ⟨v, mem_filter.mpr ⟨Sym2.mem_toFinset.mpr hve, hv⟩⟩
        _ = #(M.biUnion fun e ↦ e.toFinset.filter fun v ↦ w v ≠ y v) :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ #(univ.filter fun v ↦ w v ≠ y v) := Finset.card_le_card hsub
    exact hdist_le.trans ((minProperDist_le_paletteRadius (w := w)).trans
      (Finset.le_sup (hw_prof ▸ hm)))

/-- For any optimal profile `m ∈ feasibleProfilesOf G G.chromaticNumber.toNat`,
`Fintype.card V ≤ 2 * pairTokens m + G.chromaticNumber.toNat`. -/
lemma card_le_two_mul_pairTokens_add_of_feasible {V : Type*} [Fintype V]
    (G : SimpleGraph V) {m : Fin G.chromaticNumber.toNat → ℕ}
    (hm : m ∈ feasibleProfilesOf G G.chromaticNumber.toNat) :
    Fintype.card V ≤ 2 * pairTokens m + G.chromaticNumber.toNat := by
  have hsum := sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G _ hm)
  have hpos := feasible_profile_pos G hm
  calc Fintype.card V = ∑ i : Fin G.chromaticNumber.toNat, m i := hsum.symm
    _ ≤ ∑ i : Fin G.chromaticNumber.toNat, (2 * (m i / 2) + 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := hpos i
        omega
    _ = 2 * pairTokens m + G.chromaticNumber.toNat := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, pairTokens]

/-- A matching of size `q` in `Gᶜ` yields a proper coloring of `G` with `Fintype.card V - q`
colors, hence `Gᶜ.maxMatchingSize ≤ 2 * t` whenever
`Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t`. -/
theorem matchingNumber_compl_le_of_card_le_chromaticNumber_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ}
    (hcard : Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t) :
    Gᶜ.maxMatchingSize ≤ 2 * t := by
  classical
  obtain ⟨M, hM, hMcard⟩ := Gᶜ.exists_isMatchingSet_card_eq_maxMatchingSize
  have hex_endpts : ∀ e : M, ∃ uv : V × V, uv.1 ∈ e.1 ∧ uv.2 ∈ e.1 ∧ Gᶜ.Adj uv.1 uv.2 := by
    intro ⟨e, he⟩
    have hadj := hM.1 he
    induction e using Sym2.ind with | _ u v =>
    exact ⟨(u, v), Sym2.mem_mk_left u v, Sym2.mem_mk_right u v, hadj⟩
  choose endpts hend1 hend2 hadj_e using hex_endpts
  have hpair_uniq : ∀ (e₁ e₂ : M), (endpts e₁).2 = (endpts e₂).2 → e₁ = e₂ := by
    intro e₁ e₂ heq
    exact Subtype.ext (isMatchingSet_eq_of_mem hM e₁.2 e₂.2 (hend2 e₁) (heq ▸ hend2 e₂))
  have hfst_ne_snd : ∀ (e₁ e₂ : M), (endpts e₁).1 ≠ (endpts e₂).2 := by
    intro e₁ e₂ heq
    have he_eq : e₁ = e₂ :=
      Subtype.ext (isMatchingSet_eq_of_mem hM e₁.2 e₂.2 (hend1 e₁) (heq ▸ hend2 e₂))
    subst he_eq
    exact (hadj_e e₁).ne heq
  let dropped : Finset V := univ.image fun e : M ↦ (endpts e).2
  have hcard_dropped : #dropped = #M := by
    rw [Finset.card_image_of_injective _ hpair_uniq, Finset.card_univ, Fintype.card_coe]
  let kept : Finset V := univ \ dropped
  have hcard_kept : #kept = Fintype.card V - #M := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_dropped]
  let f : V → V := fun v ↦
    if hv : ∃ e : M, (endpts e).2 = v then (endpts hv.choose).1 else v
  have hf_mem_kept : ∀ v : V, f v ∈ kept := by
    intro v
    simp only [kept, mem_sdiff, mem_univ, true_and, dropped, mem_image, not_exists]
    dsimp [f]
    split_ifs with hv
    · intro e h
      exact hfst_ne_snd hv.choose e h.symm
    · intro e h
      exact hv ⟨e, h⟩
  have hf_not_adj : ∀ u v : V, f u = f v → ¬ G.Adj u v := by
    intro u v heq hadj
    dsimp [f] at heq
    split_ifs at heq with hu hv hv
    · have he_eq : hu.choose = hv.choose := Subtype.ext
        (isMatchingSet_eq_of_mem hM hu.choose.2 hv.choose.2
          (hend1 hu.choose) (heq ▸ hend1 hv.choose))
      have huv_eq : u = v := hu.choose_spec.symm.trans (congrArg (fun e : M ↦ (endpts e).2) he_eq
        |>.trans hv.choose_spec)
      exact hadj.ne huv_eq
    · have hadj_c : Gᶜ.Adj (endpts hu.choose).1 (endpts hu.choose).2 := hadj_e hu.choose
      rw [heq, hu.choose_spec, compl_adj] at hadj_c
      exact hadj_c.2 hadj.symm
    · have hadj_c : Gᶜ.Adj (endpts hv.choose).1 (endpts hv.choose).2 := hadj_e hv.choose
      rw [← heq, hv.choose_spec, compl_adj] at hadj_c
      exact hadj_c.2 hadj
    · rw [heq] at hadj
      exact hadj.ne rfl
  let e_kept : kept ≃ Fin (Fintype.card V - #M) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_kept)
  let c : G.Coloring (Fin (Fintype.card V - #M)) :=
    Coloring.mk (fun v ↦ e_kept ⟨f v, hf_mem_kept v⟩) fun huv hadj ↦
      hf_not_adj _ _ (congrArg Subtype.val (e_kept.injective hadj)) huv
  have hchr_le : G.chromaticNumber ≤ Fintype.card V - #M :=
    c.colorable.chromaticNumber_le.trans_eq (by simp)
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hcast : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat hne_top
  rw [← hcast] at hchr_le
  have hchr_nat : G.chromaticNumber.toNat ≤ Fintype.card V - #M := Nat.cast_le.mp hchr_le
  have htwo_mul : 2 * #M ≤ Fintype.card V := hM.two_mul_card_le_card
  rw [← hMcard]
  omega

/-- **Corollary 5.3** for weak villainy: if `weakVillainy G ≤ t`, then
either `G.maxMatchingSize ≤ t` (giving a vertex cover of `G` of size `≤ 2 * t`) or
`Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t` (giving `Gᶜ.maxMatchingSize ≤ 2 * t` and a
vertex cover of `Gᶜ` of size `≤ 4 * t`). -/
theorem structural_dichotomy_of_weakVillainy_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (hw : weakVillainy G ≤ t) :
    (G.maxMatchingSize ≤ t ∧ ∃ U : Finset V, G.IsVertexCover (U : Set V) ∧ #U ≤ 2 * t) ∨
      (Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t ∧ Gᶜ.maxMatchingSize ≤ 2 * t ∧
        ∃ U : Finset V, Gᶜ.IsVertexCover (U : Set V) ∧ #U ≤ 4 * t) := by
  by_cases hnu : G.maxMatchingSize ≤ t
  · obtain ⟨U, hUcov, hUcard⟩ := exists_isVertexCover_card_le_two_mul_maxMatchingSize G
    exact Or.inl ⟨hnu, U, hUcov, hUcard.trans (by omega)⟩
  · right
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    have hc : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hne_top
    obtain ⟨m, hm⟩ := (feasibleProfilesOf_nonempty_iff G G.chromaticNumber.toNat).mpr hc
    have hmin := (min_pairTokens_matchingNumber_le_weakVillainy G rfl hc hm).1.trans hw
    have hp_le : pairTokens m ≤ t := by
      by_contra hnot
      have hlt : t < min (pairTokens m) G.maxMatchingSize :=
        lt_min (Nat.lt_of_not_ge hnot) (Nat.lt_of_not_ge hnu)
      omega
    have hcard_le : Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t := by
      have := card_le_two_mul_pairTokens_add_of_feasible G hm
      omega
    have hnu_compl := matchingNumber_compl_le_of_card_le_chromaticNumber_add G hcard_le
    obtain ⟨U, hUcov, hUcard⟩ := exists_isVertexCover_card_le_two_mul_maxMatchingSize Gᶜ
    exact ⟨hcard_le, hnu_compl, U, hUcov, hUcard.trans (by omega)⟩

/-- **Corollary 5.3** for ordinary villainy. -/
theorem structural_dichotomy_of_villainy_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (hv : villainy G ≤ t) :
    (G.maxMatchingSize ≤ t ∧ ∃ U : Finset V, G.IsVertexCover (U : Set V) ∧ #U ≤ 2 * t) ∨
      (Fintype.card V ≤ G.chromaticNumber.toNat + 2 * t ∧ Gᶜ.maxMatchingSize ≤ 2 * t ∧
        ∃ U : Finset V, Gᶜ.IsVertexCover (U : Set V) ∧ #U ≤ 4 * t) :=
  structural_dichotomy_of_weakVillainy_le G ((weakVillainy_le_villainy G).trans hv)

/-- Permuting color labels preserves `repairRadiusOf`. -/
lemma repairRadiusOf_comp_perm {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (π : Equiv.Perm (Fin k)) (m : Fin k → ℕ) :
    repairRadiusOf G k (fun c ↦ m (π.symm c)) = repairRadiusOf G k m := by
  classical
  have hmem_iff : (fun c ↦ m (π.symm c)) ∈ feasibleProfilesOf G k ↔ m ∈ feasibleProfilesOf G k := by
    simp only [mem_feasibleProfilesOf_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Coloring.mk (fun v ↦ π.symm (y v)) fun huv ↦ π.symm.injective.ne (y.valid huv), ?_⟩
      change profile (π.symm ∘ y) = m
      rw [profile_comp_perm]
      ext c
      simpa using congrFun hy (π c)
    · rintro ⟨y, hy⟩
      refine ⟨Coloring.mk (fun v ↦ π (y v)) fun huv ↦ π.injective.ne (y.valid huv), ?_⟩
      change profile (π ∘ y) = fun c ↦ m (π.symm c)
      rw [profile_comp_perm]
      ext c
      exact congrFun hy (π.symm c)
  by_cases hp : m ∈ feasibleProfilesOf G k
  · have hp' : (fun c ↦ m (π.symm c)) ∈ feasibleProfilesOf G k := hmem_iff.mpr hp
    have hdist : ∀ w : V → Fin k,
        minProperDistWithProfile G k (fun c ↦ m (π.symm c)) (π ∘ w) =
          minProperDistWithProfile G k m w := by
      intro w
      apply le_antisymm
      · obtain ⟨y, hy, hEq⟩ := exists_properClassOf_hammingDist_eq hp w
        let y' : G.Coloring (Fin k) :=
          Coloring.mk (fun v ↦ π (y v)) fun huv ↦ π.injective.ne (y.valid huv)
        have hy' : y' ∈ properClassOf G k (fun c ↦ m (π.symm c)) := by
          rw [mem_properClassOf_iff]
          change profile (π ∘ y) = fun c ↦ m (π.symm c)
          rw [profile_comp_perm]
          ext c
          exact congrFun ((mem_properClassOf_iff G k m y).mp hy) (π.symm c)
        calc minProperDistWithProfile G k (fun c ↦ m (π.symm c)) (π ∘ w)
            ≤ hammingDist (π ∘ w) y' := minProperDistWithProfile_le _ hy'
          _ = hammingDist w y := hammingDist_comp (fun _ ↦ π) (fun _ ↦ π.injective)
          _ = minProperDistWithProfile G k m w := hEq
      · obtain ⟨y', hy', hEq⟩ := exists_properClassOf_hammingDist_eq hp' (π ∘ w)
        let y : G.Coloring (Fin k) :=
          Coloring.mk (fun v ↦ π.symm (y' v)) fun huv ↦ π.symm.injective.ne (y'.valid huv)
        have hy : y ∈ properClassOf G k m := by
          rw [mem_properClassOf_iff]
          change profile (π.symm ∘ y') = m
          rw [profile_comp_perm]
          ext c
          have h := congrFun ((mem_properClassOf_iff G k _ y').mp hy') (π c)
          simpa using h
        have hcomp : (fun v ↦ π.symm ((π ∘ w) v)) = w := by ext v; simp
        calc minProperDistWithProfile G k m w
            ≤ hammingDist w y := minProperDistWithProfile_le _ hy
          _ = hammingDist (π ∘ w) y' := by
              have h := hammingDist_comp (fun _ ↦ π.symm) (fun _ ↦ π.symm.injective)
                (x := π ∘ w) (y := y')
              change hammingDist (fun v ↦ π.symm ((π ∘ w) v)) y = hammingDist (π ∘ w) y' at h
              rw [hcomp] at h
              exact h
          _ = minProperDistWithProfile G k (fun c ↦ m (π.symm c)) (π ∘ w) := hEq
    apply le_antisymm
    · refine Finset.sup_le fun w hw ↦ ?_
      have hw' : π.symm ∘ w ∈ wordClass G k m := by
        rw [mem_wordClass_iff, profile_comp_perm]
        ext c
        simpa using congrFun ((mem_wordClass_iff G k _ w).mp hw) (π c)
      have hcomp : π ∘ (π.symm ∘ w) = w := by ext v; simp
      calc minProperDistWithProfile G k (fun c ↦ m (π.symm c)) w
          = minProperDistWithProfile G k (fun c ↦ m (π.symm c)) (π ∘ (π.symm ∘ w)) := by
              rw [hcomp]
        _ = minProperDistWithProfile G k m (π.symm ∘ w) := hdist _
        _ ≤ repairRadiusOf G k m := Finset.le_sup hw'
    · refine Finset.sup_le fun w hw ↦ ?_
      have hw' : π ∘ w ∈ wordClass G k (fun c ↦ m (π.symm c)) := by
        rw [mem_wordClass_iff, profile_comp_perm]
        ext c
        exact congrFun ((mem_wordClass_iff G k m w).mp hw) (π.symm c)
      calc minProperDistWithProfile G k m w
          = minProperDistWithProfile G k (fun c ↦ m (π.symm c)) (π ∘ w) := (hdist w).symm
        _ ≤ repairRadiusOf G k (fun c ↦ m (π.symm c)) := Finset.le_sup hw'
  · have hp' : (fun c ↦ m (π.symm c)) ∉ feasibleProfilesOf G k := fun h ↦ hp (hmem_iff.mp h)
    have hzero1 : repairRadiusOf G k (fun c ↦ m (π.symm c)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun w _ ↦ (minProperDistWithProfile_eq_zero_of_not_mem hp' w).le
    have hzero2 : repairRadiusOf G k m = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun w _ ↦ (minProperDistWithProfile_eq_zero_of_not_mem hp w).le
    rw [hzero1, hzero2]

end Dichotomy

section TypeDescriptions

/-- The type $\tau(v) = N_G(v) \cap U$ of a vertex `v` relative to `U : Finset V`. -/
def vertexType {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∩ U

/-- The type class $V_\tau = \{v \in V \setminus U \mid \tau(v) = \tau\}$. -/
def typeClass {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (τ : Finset V) : Finset V :=
  (univ \ U).filter fun v ↦ vertexType G U v = τ

/-- The size $n_\tau = |V_\tau|$ of type $\tau$ outside `U`. -/
def typeSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (τ : Finset V) : ℕ :=
  #(typeClass G U τ)

/-- The finset of nonempty vertex types outside `U`. -/
def nonemptyTypes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun τ ↦ (typeClass G U τ).Nonempty

@[simp]
lemma mem_typeClass_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U τ : Finset V) (v : V) :
    v ∈ typeClass G U τ ↔ v ∉ U ∧ vertexType G U v = τ := by
  simp [typeClass]

lemma typeClass_disjoint {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {τ₁ τ₂ : Finset V} (hne : τ₁ ≠ τ₂) :
    Disjoint (typeClass G U τ₁) (typeClass G U τ₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rw [mem_typeClass_iff] at hv₁ hv₂
  exact hne (hv₁.2.symm.trans hv₂.2)

lemma vertexType_mem_powerset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (v : V) :
    vertexType G U v ∈ U.powerset :=
  Finset.mem_powerset.mpr Finset.inter_subset_right

/-- The nonempty type classes partition `univ \ U`. -/
lemma biUnion_nonemptyTypes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    (nonemptyTypes G U).biUnion (typeClass G U) = univ \ U := by
  ext v
  simp only [mem_biUnion, nonemptyTypes, mem_filter, mem_powerset, mem_typeClass_iff, mem_sdiff,
    mem_univ, true_and]
  constructor
  · rintro ⟨τ, -, hv, -⟩; exact hv
  · intro hv
    refine ⟨vertexType G U v, ⟨Finset.inter_subset_right, ⟨v, ?_⟩⟩, hv, rfl⟩
    rw [mem_typeClass_iff]; exact ⟨hv, rfl⟩

/-- There are at most `2 ^ #U` nonempty vertex types outside `U`. -/
lemma card_nonemptyTypes_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    #(nonemptyTypes G U) ≤ 2 ^ #U :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powerset U)

/-- The type sizes of all nonempty types sum to `#(univ \ U)`. -/
lemma sum_typeSize_nonemptyTypes_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) :
    ∑ τ ∈ nonemptyTypes G U, typeSize G U τ = #(univ \ U) := by
  rw [← biUnion_nonemptyTypes G U, Finset.card_biUnion]
  · rfl
  · intro τ₁ _ τ₂ _ hne; exact typeClass_disjoint G U hne

/-- The subgroup $\Gamma \le \mathrm{Perm}(V)$ of vertex permutations fixing `U` pointwise and
preserving each outside type class $V_\tau$. -/
def typeAutomorphisms {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Subgroup (Equiv.Perm V) where
  carrier := {γ : Equiv.Perm V |
    (∀ u ∈ U, γ u = u) ∧ ∀ τ : Finset V, ∀ v ∈ typeClass G U τ, γ v ∈ typeClass G U τ}
  mul_mem' {γ₁ γ₂} h1 h2 := ⟨fun u hu ↦ by simp [h2.1 u hu, h1.1 u hu],
    fun τ v hv ↦ h1.2 τ (γ₂ v) (h2.2 τ v hv)⟩
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ hv ↦ hv⟩
  inv_mem' {γ} h := by
    refine ⟨fun u hu ↦ γ.injective (by simp [h.1 u hu]), fun τ v hv ↦ ?_⟩
    rw [mem_typeClass_iff] at hv ⊢
    have hnotU : γ⁻¹ v ∉ U := by
      intro hmem
      have happ : γ (γ⁻¹ v) = v := γ.apply_symm_apply v
      have hfix : γ (γ⁻¹ v) = γ⁻¹ v := h.1 _ hmem
      have h1 : γ (γ⁻¹ v) ∈ U := hfix.symm ▸ hmem
      exact hv.1 (happ ▸ h1)
    refine ⟨hnotU, ?_⟩
    have hmem_orig : γ⁻¹ v ∈ typeClass G U (vertexType G U (γ⁻¹ v)) :=
      (mem_typeClass_iff G U _ _).mpr ⟨hnotU, rfl⟩
    have hmem_img := (mem_typeClass_iff G U _ _).mp (h.2 _ (γ⁻¹ v) hmem_orig)
    have happ : γ (γ⁻¹ v) = v := γ.apply_symm_apply v
    rw [happ] at hmem_img
    exact hmem_img.2.symm.trans hv.2

lemma mem_typeAutomorphisms_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (γ : Equiv.Perm V) :
    γ ∈ typeAutomorphisms G U ↔
      (∀ u ∈ U, γ u = u) ∧ ∀ τ : Finset V, ∀ v ∈ typeClass G U τ, γ v ∈ typeClass G U τ :=
  Iff.rfl

/-- When $V \setminus U$ is an independent set or a clique, every element of `typeAutomorphisms G U`
is an automorphism of `G`. -/
def typeAutomorphisms.toGraphIso {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V}
    (hU : G.IsIndepSet (Uᶜ : Set V) ∨ G.IsClique (Uᶜ : Set V))
    (γ : typeAutomorphisms G U) : G ≃g G where
  toEquiv := γ.1
  map_rel_iff' {x y} := by
    have htype_eq : ∀ v : V, v ∉ U → γ.1 v ∉ U ∧ vertexType G U (γ.1 v) = vertexType G U v := by
      intro v hv
      have hmem := γ.2.2 (vertexType G U v) v ((mem_typeClass_iff G U _ v).mpr ⟨hv, rfl⟩)
      exact (mem_typeClass_iff G U _ _).mp hmem
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp [γ.2.1 x hx, γ.2.1 y hy]
    · obtain ⟨_, hty⟩ := htype_eq y hy
      have h1 : G.Adj (γ.1 x) (γ.1 y) ↔ x ∈ vertexType G U (γ.1 y) := by
        rw [γ.2.1 x hx, vertexType, mem_inter, mem_neighborFinset, adj_comm]
        exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
      have h2 : G.Adj x y ↔ x ∈ vertexType G U y := by
        rw [vertexType, mem_inter, mem_neighborFinset, adj_comm]
        exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
      rw [h1, h2, hty]
    · obtain ⟨_, htx⟩ := htype_eq x hx
      have h1 : G.Adj (γ.1 x) (γ.1 y) ↔ y ∈ vertexType G U (γ.1 x) := by
        rw [γ.2.1 y hy, vertexType, mem_inter, mem_neighborFinset]
        exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
      have h2 : G.Adj x y ↔ y ∈ vertexType G U x := by
        rw [vertexType, mem_inter, mem_neighborFinset]
        exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
      rw [h1, h2, htx]
    · obtain ⟨hγx, _⟩ := htype_eq x hx
      obtain ⟨hγy, _⟩ := htype_eq y hy
      by_cases heq : x = y
      · subst heq; simp
      · have hγne : γ.1 x ≠ γ.1 y := γ.1.injective.ne heq
        rcases hU with hind | hclq
        · simp [hind (Set.mem_compl hγx) (Set.mem_compl hγy) hγne,
            hind (Set.mem_compl hx) (Set.mem_compl hy) heq]
        · simp [hclq (Set.mem_compl hγx) (Set.mem_compl hγy) hγne,
            hclq (Set.mem_compl hx) (Set.mem_compl hy) heq]

/-- A type description of a word $x : V \to L$ relative to $U \subseteq V$, consisting of its
core restriction `core : U → L` and its label counts `counts τ i` on each type class $V_\tau$. -/
@[ext]
structure WordDescription {V : Type*} (U : Finset V) (L : Type*) where
  /-- Restriction of the word to `U`. -/
  core : U → L
  /-- Number of vertices in `typeClass G U τ` receiving label `i`. -/
  counts : Finset V → L → ℕ

instance {V : Type*} [Fintype V] (U : Finset V) (L : Type*)
    [Fintype L] [DecidableEq L] : DecidableEq (WordDescription U L) := fun A C ↦
  decidable_of_iff (A.core = C.core ∧ A.counts = C.counts)
    ⟨fun ⟨h1, h2⟩ ↦ WordDescription.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- The type description of `w : V → L` relative to `U`. -/
def descriptionOf {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → L) :
    WordDescription U L where
  core u := w u.1
  counts τ i := #((typeClass G U τ).filter fun v ↦ w v = i)

lemma sum_descriptionOf_counts {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (w : V → L) (τ : Finset V) :
    ∑ i : L, (descriptionOf G U w).counts τ i = typeSize G U τ := by
  dsimp [descriptionOf, typeSize]
  have h := Finset.card_eq_sum_card_fiberwise (s := typeClass G U τ) (t := (univ : Finset L))
    (f := w) (fun _ _ ↦ mem_univ _)
  exact h.symm

private abbrev DescFiber {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (z : V → L) : Type _ :=
  (U : Set V) ⊕ (Σ (p : U.powerset × L),
    {v : V // v ∈ (typeClass G U p.1.1).filter fun w ↦ z w = p.2})

private def descFiberToV {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {z : V → L} :
    DescFiber G U z → V
  | .inl u => u.1
  | .inr ⟨_, v⟩ => v.1

private lemma descFiberToV_bijective {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (z : V → L) :
    Function.Bijective (descFiberToV (G := G) (U := U) (z := z)) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ heq
    rcases s₁ with u₁ | ⟨⟨⟨τ₁, hτ₁⟩, i₁⟩, ⟨v₁, hv₁⟩⟩ <;>
      rcases s₂ with u₂ | ⟨⟨⟨τ₂, hτ₂⟩, i₂⟩, ⟨v₂, hv₂⟩⟩
    · exact congrArg Sum.inl (Subtype.ext heq)
    · dsimp [descFiberToV] at heq
      have hv₂' := (mem_typeClass_iff G U τ₂ v₂).mp (mem_filter.mp hv₂).1
      exact (hv₂'.1 (heq ▸ u₁.2)).elim
    · dsimp [descFiberToV] at heq
      have hv₁' := (mem_typeClass_iff G U τ₁ v₁).mp (mem_filter.mp hv₁).1
      exact (hv₁'.1 (heq.symm ▸ u₂.2)).elim
    · dsimp [descFiberToV] at heq
      subst heq
      have hv₁' := (mem_typeClass_iff G U τ₁ v₁).mp (mem_filter.mp hv₁).1
      have hv₂' := (mem_typeClass_iff G U τ₂ v₁).mp (mem_filter.mp hv₂).1
      have hτeq : τ₁ = τ₂ := hv₁'.2.symm.trans hv₂'.2
      have hieq : i₁ = i₂ := (mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2
      subst hτeq; subst hieq; rfl
  · intro v
    by_cases hvU : v ∈ U
    · exact ⟨.inl ⟨v, hvU⟩, rfl⟩
    · let τ : U.powerset := ⟨vertexType G U v, vertexType_mem_powerset G U v⟩
      have hmem : v ∈ (typeClass G U τ.1).filter fun w ↦ z w = z v :=
        mem_filter.mpr ⟨(mem_typeClass_iff G U τ.1 v).mpr ⟨hvU, rfl⟩, rfl⟩
      exact ⟨.inr ⟨(τ, z v), ⟨v, hmem⟩⟩, rfl⟩

/-- **Orbit equivalence**: Two maps $x, y : V \to L$ have the same type
description relative to `U` if and only if some permutation $\gamma \in \Gamma$ satisfies
$y = x \circ \gamma$. -/
theorem descriptionOf_eq_iff_exists_typeAutomorphism {V L : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (x y : V → L) :
    descriptionOf G U x = descriptionOf G U y ↔
      ∃ γ ∈ typeAutomorphisms G U, y = x ∘ γ := by
  constructor
  · intro hdesc
    have hcore : ∀ u : U, x u.1 = y u.1 := fun u ↦ congrFun (congrArg WordDescription.core hdesc) u
    have hcnt : ∀ (τ : Finset V) (i : L),
        #((typeClass G U τ).filter fun v ↦ y v = i) =
          #((typeClass G U τ).filter fun v ↦ x v = i) := fun τ i ↦
      (congrFun (congrFun (congrArg WordDescription.counts hdesc) τ) i).symm
    let e_y := Equiv.ofBijective _ (descFiberToV_bijective G U y)
    let e_x := Equiv.ofBijective _ (descFiberToV_bijective G U x)
    let e_cell : ∀ p : U.powerset × L,
        {v : V // v ∈ (typeClass G U p.1.1).filter fun w ↦ y w = p.2} ≃
          {v : V // v ∈ (typeClass G U p.1.1).filter fun w ↦ x w = p.2} := fun p ↦
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcnt p.1.1 p.2)
    let e_fiber : DescFiber G U y ≃ DescFiber G U x :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight e_cell)
    let γ : Equiv.Perm V := e_y.symm.trans (e_fiber.trans e_x)
    refine ⟨γ, ?_, ?_⟩
    · refine ⟨fun u hu ↦ ?_, fun τ v hv ↦ ?_⟩
      · have hpre : e_y.symm u = .inl ⟨u, hu⟩ := e_y.injective (by simp [e_y, descFiberToV])
        have hstep : e_fiber (e_y.symm u) = .inl ⟨u, hu⟩ := by rw [hpre]; rfl
        simp [γ, hstep, e_x, descFiberToV]
      · have hv_mem := (mem_typeClass_iff G U τ v).mp hv
        have hτ_mem : τ ∈ U.powerset :=
          Finset.mem_powerset.mpr (hv_mem.2 ▸ Finset.inter_subset_right)
        let p : U.powerset × L := (⟨τ, hτ_mem⟩, y v)
        have hv_filt : v ∈ (typeClass G U p.1.1).filter fun w ↦ y w = p.2 :=
          mem_filter.mpr ⟨hv, rfl⟩
        have hpre : e_y.symm v = .inr ⟨p, ⟨v, hv_filt⟩⟩ :=
          e_y.injective (by simp [e_y, descFiberToV])
        have hstep : e_fiber (e_y.symm v) = .inr ⟨p, e_cell p ⟨v, hv_filt⟩⟩ := by
          rw [hpre]; rfl
        have hγv : γ v = (e_cell p ⟨v, hv_filt⟩).1 := by
          simp [γ, hstep, e_x, descFiberToV]
        rw [hγv]
        exact (mem_filter.mp (e_cell p ⟨v, hv_filt⟩).2).1
    · ext v
      by_cases hvU : v ∈ U
      · have hpre : e_y.symm v = .inl ⟨v, hvU⟩ := e_y.injective (by simp [e_y, descFiberToV])
        have hstep : e_fiber (e_y.symm v) = .inl ⟨v, hvU⟩ := by rw [hpre]; rfl
        have hγv : γ v = v := by simp [γ, hstep, e_x, descFiberToV]
        simp only [Function.comp_apply, hγv]
        exact (hcore ⟨v, hvU⟩).symm
      · let τ : U.powerset := ⟨vertexType G U v, vertexType_mem_powerset G U v⟩
        let p : U.powerset × L := (τ, y v)
        have hv_filt : v ∈ (typeClass G U p.1.1).filter fun w ↦ y w = p.2 :=
          mem_filter.mpr ⟨(mem_typeClass_iff G U τ.1 v).mpr ⟨hvU, rfl⟩, rfl⟩
        have hpre : e_y.symm v = .inr ⟨p, ⟨v, hv_filt⟩⟩ :=
          e_y.injective (by simp [e_y, descFiberToV])
        have hstep : e_fiber (e_y.symm v) = .inr ⟨p, e_cell p ⟨v, hv_filt⟩⟩ := by
          rw [hpre]; rfl
        have hγv : γ v = (e_cell p ⟨v, hv_filt⟩).1 := by
          simp [γ, hstep, e_x, descFiberToV]
        simp only [Function.comp_apply, hγv]
        exact (mem_filter.mp (e_cell p ⟨v, hv_filt⟩).2).2.symm
  · rintro ⟨γ, hγ, rfl⟩
    have hinv : γ⁻¹ ∈ typeAutomorphisms G U := (typeAutomorphisms G U).inv_mem hγ
    ext u
    · simp [descriptionOf, hγ.1 u.1 u.2]
    · rename_i i
      rename' u => τ
      dsimp [descriptionOf]
      refine Finset.card_bij (fun v _ ↦ γ⁻¹ v) ?_ ?_ ?_
      · intro v hv
        rw [mem_filter] at hv ⊢
        have happ : γ (γ⁻¹ v) = v := γ.apply_symm_apply v
        exact ⟨hinv.2 τ v hv.1, by simp only [happ, hv.2]⟩
      · intro v₁ _ v₂ _ h; exact γ⁻¹.injective h
      · intro w hw
        rw [mem_filter] at hw
        exact ⟨γ w, mem_filter.mpr ⟨hγ.2 τ w hw.1, hw.2⟩, γ.symm_apply_apply w⟩

/-- Minimum Hamming distance $\delta(\mathcal A, \mathcal C)$ between realizations of two
type descriptions relative to `U`. -/
def descriptionDist {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (A C : WordDescription U L) : ℕ :=
  #(univ.filter fun u : U ↦ A.core u ≠ C.core u) +
    ∑ τ ∈ nonemptyTypes G U,
      (typeSize G U τ - ∑ i : L, min (A.counts τ i) (C.counts τ i))

/-- Every pair of realizations `x` of `A` and `y` of `C` satisfies
`descriptionDist G U A C ≤ hammingDist x y`. -/
theorem descriptionDist_le_hammingDist {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {A C : WordDescription U L} {x y : V → L}
    (hx : descriptionOf G U x = A) (hy : descriptionOf G U y = C) :
    descriptionDist G U A C ≤ hammingDist x y := by
  have hpart : (univ : Finset V) = U ∪ (nonemptyTypes G U).biUnion (typeClass G U) := by
    rw [biUnion_nonemptyTypes]; ext v; simp
  have hdisj_U : Disjoint U ((nonemptyTypes G U).biUnion (typeClass G U)) := by
    rw [biUnion_nonemptyTypes]; exact disjoint_sdiff
  have hdisj_T : ((nonemptyTypes G U : Set (Finset V))).PairwiseDisjoint (typeClass G U) :=
    fun τ₁ _ τ₂ _ hne ↦ typeClass_disjoint G U hne
  rw [hammingDist, hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj_U.mono (filter_subset _ _) (filter_subset _ _)),
    Finset.filter_biUnion, Finset.card_biUnion (fun τ₁ h1 τ₂ h2 hne ↦
      (hdisj_T h1 h2 hne).mono (filter_subset _ _) (filter_subset _ _))]
  dsimp [descriptionDist]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun τ _ ↦ ?_)
  · have hcore_x : ∀ u : U, x u.1 = A.core u := fun u ↦
      congrFun (congrArg WordDescription.core hx) u
    have hcore_y : ∀ u : U, y u.1 = C.core u := fun u ↦
      congrFun (congrArg WordDescription.core hy) u
    refine le_of_eq (Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_)
    · intro u hu
      have hne := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨u.2, by rwa [hcore_x, hcore_y]⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro v hv
      rcases mem_filter.mp hv with ⟨hvU, hne⟩
      exact ⟨⟨v, hvU⟩, mem_filter.mpr ⟨mem_univ _, by rwa [← hcore_x, ← hcore_y]⟩, rfl⟩
  · have hsplit : #((typeClass G U τ).filter fun v ↦ x v = y v) +
        #((typeClass G U τ).filter fun v ↦ ¬ x v = y v) = typeSize G U τ :=
      Finset.card_filter_add_card_filter_not (fun v ↦ x v = y v)
    have h_agree : #((typeClass G U τ).filter fun v ↦ x v = y v) ≤
        ∑ i : L, min (A.counts τ i) (C.counts τ i) := by
      have hfib : ((typeClass G U τ).filter fun v ↦ x v = y v) =
          (univ : Finset L).biUnion fun i ↦ (typeClass G U τ).filter fun v ↦ x v = i ∧ y v = i := by
        ext v; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun ⟨hvS, heq⟩ ↦ ⟨x v, hvS, rfl, heq.symm⟩,
          fun ⟨i, hvS, hxi, hyi⟩ ↦ ⟨hvS, hxi.trans hyi.symm⟩⟩
      rw [hfib, Finset.card_biUnion]
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        refine le_min ?_ ?_
        · have hcnt := congrFun (congrFun (congrArg WordDescription.counts hx) τ) i
          rw [← hcnt]
          exact Finset.card_le_card fun v hv ↦ by
            simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
        · have hcnt := congrFun (congrFun (congrArg WordDescription.counts hy) τ) i
          rw [← hcnt]
          exact Finset.card_le_card fun v hv ↦ by
            simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.2⟩
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          hne ((mem_filter.mp hv₁).2.1.symm.trans (mem_filter.mp hv₂).2.1)
    omega

/-- For any fixed realization `x` of `A` and any realizable description `C`, there exists a
realization `y` of `C` achieving `hammingDist x y = descriptionDist G U A C`. -/
theorem exists_realization_hammingDist_eq_descriptionDist {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {A C : WordDescription U L} {x y₀ : V → L}
    (hx : descriptionOf G U x = A) (hy₀ : descriptionOf G U y₀ = C) :
    ∃ y : V → L, descriptionOf G U y = C ∧ hammingDist x y = descriptionDist G U A C := by
  have hcnt_x : ∀ τ i, #((typeClass G U τ).filter fun v ↦ x v = i) = A.counts τ i := fun τ i ↦
    congrFun (congrFun (congrArg WordDescription.counts hx) τ) i
  have hsum_C : ∀ τ, ∑ i : L, C.counts τ i = typeSize G U τ := fun τ ↦ by
    have h := sum_descriptionOf_counts G U y₀ τ
    rwa [hy₀] at h
  have hex_M : ∀ (τ : Finset V) (i : L),
      ∃ M : Finset V, M ⊆ (typeClass G U τ).filter (fun v ↦ x v = i) ∧
        #M = min (A.counts τ i) (C.counts τ i) := fun τ i ↦
    Finset.exists_subset_card_eq ((Nat.min_le_left _ _).trans_eq (hcnt_x τ i).symm)
  choose M hM_sub hM_card using hex_M
  let matched : Finset V → Finset V := fun τ ↦ (univ : Finset L).biUnion (M τ)
  have hM_disj : ∀ τ, ((univ : Finset L) : Set L).PairwiseDisjoint (M τ) := by
    intro τ i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((mem_filter.mp (hM_sub τ i₁ hv₁)).2.symm.trans (mem_filter.mp (hM_sub τ i₂ hv₂)).2)
  have hcard_matched : ∀ τ, #(matched τ) = ∑ i : L, min (A.counts τ i) (C.counts τ i) := by
    intro τ
    rw [Finset.card_biUnion (hM_disj τ)]
    exact Finset.sum_congr rfl fun i _ ↦ hM_card τ i
  have hmatched_sub : ∀ τ, matched τ ⊆ typeClass G U τ := by
    intro τ v hv
    rcases mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact (mem_filter.mp (hM_sub τ i hvi)).1
  let rem : Finset V → Finset V := fun τ ↦ typeClass G U τ \ matched τ
  let RemTok := fun τ : Finset V ↦ Σ i : L, Fin (C.counts τ i - min (A.counts τ i) (C.counts τ i))
  have hcard_rem : ∀ τ, Fintype.card (rem τ) = Fintype.card (RemTok τ) := by
    intro τ
    rw [Fintype.card_coe]
    dsimp [rem, RemTok]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hmatched_sub τ), hcard_matched τ]
    simp only [Fintype.card_sigma, Fintype.card_fin]
    change typeSize G U τ - ∑ i : L, min (A.counts τ i) (C.counts τ i) = _
    rw [← hsum_C τ, ← Finset.sum_tsub_distrib _ (fun i _ ↦ Nat.min_le_right _ _)]
  let e_rem : ∀ τ : Finset V, rem τ ≃ RemTok τ := fun τ ↦ Fintype.equivOfCardEq (hcard_rem τ)
  let y : V → L := fun v ↦
    if hvU : v ∈ U then C.core ⟨v, hvU⟩
    else
      let τ := vertexType G U v
      if hvm : v ∈ matched τ then x v
      else
        have hvr : v ∈ rem τ := mem_sdiff.mpr
          ⟨(mem_typeClass_iff G U τ v).mpr ⟨hvU, rfl⟩, hvm⟩
        (e_rem τ ⟨v, hvr⟩).1
  have hy_in_U : ∀ {v : V} (hvU : v ∈ U), y v = C.core ⟨v, hvU⟩ := fun hvU ↦ by
    simp only [y, hvU, ↓reduceDIte]
  have hy_matched : ∀ {v : V} {τ : Finset V}, v ∈ typeClass G U τ → v ∈ matched τ → y v = x v := by
    intro v τ hvτ hvm
    obtain ⟨hvU, hτv⟩ := (mem_typeClass_iff G U τ v).mp hvτ
    have hvm' : v ∈ matched (vertexType G U v) := hτv.symm ▸ hvm
    simp only [y, hvU, hvm', ↓reduceDIte]
  have hy_rem : ∀ {v : V} {τ : Finset V} (hvr : v ∈ rem τ),
      y v = (e_rem τ ⟨v, hvr⟩).1 := by
    intro v τ hvr
    obtain ⟨hvτ, hvm⟩ := mem_sdiff.mp hvr
    obtain ⟨hvU, hτv⟩ := (mem_typeClass_iff G U τ v).mp hvτ
    have hvm' : v ∉ matched (vertexType G U v) := hτv.symm ▸ hvm
    simp only [y, hvU, hvm', ↓reduceDIte]
    subst hτv
    rfl
  have hy_desc : descriptionOf G U y = C := by
    ext u
    · simp [descriptionOf, hy_in_U u.2]
    · rename_i i
      rename' u => τ
      dsimp [descriptionOf]
      have h_eq : (typeClass G U τ).filter (fun v ↦ y v = i) =
          M τ i ∪ (rem τ).filter (fun v ↦ y v = i) := by
        ext v
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hvτ, hyi⟩
          by_cases hvm : v ∈ matched τ
          · left
            rcases mem_biUnion.mp hvm with ⟨i', _, hvi'⟩
            have hy_eq_x := hy_matched hvτ hvm
            have hxi' : x v = i' := (mem_filter.mp (hM_sub τ i' hvi')).2
            have hi_eq : i' = i := hxi'.symm.trans (hy_eq_x.symm.trans hyi)
            exact hi_eq ▸ hvi'
          · right
            exact ⟨mem_sdiff.mpr ⟨hvτ, hvm⟩, hyi⟩
        · rintro (hvM | ⟨hvr, hyi⟩)
          · have hv_filt := hM_sub τ i hvM
            have hvτ : v ∈ typeClass G U τ := (mem_filter.mp hv_filt).1
            have hvm : v ∈ matched τ := mem_biUnion.mpr ⟨i, mem_univ _, hvM⟩
            refine ⟨hvτ, (hy_matched hvτ hvm).trans (mem_filter.mp hv_filt).2⟩
          · exact ⟨(mem_sdiff.mp hvr).1, hyi⟩
      rw [h_eq, Finset.card_union_of_disjoint]
      · have hrem_card : #((rem τ).filter fun v ↦ y v = i) =
            C.counts τ i - min (A.counts τ i) (C.counts τ i) := by
          rw [Finset.card_bij
            (t := (univ : Finset (Fin (C.counts τ i - min (A.counts τ i) (C.counts τ i)))))
            (fun v hv ↦ ⟨(e_rem τ ⟨v, (mem_filter.mp hv).1⟩).2.1, by
              have hvr := (mem_filter.mp hv).1
              have hi : (e_rem τ ⟨v, hvr⟩).1 = i := (hy_rem hvr).symm.trans (mem_filter.mp hv).2
              simpa [hi] using (e_rem τ ⟨v, hvr⟩).2.2⟩) ?_ ?_ ?_]
          · simp
          · intro _ _; exact mem_univ _
          · intro v₁ hv₁ v₂ hv₂ h
            have hvr₁ := (mem_filter.mp hv₁).1
            have hvr₂ := (mem_filter.mp hv₂).1
            have hi₁ : (e_rem τ ⟨v₁, hvr₁⟩).1 = i := (hy_rem hvr₁).symm.trans (mem_filter.mp hv₁).2
            have hi₂ : (e_rem τ ⟨v₂, hvr₂⟩).1 = i := (hy_rem hvr₂).symm.trans (mem_filter.mp hv₂).2
            have hval : ((e_rem τ ⟨v₁, hvr₁⟩).2.1 : ℕ) = ((e_rem τ ⟨v₂, hvr₂⟩).2.1 : ℕ) := by
              have := congrArg Fin.val h
              dsimp only at this
              exact this
            have heq_tok : e_rem τ ⟨v₁, hvr₁⟩ = e_rem τ ⟨v₂, hvr₂⟩ := by
              rcases h1 : e_rem τ ⟨v₁, hvr₁⟩ with ⟨c₁, j₁⟩
              rcases h2 : e_rem τ ⟨v₂, hvr₂⟩ with ⟨c₂, j₂⟩
              rw [h1] at hi₁ hval; rw [h2] at hi₂ hval
              subst hi₁ hi₂; congr 1; ext; exact hval
            exact congrArg Subtype.val ((e_rem τ).injective heq_tok)
          · intro j _
            let v_sub : rem τ := (e_rem τ).symm ⟨i, j⟩
            have hy_eq : y v_sub.1 = i := by
              rw [hy_rem v_sub.2]
              exact congrArg Sigma.fst ((e_rem τ).apply_symm_apply ⟨i, j⟩)
            refine ⟨v_sub.1, mem_filter.mpr ⟨v_sub.2, hy_eq⟩, ?_⟩
            ext
            have h_app : e_rem τ ⟨v_sub.1, v_sub.2⟩ = ⟨i, j⟩ :=
              (e_rem τ).apply_symm_apply ⟨i, j⟩
            exact congrArg (fun t : RemTok τ ↦ t.2.1) h_app
        rw [hM_card τ i, hrem_card]
        omega
      · exact Finset.disjoint_left.mpr fun v hvM hvr ↦
          (mem_sdiff.mp (mem_filter.mp hvr).1).2 (mem_biUnion.mpr ⟨i, mem_univ _, hvM⟩)
  refine ⟨y, hy_desc, le_antisymm ?_ (descriptionDist_le_hammingDist G U hx hy_desc)⟩
  have hpart : (univ : Finset V) = U ∪ (nonemptyTypes G U).biUnion (typeClass G U) := by
    rw [biUnion_nonemptyTypes]; ext v; simp
  have hdisj_U : Disjoint U ((nonemptyTypes G U).biUnion (typeClass G U)) := by
    rw [biUnion_nonemptyTypes]; exact disjoint_sdiff
  have hdisj_T : ((nonemptyTypes G U : Set (Finset V))).PairwiseDisjoint (typeClass G U) :=
    fun τ₁ _ τ₂ _ hne ↦ typeClass_disjoint G U hne
  rw [hammingDist, hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj_U.mono (filter_subset _ _) (filter_subset _ _)),
    Finset.filter_biUnion, Finset.card_biUnion (fun τ₁ h1 τ₂ h2 hne ↦
      (hdisj_T h1 h2 hne).mono (filter_subset _ _) (filter_subset _ _))]
  dsimp [descriptionDist]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun τ _ ↦ ?_)
  · have hcore_x : ∀ u : U, x u.1 = A.core u := fun u ↦
      congrFun (congrArg WordDescription.core hx) u
    refine le_of_eq (Finset.card_bij (fun v _ ↦ (⟨v, (mem_filter.mp ‹_›).1⟩ : U)) ?_ ?_ ?_)
    · intro v hv
      rcases mem_filter.mp hv with ⟨hvU, hne⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hy_in_U hvU] at hne
      rwa [← hcore_x ⟨v, hvU⟩]
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro u hu
      have hne := (mem_filter.mp hu).2
      refine ⟨u.1, mem_filter.mpr ⟨u.2, ?_⟩, rfl⟩
      rw [hy_in_U u.2]
      rwa [hcore_x u]
  · have hsub_rem : (typeClass G U τ).filter (fun v ↦ x v ≠ y v) ⊆ rem τ := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvτ, hne⟩
      exact mem_sdiff.mpr ⟨hvτ, fun hvm ↦ hne (hy_matched hvτ hvm).symm⟩
    calc #((typeClass G U τ).filter fun v ↦ x v ≠ y v) ≤ #(rem τ) := Finset.card_le_card hsub_rem
      _ = typeSize G U τ - ∑ i : L, min (A.counts τ i) (C.counts τ i) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hmatched_sub τ), hcard_matched τ]
          rfl

/-- **Lemma 5.4**: For any fixed realization `x` of `A` and any
realizable description `C` (witnessed by `y₀`), `descriptionDist G U A C` equals the minimum
`hammingDist x y` over all realizations `y` of `C`. -/
theorem descriptionDist_eq_inf {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {A C : WordDescription U L} {x y₀ : V → L}
    (hx : descriptionOf G U x = A) (hy₀ : descriptionOf G U y₀ = C) :
    descriptionDist G U A C =
      ((univ : Finset (V → L)).filter fun y ↦ descriptionOf G U y = C).inf'
        ⟨y₀, mem_filter.mpr ⟨mem_univ _, hy₀⟩⟩ (fun y ↦ hammingDist x y) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun y hy ↦ ?_
    exact descriptionDist_le_hammingDist G U hx (mem_filter.mp hy).2
  · obtain ⟨y, hyC, hdist⟩ := exists_realization_hammingDist_eq_descriptionDist G U hx hy₀
    rw [← hdist]
    exact Finset.inf'_le (fun y ↦ hammingDist x y) (mem_filter.mpr ⟨mem_univ y, hyC⟩)

end TypeDescriptions

end Papers.arxiv_2610_13556
