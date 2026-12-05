module

public import Papers.arxiv_2608_15344.CantorIndependent

import PaperLib.Dynamics.OrbitEquivalence.EssentiallyFree

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Algebraic Path Decoder and Borel Measurability

Formalization of the algebraic decoder $c : \mathbb{R} \to \mathcal{V}$ and its Borel
measurability from Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time Markov process
without wide-sense regenerative structure* (`arXiv:2608.15344`, Section 4 Lemma 1 and Section 6.1).

## Source correspondence

- `aap-template.tex`:
  - Section 4, Lemma 1: `IsSimplePath`, `pathLength`, `algebraicDecoder`,
    `algebraicDecoder_spec`.
  - Section 6.1 (`Measurability in Lemma \ref{lem_decode}`): `vertexLexLT`, `DirectedEdge`,
    `edgeLexLT`, `SignedEdgeTuple`, `IsValidSignedTuple`, `SignedEdgeData`, `signedEdgeSum`,
    `measurableEmbedding_signedEdgeSum`, `commonIncoming`, `lexSelector`, `measurable_lexSelector`,
    `measurable_algebraicDecoder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory Set Topology

/-! ### Lexicographic Orders on $\mathcal{V}$ and $\mathcal{E}$ -/

/-- Strict lexicographic order $\prec$ on $\mathcal{V} = \{0, 1\}^{\mathbb{N}}$. -/
def vertexLexLT (u v : VertexSpace) : Prop :=
  ∃ k : ℕ, (∀ j < k, u j = v j) ∧ u k = false ∧ v k = true

theorem vertexLexLT_irrefl (u : VertexSpace) : ¬ vertexLexLT u u := by
  rintro ⟨k, _, h0, h1⟩; rw [h0] at h1; cases h1

theorem vertexLexLT_trans {u v w : VertexSpace}
    (huv : vertexLexLT u v) (hvw : vertexLexLT v w) : vertexLexLT u w := by
  rcases huv with ⟨k₁, heq₁, hu, hv₁⟩
  rcases hvw with ⟨k₂, heq₂, hv₂, hw⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), hu, heq₂ k₁ hlt ▸ hv₁⟩
  · rw [hv₁] at hv₂; cases hv₂
  · exact ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), (heq₁ k₂ hgt).symm ▸ hv₂, hw⟩

private theorem vertexLexLT_asymm {u v : VertexSpace} (huv : vertexLexLT u v) :
    ¬ vertexLexLT v u :=
  fun hvu ↦ vertexLexLT_irrefl u (vertexLexLT_trans huv hvu)

theorem vertexLexLT_trichotomous (u v : VertexSpace) :
    vertexLexLT u v ∨ u = v ∨ vertexLexLT v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hex : ∃ k : ℕ, u k ≠ v k := Function.ne_iff.mp huv
    let k := Nat.find hex
    have hk : u k ≠ v k := Nat.find_spec hex
    have hlt : ∀ j < k, u j = v j := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
    cases hu : u k <;> cases hv : v k
    · exact absurd (hu.trans hv.symm) hk
    · exact Or.inl ⟨k, hlt, hu, hv⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hlt j hj).symm, hv, hu⟩)
    · exact absurd (hu.trans hv.symm) hk

theorem measurableSet_vertexLexLT :
    MeasurableSet {p : VertexSpace × VertexSpace | vertexLexLT p.1 p.2} := by
  have heq : {p : VertexSpace × VertexSpace | vertexLexLT p.1 p.2} =
      ⋃ k : ℕ,
        ((⋂ j ∈ Finset.range k, {p : VertexSpace × VertexSpace | p.1 j = p.2 j}) ∩
          {p : VertexSpace × VertexSpace | p.1 k = false}) ∩
        {p : VertexSpace × VertexSpace | p.2 k = true} := by
    ext p; simp only [mem_ofPred_eq, vertexLexLT, mem_iUnion, mem_inter_iff, mem_iInter,
      Finset.mem_range, and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact Finset.measurableSet_biInter (Finset.range k) fun j _ ↦
      (isClosed_eq ((continuous_apply j).comp continuous_fst)
        ((continuous_apply j).comp continuous_snd)).measurableSet
  · exact (isClosed_eq ((continuous_apply k).comp continuous_fst) continuous_const).measurableSet
  · exact (isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const).measurableSet

private theorem measurableSet_eq_vertex {α : Type*} [MeasurableSpace α]
    {f g : α → VertexSpace} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : α | f x = g x} :=
  (hf.prodMk hg) (isClosed_eq continuous_fst continuous_snd).measurableSet

private theorem measurableSet_lex_vertex {α : Type*} [MeasurableSpace α]
    {f g : α → VertexSpace} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : α | vertexLexLT (f x) (g x)} :=
  (hf.prodMk hg) measurableSet_vertexLexLT

/-- Space of non-loop directed edges $\mathcal{E} = \{(u, v) \in \mathcal{V}^2 : u \neq v\}$. -/
abbrev DirectedEdge := {e : VertexSpace × VertexSpace // e.1 ≠ e.2}

theorem measurableSet_directedEdge :
    MeasurableSet {e : VertexSpace × VertexSpace | e.1 ≠ e.2} :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

private local instance instStandardBorelSpaceDirectedEdge :
    StandardBorelSpace DirectedEdge :=
  measurableSet_directedEdge.standardBorel

/-- Induced strict lexicographic order $\prec_{\mathcal{E}}$ on non-loop directed edges. -/
def edgeLexLT (e₁ e₂ : DirectedEdge) : Prop :=
  vertexLexLT e₁.1.1 e₂.1.1 ∨ (e₁.1.1 = e₂.1.1 ∧ vertexLexLT e₁.1.2 e₂.1.2)

theorem edgeLexLT_irrefl (e : DirectedEdge) : ¬ edgeLexLT e e := by
  rintro (h | ⟨_, h⟩) <;> exact vertexLexLT_irrefl _ h

theorem edgeLexLT_trans {e₁ e₂ e₃ : DirectedEdge}
    (h₁₂ : edgeLexLT e₁ e₂) (h₂₃ : edgeLexLT e₂ e₃) : edgeLexLT e₁ e₃ := by
  rcases h₁₂ with h1 | ⟨heq1, h1⟩ <;> rcases h₂₃ with h2 | ⟨heq2, h2⟩
  · exact Or.inl (vertexLexLT_trans h1 h2)
  · rw [heq2] at h1; exact Or.inl h1
  · rw [← heq1] at h2; exact Or.inl h2
  · exact Or.inr ⟨heq1.trans heq2, vertexLexLT_trans h1 h2⟩

private theorem edgeLexLT_asymm {e₁ e₂ : DirectedEdge} (h₁₂ : edgeLexLT e₁ e₂) :
    ¬ edgeLexLT e₂ e₁ :=
  fun h₂₁ ↦ edgeLexLT_irrefl e₁ (edgeLexLT_trans h₁₂ h₂₁)

theorem edgeLexLT_trichotomous (e₁ e₂ : DirectedEdge) :
    edgeLexLT e₁ e₂ ∨ e₁ = e₂ ∨ edgeLexLT e₂ e₁ := by
  rcases vertexLexLT_trichotomous e₁.1.1 e₂.1.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases vertexLexLT_trichotomous e₁.1.2 e₂.1.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Subtype.ext (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

theorem measurableSet_edgeLexLT :
    MeasurableSet {p : DirectedEdge × DirectedEdge | edgeLexLT p.1 p.2} := by
  have h11 : Measurable (fun p : DirectedEdge × DirectedEdge ↦ p.1.1.1) :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
  have h21 : Measurable (fun p : DirectedEdge × DirectedEdge ↦ p.2.1.1) :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)
  have h12 : Measurable (fun p : DirectedEdge × DirectedEdge ↦ p.1.1.2) :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)
  have h22 : Measurable (fun p : DirectedEdge × DirectedEdge ↦ p.2.1.2) :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
  have heq : {p : DirectedEdge × DirectedEdge | edgeLexLT p.1 p.2} =
      {p | vertexLexLT p.1.1.1 p.2.1.1} ∪
        ({p | p.1.1.1 = p.2.1.1} ∩ {p | vertexLexLT p.1.1.2 p.2.1.2}) := by ext p; rfl
  rw [heq]
  exact (measurableSet_lex_vertex h11 h21).union
    ((measurableSet_eq_vertex h11 h21).inter (measurableSet_lex_vertex h12 h22))

/-! ### Signed Edge Tuples $\mathcal{D}_{m,n}$ and $\mathcal{D}$ -/

/-- Ambient space $\bigsqcup_{m, n \ge 0} (\mathcal{E}^m \times \mathcal{E}^n)$ of ordered pairs
of finite tuples of non-loop directed edges. -/
abbrev SignedEdgeTuple :=
  Σ p : ℕ × ℕ, (Fin p.1 → DirectedEdge) × (Fin p.2 → DirectedEdge)

private local instance instStandardBorelSpaceSignedEdgeTuple :
    StandardBorelSpace SignedEdgeTuple :=
  MeasureTheory.standardBorelSpace_sigma
    (fun p : ℕ × ℕ ↦ (Fin p.1 → DirectedEdge) × (Fin p.2 → DirectedEdge))

/-- Validity predicate cutting out $\mathcal{D}_{m,n} \subset \mathcal{E}^m \times \mathcal{E}^n$:
both edge lists are strictly increasing under `edgeLexLT` and pairwise disjoint. -/
def IsValidSignedTuple (δ : SignedEdgeTuple) : Prop :=
  (∀ i j : Fin δ.1.1, i < j → edgeLexLT (δ.2.1 i) (δ.2.1 j)) ∧
    (∀ i j : Fin δ.1.2, i < j → edgeLexLT (δ.2.2 i) (δ.2.2 j)) ∧
    (∀ (i : Fin δ.1.1) (j : Fin δ.1.2), δ.2.1 i ≠ δ.2.2 j)

private theorem measurableSet_isValidSignedTuple_fiber (p : ℕ × ℕ) :
    MeasurableSet
      {x : (Fin p.1 → DirectedEdge) × (Fin p.2 → DirectedEdge) | IsValidSignedTuple ⟨p, x⟩} := by
  let X := (Fin p.1 → DirectedEdge) × (Fin p.2 → DirectedEdge)
  have heq : {x : X | IsValidSignedTuple ⟨p, x⟩} =
      ((⋂ (i : Fin p.1) (j : Fin p.1) (_ : i < j),
          (fun x : X ↦ (x.1 i, x.1 j)) ⁻¹' {q : DirectedEdge × DirectedEdge | edgeLexLT q.1 q.2}) ∩
        (⋂ (i : Fin p.2) (j : Fin p.2) (_ : i < j),
          (fun x : X ↦ (x.2 i, x.2 j)) ⁻¹' {q : DirectedEdge × DirectedEdge | edgeLexLT q.1 q.2})) ∩
      (⋂ (i : Fin p.1) (j : Fin p.2),
        ({x : X | (x.1 i).1.1 = (x.2 j).1.1} ∩ {x : X | (x.1 i).1.2 = (x.2 j).1.2})ᶜ) := by
    ext x; simp only [IsValidSignedTuple, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_compl_iff, ne_eq, Subtype.ext_iff, Prod.ext_iff, and_assoc]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        ((measurable_pi_apply i).comp measurable_fst |>.prodMk
          ((measurable_pi_apply j).comp measurable_fst)) measurableSet_edgeLexLT
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        ((measurable_pi_apply i).comp measurable_snd |>.prodMk
          ((measurable_pi_apply j).comp measurable_snd)) measurableSet_edgeLexLT
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    have hi : Measurable (fun x : X ↦ (x.1 i).1) :=
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)
    have hj : Measurable (fun x : X ↦ (x.2 j).1) :=
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
    exact ((measurableSet_eq_vertex (measurable_fst.comp hi) (measurable_fst.comp hj)).inter
      (measurableSet_eq_vertex (measurable_snd.comp hi) (measurable_snd.comp hj))).compl

theorem measurableSet_isValidSignedTuple :
    MeasurableSet {δ : SignedEdgeTuple | IsValidSignedTuple δ} := by
  unfold Sigma.instMeasurableSpace
  rw [MeasurableSpace.measurableSet_iInf]
  exact measurableSet_isValidSignedTuple_fiber

/-- Standard Borel space $\mathcal{D} = \bigsqcup_{m, n \ge 0} \mathcal{D}_{m,n}$. -/
abbrev SignedEdgeData := {δ : SignedEdgeTuple // IsValidSignedTuple δ}

private local instance instStandardBorelSpaceSignedEdgeData :
    StandardBorelSpace SignedEdgeData :=
  measurableSet_isValidSignedTuple.standardBorel

/-! ### Signed Edge-Length Difference $d : \mathcal{D} \to \mathbb{R}$ and Lusin–Suslin Inverse -/

private noncomputable def signedEdgeSumRaw (δ : SignedEdgeTuple) : ℝ :=
  (∑ i : Fin δ.1.1, edgeLen (δ.2.1 i).1) - (∑ j : Fin δ.1.2, edgeLen (δ.2.2 j).1)

/-- Signed edge-length difference $d(\delta) = \sum_{i=1}^m l(e_i) - \sum_{j=1}^n l(f_j)$ on
$\mathcal{D}$. -/
noncomputable def signedEdgeSum (δ : SignedEdgeData) : ℝ :=
  (∑ i : Fin δ.1.1.1, edgeLen (δ.1.2.1 i).1) - (∑ j : Fin δ.1.1.2, edgeLen (δ.1.2.2 j).1)

private theorem measurable_signedEdgeSumRaw : Measurable signedEdgeSumRaw := by
  refine Measurable.of_comap_le (le_iInf fun p ↦ MeasurableSpace.comap_le_iff_le_map.2 ?_)
  change Measurable (fun x : (Fin p.1 → DirectedEdge) × (Fin p.2 → DirectedEdge) ↦
    (∑ i : Fin p.1, edgeLen (x.1 i).1) - (∑ j : Fin p.2, edgeLen (x.2 j).1))
  refine Measurable.sub ?_ ?_
  · exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_edgeLen.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  · exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_edgeLen.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_signedEdgeSum : Measurable signedEdgeSum :=
  measurable_signedEdgeSumRaw.comp measurable_subtype_coe

private theorem strictMono_edgeLexLT_injective {m : ℕ} {f : Fin m → DirectedEdge}
    (hf : ∀ i j : Fin m, i < j → edgeLexLT (f i) (f j)) : Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ hf i j hlt) (edgeLexLT_irrefl _)
  · rfl
  · exact absurd (hij ▸ hf j i hgt) (edgeLexLT_irrefl _)

private theorem strictMono_fin_eq_of_image_eq [DecidableEq DirectedEdge] {m₁ m₂ : ℕ}
    {f₁ : Fin m₁ → DirectedEdge} {f₂ : Fin m₂ → DirectedEdge}
    (hf₁ : ∀ i j : Fin m₁, i < j → edgeLexLT (f₁ i) (f₁ j))
    (hf₂ : ∀ i j : Fin m₂, i < j → edgeLexLT (f₂ i) (f₂ j))
    (himg : Finset.univ.image f₁ = Finset.univ.image f₂) :
    ∃ h : m₁ = m₂, ∀ i : Fin m₁, f₁ i = f₂ (finCongr h i) := by
  have hinj₁ := strictMono_edgeLexLT_injective hf₁
  have hinj₂ := strictMono_edgeLexLT_injective hf₂
  have hm : m₁ = m₂ := by
    have hcard := congrArg Finset.card himg
    rwa [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, Finset.card_fin] at hcard
  subst hm
  refine ⟨rfl, fun i ↦ ?_⟩
  rcases i with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    change ∀ y < k, ∀ (hy : y < m₁), f₁ ⟨y, hy⟩ = f₂ ⟨y, hy⟩ at ih
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp
      (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin m₁)))
    rcases lt_trichotomy j₂.1 k with hlt | heq | hgt
    · have hj_eq : j₂ = ⟨k, hk⟩ := hinj₁ ((ih j₂.1 hlt (j₂.1.lt_of_lt_of_le hlt hk.le)).trans hj₂)
      have hval := congrArg Fin.val hj_eq; dsimp at hval; omega
    · have hj₂_eq : j₂ = ⟨k, hk⟩ := Fin.ext heq
      exact hj₂.symm.trans (congrArg f₂ hj₂_eq)
    · obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp
        (himg.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin m₁)))
      rcases lt_trichotomy j₁.1 k with hlt₁ | heq₁ | hgt₁
      · have hj_eq : j₁ = ⟨k, hk⟩ :=
          hinj₂ ((ih j₁.1 hlt₁ (j₁.1.lt_of_lt_of_le hlt₁ hk.le)).symm.trans hj₁)
        have hval := congrArg Fin.val hj_eq; dsimp at hval; omega
      · have hj₁_eq : j₁ = ⟨k, hk⟩ := Fin.ext heq₁
        have hj₂_eq : (⟨k, hk⟩ : Fin m₁) = j₂ :=
          hinj₂ (hj₁.symm.trans ((congrArg f₁ hj₁_eq).trans hj₂.symm))
        have hval := congrArg Fin.val hj₂_eq; dsimp at hval; omega
      · have h1 := hf₁ ⟨k, hk⟩ j₁ (Fin.mk_lt_mk.mpr hgt₁)
        have h2 := hf₂ ⟨k, hk⟩ j₂ (Fin.mk_lt_mk.mpr hgt)
        rw [← hj₂, hj₁] at h1
        exact absurd h1 (edgeLexLT_asymm h2)

theorem signedEdgeSum_injective : Function.Injective signedEdgeSum := by
  classical
  intro δ₁ δ₂ hsum
  let P₁ := Finset.univ.image (fun i ↦ (δ₁.1.2.1 i).1)
  let N₁ := Finset.univ.image (fun j ↦ (δ₁.1.2.2 j).1)
  let P₂ := Finset.univ.image (fun i ↦ (δ₂.1.2.1 i).1)
  let N₂ := Finset.univ.image (fun j ↦ (δ₂.1.2.2 j).1)
  have hsum_eq : ∀ δ : SignedEdgeData,
      signedEdgeSum δ =
        (∑ e ∈ Finset.univ.image (fun i ↦ (δ.1.2.1 i).1), edgeLen e) -
          (∑ e ∈ Finset.univ.image (fun j ↦ (δ.1.2.2 j).1), edgeLen e) := fun δ ↦ by
    dsimp [signedEdgeSum]
    rw [Finset.sum_image (fun (i : Fin _) _ (j : Fin _) _ h ↦
        strictMono_edgeLexLT_injective δ.2.1 (Subtype.ext h)),
      Finset.sum_image (fun (i : Fin _) _ (j : Fin _) _ h ↦
        strictMono_edgeLexLT_injective δ.2.2.1 (Subtype.ext h))]
  have hsum₁ := hsum_eq δ₁
  have hsum₂ := hsum_eq δ₂
  let E : Finset (VertexSpace × VertexSpace) := (P₁ ∪ N₁) ∪ (P₂ ∪ N₂)
  let q : E → ℚ := fun e ↦
    (if e.1 ∈ P₁ then 1 else 0) - (if e.1 ∈ N₁ then 1 else 0) -
      (if e.1 ∈ P₂ then 1 else 0) + (if e.1 ∈ N₂ then 1 else 0)
  have hsum_set : ∀ S : Finset (VertexSpace × VertexSpace), S ⊆ E →
      ∑ e : E, (if e.1 ∈ S then (1 : ℝ) else 0) * edgeLen e.1 = ∑ e ∈ S, edgeLen e := by
    intro S hSE
    rw [Finset.sum_coe_sort E (fun e ↦ (if e ∈ S then (1 : ℝ) else 0) * edgeLen e)]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSE]
  have hlin : ∑ e : E, (q e : ℝ) * edgeLen e.1 = 0 := by
    have hq_cast : ∀ e : E, (q e : ℝ) =
        (if e.1 ∈ P₁ then (1 : ℝ) else 0) - (if e.1 ∈ N₁ then (1 : ℝ) else 0) -
          (if e.1 ∈ P₂ then (1 : ℝ) else 0) + (if e.1 ∈ N₂ then (1 : ℝ) else 0) := by
      intro e; dsimp [q]; push_cast; split_ifs <;> norm_num
    simp_rw [hq_cast, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_set P₁ (Finset.subset_union_left.trans Finset.subset_union_left),
      hsum_set N₁ (Finset.subset_union_right.trans Finset.subset_union_left),
      hsum_set P₂ (Finset.subset_union_left.trans Finset.subset_union_right),
      hsum_set N₂ (Finset.subset_union_right.trans Finset.subset_union_right), ← hsum₁]
    linarith [hsum, hsum₂]
  have hq_zero := edgeLen_linearIndependent E q hlin
  have hdisj : ∀ (δ : SignedEdgeData) e,
      ¬ (e ∈ Finset.univ.image (fun i ↦ (δ.1.2.1 i).1) ∧
         e ∈ Finset.univ.image (fun j ↦ (δ.1.2.2 j).1)) := by
    rintro δ e ⟨hp, hn⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn
    exact δ.2.2.2 i j (Subtype.ext (hi.trans hj.symm))
  have hiff_PN : ∀ e, (e ∈ P₁ ↔ e ∈ P₂) ∧ (e ∈ N₁ ↔ e ∈ N₂) := by
    intro e
    by_cases heE : e ∈ E
    · have h0 := hq_zero ⟨e, heE⟩; dsimp [q] at h0
      by_cases hp1 : e ∈ P₁ <;> by_cases hn1 : e ∈ N₁ <;>
        by_cases hp2 : e ∈ P₂ <;> by_cases hn2 : e ∈ N₂
      all_goals simp only [hp1, hn1, hp2, hn2, ↓reduceIte] at h0
      all_goals first
        | (have := hdisj δ₁ e ⟨by assumption, by assumption⟩; contradiction)
        | (have := hdisj δ₂ e ⟨by assumption, by assumption⟩; contradiction)
        | (norm_num at h0; done)
        | simp [hp1, hn1, hp2, hn2]
    · have hp1 : e ∉ P₁ := fun h ↦ heE (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hn1 : e ∉ N₁ := fun h ↦ heE (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hp2 : e ∉ P₂ := fun h ↦ heE (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hn2 : e ∉ N₂ := fun h ↦ heE (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      simp [hp1, hn1, hp2, hn2]
  have himg_lift : ∀ {k₁ k₂ : ℕ} {g₁ : Fin k₁ → DirectedEdge} {g₂ : Fin k₂ → DirectedEdge},
      Finset.univ.image (fun i ↦ (g₁ i).1) = Finset.univ.image (fun j ↦ (g₂ j).1) →
      Finset.univ.image g₁ = Finset.univ.image g₂ := by
    intro k₁ k₂ g₁ g₂ hval
    ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (show (g₁ i).1 ∈ Finset.univ.image (fun j ↦ (g₂ j).1) from
          hval ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨j, Subtype.ext hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (show (g₂ j).1 ∈ Finset.univ.image (fun i ↦ (g₁ i).1) from
          hval.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact ⟨i, Subtype.ext hi⟩
  obtain ⟨hm_eq, hfp⟩ := strictMono_fin_eq_of_image_eq δ₁.2.1 δ₂.2.1
    (himg_lift (Finset.ext fun e ↦ (hiff_PN e).1))
  obtain ⟨hn_eq, hfn⟩ := strictMono_fin_eq_of_image_eq δ₁.2.2.1 δ₂.2.2.1
    (himg_lift (Finset.ext fun e ↦ (hiff_PN e).2))
  apply Subtype.ext
  rcases δ₁ with ⟨⟨⟨m₁, n₁⟩, ⟨f₁, g₁⟩⟩, _⟩
  rcases δ₂ with ⟨⟨⟨m₂, n₂⟩, ⟨f₂, g₂⟩⟩, _⟩
  dsimp only at hm_eq hn_eq hfp hfn
  subst hm_eq hn_eq
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext hfp) (funext hfn)))

theorem measurableEmbedding_signedEdgeSum : MeasurableEmbedding signedEdgeSum :=
  measurable_signedEdgeSum.measurableEmbedding signedEdgeSum_injective

/-! ### Lexicographic Selector $\kappa$ and Borel Decoder $c$ -/

/-- Common terminal vertices of positive and negative edges in $\delta \in \mathcal{D}$. -/
def commonIncoming (δ : SignedEdgeData) : Set VertexSpace :=
  {v : VertexSpace |
    (∃ i : Fin δ.1.1.1, (δ.1.2.1 i).1.2 = v) ∧ (∃ j : Fin δ.1.1.2, (δ.1.2.2 j).1.2 = v)}

private def IsLexMinCommonIncoming (δ : SignedEdgeData) (v : VertexSpace) : Prop :=
  v ∈ commonIncoming δ ∧ ∀ w ∈ commonIncoming δ, w = v ∨ vertexLexLT v w

private theorem isLexMinCommonIncoming_unique {δ : SignedEdgeData} {v₁ v₂ : VertexSpace}
    (h₁ : IsLexMinCommonIncoming δ v₁) (h₂ : IsLexMinCommonIncoming δ v₂) : v₁ = v₂ := by
  rcases h₁.2 v₂ h₂.1 with rfl | hlt
  · rfl
  · rcases h₂.2 v₁ h₁.1 with rfl | hgt
    · rfl
    · exact absurd hgt (vertexLexLT_asymm hlt)

private theorem exists_isLexMinCommonIncoming {δ : SignedEdgeData}
    (hne : (commonIncoming δ).Nonempty) :
    ∃ v : VertexSpace, IsLexMinCommonIncoming δ v := by
  classical
  let S : Finset VertexSpace :=
    (Finset.univ.filter (fun i : Fin δ.1.1.1 ↦
      ∃ j : Fin δ.1.1.2, (δ.1.2.2 j).1.2 = (δ.1.2.1 i).1.2)).image
      (fun i ↦ (δ.1.2.1 i).1.2)
  have hS_mem : ∀ v : VertexSpace, v ∈ S ↔ v ∈ commonIncoming δ := fun v ↦ by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      commonIncoming, mem_ofPred_eq]
    exact ⟨fun ⟨i, ⟨j, hj⟩, hiv⟩ ↦ ⟨⟨i, hiv⟩, ⟨j, hiv ▸ hj⟩⟩,
      fun ⟨⟨i, hiv⟩, ⟨j, hj⟩⟩ ↦ ⟨i, ⟨j, hiv.symm ▸ hj⟩, hiv⟩⟩
  obtain ⟨v₀, hv₀⟩ := hne
  suffices ∀ T : Finset VertexSpace, T.Nonempty →
      ∃ v ∈ T, ∀ w ∈ T, w = v ∨ vertexLexLT v w by
    obtain ⟨v, hvS, hvmin⟩ := this S ⟨v₀, (hS_mem v₀).mpr hv₀⟩
    exact ⟨v, (hS_mem v).mp hvS, fun w hw ↦ hvmin w ((hS_mem w).mpr hw)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s _ ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨v, hvs, hvmin⟩ := ih hs
      rcases vertexLexLT_trichotomous a v with hav | rfl | hva
      · exact ⟨a, Finset.mem_insert_self a s, fun w hw ↦
          (Finset.mem_insert.mp hw).elim Or.inl fun hws ↦
            (hvmin w hws).elim (fun h ↦ Or.inr (h ▸ hav))
              (fun h ↦ Or.inr (vertexLexLT_trans hav h))⟩
      · exact ⟨a, Finset.mem_insert_self a s, fun w hw ↦
          (Finset.mem_insert.mp hw).elim Or.inl (hvmin w)⟩
      · exact ⟨v, Finset.mem_insert_of_mem hvs, fun w hw ↦
          (Finset.mem_insert.mp hw).elim (fun h ↦ Or.inr (h ▸ hva)) (hvmin w)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw)⟩

/-- Lexicographic selector $\kappa : \mathcal{D} \to \mathcal{V}$ choosing the
`vertexLexLT`-least vertex in `commonIncoming δ`, or all-`false` when empty. -/
noncomputable def lexSelector (δ : SignedEdgeData) : VertexSpace := by
  classical
  exact if h : (commonIncoming δ).Nonempty then
    Classical.choose (exists_isLexMinCommonIncoming h)
  else
    fun _ ↦ false

theorem lexSelector_mem {δ : SignedEdgeData} (h : (commonIncoming δ).Nonempty) :
    lexSelector δ ∈ commonIncoming δ := by
  classical
  dsimp only [lexSelector]; split_ifs
  exact (Classical.choose_spec (exists_isLexMinCommonIncoming h)).1

theorem measurable_lexSelector : Measurable lexSelector := by
  classical
  intro B hB
  let S_tup : Set SignedEdgeTuple :=
    {δ : SignedEdgeTuple | ∃ h : IsValidSignedTuple δ, lexSelector ⟨δ, h⟩ ∈ B}
  have hpre : lexSelector ⁻¹' B = Subtype.val ⁻¹' S_tup := by
    ext δ; exact ⟨fun h ↦ ⟨δ.2, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hpre]
  refine measurable_subtype_coe ?_
  unfold Sigma.instMeasurableSpace
  rw [MeasurableSpace.measurableSet_iInf]
  rintro ⟨m, n⟩
  change MeasurableSet (Sigma.mk (m, n) ⁻¹' S_tup)
  let X := (Fin m → DirectedEdge) × (Fin n → DirectedEdge)
  let π₁ : Fin m → X → VertexSpace := fun i x ↦ (x.1 i).1.2
  let π₂ : Fin n → X → VertexSpace := fun j x ↦ (x.2 j).1.2
  have hπ₁ : ∀ i : Fin m, Measurable (π₁ i) := fun i ↦
    measurable_snd.comp (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))
  have hπ₂ : ∀ j : Fin n, Measurable (π₂ j) := fun j ↦
    measurable_snd.comp (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd))
  let V_valid : Set X := {x : X | IsValidSignedTuple ⟨(m, n), x⟩}
  let V_ne : Set X := ⋃ (i : Fin m) (j : Fin n), {x : X | π₁ i x = π₂ j x}
  let IsMinAt : X → Fin m → Prop := fun x i ↦
    (∃ j : Fin n, π₂ j x = π₁ i x) ∧
      ∀ k : Fin m, (∀ j : Fin n, π₂ j x ≠ π₁ k x) ∨
        π₁ i x = π₁ k x ∨ vertexLexLT (π₁ i x) (π₁ k x)
  have hIsMinAt : ∀ i : Fin m, MeasurableSet {x : X | IsMinAt x i} := fun i ↦ by
    have heq : {x : X | IsMinAt x i} =
        (⋃ j : Fin n, {x : X | π₂ j x = π₁ i x}) ∩
          ⋂ k : Fin m,
            ((⋂ j : Fin n, {x : X | π₂ j x ≠ π₁ k x}) ∪
              {x : X | π₁ i x = π₁ k x} ∪ {x : X | vertexLexLT (π₁ i x) (π₁ k x)}) := by
      ext x; simp only [IsMinAt, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union,
        or_assoc]
    rw [heq]
    exact (MeasurableSet.iUnion fun j ↦ measurableSet_eq_vertex (hπ₂ j) (hπ₁ i)).inter
      (MeasurableSet.iInter fun k ↦
        ((MeasurableSet.iInter fun j ↦ (measurableSet_eq_vertex (hπ₂ j) (hπ₁ k)).compl).union
          (measurableSet_eq_vertex (hπ₁ i) (hπ₁ k))).union
          (measurableSet_lex_vertex (hπ₁ i) (hπ₁ k)))
  have hfib_eq : Sigma.mk (m, n) ⁻¹' S_tup =
      (V_valid ∩ V_ne ∩ ⋃ i : Fin m, ({x : X | IsMinAt x i} ∩ (π₁ i ⁻¹' B))) ∪
      (if (fun _ ↦ false) ∈ B then V_valid ∩ V_neᶜ else ∅) := by
    ext x
    simp only [mem_preimage, S_tup, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, π₁]
    have hne_iff : ∀ hx : IsValidSignedTuple ⟨(m, n), x⟩,
        (commonIncoming ⟨⟨(m, n), x⟩, hx⟩).Nonempty ↔ x ∈ V_ne := fun hx ↦ by
      simp only [Set.Nonempty, commonIncoming, mem_ofPred_eq, V_ne, mem_iUnion, π₁, π₂]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, ⟨j, hj⟩⟩ ↦ ⟨i, j, hj.symm⟩,
        fun ⟨i, j, hij⟩ ↦ ⟨(x.1 i).1.2, ⟨i, rfl⟩, ⟨j, hij.symm⟩⟩⟩
    constructor
    · rintro ⟨hx, hB_sel⟩
      by_cases hxne : x ∈ V_ne
      · refine Or.inl ⟨⟨hx, hxne⟩, ?_⟩
        have hci := (hne_iff hx).mpr hxne
        have hspec : IsLexMinCommonIncoming ⟨⟨(m, n), x⟩, hx⟩ (lexSelector ⟨⟨(m, n), x⟩, hx⟩) := by
          dsimp only [lexSelector]; split_ifs
          exact Classical.choose_spec (exists_isLexMinCommonIncoming hci)
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hspec.1
        refine ⟨i, ⟨⟨j, hj.trans hi.symm⟩, fun k ↦ ?_⟩, hi.symm ▸ hB_sel⟩
        by_cases hk : ∃ j' : Fin n, (x.2 j').1.2 = (x.1 k).1.2
        · refine Or.inr ?_
          rcases hspec.2 _ ⟨⟨k, rfl⟩, hk⟩ with h_eq | h_lt
          · exact Or.inl (hi.trans h_eq.symm)
          · exact Or.inr (by rw [← hi] at h_lt; exact h_lt)
        · push Not at hk; exact Or.inl hk
      · have hnci : ¬ (commonIncoming ⟨⟨(m, n), x⟩, hx⟩).Nonempty :=
          fun h ↦ hxne ((hne_iff hx).mp h)
        dsimp only [lexSelector] at hB_sel; split_ifs at hB_sel
        exact Or.inr (by
          simp only [mem_ite_empty_right, mem_inter_iff, mem_compl_iff]
          exact ⟨hB_sel, hx, hxne⟩)
    · rintro (⟨⟨hx, _⟩, i, hmin, hiB⟩ | hfalse)
      · refine ⟨hx, ?_⟩
        have hci : (commonIncoming ⟨⟨(m, n), x⟩, hx⟩).Nonempty :=
          ⟨(x.1 i).1.2, ⟨i, rfl⟩, hmin.1⟩
        have hspec : IsLexMinCommonIncoming ⟨⟨(m, n), x⟩, hx⟩ (lexSelector ⟨⟨(m, n), x⟩, hx⟩) := by
          dsimp only [lexSelector]; split_ifs
          exact Classical.choose_spec (exists_isLexMinCommonIncoming hci)
        have hmin_v : IsLexMinCommonIncoming ⟨⟨(m, n), x⟩, hx⟩ (x.1 i).1.2 := by
          refine ⟨⟨⟨i, rfl⟩, hmin.1⟩, ?_⟩
          rintro w ⟨⟨k, rfl⟩, ⟨j, hj⟩⟩
          rcases hmin.2 k with hno | heq | hlt
          · exact absurd hj (hno j)
          · exact Or.inl heq.symm
          · exact Or.inr hlt
        rw [isLexMinCommonIncoming_unique hspec hmin_v]; exact hiB
      · split_ifs at hfalse with hfB
        · rcases hfalse with ⟨hx, hxne⟩
          have hnci : ¬ (commonIncoming ⟨⟨(m, n), x⟩, hx⟩).Nonempty :=
            fun h ↦ hxne ((hne_iff hx).mp h)
          refine ⟨hx, ?_⟩; dsimp only [lexSelector]; split_ifs; exact hfB
        · exact False.elim hfalse
  rw [hfib_eq]
  have hV_valid : MeasurableSet V_valid := measurableSet_isValidSignedTuple_fiber (m, n)
  have hV_ne : MeasurableSet V_ne :=
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_eq_vertex (hπ₁ i) (hπ₂ j)
  refine MeasurableSet.union (MeasurableSet.inter (MeasurableSet.inter hV_valid hV_ne) ?_) ?_
  · exact MeasurableSet.iUnion fun i ↦ (hIsMinAt i).inter ((hπ₁ i) hB)
  · split_ifs
    · exact hV_valid.inter hV_ne.compl
    · exact MeasurableSet.empty

/-- Algebraic decoder $c : \mathbb{R} \to \mathcal{V}$ inverting $d$ via Lusin–Suslin and
applying $\kappa$. -/
noncomputable def algebraicDecoder (r : ℝ) : VertexSpace := by
  classical
  exact if hr : r ∈ Set.range signedEdgeSum then
    lexSelector (Classical.choose hr)
  else
    fun _ ↦ false

theorem algebraicDecoder_signedEdgeSum (δ : SignedEdgeData) :
    algebraicDecoder (signedEdgeSum δ) = lexSelector δ := by
  classical
  have hr : signedEdgeSum δ ∈ Set.range signedEdgeSum := ⟨δ, rfl⟩
  dsimp only [algebraicDecoder]; split_ifs
  rw [signedEdgeSum_injective (Classical.choose_spec hr)]

theorem measurable_algebraicDecoder : Measurable algebraicDecoder := by
  classical
  intro B hB
  have heq : algebraicDecoder ⁻¹' B =
      (signedEdgeSum '' (lexSelector ⁻¹' B)) ∪
        (if (fun _ ↦ false) ∈ B then (Set.range signedEdgeSum)ᶜ else ∅) := by
    ext r
    simp only [mem_preimage, mem_union, mem_image]
    by_cases hr : r ∈ Set.range signedEdgeSum
    · obtain ⟨δ, rfl⟩ := hr
      rw [algebraicDecoder_signedEdgeSum]
      refine ⟨fun h ↦ Or.inl ⟨δ, h, rfl⟩, ?_⟩
      rintro (⟨δ', hδ', heq_d⟩ | h_else)
      · rwa [← signedEdgeSum_injective heq_d]
      · split_ifs at h_else with hfB
        · exact absurd ⟨δ, rfl⟩ h_else
        · exact False.elim h_else
    · have hval : algebraicDecoder r = fun _ ↦ false := by
        dsimp only [algebraicDecoder]; split_ifs; rfl
      rw [hval]
      refine ⟨fun hfB ↦ Or.inr (by simp [hfB, hr]), ?_⟩
      rintro (⟨δ, _, rfl⟩ | h_else)
      · exact absurd ⟨δ, rfl⟩ hr
      · split_ifs at h_else with hfB
        · exact hfB
        · exact False.elim h_else
  rw [heq]
  refine (measurableEmbedding_signedEdgeSum.measurableSet_image.mpr
    (measurable_lexSelector hB)).union ?_
  split_ifs
  · exact measurableEmbedding_signedEdgeSum.measurableSet_range.compl
  · exact MeasurableSet.empty

/-! ### Lemma 1: Algebraic Path Decoder Specification -/

/-- Simple directed path $p = (p_0, p_1, \dots, p_m)$ ($m \ge 0$) with distinct vertices. -/
def IsSimplePath (p : List VertexSpace) : Prop :=
  p ≠ [] ∧ p.Nodup

theorem isSimplePath_def (p : List VertexSpace) :
    IsSimplePath p ↔ p ≠ [] ∧ p.Nodup := Iff.rfl

/-- Total edge length $\sum_{i=1}^m l(p_{i-1}, p_i)$ of a finite vertex sequence. -/
noncomputable def pathLength (p : List VertexSpace) : ℝ :=
  ∑ i : Fin (p.length - 1), edgeLen (p[i.1], p[i.1 + 1])

theorem pathLength_def (p : List VertexSpace) :
    pathLength p = ∑ i : Fin (p.length - 1), edgeLen (p[i.1], p[i.1 + 1]) := by
  dsimp [pathLength]

private def pathEdge {p : List VertexSpace} (hp : IsSimplePath p)
    (i : Fin (p.length - 1)) : DirectedEdge :=
  ⟨(p[i.1], p[i.1 + 1]), fun heq ↦ by
    have hidx := (hp.2.getElem_inj_iff).mp heq; omega⟩

private theorem pathEdge_injective {p : List VertexSpace} (hp : IsSimplePath p) :
    Function.Injective (pathEdge hp) := fun _ _ hij ↦
  Fin.ext ((hp.2.getElem_inj_iff).mp (congrArg (fun e : DirectedEdge ↦ e.1.1) hij))

private theorem exists_strictMono_edgeLexLT [DecidableEq DirectedEdge] (S : Finset DirectedEdge) :
    ∃ (m : ℕ) (f : Fin m → DirectedEdge),
      (∀ i j : Fin m, i < j → edgeLexLT (f i) (f j)) ∧
      Finset.univ.image f = S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, f, hmono, himg⟩ := ih
    have ha_not : ∀ i : Fin m, f i ≠ a := fun i hfa ↦
      ha (himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfa⟩)
    let below : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ edgeLexLT (f i) a
    have hk_le' : below.card ≤ m := (Finset.card_le_univ below).trans_eq (Fintype.card_fin m)
    generalize hk_def : below.card = k
    have hk_le : k ≤ m := hk_def ▸ hk_le'
    have hcard_init : ∀ c ≤ m, (Finset.univ.filter (fun j : Fin m ↦ j.1 < c)).card = c := by
      intro c hc
      have heq_f : Finset.univ.filter (fun j : Fin m ↦ j.1 < c) =
          Finset.attachFin (Finset.range c)
            (fun x hx ↦ (Finset.mem_range.mp hx).trans_le hc) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_attachFin, Finset.mem_range]
      rw [heq_f, Finset.card_attachFin, Finset.card_range]
    have hbelow_iff : ∀ i : Fin m, i ∈ below ↔ i.1 < k := by
      intro i
      have hbelow_eq : below = Finset.univ.filter (fun j : Fin m ↦ j.1 < k) := by
        have hdown : ∀ j₁ j₂ : Fin m, j₁ < j₂ → j₂ ∈ below → j₁ ∈ below := fun j₁ j₂ hlt hj₂ ↦
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, edgeLexLT_trans (hmono j₁ j₂ hlt) (Finset.mem_filter.mp hj₂).2⟩
        refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) (by rw [hcard_init k hk_le, hk_def])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge; push Not at hge
        have hsub : Finset.univ.filter (fun r : Fin m ↦ r.1 < j.1 + 1) ⊆ below := by
          intro r hr
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).2) with heq_r | hlt
          · exact Fin.ext heq_r ▸ hj
          · exact hdown r j (Fin.mk_lt_mk.mpr hlt) hj
        have := (hcard_init (j.1 + 1) (by omega)).symm.trans_le (Finset.card_le_card hsub)
        omega
      simp only [hbelow_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_a : ∀ i : Fin m, i.1 < k → edgeLexLT (f i) a := fun i hi ↦
      (Finset.mem_filter.mp ((hbelow_iff i).mpr hi)).2
    have hgt_a : ∀ i : Fin m, k ≤ i.1 → edgeLexLT a (f i) := fun i hi ↦ by
      have hnot : ¬ edgeLexLT (f i) a := fun hlt ↦ by
        have := (hbelow_iff i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩); omega
      rcases edgeLexLT_trichotomous a (f i) with h1 | h2 | h3
      · exact h1
      · exact absurd h2.symm (ha_not i)
      · exact absurd h3 hnot
    let f' : Fin (m + 1) → DirectedEdge := fun i ↦
      if hlt : i.1 < k then f ⟨i.1, hlt.trans_le hk_le⟩
      else if heq : i.1 = k then a
      else f ⟨i.1 - 1, by omega⟩
    refine ⟨m + 1, f', fun i j hij ↦ ?_, ?_⟩
    · dsimp only [f']
      have hij' : i.1 < j.1 := hij
      split_ifs with hi1 hi2 hj1 hj2
      · exact hmono _ _ (Fin.mk_lt_mk.mpr (by omega))
      · exact hlt_a _ (by omega)
      · exact hmono _ _ (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · omega
      · exact hgt_a _ (by dsimp only; omega)
      · omega
      · omega
      · exact hmono _ _ (Fin.mk_lt_mk.mpr (by omega))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; dsimp only [f']; split_ifs
        · exact Or.inr (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Or.inl rfl
        · exact Or.inr (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rintro (rfl | hx)
        · exact ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, by dsimp only [f']; simp⟩
        · rw [← himg] at hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          by_cases hik : i.1 < k
          · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by dsimp only [f']; simp [hik]⟩
          · refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ?_⟩
            dsimp only [f']
            have h1 : ¬ i.1 + 1 < k := by omega
            have h2 : ¬ i.1 + 1 = k := by omega
            simp [h1, h2]

/-- **Lemma 1 (Algebraic decoder)**: if $p = (p_0, \dots, p_m)$ and
$q = (q_0, \dots, q_n)$ are two finite simple directed paths with the same initial vertex
($p_0 = q_0$) and the same terminal vertex ($p_m = q_n$), and if $d = L(p) - L(q) \neq 0$, then
$c(d)$ is a non-initial vertex occurring in both $p$ and $q$. -/
theorem algebraicDecoder_spec {p q : List VertexSpace}
    (hp : IsSimplePath p) (hq : IsSimplePath q)
    (hinit : p[0]? = q[0]?) (hlast : p.getLast? = q.getLast?)
    (hne : pathLength p - pathLength q ≠ 0) :
    algebraicDecoder (pathLength p - pathLength q) ∈ p.tail ∧
      algebraicDecoder (pathLength p - pathLength q) ∈ q.tail := by
  classical
  let Ep : Finset DirectedEdge := Finset.univ.image (pathEdge hp)
  let Eq : Finset DirectedEdge := Finset.univ.image (pathEdge hq)
  let Aplus : Finset DirectedEdge := Ep \ Eq
  let Aminus : Finset DirectedEdge := Eq \ Ep
  obtain ⟨m, fplus, hmono_plus, himg_plus⟩ := exists_strictMono_edgeLexLT Aplus
  obtain ⟨n, fminus, hmono_minus, himg_minus⟩ := exists_strictMono_edgeLexLT Aminus
  have hdisj_pn : ∀ (i : Fin m) (j : Fin n), fplus i ≠ fminus j := fun i j heq ↦ by
    have hp_mem : fplus i ∈ Aplus := himg_plus ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hn_mem : fminus j ∈ Aminus := himg_minus ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [heq] at hp_mem
    exact (Finset.mem_sdiff.mp hp_mem).2 (Finset.mem_sdiff.mp hn_mem).1
  let δ : SignedEdgeData := ⟨⟨(m, n), (fplus, fminus)⟩, ⟨hmono_plus, hmono_minus, hdisj_pn⟩⟩
  have hsum_δ : signedEdgeSum δ = pathLength p - pathLength q := by
    have h1 : ∑ i : Fin m, edgeLen (fplus i).1 = ∑ e ∈ Aplus, edgeLen e.1 := by
      rw [← himg_plus,
        Finset.sum_image (fun i _ j _ h ↦ strictMono_edgeLexLT_injective hmono_plus h)]
    have h2 : ∑ j : Fin n, edgeLen (fminus j).1 = ∑ e ∈ Aminus, edgeLen e.1 := by
      rw [← himg_minus,
        Finset.sum_image (fun i _ j _ h ↦ strictMono_edgeLexLT_injective hmono_minus h)]
    have h3 : pathLength p = ∑ e ∈ Ep, edgeLen e.1 := by
      dsimp [pathLength, Ep]; rw [Finset.sum_image (fun i _ j _ h ↦ pathEdge_injective hp h)]; rfl
    have h4 : pathLength q = ∑ e ∈ Eq, edgeLen e.1 := by
      dsimp [pathLength, Eq]; rw [Finset.sum_image (fun i _ j _ h ↦ pathEdge_injective hq h)]; rfl
    have hs1 : ∑ e ∈ Ep, edgeLen e.1 = (∑ e ∈ Aplus, edgeLen e.1) + ∑ e ∈ Ep ∩ Eq, edgeLen e.1 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Ep Eq), Finset.sdiff_union_inter]
    have hs2 : ∑ e ∈ Eq, edgeLen e.1 =
        (∑ e ∈ Aminus, edgeLen e.1) + ∑ e ∈ Eq ∩ Ep, edgeLen e.1 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Eq Ep), Finset.sdiff_union_inter]
    rw [Finset.inter_comm Eq Ep] at hs2
    dsimp [signedEdgeSum, δ]; linarith
  have hp_pos : 1 ≤ p.length := List.length_pos_of_ne_nil hp.1
  have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hq.1
  have hp0_eq_q0 : p[0]'(by omega) = q[0]'(by omega) := by
    have hp0 : p[0]? = some (p[0]'(by omega)) := List.getElem?_eq_getElem _
    have hq0 : q[0]? = some (q[0]'(by omega)) := List.getElem?_eq_getElem _
    exact Option.some.inj (hp0.symm.trans (hinit.trans hq0))
  have hplast_eq_qlast :
      p[p.length - 1]'(by omega) = q[q.length - 1]'(by omega) := by
    have hplast : p.getLast? = some (p.getLast hp.1) := List.getLast?_eq_some_getLast _
    have hqlast : q.getLast? = some (q.getLast hq.1) := List.getLast?_eq_some_getLast _
    simpa [List.getLast_eq_getElem] using Option.some.inj (hplast.symm.trans (hlast.trans hqlast))
  have hp2 : 2 ≤ p.length := by
    by_contra hp_lt
    have hp1 : p.length = 1 := by omega
    by_cases hq1 : q.length = 1
    · have hlen_p : pathLength p = 0 := by
        rw [pathLength_def]; exact Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
      have hlen_q : pathLength q = 0 := by
        rw [pathLength_def]; exact Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
      exact hne (by rw [hlen_p, hlen_q, sub_zero])
    · have hq0_last : q[0]'(by omega) = q[q.length - 1]'(by omega) := by
        calc
          q[0]'(by omega) = p[0]'(by omega) := hp0_eq_q0.symm
          _ = p[p.length - 1]'(by omega) := by congr 1; omega
          _ = q[q.length - 1]'(by omega) := hplast_eq_qlast
      have h0_eq : 0 = q.length - 1 := (hq.2.getElem_inj_iff).mp hq0_last
      omega
  have hq2 : 2 ≤ q.length := by
    by_contra hq_lt
    have hq1 : q.length = 1 := by omega
    have hp0_last : p[0]'(by omega) = p[p.length - 1]'(by omega) := by
      calc
        p[0]'(by omega) = q[0]'(by omega) := hp0_eq_q0
        _ = q[q.length - 1]'(by omega) := by congr 1; omega
        _ = p[p.length - 1]'(by omega) := hplast_eq_qlast.symm
    have h0_eq : 0 = p.length - 1 := (hp.2.getElem_inj_iff).mp hp0_last
    omega
  have hex_diff : ∃ t : ℕ, ∃ (_ : t < min p.length q.length), p[t] ≠ q[t] := by
    by_contra hno; push Not at hno
    rcases lt_trichotomy p.length q.length with hlt | hlen | hgt
    · have heq_last : q[p.length - 1]'(by omega) = q[q.length - 1]'(by omega) :=
        (hno (p.length - 1) (by omega)).symm.trans hplast_eq_qlast
      have := (hq.2.getElem_inj_iff).mp heq_last; omega
    · have hpq : p = q := List.ext_getElem hlen fun t ht1 ht2 ↦ hno t (by omega)
      subst hpq; exact hne (sub_self _)
    · have heq_last : p[q.length - 1]'(by omega) = p[p.length - 1]'(by omega) :=
        (hno (q.length - 1) (by omega)).trans hplast_eq_qlast.symm
      have := (hp.2.getElem_inj_iff).mp heq_last; omega
  let k := Nat.find hex_diff
  obtain ⟨hk_min, hk_ne⟩ := Nat.find_spec hex_diff
  have hk_p : k < p.length := lt_of_lt_of_le hk_min (min_le_left _ _)
  have hk_q : k < q.length := lt_of_lt_of_le hk_min (min_le_right _ _)
  have hk_eq : ∀ (j : ℕ) (hj : j < k), p[j]'(lt_trans hj hk_p) = q[j]'(lt_trans hj hk_q) :=
    fun j hj ↦ by
      by_contra hne_j; exact Nat.find_min hex_diff hj ⟨lt_trans hj hk_min, hne_j⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hk_ne' : p[k]'hk_p ≠ q[k]'hk_q := hk_ne
    simp only [hk_eq0] at hk_ne'
    exact hk_ne' hp0_eq_q0
  have hex_reconv : ∃ r : ℕ, ∃ (_ : r < p.length), k ≤ r ∧ p[r] ∈ q := by
    refine ⟨p.length - 1, by omega, by omega, ?_⟩
    rw [hplast_eq_qlast]; exact List.getElem_mem _
  let r := Nat.find hex_reconv
  obtain ⟨hr_lt, hr_ge, hr_mem⟩ := Nat.find_spec hex_reconv
  have hr_min : ∀ (t : ℕ) (hkt : k ≤ t) (htr : t < r), p[t]'(lt_trans htr hr_lt) ∉ q :=
    fun t hkt htr hmem ↦ Nat.find_min hex_reconv htr ⟨lt_trans htr hr_lt, hkt, hmem⟩
  obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp hr_mem
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq0 : s = 0 := by omega
    have hq0 : q[s]'hs_lt = q[0]'(by omega) := by congr 1
    have hr0 : p[r]'hr_lt = p[0]'(by omega) :=
      hs_eq.symm.trans (hq0.trans hp0_eq_q0.symm)
    have := (hp.2.getElem_inj_iff).mp hr0; omega
  have hr_pos : 1 ≤ r := by omega
  have hprev_ne : p[r - 1]'(by omega) ≠ q[s - 1]'(by omega) := by
    rcases eq_or_lt_of_le hr_ge with hkr | hkr
    · intro hprev
      have hqk_eq : q[r - 1]'(by omega) = q[k - 1]'(by omega) := by congr 1; omega
      have hqk : q[s - 1]'(by omega) = q[k - 1]'(by omega) :=
        hprev.symm.trans ((hk_eq (r - 1) (by omega)).trans hqk_eq)
      have hs_eq_k : s - 1 = k - 1 := (hq.2.getElem_inj_iff).mp hqk
      have hpr_pk : p[r]'hr_lt = p[k]'hk_p := by congr 1; omega
      have hqs_qk : q[s]'hs_lt = q[k]'hk_q := by congr 1; omega
      exact hk_ne (hpr_pk.symm.trans (hs_eq.symm.trans hqs_qk))
    · intro hprev
      have hmem_prev : p[r - 1]'(by omega) ∈ q := by rw [hprev]; exact List.getElem_mem _
      exact hr_min (r - 1) (by omega) (by omega) hmem_prev
  let ep : DirectedEdge := pathEdge hp ⟨r - 1, by omega⟩
  let eq : DirectedEdge := pathEdge hq ⟨s - 1, by omega⟩
  have hep_not_Eq : ep ∉ Eq := by
    intro hmem; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have h2 : q[j.1 + 1] = q[s] := by
      have : (pathEdge hq j).1.2 = ep.1.2 := congrArg (fun e : DirectedEdge ↦ e.1.2) hj
      dsimp [pathEdge, ep] at this
      have hr_idx : r - 1 + 1 = r := by omega
      simp only [hr_idx] at this; exact this.trans hs_eq.symm
    have hj_s : j.1 + 1 = s := (hq.2.getElem_inj_iff).mp h2
    have h1 : q[s - 1]'(by omega) = p[r - 1]'(by omega) := by
      have : (pathEdge hq j).1.1 = ep.1.1 := congrArg (fun e : DirectedEdge ↦ e.1.1) hj
      dsimp [pathEdge, ep] at this
      have hj_eq : j.1 = s - 1 := by omega
      simp only [hj_eq] at this; exact this
    exact hprev_ne h1.symm
  have heq_not_Ep : eq ∉ Ep := by
    intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h2 : p[i.1 + 1] = p[r] := by
      have : (pathEdge hp i).1.2 = eq.1.2 := congrArg (fun e : DirectedEdge ↦ e.1.2) hi
      dsimp [pathEdge, eq] at this
      have hs_idx : s - 1 + 1 = s := by omega
      simp only [hs_idx] at this; exact this.trans hs_eq
    have hi_r : i.1 + 1 = r := (hp.2.getElem_inj_iff).mp h2
    have h1 : p[r - 1]'(by omega) = q[s - 1]'(by omega) := by
      have : (pathEdge hp i).1.1 = eq.1.1 := congrArg (fun e : DirectedEdge ↦ e.1.1) hi
      dsimp [pathEdge, eq] at this
      have hi_eq : i.1 = r - 1 := by omega
      simp only [hi_eq] at this; exact this
    exact hprev_ne h1
  have hep_Aplus : ep ∈ Aplus :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hep_not_Eq⟩
  have heq_Aminus : eq ∈ Aminus :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), heq_not_Ep⟩
  have hv_mem : p[r] ∈ commonIncoming δ := by
    rw [← himg_plus] at hep_Aplus; rw [← himg_minus] at heq_Aminus
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hep_Aplus
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp heq_Aminus
    refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · have h_ep : (fplus i).1.2 = ep.1.2 := congrArg (fun e : DirectedEdge ↦ e.1.2) hi
      dsimp [ep, pathEdge] at h_ep; have hr_idx : r - 1 + 1 = r := by omega
      simp only [hr_idx] at h_ep; exact h_ep
    · have h_eq : (fminus j).1.2 = eq.1.2 := congrArg (fun e : DirectedEdge ↦ e.1.2) hj
      dsimp [eq, pathEdge] at h_eq; have hs_idx : s - 1 + 1 = s := by omega
      simp only [hs_idx] at h_eq; exact h_eq.trans hs_eq
  have hdec_mem : algebraicDecoder (pathLength p - pathLength q) ∈ commonIncoming δ := by
    rw [← hsum_δ, algebraicDecoder_signedEdgeSum]
    exact lexSelector_mem ⟨p[r], hv_mem⟩
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hdec_mem
  obtain ⟨ip, _, hip⟩ := Finset.mem_image.mp
    (Finset.mem_sdiff.mp (himg_plus ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))).1
  obtain ⟨iq, _, hiq⟩ := Finset.mem_image.mp
    (Finset.mem_sdiff.mp (himg_minus ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  refine ⟨?_, ?_⟩
  · have hv_eq : algebraicDecoder (pathLength p - pathLength q) = p[ip.1 + 1] := by
      change (fplus i).1.2 = algebraicDecoder (pathLength p - pathLength q) at hi
      rw [← hi, ← hip]; rfl
    rw [hv_eq, List.mem_iff_getElem]
    exact ⟨ip.1, by simp [List.length_tail], by simp [List.getElem_tail]⟩
  · have hv_eq : algebraicDecoder (pathLength p - pathLength q) = q[iq.1 + 1] := by
      change (fminus j).1.2 = algebraicDecoder (pathLength p - pathLength q) at hj
      rw [← hj, ← hiq]; rfl
    rw [hv_eq, List.mem_iff_getElem]
    exact ⟨iq.1, by simp [List.length_tail], by simp [List.getElem_tail]⟩

end Papers.arxiv_2608_15344
