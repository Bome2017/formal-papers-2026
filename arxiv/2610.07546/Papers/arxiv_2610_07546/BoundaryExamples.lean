module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2610_07546.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Coloring-Dependent Embedding Examples on Complete Graphs

Formalization of the coloring-dependent embedding examples on complete graphs from the concluding
discussion of equitable `(s, p)`-edge-colorings, proved under standard Lean axioms.

When at least one of the congruence hypotheses `n₁ ≡ p₁ + 1 (mod 2p₁)` or
`n₂ ≡ p₂ + 1 (mod 2p₂)` is omitted, whether an equitable `(s₁, p₁)`-edge-coloring of `K_{n₁}` can
be embedded into an equitable `(s₂, p₂)`-edge-coloring of `K_{n₂}` depends on the structure of the
initial coloring:

- For `(n₁, s₁, p₁) = (4, 2, 2)` and `(n₂, s₂, p₂) = (5, 2, 2)`, the equitable `(2, 2)`-coloring
  `figEmbedK4H1` of `K_4` embeds into the equitable `(2, 2)`-coloring `figEmbedK5Ext` of `K_5`,
  whereas the equitable `(2, 2)`-coloring `figEmbedK4H2` of `K_4` admits no embedding into any
  equitable `(2, 2)`-coloring of `K_5`.
- For `(n₁, s₁, p₁) = (13, 5, 4)` and `(n₂, s₂, p₂) = (15, 5, 5)`, every equitable
  `(5, 4)`-edge-coloring of `K_{13}` with sorted color vector `(10, 10, 10, 10, 12)` embeds into
  an equitable `(5, 5)`-edge-coloring of `K_{15}`, whereas no equitable `(5, 4)`-edge-coloring of
  `K_{13}` with sorted color vector `(4, 12, 12, 12, 12)` can be embedded into an equitable
  `(5, 5)`-edge-coloring of `K_{15}`, and both color vectors are realized by explicit equitable
  `(5, 4)`-edge-colorings on `K_{13}`.

## Main declarations

- `Papers.«arxiv-2610.07546».figEmbedK4H1`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_figEmbedK4H1`: first equitable
  `(2, 2)`-edge-coloring `H_1` of `K_4`.
- `Papers.«arxiv-2610.07546».figEmbedK5Ext`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_figEmbedK5Ext`,
  `Papers.«arxiv-2610.07546».embedsInto_figEmbedK4H1_figEmbedK5Ext`,
  `Papers.«arxiv-2610.07546».canEmbed_figEmbedK4H1`: equitable `(2, 2)`-edge-coloring of `K_5`
  extending `figEmbedK4H1`.
- `Papers.«arxiv-2610.07546».figEmbedK4H2`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_figEmbedK4H2`,
  `Papers.«arxiv-2610.07546».not_canEmbed_figEmbedK4H2`: second equitable `(2, 2)`-edge-coloring
  `H_2` of `K_4` and impossibility of embedding it into any equitable `(2, 2)`-edge-coloring of
  `K_5`.
- `Papers.«arxiv-2610.07546».canEmbed_k13_k15_of_colorVector_ten`,
  `Papers.«arxiv-2610.07546».not_canEmbed_k13_k15_of_colorVector_four`: universal embedding and
  non-embedding criteria for equitable `(5, 4)`-edge-colorings of `K_{13}` into equitable
  `(5, 5)`-edge-colorings of `K_{15}` determined by the color vector.
- `Papers.«arxiv-2610.07546».k13ColorVectorFour`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_k13ColorVectorFour`,
  `Papers.«arxiv-2610.07546».colorVector_k13ColorVectorFour`,
  `Papers.«arxiv-2610.07546».not_canEmbed_k13ColorVectorFour`: explicit equitable
  `(5, 4)`-edge-coloring of `K_{13}` with color vector `(4, 12, 12, 12, 12)`.
- `Papers.«arxiv-2610.07546».k13ColorVectorTen`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_k13ColorVectorTen`,
  `Papers.«arxiv-2610.07546».colorVector_k13ColorVectorTen`,
  `Papers.«arxiv-2610.07546».canEmbed_k13ColorVectorTen`: explicit equitable
  `(5, 4)`-edge-coloring of `K_{13}` with color vector `(10, 10, 10, 10, 12)`.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 5 (`L1740–1808`),
specifically Case 2 (`L1740–1802`, Figure `\label{embedK4}`) and Case 3 (`L1804–1808`).
-/

public section

namespace Papers.arxiv_2610_07546

/-! ### Finite counting and equitability helpers -/

private lemma card_filter_fin_split {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (P : Fin n₂ → Prop)
    [DecidablePred P] :
    ((Finset.univ : Finset (Fin n₂)).filter P).card =
      ((Finset.univ : Finset (Fin n₁)).filter fun i ↦ P (Fin.castLE hn i)).card +
        ((Finset.univ : Finset (Fin n₂)).filter fun v ↦ n₁ ≤ v.1 ∧ P v).card := by
  let s₁ := ((Finset.univ : Finset (Fin n₂)).filter P).filter (fun v : Fin n₂ ↦ v.1 < n₁)
  let s₂ := ((Finset.univ : Finset (Fin n₂)).filter P).filter (fun v : Fin n₂ ↦ ¬ v.1 < n₁)
  have hunion : s₁ ∪ s₂ = (Finset.univ : Finset (Fin n₂)).filter P := by
    ext v
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint s₁ s₂ := by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    simp only [s₁, s₂, Finset.mem_filter] at hv₁ hv₂
    exact hv₂.2 hv₁.2
  have hpart : ((Finset.univ : Finset (Fin n₂)).filter P).card = s₁.card + s₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlt : s₁ = ((Finset.univ : Finset (Fin n₁)).filter fun i ↦ P (Fin.castLE hn i)).map
      (Fin.castLEEmb hn) := by
    ext v
    simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun ⟨hp, hv⟩ ↦ ⟨⟨v.1, hv⟩, hp, rfl⟩, fun ⟨i, hp, hvi⟩ ↦ ⟨hvi ▸ hp, hvi ▸ i.isLt⟩⟩
  have hge : s₂ = (Finset.univ : Finset (Fin n₂)).filter fun v ↦ n₁ ≤ v.1 ∧ P v := by
    ext v
    simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact and_comm
  rw [hpart, hlt, Finset.card_map, hge]

private lemma colorIncidence_fin_eq_card {n s : ℕ}
    (W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s)) (u : Fin n) (c : Fin s) :
    colorIncidence W u c =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ ∃ h : u ≠ v, W.get u v h = c).card := by
  have hset : (W.labelGraph c).neighborSet u =
      (((Finset.univ : Finset (Fin n)).filter fun v ↦
        ∃ h : u ≠ v, W.get u v h = c) : Set (Fin n)) := by
    ext v
    simp [SimpleGraph.mem_neighborSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  rw [colorIncidence_def, hset, Set.ncard_coe_finset]

private lemma colorIncidence_eq_filter_of_get {n s : ℕ}
    (W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s)) (f : Fin n → Fin n → Fin s)
    (hf : ∀ u v (h : (⊤ : SimpleGraph (Fin n)).Adj u v), W.get u v h = f u v)
    (u : Fin n) (c : Fin s) :
    colorIncidence W u c =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v ∧ f u v = c).card := by
  rw [colorIncidence_fin_eq_card]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, (hf u v h).symm.trans hc⟩,
    fun ⟨h, hc⟩ ↦ ⟨h, (hf u v h).trans hc⟩⟩

private lemma colorVertexCount_eq_filter_of_get {n s : ℕ}
    (W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s)) (f : Fin n → Fin n → Fin s)
    (hf : ∀ u v (h : (⊤ : SimpleGraph (Fin n)).Adj u v), W.get u v h = f u v) (c : Fin s) :
    colorVertexCount W c =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦
        ∃ v : Fin n, u ≠ v ∧ f u v = c).card := by
  have hset : {u : Fin n | c ∈ W.incidentColorSet u} =
      (((Finset.univ : Finset (Fin n)).filter fun u ↦
        ∃ v : Fin n, u ≠ v ∧ f u v = c) : Set (Fin n)) := by
    ext u
    simp only [Set.mem_ofPred_eq, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff,
      SimpleGraph.top_adj, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, huv, hcol⟩ ↦ ⟨v, huv, (hf u v huv).symm.trans hcol⟩,
      fun ⟨v, huv, hcol⟩ ↦ ⟨v, huv, (hf u v huv).trans hcol⟩⟩
  rw [colorVertexCount_def, hset, Set.ncard_coe_finset]

private lemma isEquitableSPEdgeColoring_top_of_bounds {n s b : ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s))
    (hbounds : ∀ (u : Fin n) (c : Fin s),
      b ≤ colorIncidence W u c ∧ colorIncidence W u c ≤ b + 1) :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin n)) s s W := by
  rw [isEquitableSPEdgeColoring_iff, isSPEdgeColoring_iff]
  refine ⟨⟨by simp, fun c ↦ ?_, fun u ↦ ?_⟩, fun u i _ j _ ↦ ?_⟩
  · let u₀ : Fin n := ⟨0, hn⟩
    have hpos : 0 < colorIncidence W u₀ c := by
      have := (hbounds u₀ c).1; omega
    obtain ⟨v, huv, hcol⟩ := colorIncidence_pos_iff.mp hpos
    exact ⟨s(u₀, v), (SimpleGraph.EdgeLabeling.labelGraph_adj u₀ v).mpr ⟨huv, hcol⟩⟩
  · have huniv : W.incidentColorSet u = Set.univ := by
      ext c
      simp only [Set.mem_univ, iff_true, ← colorIncidence_pos_iff]
      have := (hbounds u c).1; omega
    simp [SimpleGraph.EdgeLabeling.colorDegree_def, huniv]
  · have hi := (hbounds u i).2
    have hj := (hbounds u j).1
    omega

private lemma colorIncidence_castLE_of_extending {n₁ n₂ s : ℕ} (hn : n₁ ≤ n₂)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s)}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s)}
    (hext : ∀ (i j : Fin n₁) (hij : i ≠ j),
      W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) = W₁.get i j hij)
    (i : Fin n₁) (c : Fin s) :
    colorIncidence W₂ (Fin.castLE hn i) c =
      colorIncidence W₁ i c +
        ((Finset.univ : Finset (Fin n₂)).filter fun v ↦
          n₁ ≤ v.1 ∧ ∃ hv : Fin.castLE hn i ≠ v, W₂.get (Fin.castLE hn i) v hv = c).card := by
  rw [colorIncidence_fin_eq_card W₂, card_filter_fin_split hn, colorIncidence_fin_eq_card W₁]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij, hcol⟩
    have hij' : i ≠ j := fun h ↦ hij (congrArg (Fin.castLE hn) h)
    exact ⟨hij', (hext i j hij').symm.trans hcol⟩
  · rintro ⟨hij', hcol⟩
    exact ⟨by simpa using hij', (hext i j hij').trans hcol⟩

private lemma colorVertexCount_compRight_equiv {V C₁ C₂ : Type*} {G : SimpleGraph V}
    (W : G.EdgeLabeling C₁) (e : C₁ ≃ C₂) (c : C₂) :
    colorVertexCount (W.compRight e) c = colorVertexCount W (e.symm c) := by
  rw [colorVertexCount_def, colorVertexCount_def]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, SimpleGraph.EdgeLabeling.incidentColorSet_compRight,
    Set.mem_image]
  exact ⟨fun ⟨a, ha, hac⟩ ↦ by simpa [← hac] using ha,
    fun ha ↦ ⟨e.symm c, ha, e.apply_symm_apply c⟩⟩

private lemma colorVector_eq_of_colorVertexCount {V : Type*} {s : ℕ} {G : SimpleGraph V}
    (W : G.EdgeLabeling (Fin s)) {v : Fin s → ℕ} (hv : Monotone v)
    (hc : ∀ i : Fin s, colorVertexCount W i = v i) :
    colorVector W = v := by
  have hfun : (fun i ↦ colorVertexCount W i) = v := funext hc
  have hcomp : colorVector W = v ∘ Tuple.sort v := by
    ext k
    simp [colorVector_apply, hfun]
  rw [hcomp]
  exact Tuple.unique_monotone (σ := Tuple.sort v) (τ := Equiv.refl (Fin s))
    (Tuple.monotone_sort v) hv

/-! ### Coloring-dependent embedding of `K_4` into `K_5` -/

/-- The first equitable `(2, 2)`-edge-coloring `H_1` of `K_4`, where color `0` forms the path
`0 - 1 - 3 - 2` and color `1` forms the complementary path `1 - 2 - 0 - 3`. -/
def figEmbedK4H1 : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let a := min u.1 v.1
      let b := max u.1 v.1
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) then 0 else 1)
    (fun u v _ ↦ by simp only [Nat.min_comm, Nat.max_comm])

/-- Pointwise edge-color formula for `figEmbedK4H1`. -/
@[simp]
theorem figEmbedK4H1_get (u v : Fin 4) (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    figEmbedK4H1.get u v h =
      if (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨
          (min u.1 v.1 = 1 ∧ max u.1 v.1 = 3) ∨
          (min u.1 v.1 = 2 ∧ max u.1 v.1 = 3)
        then 0 else 1 := by rfl

/-- `figEmbedK4H1` is an equitable `(2, 2)`-edge-coloring of `K_4`. -/
theorem isEquitableSPEdgeColoring_figEmbedK4H1 :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 4)) 2 2 figEmbedK4H1 := by
  let f : Fin 4 → Fin 4 → Fin 2 := fun u v ↦
    if (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨
        (min u.1 v.1 = 1 ∧ max u.1 v.1 = 3) ∨
        (min u.1 v.1 = 2 ∧ max u.1 v.1 = 3)
      then 0 else 1
  have hb : ∀ (u : Fin 4) (c : Fin 2),
      1 ≤ ((Finset.univ : Finset (Fin 4)).filter fun v ↦ u ≠ v ∧ f u v = c).card ∧
        ((Finset.univ : Finset (Fin 4)).filter fun v ↦ u ≠ v ∧ f u v = c).card ≤ 2 := by decide
  refine isEquitableSPEdgeColoring_top_of_bounds (b := 1) (by omega) le_rfl figEmbedK4H1
    fun u c ↦ ?_
  rw [colorIncidence_eq_filter_of_get figEmbedK4H1 f (fun _ _ _ ↦ rfl) u c]
  exact hb u c

/-- The equitable `(2, 2)`-edge-coloring of `K_5` extending `figEmbedK4H1` on `{0, 1, 2, 3}` by
coloring `{0, 4}` and `{2, 4}` with `0` and `{1, 4}` and `{3, 4}` with `1`. -/
def figEmbedK5Ext : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦
      let a := min u.1 v.1
      let b := max u.1 v.1
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) ∨
          (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 4)
        then 0 else 1)
    (fun u v _ ↦ by simp only [Nat.min_comm, Nat.max_comm])

/-- Pointwise edge-color formula for `figEmbedK5Ext`. -/
@[simp]
theorem figEmbedK5Ext_get (u v : Fin 5) (h : (⊤ : SimpleGraph (Fin 5)).Adj u v) :
    figEmbedK5Ext.get u v h =
      if (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨
          (min u.1 v.1 = 1 ∧ max u.1 v.1 = 3) ∨
          (min u.1 v.1 = 2 ∧ max u.1 v.1 = 3) ∨
          (min u.1 v.1 = 0 ∧ max u.1 v.1 = 4) ∨
          (min u.1 v.1 = 2 ∧ max u.1 v.1 = 4)
        then 0 else 1 := by rfl

/-- `figEmbedK5Ext` is an equitable `(2, 2)`-edge-coloring of `K_5`. -/
theorem isEquitableSPEdgeColoring_figEmbedK5Ext :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 5)) 2 2 figEmbedK5Ext := by
  let f : Fin 5 → Fin 5 → Fin 2 := fun u v ↦
    if (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨
        (min u.1 v.1 = 1 ∧ max u.1 v.1 = 3) ∨
        (min u.1 v.1 = 2 ∧ max u.1 v.1 = 3) ∨
        (min u.1 v.1 = 0 ∧ max u.1 v.1 = 4) ∨
        (min u.1 v.1 = 2 ∧ max u.1 v.1 = 4)
      then 0 else 1
  have hb : ∀ (u : Fin 5) (c : Fin 2),
      2 ≤ ((Finset.univ : Finset (Fin 5)).filter fun v ↦ u ≠ v ∧ f u v = c).card ∧
        ((Finset.univ : Finset (Fin 5)).filter fun v ↦ u ≠ v ∧ f u v = c).card ≤ 3 := by decide
  refine isEquitableSPEdgeColoring_top_of_bounds (b := 2) (by omega) (by omega) figEmbedK5Ext
    fun u c ↦ ?_
  rw [colorIncidence_eq_filter_of_get figEmbedK5Ext f (fun _ _ _ ↦ rfl) u c]
  exact hb u c

/-- `figEmbedK4H1` embeds as a proper subgraph coloring into `figEmbedK5Ext`. -/
theorem embedsInto_figEmbedK4H1_figEmbedK5Ext :
    EmbedsInto figEmbedK4H1 figEmbedK5Ext := by
  let ι : (⊤ : SimpleGraph (Fin 4)) ↪g (⊤ : SimpleGraph (Fin 5)) :=
    ⟨Fin.castLEEmb (by decide), by simp⟩
  have hext : ∀ (i j : Fin 4) (hij : i ≠ j),
      figEmbedK5Ext.get (ι i) (ι j) (ι.map_rel_iff.mpr hij) =
        figEmbedK4H1.get i j hij := by
    intro i j hij
    simp only [figEmbedK5Ext_get, figEmbedK4H1_get, ι]
    revert i j hij
    decide
  rw [embedsInto_iff]
  refine ⟨ι, Function.Embedding.refl (Fin 2), isColoringEmbedding_iff.mpr
    ⟨⟨4, ?_⟩, SimpleGraph.EdgeLabeling.ext_get fun i j hij ↦ ?_⟩⟩
  · rintro ⟨i, hi⟩
    have hlt : (ι i).1 < 4 := i.isLt
    rw [hi] at hlt
    omega
  · simpa using hext i j hij

/-- `figEmbedK4H1` embeds into an equitable `(2, 2)`-edge-coloring of `K_5`. -/
theorem canEmbed_figEmbedK4H1 :
    CanEmbedTopEquitable 5 2 2 figEmbedK4H1 :=
  canEmbedTopEquitable_iff.mpr
    ⟨figEmbedK5Ext, isEquitableSPEdgeColoring_figEmbedK5Ext, embedsInto_figEmbedK4H1_figEmbedK5Ext⟩

/-- The second equitable `(2, 2)`-edge-coloring `H_2` of `K_4`, where color `0` forms the `4`-cycle
`0 - 1 - 2 - 3 - 0` and color `1` forms the perfect matching `{0, 2}, {1, 3}`. -/
def figEmbedK4H2 : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ if u.1 % 2 = v.1 % 2 then 1 else 0)
    (fun u v _ ↦ by simp only [eq_comm])

/-- Pointwise edge-color formula for `figEmbedK4H2`. -/
@[simp]
theorem figEmbedK4H2_get (u v : Fin 4) (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    figEmbedK4H2.get u v h = if u.1 % 2 = v.1 % 2 then 1 else 0 := by rfl

/-- `figEmbedK4H2` is an equitable `(2, 2)`-edge-coloring of `K_4`. -/
theorem isEquitableSPEdgeColoring_figEmbedK4H2 :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 4)) 2 2 figEmbedK4H2 := by
  let f : Fin 4 → Fin 4 → Fin 2 := fun u v ↦ if u.1 % 2 = v.1 % 2 then 1 else 0
  have hb : ∀ (u : Fin 4) (c : Fin 2),
      1 ≤ ((Finset.univ : Finset (Fin 4)).filter fun v ↦ u ≠ v ∧ f u v = c).card ∧
        ((Finset.univ : Finset (Fin 4)).filter fun v ↦ u ≠ v ∧ f u v = c).card ≤ 2 := by decide
  refine isEquitableSPEdgeColoring_top_of_bounds (b := 1) (by omega) le_rfl figEmbedK4H2
    fun u c ↦ ?_
  rw [colorIncidence_eq_filter_of_get figEmbedK4H2 f (fun _ _ _ ↦ rfl) u c]
  exact hb u c

/-- `figEmbedK4H2` cannot be embedded into any equitable `(2, 2)`-edge-coloring of `K_5`. -/
theorem not_canEmbed_figEmbedK4H2 :
    ¬ CanEmbedTopEquitable 5 2 2 figEmbedK4H2 := by
  intro hemb
  obtain ⟨W₂, hW₂, hext⟩ :=
    (canEmbedTopEquitable_iff_exists_extending (by decide : 4 < 5) le_rfl figEmbedK4H2).mp hemb
  have hinc_two : ∀ x : Fin 5, colorIncidence W₂ x 0 = 2 := fun x ↦ by
    have hdegc : W₂.colorDegree x = 2 := hW₂.colorDegree_eq x
    have hcompl := Set.ncard_add_ncard_compl (W₂.incidentColorSet x)
    rw [← SimpleGraph.EdgeLabeling.colorDegree_def, hdegc, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hcompl
    have hmem : ∀ c : Fin 2, c ∈ W₂.incidentColorSet x := fun c ↦ by
      by_contra hc
      have hpos : 0 < (W₂.incidentColorSet x)ᶜ.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hc⟩
      omega
    have hsum : colorIncidence W₂ x 0 + colorIncidence W₂ x 1 = 4 := by
      have htot := (sum_colorIncidence_eq_degree W₂ x).trans (SimpleGraph.IsRegularOfDegree.top x)
      simpa [Fin.sum_univ_two] using htot
    have h01 := hW₂.colorIncidence_le_add_one x (hmem 0) (hmem 1)
    have h10 := hW₂.colorIncidence_le_add_one x (hmem 1) (hmem 0)
    omega
  have hpos4 : 0 < colorIncidence W₂ 4 0 := by rw [hinc_two 4]; omega
  obtain ⟨v, h4v, hvcol⟩ := colorIncidence_pos_iff.mp hpos4
  have hvlt : v.1 < 4 := by
    have := v.isLt
    have : v.1 ≠ 4 := fun h ↦ h4v (Fin.ext h.symm)
    omega
  let i : Fin 4 := ⟨v.1, hvlt⟩
  have hvi : Fin.castLE (by decide : 4 ≤ 5) i = v := Fin.ext rfl
  have hi4_ne : Fin.castLE (by decide : 4 ≤ 5) i ≠ (4 : Fin 5) := hvi ▸ h4v.symm
  have hi4_col : W₂.get (Fin.castLE (by decide : 4 ≤ 5) i) 4 hi4_ne = 0 := by
    have hcomm : W₂.get (Fin.castLE (by decide : 4 ≤ 5) i) 4 hi4_ne = W₂.get 4 v h4v := by
      simp [SimpleGraph.EdgeLabeling.get_eq, hvi, Sym2.eq_swap]
    exact hcomm.trans hvcol
  have hH2_two : ∀ j : Fin 4, colorIncidence figEmbedK4H2 j 0 = 2 := by
    let f : Fin 4 → Fin 4 → Fin 2 := fun u w ↦ if u.1 % 2 = w.1 % 2 then 1 else 0
    have hc : ∀ j : Fin 4,
        ((Finset.univ : Finset (Fin 4)).filter fun w ↦ j ≠ w ∧ f j w = 0).card = 2 := by decide
    exact fun j ↦
      (colorIncidence_eq_filter_of_get figEmbedK4H2 f (fun _ _ _ ↦ rfl) j 0).trans (hc j)
  have hsplit := colorIncidence_castLE_of_extending (W₁ := figEmbedK4H2) (W₂ := W₂)
    (by decide : 4 ≤ 5) (fun a b hab ↦ hext a b hab) i 0
  have htail : 1 ≤ ((Finset.univ : Finset (Fin 5)).filter fun w ↦
      4 ≤ w.1 ∧ ∃ hw : Fin.castLE (by decide : 4 ≤ 5) i ≠ w,
        W₂.get (Fin.castLE (by decide : 4 ≤ 5) i) w hw = 0).card :=
    Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi4_ne, hi4_col⟩⟩
  have htwo := hinc_two (Fin.castLE (by decide : 4 ≤ 5) i)
  have hbase := hH2_two i
  omega

/-! ### Coloring-dependent embedding of `K_{13}` into `K_{15}` -/

private lemma colorIncidence_k15_bounds_of_equitable
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin 15) (Fin 5)}
    (hW₂ : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 15)) 5 5 W₂)
    (x : Fin 15) (c : Fin 5) :
    2 ≤ colorIncidence W₂ x c ∧ colorIncidence W₂ x c ≤ 3 := by
  have hdegc : W₂.colorDegree x = 5 := hW₂.colorDegree_eq x
  have hcompl := Set.ncard_add_ncard_compl (W₂.incidentColorSet x)
  rw [← SimpleGraph.EdgeLabeling.colorDegree_def, hdegc, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hcompl
  have hmem : ∀ j : Fin 5, j ∈ W₂.incidentColorSet x := fun j ↦ by
    by_contra hj
    have hpos : 0 < (W₂.incidentColorSet x)ᶜ.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩
    omega
  have hsum : ∑ j : Fin 5, colorIncidence W₂ x j = 14 := by
    have htot := (sum_colorIncidence_eq_degree W₂ x).trans (SimpleGraph.IsRegularOfDegree.top x)
    simpa using htot
  constructor
  · by_contra hlt
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin 5)), colorIncidence W₂ x j ≤ 2 := fun j _ ↦ by
      have := hW₂.colorIncidence_le_add_one x (hmem j) (hmem c); omega
    have hle := Finset.sum_le_sum hall
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  · by_contra hgt
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 3 ≤ colorIncidence W₂ x j := fun j _ ↦ by
      have := hW₂.colorIncidence_le_add_one x (hmem c) (hmem j); omega
    have hge := Finset.sum_le_sum hall
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
    omega

/-- Every equitable `(5, 4)`-edge-coloring of `K_{13}` with color vector `(10, 10, 10, 10, 12)`
embeds into an equitable `(5, 5)`-edge-coloring of `K_{15}`. -/
theorem canEmbed_k13_k15_of_colorVector_ten
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5)}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ 5 4 W₁)
    (hvec : colorVector W₁ = ![10, 10, 10, 10, 12]) :
    CanEmbedTopEquitable 15 5 5 W₁ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_colorVector W₁
  let W₁' : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5) := W₁.compRight σ.symm
  have hW₁' : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 13)) 5 4 W₁' :=
    (isEquitableSPEdgeColoring_compRight_equiv_iff W₁ σ.symm).mpr hW₁
  have hcongr : CanEmbedTopEquitable 15 5 5 W₁ ↔ CanEmbedTopEquitable 15 5 5 W₁' :=
    CanEmbedTopEquitable.congr SimpleGraph.Iso.refl σ.symm (by ext e; rfl)
  rw [hcongr, canEmbedTopEquitable_iff_exists_extending (by decide : 13 < 15) le_rfl W₁']
  have hvc : ∀ c : Fin 5, colorVertexCount W₁' c = (![10, 10, 10, 10, 12] : Fin 5 → ℕ) c :=
    fun c ↦ by rw [colorVertexCount_compRight_equiv, Equiv.symm_symm, ← hσ c, hvec]
  have hmiss_card : ∀ c : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun u ↦ missingColorOf hW₁' u = c).card =
        if c = 4 then 1 else 3 := fun c ↦ by
    have hadd := colorVertexCount_add_ncard_isMissingColor W₁' c
    have hset : {u : Fin 13 | IsMissingColor W₁' u c} =
        (((Finset.univ : Finset (Fin 13)).filter fun u ↦ missingColorOf hW₁' u = c) :
          Set (Fin 13)) := by
      ext u
      rw [Set.mem_ofPred_eq, isMissingColor_iff_eq_missingColorOf hW₁' u c,
        Finset.mem_coe, Finset.mem_filter]
      simp [eq_comm]
    rw [hset, Set.ncard_coe_finset, Fintype.card_fin, hvc c] at hadd
    fin_cases c <;> (simp at hadd ⊢; omega)
  let extFun : Fin 15 → Fin 15 → Fin 5 := fun x y ↦
    if hx : x.1 < 13 then
      if hy : y.1 < 13 then
        if hxy : x.1 ≠ y.1 then
          W₁'.get ⟨x.1, hx⟩ ⟨y.1, hy⟩ (Fin.ne_of_val_ne hxy)
        else 0
      else missingColorOf hW₁' ⟨x.1, hx⟩
    else if hy : y.1 < 13 then
      missingColorOf hW₁' ⟨y.1, hy⟩
    else 4
  have hsymm : ∀ x y : Fin 15, extFun y x = extFun x y := fun x y ↦ by
    dsimp only [extFun]
    split_ifs with hy hx hyx hxy <;> try rfl
    · exact W₁'.get_comm _ _ _
    · omega
    · omega
  let W₂ : SimpleGraph.TopEdgeLabeling (Fin 15) (Fin 5) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ extFun x y) (fun x y _ ↦ hsymm x y)
  have hext : ∀ (i j : Fin 13) (hij : i ≠ j),
      W₂.get (Fin.castLE (by decide : 13 ≤ 15) i) (Fin.castLE (by decide : 13 ≤ 15) j)
        (by simpa using hij) = W₁'.get i j hij := fun i j hij ↦ by
    change extFun (Fin.castLE _ i) (Fin.castLE _ j) = W₁'.get i j hij
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [extFun, hij_val]
  have htail_set : ((Finset.univ : Finset (Fin 15)).filter fun v ↦ 13 ≤ v.1) = {13, 14} := by
    decide
  have hW₂_eq : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 15)) 5 5 W₂ := by
    refine isEquitableSPEdgeColoring_top_of_bounds (b := 2) (by omega) (by omega) W₂ fun x c ↦ ?_
    by_cases hx : x.1 < 13
    · let u : Fin 13 := ⟨x.1, hx⟩
      have hxu : x = Fin.castLE (by decide : 13 ≤ 15) u := Fin.ext rfl
      rw [hxu, colorIncidence_castLE_of_extending (by decide : 13 ≤ 15) hext u c]
      have hW₁'_inc : colorIncidence W₁' u c = if missingColorOf hW₁' u = c then 0 else 3 := by
        rw [colorIncidence_eq_ite_isMissingColor (t := 2) (b := 3) (by simp) hW₁' u c,
          isMissingColor_iff_eq_missingColorOf hW₁' u c]
        congr 1
        exact propext eq_comm
      have htail_eq : ((Finset.univ : Finset (Fin 15)).filter fun v ↦
          13 ≤ v.1 ∧ ∃ hv : Fin.castLE (by decide : 13 ≤ 15) u ≠ v,
            W₂.get (Fin.castLE (by decide : 13 ≤ 15) u) v hv = c) =
          ({13, 14} : Finset (Fin 15)).filter fun v ↦ missingColorOf hW₁' u = c := by
        rw [← Finset.filter_filter, htail_set]
        refine Finset.filter_congr fun v hv ↦ ?_
        have hge : ¬ v.1 < 13 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> decide
        have hne : Fin.castLE (by decide : 13 ≤ 15) u ≠ v := fun h ↦ hge (h ▸ u.isLt)
        have hcol_eq : ∀ hv' : Fin.castLE (by decide : 13 ≤ 15) u ≠ v,
            W₂.get (Fin.castLE (by decide : 13 ≤ 15) u) v hv' = missingColorOf hW₁' u :=
          fun _ ↦ by
            change extFun (Fin.castLE _ u) v = missingColorOf hW₁' u
            simp [extFun, hge]
        exact ⟨fun ⟨hv', hcol⟩ ↦ (hcol_eq hv').symm.trans hcol,
          fun hmc ↦ ⟨hne, (hcol_eq hne).trans hmc⟩⟩
      rw [hW₁'_inc, htail_eq]
      by_cases hmc : missingColorOf hW₁' u = c <;> simp [hmc]
    · rw [colorIncidence_eq_filter_of_get W₂ extFun (fun _ _ _ ↦ rfl) x c,
        card_filter_fin_split (by decide : 13 ≤ 15)]
      have hhead : ((Finset.univ : Finset (Fin 13)).filter fun u ↦
          x ≠ Fin.castLE (by decide : 13 ≤ 15) u ∧
            extFun x (Fin.castLE (by decide : 13 ≤ 15) u) = c) =
          (Finset.univ : Finset (Fin 13)).filter fun u ↦ missingColorOf hW₁' u = c := by
        ext u
        have hne : x ≠ Fin.castLE (by decide : 13 ≤ 15) u := fun h ↦ hx (h ▸ u.isLt)
        simp [hne, extFun, hx]
      have hx1314 : x = 13 ∨ x = 14 := by
        have := x.isLt
        rcases (by omega : x.1 = 13 ∨ x.1 = 14) with h13 | h14
        · exact Or.inl (Fin.ext h13)
        · exact Or.inr (Fin.ext h14)
      have h13_14 : extFun 13 14 = 4 := by simp [extFun]
      have h14_13 : extFun 14 13 = 4 := by simp [extFun]
      have htail_card : ((Finset.univ : Finset (Fin 15)).filter fun v ↦
          13 ≤ v.1 ∧ x ≠ v ∧ extFun x v = c).card = if c = 4 then 1 else 0 := by
        rw [← Finset.filter_filter, htail_set, Finset.filter_insert, Finset.filter_singleton]
        rcases hx1314 with rfl | rfl
        · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            show ¬ ((13 : Fin 15) = 14) by decide, not_false_eq_true, true_and, h13_14]
          rcases eq_or_ne c 4 with rfl | hc4
          · simp
          · simp [hc4, hc4.symm]
        · simp only [ne_eq, show ¬ ((14 : Fin 15) = 13) by decide, not_false_eq_true, true_and,
            h14_13, not_true_eq_false, false_and, ↓reduceIte]
          rcases eq_or_ne c 4 with rfl | hc4
          · simp
          · simp [hc4, hc4.symm]
      rw [hhead, hmiss_card c, htail_card]
      by_cases hc4 : c = 4 <;> simp [hc4]
  exact ⟨W₂, hW₂_eq, fun i j hij ↦ hext i j hij⟩

/-- No equitable `(5, 4)`-edge-coloring of `K_{13}` with color vector `(4, 12, 12, 12, 12)` can be
embedded into any equitable `(5, 5)`-edge-coloring of `K_{15}`. -/
theorem not_canEmbed_k13_k15_of_colorVector_four
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5)}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ 5 4 W₁)
    (hvec : colorVector W₁ = ![4, 12, 12, 12, 12]) :
    ¬ CanEmbedTopEquitable 15 5 5 W₁ := by
  classical
  intro hemb
  obtain ⟨W₂, hW₂, hext⟩ :=
    (canEmbedTopEquitable_iff_exists_extending (by decide : 13 < 15) le_rfl W₁).mp hemb
  have hext' : ∀ (i j : Fin 13) (hij : i ≠ j),
      W₂.get (Fin.castLE (by decide : 13 ≤ 15) i) (Fin.castLE (by decide : 13 ≤ 15) j)
        (by simpa using hij) = W₁.get i j hij :=
    fun i j hij ↦ hext i j hij
  obtain ⟨σ, hσ⟩ := exists_perm_colorVector W₁
  let c₀ : Fin 5 := σ 0
  have hvc₀ : colorVertexCount W₁ c₀ = 4 := by
    rw [← hσ 0, hvec]; rfl
  let U : Finset (Fin 13) :=
    (Finset.univ : Finset (Fin 13)).filter fun u ↦ missingColorOf hW₁ u = c₀
  have hU_card : U.card = 9 := by
    have hadd := colorVertexCount_add_ncard_isMissingColor W₁ c₀
    have hset : {u : Fin 13 | IsMissingColor W₁ u c₀} = (U : Set (Fin 13)) := by
      ext u
      rw [Set.mem_ofPred_eq, isMissingColor_iff_eq_missingColorOf hW₁ u c₀,
        Finset.mem_coe, Finset.mem_filter]
      simp [eq_comm]
    rw [hvc₀, hset, Set.ncard_coe_finset, Fintype.card_fin] at hadd
    omega
  have htail_set : ((Finset.univ : Finset (Fin 15)).filter fun v ↦ 13 ≤ v.1) = {13, 14} := by
    decide
  have hjoin13 : ∀ u ∈ U,
      ∃ h13u : (13 : Fin 15) ≠ Fin.castLE (by decide : 13 ≤ 15) u,
        W₂.get 13 (Fin.castLE (by decide : 13 ≤ 15) u) h13u = c₀ := by
    intro u hu
    have hmc : missingColorOf hW₁ u = c₀ := (Finset.mem_filter.mp hu).2
    have hu0 : colorIncidence W₁ u c₀ = 0 := hmc ▸ colorIncidence_missingColorOf hW₁ u
    have hlb : 2 ≤ colorIncidence W₂ (Fin.castLE (by decide : 13 ≤ 15) u) c₀ :=
      (colorIncidence_k15_bounds_of_equitable hW₂ _ c₀).1
    rw [colorIncidence_castLE_of_extending (by decide : 13 ≤ 15) hext' u c₀, hu0, zero_add,
      ← Finset.filter_filter, htail_set] at hlb
    have hmem13 : (13 : Fin 15) ∈ ({13, 14} : Finset (Fin 15)).filter fun v ↦
        ∃ hv : Fin.castLE (by decide : 13 ≤ 15) u ≠ v,
          W₂.get (Fin.castLE (by decide : 13 ≤ 15) u) v hv = c₀ := by
      by_contra hnot13
      have hsub : (({13, 14} : Finset (Fin 15)).filter fun v ↦
          ∃ hv : Fin.castLE (by decide : 13 ≤ 15) u ≠ v,
            W₂.get (Fin.castLE (by decide : 13 ≤ 15) u) v hv = c₀) ⊆ {14} := by
        intro v hv
        have hv1314 := (Finset.mem_filter.mp hv).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv1314 ⊢
        exact hv1314.resolve_left fun hv13 ↦ hnot13 (hv13 ▸ hv)
      have hcard_le := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hcard_le
      omega
    obtain ⟨hu13, hcol⟩ := (Finset.mem_filter.mp hmem13).2
    refine ⟨hu13.symm, ?_⟩
    exact (W₂.get_comm _ _ _).trans hcol
  have hsub13 : U.map (Fin.castLEEmb (by decide : 13 ≤ 15)) ⊆
      (Finset.univ : Finset (Fin 15)).filter fun v ↦
        ∃ hv : (13 : Fin 15) ≠ v, W₂.get 13 v hv = c₀ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjoin13 u hu⟩
  have hge9 : 9 ≤ colorIncidence W₂ 13 c₀ := by
    rw [colorIncidence_fin_eq_card W₂ 13 c₀, ← hU_card,
      ← Finset.card_map (Fin.castLEEmb (by decide : 13 ≤ 15))]
    exact Finset.card_le_card hsub13
  have hle3 : colorIncidence W₂ 13 c₀ ≤ 3 :=
    (colorIncidence_k15_bounds_of_equitable hW₂ 13 c₀).2
  omega

/-! ### Explicit `K_{13}` witnesses for both color vectors -/

private def k13FourEdgeFun (u v : Fin 13) : Fin 5 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if b < 4 then 0
  else if ha : a < 4 then
    ⟨Nat.xor a (((b - 4) % 3) + 1) + 1, by
      have h1 : ((b - 4) % 3) + 1 < 4 := by omega
      have hxor : Nat.xor a (((b - 4) % 3) + 1) < 4 := Nat.xor_lt_two_pow (n := 2) ha h1
      omega⟩
  else
    let q₁ := a - 4
    let q₂ := b - 4
    if q₁ / 3 = q₂ / 3 then 1
    else if q₁ % 3 = q₂ % 3 then 2
    else if (q₁ / 3 + q₁ % 3) % 3 = (q₂ / 3 + q₂ % 3) % 3 then 3
    else 4

/-- Explicit equitable `(5, 4)`-edge-coloring of `K_{13}` realizing the color vector
`(4, 12, 12, 12, 12)`: `{0, 1, 2, 3}` induces a monochromatic `K_4` in color `0`, `{4, …, 12}`
is colored in colors `1, 2, 3, 4` via the four parallel classes of `AG(2, 3)`, and the bipartite
edges between `{0, 1, 2, 3}` and `{4, …, 12}` use the Klein four-group action on `{1, 2, 3, 4}`. -/
def k13ColorVectorFour : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ k13FourEdgeFun u v)
    (fun u v _ ↦ by simp only [k13FourEdgeFun, Nat.min_comm, Nat.max_comm])

/-- Pointwise edge-color formula for `k13ColorVectorFour`. -/
@[simp]
theorem k13ColorVectorFour_get (u v : Fin 13) (h : (⊤ : SimpleGraph (Fin 13)).Adj u v) :
    k13ColorVectorFour.get u v h =
      let a := min u.1 v.1
      let b := max u.1 v.1
      if b < 4 then 0
      else if ha : a < 4 then
        ⟨Nat.xor a (((b - 4) % 3) + 1) + 1, by
          have h1 : ((b - 4) % 3) + 1 < 4 := by omega
          have hxor : Nat.xor a (((b - 4) % 3) + 1) < 4 := Nat.xor_lt_two_pow (n := 2) ha h1
          omega⟩
      else
        let q₁ := a - 4
        let q₂ := b - 4
        if q₁ / 3 = q₂ / 3 then 1
        else if q₁ % 3 = q₂ % 3 then 2
        else if (q₁ / 3 + q₁ % 3) % 3 = (q₂ / 3 + q₂ % 3) % 3 then 3
        else 4 := by rfl

/-- `k13ColorVectorFour` is an equitable `(5, 4)`-edge-coloring of `K_{13}`. -/
theorem isEquitableSPEdgeColoring_k13ColorVectorFour :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 13)) 5 4 k13ColorVectorFour := by
  have hmiss : ∀ u : Fin 13, ∃ c₀ : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun v ↦ u ≠ v ∧ k13FourEdgeFun u v = c₀).card = 0 ∧
        ∀ i : Fin 5, i ≠ c₀ →
          ((Finset.univ : Finset (Fin 13)).filter fun v ↦
            u ≠ v ∧ k13FourEdgeFun u v = i).card = 3 := by decide
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 2) (b := 3) (by omega)
    (by omega) ⟨1, rfl⟩ (by simp) (by simp) k13ColorVectorFour fun u ↦ ?_
  obtain ⟨c₀, hc₀, hother⟩ := hmiss u
  exact ⟨c₀,
    (colorIncidence_eq_filter_of_get k13ColorVectorFour k13FourEdgeFun
      (fun _ _ _ ↦ rfl) u c₀).trans hc₀,
    fun i hi ↦
      (colorIncidence_eq_filter_of_get k13ColorVectorFour k13FourEdgeFun
        (fun _ _ _ ↦ rfl) u i).trans (hother i hi)⟩

/-- `k13ColorVectorFour` has sorted color vector `(4, 12, 12, 12, 12)`. -/
theorem colorVector_k13ColorVectorFour :
    colorVector k13ColorVectorFour = ![4, 12, 12, 12, 12] := by
  have hc : ∀ i : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun u ↦
        ∃ v : Fin 13, u ≠ v ∧ k13FourEdgeFun u v = i).card =
        (![4, 12, 12, 12, 12] : Fin 5 → ℕ) i := by decide
  have hmono : Monotone (![4, 12, 12, 12, 12] : Fin 5 → ℕ) := by decide
  exact colorVector_eq_of_colorVertexCount k13ColorVectorFour hmono fun i ↦
    (colorVertexCount_eq_filter_of_get k13ColorVectorFour k13FourEdgeFun
      (fun _ _ _ ↦ rfl) i).trans (hc i)

/-- `k13ColorVectorFour` cannot be embedded into any equitable `(5, 5)`-edge-coloring of
`K_{15}`. -/
theorem not_canEmbed_k13ColorVectorFour :
    ¬ CanEmbedTopEquitable 15 5 5 k13ColorVectorFour :=
  not_canEmbed_k13_k15_of_colorVector_four isEquitableSPEdgeColoring_k13ColorVectorFour
    colorVector_k13ColorVectorFour

private def k13TenEdgeFun (u v : Fin 13) : Fin 5 :=
  if v.1 = 12 then ⟨(u.1 / 3 + 1 + u.1 % 3) % 4, by omega⟩
  else if u.1 = 12 then ⟨(v.1 / 3 + 1 + v.1 % 3) % 4, by omega⟩
  else
    let g := u.1 / 3
    let vp := 3 * ((v.1 / 3 + 4 - g) % 4) + v.1 % 3
    let row : List ℕ :=
      match u.1 % 3 with
      | 0 => [0, 1, 1, 3, 2, 3, 4, 3, 4, 2, 4, 2]
      | 1 => [1, 0, 4, 4, 3, 3, 1, 4, 3, 1, 2, 2]
      | _ => [1, 4, 0, 3, 3, 2, 4, 1, 4, 2, 2, 1]
    let c₀ := row.getD vp 0
    if c₀ < 4 then ⟨(c₀ + g) % 4, by omega⟩ else 4

private lemma k13TenEdgeFun_symm (u v : Fin 13) :
    k13TenEdgeFun v u = k13TenEdgeFun u v := by
  revert u v
  decide

/-- Explicit `ℤ_4`-equivariant equitable `(5, 4)`-edge-coloring of `K_{13}` realizing the color
vector `(10, 10, 10, 10, 12)`. -/
def k13ColorVectorTen : SimpleGraph.TopEdgeLabeling (Fin 13) (Fin 5) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ k13TenEdgeFun u v)
    (fun u v _ ↦ k13TenEdgeFun_symm u v)

/-- Pointwise edge-color formula for `k13ColorVectorTen`. -/
@[simp]
theorem k13ColorVectorTen_get (u v : Fin 13) (h : (⊤ : SimpleGraph (Fin 13)).Adj u v) :
    k13ColorVectorTen.get u v h =
      if v.1 = 12 then ⟨(u.1 / 3 + 1 + u.1 % 3) % 4, by omega⟩
      else if u.1 = 12 then ⟨(v.1 / 3 + 1 + v.1 % 3) % 4, by omega⟩
      else
        let g := u.1 / 3
        let vp := 3 * ((v.1 / 3 + 4 - g) % 4) + v.1 % 3
        let row : List ℕ :=
          match u.1 % 3 with
          | 0 => [0, 1, 1, 3, 2, 3, 4, 3, 4, 2, 4, 2]
          | 1 => [1, 0, 4, 4, 3, 3, 1, 4, 3, 1, 2, 2]
          | _ => [1, 4, 0, 3, 3, 2, 4, 1, 4, 2, 2, 1]
        let c₀ := row.getD vp 0
        if c₀ < 4 then ⟨(c₀ + g) % 4, by omega⟩ else 4 := by rfl

/-- `k13ColorVectorTen` is an equitable `(5, 4)`-edge-coloring of `K_{13}`. -/
theorem isEquitableSPEdgeColoring_k13ColorVectorTen :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 13)) 5 4 k13ColorVectorTen := by
  have hmiss : ∀ u : Fin 13, ∃ c₀ : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun v ↦ u ≠ v ∧ k13TenEdgeFun u v = c₀).card = 0 ∧
        ∀ i : Fin 5, i ≠ c₀ →
          ((Finset.univ : Finset (Fin 13)).filter fun v ↦
            u ≠ v ∧ k13TenEdgeFun u v = i).card = 3 := by decide
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 2) (b := 3) (by omega)
    (by omega) ⟨1, rfl⟩ (by simp) (by simp) k13ColorVectorTen fun u ↦ ?_
  obtain ⟨c₀, hc₀, hother⟩ := hmiss u
  exact ⟨c₀,
    (colorIncidence_eq_filter_of_get k13ColorVectorTen k13TenEdgeFun
      (fun _ _ _ ↦ rfl) u c₀).trans hc₀,
    fun i hi ↦
      (colorIncidence_eq_filter_of_get k13ColorVectorTen k13TenEdgeFun
        (fun _ _ _ ↦ rfl) u i).trans (hother i hi)⟩

/-- `k13ColorVectorTen` has sorted color vector `(10, 10, 10, 10, 12)`. -/
theorem colorVector_k13ColorVectorTen :
    colorVector k13ColorVectorTen = ![10, 10, 10, 10, 12] := by
  have hc : ∀ i : Fin 5,
      ((Finset.univ : Finset (Fin 13)).filter fun u ↦
        ∃ v : Fin 13, u ≠ v ∧ k13TenEdgeFun u v = i).card =
        (![10, 10, 10, 10, 12] : Fin 5 → ℕ) i := by decide
  have hmono : Monotone (![10, 10, 10, 10, 12] : Fin 5 → ℕ) := by decide
  exact colorVector_eq_of_colorVertexCount k13ColorVectorTen hmono fun i ↦
    (colorVertexCount_eq_filter_of_get k13ColorVectorTen k13TenEdgeFun
      (fun _ _ _ ↦ rfl) i).trans (hc i)

/-- `k13ColorVectorTen` embeds into an equitable `(5, 5)`-edge-coloring of `K_{15}`. -/
theorem canEmbed_k13ColorVectorTen :
    CanEmbedTopEquitable 15 5 5 k13ColorVectorTen :=
  canEmbed_k13_k15_of_colorVector_ten isEquitableSPEdgeColoring_k13ColorVectorTen
    colorVector_k13ColorVectorTen

end Papers.arxiv_2610_07546
