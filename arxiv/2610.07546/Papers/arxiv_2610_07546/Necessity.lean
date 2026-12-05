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

public import Papers.arxiv_2610_07546.Defs

import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions for Embedding Equitable `(2t + 1, 2t)`-Edge-Colorings

Cross-cut new-color edge-counting identities, parity of the new-color missing-vertex set, the
sharp necessary inequality for embedding an equitable `(2t₁ + 1, 2t₁)`-edge-coloring of
`K_{2t₁b + 1}` into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`, the resulting
`2t₁ ≤ t₂` and `2n₁ - 1 ≤ n₂` bounds, and obstructions explaining why single-method embeddings
cannot cover all parameter regimes, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».oldVertices`, `Papers.«arxiv-2610.07546».newVertices`,
  `Papers.«arxiv-2610.07546».oldColors`, `Papers.«arxiv-2610.07546».newColors`,
  `Papers.«arxiv-2610.07546».missingNewColorSet`, `Papers.«arxiv-2610.07546».crossNewColorEdges`:
  vertex/color partitions, vertices missing a new color, and cross-cut new-color edges in
  `K_{n₂}`.
- `Papers.«arxiv-2610.07546».ncard_crossNewColorEdges_eq`,
  `Papers.«arxiv-2610.07546».ncard_crossNewColorEdges_le`,
  `Papers.«arxiv-2610.07546».ncard_crossNewColorEdges_bounds`,
  `Papers.«arxiv-2610.07546».even_ncard_missingNewColorSet`: exact count from old vertices, upper
  bound from new vertices, immediate two-sided bound, and even cardinality of
  `missingNewColorSet`.
- `Papers.«arxiv-2610.07546».embed_necessity_ineq`,
  `Papers.«arxiv-2610.07546».embed_necessity_ineq_of_embedsInto`: necessary inequality
  `n₁ (m - 1) ≤ (n₂ - n₁) m - 1` for equitable `(2t + 1, 2t)`-edge-coloring embeddings.
- `Papers.«arxiv-2610.07546».two_mul_le_of_canEmbed`,
  `Papers.«arxiv-2610.07546».two_mul_le_of_embedsInto`,
  `Papers.«arxiv-2610.07546».two_mul_sub_one_le_of_canEmbed`,
  `Papers.«arxiv-2610.07546».two_mul_sub_one_le_of_embedsInto`: deduced `2 * t₁ ≤ t₂` and
  `2 * n₁ - 1 ≤ n₂` bounds.
- `Papers.«arxiv-2610.07546».le_mul_of_forall_newVertices_missing_same`,
  `Papers.«arxiv-2610.07546».not_forall_oldVertices_missing_oldColors_of_eq_two_mul`: structural
  obstructions when all new vertices miss a common color or when `t₂ = 2 * t₁` and all old
  vertices miss old colors.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 2 (`L258–368`, including
`\label{ineqlem}`, `\label{oldvertineq}`, `\label{newvertineq}`,
`\label{equitableembedinequality}`, and `\label{equitableembedinequalitywithn}`) and
Subsection 3.4 (`L1611–1658`, including `\label{obs:color-missing-observation}` and the
unlabelled observation on `L1641–1655`).
-/

public section

namespace Papers.arxiv_2610_07546

/-! ### Old/new vertex and color partitions and cross-cut new-color edges -/

/-- The old vertex set `V_O ⊆ Fin n₂`, embedded as the range of `Fin.castLE hn`. -/
def oldVertices {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : Set (Fin n₂) :=
  Set.range (Fin.castLE hn)

/-- Definitional expansion of `oldVertices`. -/
theorem oldVertices_def {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    oldVertices hn = Set.range (Fin.castLE hn) := by rfl

/-- Membership in `oldVertices hn` holds iff the underlying index is strictly less than `n₁`. -/
@[simp, grind =]
theorem mem_oldVertices_iff {n₁ n₂ : ℕ} {hn : n₁ ≤ n₂} {v : Fin n₂} :
    v ∈ oldVertices hn ↔ (v : ℕ) < n₁ := by
  rw [oldVertices_def, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩

/-- Every `Fin.castLE hn i` belongs to `oldVertices hn`. -/
theorem castLE_mem_oldVertices {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (i : Fin n₁) :
    Fin.castLE hn i ∈ oldVertices hn := by
  simp

/-- Cardinality of `oldVertices hn`. -/
@[simp]
theorem ncard_oldVertices {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (oldVertices hn).ncard = n₁ := by
  rw [oldVertices_def, Set.ncard_range_of_injective (Fin.castLE_injective hn), Nat.card_fin]

/-- The new vertex set `V_N = (oldVertices hn)ᶜ ⊆ Fin n₂`. -/
def newVertices {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) : Set (Fin n₂) :=
  (oldVertices hn)ᶜ

/-- Definitional expansion of `newVertices`. -/
theorem newVertices_def {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    newVertices hn = (oldVertices hn)ᶜ := by rfl

/-- Membership in `newVertices hn` holds iff `n₁ ≤ v`. -/
@[simp, grind =]
theorem mem_newVertices_iff {n₁ n₂ : ℕ} {hn : n₁ ≤ n₂} {v : Fin n₂} :
    v ∈ newVertices hn ↔ n₁ ≤ (v : ℕ) := by
  rw [newVertices_def, Set.mem_compl_iff, mem_oldVertices_iff, not_lt]

/-- Cardinality of `newVertices hn`. -/
@[simp]
theorem ncard_newVertices {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (newVertices hn).ncard = n₂ - n₁ := by
  have hcompl := Set.ncard_add_ncard_compl (oldVertices hn)
  rw [ncard_oldVertices, Nat.card_fin, ← newVertices_def] at hcompl
  omega

/-- The old color set `C_O ⊆ Fin s₂`, embedded as the range of `Fin.castLE hs`. -/
def oldColors {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : Set (Fin s₂) :=
  Set.range (Fin.castLE hs)

/-- Definitional expansion of `oldColors`. -/
theorem oldColors_def {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    oldColors hs = Set.range (Fin.castLE hs) := by rfl

/-- Membership in `oldColors hs` holds iff the underlying color index is strictly less than
`s₁`. -/
@[simp, grind =]
theorem mem_oldColors_iff {s₁ s₂ : ℕ} {hs : s₁ ≤ s₂} {c : Fin s₂} :
    c ∈ oldColors hs ↔ (c : ℕ) < s₁ := by
  rw [oldColors_def, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hc ↦ ⟨⟨c.1, hc⟩, Fin.ext rfl⟩⟩

/-- Every `Fin.castLE hs i` belongs to `oldColors hs`. -/
theorem castLE_mem_oldColors {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (i : Fin s₁) :
    Fin.castLE hs i ∈ oldColors hs := by
  simp

/-- Cardinality of `oldColors hs`. -/
@[simp]
theorem ncard_oldColors {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    (oldColors hs).ncard = s₁ := by
  rw [oldColors_def, Set.ncard_range_of_injective (Fin.castLE_injective hs), Nat.card_fin]

/-- The new color set `C_N = (oldColors hs)ᶜ ⊆ Fin s₂`. -/
def newColors {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : Set (Fin s₂) :=
  (oldColors hs)ᶜ

/-- Definitional expansion of `newColors`. -/
theorem newColors_def {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    newColors hs = (oldColors hs)ᶜ := by rfl

/-- Membership in `newColors hs` holds iff `s₁ ≤ c`. -/
@[simp, grind =]
theorem mem_newColors_iff {s₁ s₂ : ℕ} {hs : s₁ ≤ s₂} {c : Fin s₂} :
    c ∈ newColors hs ↔ s₁ ≤ (c : ℕ) := by
  rw [newColors_def, Set.mem_compl_iff, mem_oldColors_iff, not_lt]

/-- Cardinality of `newColors hs`. -/
@[simp]
theorem ncard_newColors {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    (newColors hs).ncard = s₂ - s₁ := by
  have hcompl := Set.ncard_add_ncard_compl (oldColors hs)
  rw [ncard_oldColors, Nat.card_fin, ← newColors_def] at hcompl
  omega

/-- The set `N` of vertices in `Fin n₂` whose unique missing color under `W₂` lies in
`newColors hs`. -/
noncomputable def missingNewColorSet {n₂ s₁ p₂ : ℕ} (hs : s₁ ≤ p₂ + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin (p₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (p₂ + 1) p₂ W₂) : Set (Fin n₂) :=
  {v : Fin n₂ | missingColorOf hW₂ v ∈ newColors hs}

/-- Definitional expansion of `missingNewColorSet`. -/
theorem missingNewColorSet_def {n₂ s₁ p₂ : ℕ} (hs : s₁ ≤ p₂ + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin (p₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (p₂ + 1) p₂ W₂) :
    missingNewColorSet hs hW₂ = {v : Fin n₂ | missingColorOf hW₂ v ∈ newColors hs} := by rfl

/-- Characterization of membership in `missingNewColorSet`. -/
@[simp, grind =]
theorem mem_missingNewColorSet_iff {n₂ s₁ p₂ : ℕ} {hs : s₁ ≤ p₂ + 1}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin (p₂ + 1))}
    {hW₂ : IsEquitableSPEdgeColoring ⊤ (p₂ + 1) p₂ W₂} {v : Fin n₂} :
    v ∈ missingNewColorSet hs hW₂ ↔ missingColorOf hW₂ v ∈ newColors hs := by rfl

/-- The set `E_{C_N}(V_O, V_N)` of edges of `K_{n₂}` with one endpoint in `oldVertices hn`, one
endpoint in `newVertices hn`, and color in `newColors hs` under `W₂`. -/
def crossNewColorEdges {n₁ n₂ s₁ s₂ : ℕ} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂)
    (W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂)) : Set (Sym2 (Fin n₂)) :=
  {e : Sym2 (Fin n₂) | ∃ u ∈ oldVertices hn, ∃ v ∈ newVertices hn,
    ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj u v,
      e = s(u, v) ∧ W₂.get u v huv ∈ newColors hs}

/-- Definitional expansion of `crossNewColorEdges`. -/
theorem crossNewColorEdges_def {n₁ n₂ s₁ s₂ : ℕ} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂)
    (W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂)) :
    crossNewColorEdges hn hs W₂ =
      {e : Sym2 (Fin n₂) | ∃ u ∈ oldVertices hn, ∃ v ∈ newVertices hn,
        ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj u v,
          e = s(u, v) ∧ W₂.get u v huv ∈ newColors hs} := by rfl

/-- Characterization of membership in `crossNewColorEdges`. -/
@[simp, grind =]
theorem mem_crossNewColorEdges_iff {n₁ n₂ s₁ s₂ : ℕ} {hn : n₁ ≤ n₂} {hs : s₁ ≤ s₂}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂)} {e : Sym2 (Fin n₂)} :
    e ∈ crossNewColorEdges hn hs W₂ ↔
      ∃ u ∈ oldVertices hn, ∃ v ∈ newVertices hn,
        ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj u v,
          e = s(u, v) ∧ W₂.get u v huv ∈ newColors hs := by rfl

/-! ### Cross-cut new-color edge counts and parity of `missingNewColorSet` -/

private lemma card_allNewNbrs_eq {s₁ t₂ b : ℕ} (hs : s₁ ≤ 2 * t₂ + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (w : Fin (2 * t₂ * b + 1)) [DecidablePred (· ∈ newColors hs)]
    [DecidablePred (· ∈ missingNewColorSet hs hW₂)] :
    (Finset.univ.filter fun z : Fin (2 * t₂ * b + 1) ↦
      ∃ h : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj w z,
        W₂.get w z h ∈ newColors hs).card =
      if w ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
      else (2 * t₂ + 1 - s₁) * b := by
  classical
  let CN : Finset (Fin (2 * t₂ + 1)) := Finset.univ.filter (· ∈ newColors hs)
  have hCN_card : CN.card = 2 * t₂ + 1 - s₁ := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (CN : Set (Fin (2 * t₂ + 1))) = newColors hs := by ext c; simp [CN]
    rw [hcoe, ncard_newColors]
  let fib : Fin (2 * t₂ + 1) → Finset (Fin (2 * t₂ * b + 1)) := fun c ↦
    Finset.univ.filter fun z ↦ (W₂.labelGraph c).Adj w z
  have hfib_card : ∀ c, (fib c).card = colorIncidence W₂ w c := fun c ↦ by
    rw [colorIncidence_def, ← Set.ncard_coe_finset]
    congr 1; ext z; simp [fib, SimpleGraph.mem_neighborSet]
  have hdisj : (CN : Set (Fin (2 * t₂ + 1))).PairwiseDisjoint fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.EdgeLabeling.labelGraph_adj] at hz₁ hz₂
    obtain ⟨_, hc₁⟩ := hz₁
    obtain ⟨_, hc₂⟩ := hz₂
    exact hne (hc₁.symm.trans hc₂)
  have hbiUnion : (Finset.univ.filter fun z : Fin (2 * t₂ * b + 1) ↦
      ∃ h : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj w z,
        W₂.get w z h ∈ newColors hs) = CN.biUnion fib := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, CN, fib,
      SimpleGraph.EdgeLabeling.labelGraph_adj]
    simp only [SimpleGraph.EdgeLabeling.get_eq]
    exact ⟨fun ⟨h, hc⟩ ↦ ⟨W₂ ⟨s(w, z), h⟩, hc, h, rfl⟩,
      fun ⟨c, hc, h, hget⟩ ↦ ⟨h, hget.symm ▸ hc⟩⟩
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hsum : ∑ c ∈ CN, (fib c).card =
      ∑ c ∈ CN, (if c = missingColorOf hW₂ w then 0 else b) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hfib_card, colorIncidence_eq_ite_isMissingColor (Fintype.card_fin _) hW₂ w c]
    simp only [isMissingColor_iff_eq_missingColorOf hW₂ w c]
  rw [hsum]
  split_ifs with hw
  · have hc₀ : missingColorOf hW₂ w ∈ CN :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_missingNewColorSet_iff.mp hw⟩
    rw [← Finset.insert_erase hc₀, Finset.sum_insert (Finset.notMem_erase _ _),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    have herase : ∑ c ∈ CN.erase (missingColorOf hW₂ w),
        (if c = missingColorOf hW₂ w then 0 else b) =
        ∑ _c ∈ CN.erase (missingColorOf hW₂ w), b :=
      Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
    rw [herase, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc₀, hCN_card]
  · have hno : ∑ c ∈ CN, (if c = missingColorOf hW₂ w then 0 else b) = ∑ _c ∈ CN, b := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hne : c ≠ missingColorOf hW₂ w := fun heq ↦
        hw (mem_missingNewColorSet_iff.mpr (heq ▸ (Finset.mem_filter.mp hc).2))
      simp [hne]
    rw [hno, Finset.sum_const, smul_eq_mul, hCN_card]

private lemma ncard_crossNewColorEdges_eq_card_pairs {n₁ s₁ n₂ s₂ : ℕ}
    (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂)
    (W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂))
    [DecidablePred fun p : Fin n₂ × Fin n₂ ↦
      ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj p.1 p.2, W₂.get p.1 p.2 huv ∈ newColors hs]
    [DecidablePred (· ∈ oldVertices hn)] [DecidablePred (· ∈ newVertices hn)] :
    (crossNewColorEdges hn hs W₂).ncard =
      (((Finset.univ.filter (· ∈ oldVertices hn)) ×ˢ
        (Finset.univ.filter (· ∈ newVertices hn))).filter fun p ↦
          ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj p.1 p.2,
            W₂.get p.1 p.2 huv ∈ newColors hs).card := by
  let P : Finset (Fin n₂ × Fin n₂) :=
    ((Finset.univ.filter (· ∈ oldVertices hn)) ×ˢ
      (Finset.univ.filter (· ∈ newVertices hn))).filter fun p ↦
        ∃ huv : (⊤ : SimpleGraph (Fin n₂)).Adj p.1 p.2, W₂.get p.1 p.2 huv ∈ newColors hs
  let f : Fin n₂ × Fin n₂ → Sym2 (Fin n₂) := fun p ↦ s(p.1, p.2)
  have hset : crossNewColorEdges hn hs W₂ = ((P.image f : Finset (Sym2 (Fin n₂))) :
      Set (Sym2 (Fin n₂))) := by
    ext e
    simp only [crossNewColorEdges_def, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨u, hu, v, hv, huv, rfl, hcol⟩
      exact ⟨(u, v), ⟨⟨hu, hv⟩, huv, hcol⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv, hcol⟩, rfl⟩
      exact ⟨u, hu, v, hv, huv, rfl, hcol⟩
  have hinj : Set.InjOn f (P : Set (Fin n₂ × Fin n₂)) := by
    intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim
        ((Nat.not_lt.mpr (mem_newVertices_iff.mp hp₂.1.2)) (mem_oldVertices_iff.mp hp₁.1.1))
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

/-- Exact count of cross-cut new-color edges `E_{C_N}(V_O, V_N)` from `oldVertices hn` when `W₂`
extends `W₁` via `Fin.castLE`. -/
theorem ncard_crossNewColorEdges_eq {n₁ s₁ t₂ b : ℕ}
    (hn : n₁ ≤ 2 * t₂ * b + 1) (hs : s₁ ≤ 2 * t₂ + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hext : ∀ (i j : Fin n₁) (hij : i ≠ j),
      W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
        Fin.castLE hs (W₁.get i j hij)) :
    (crossNewColorEdges hn hs W₂).ncard =
      (oldVertices hn ∩ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁ - 1) * b +
        (oldVertices hn \ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁) * b := by
  classical
  let VO : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ oldVertices hn)
  let VN : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ newVertices hn)
  rw [ncard_crossNewColorEdges_eq_card_pairs hn hs W₂, Finset.card_filter, Finset.sum_product]
  have hfib : ∀ u ∈ VO,
      (∑ v ∈ VN, if ∃ huv : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj u v,
          W₂.get u v huv ∈ newColors hs then 1 else 0) =
        if u ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
        else (2 * t₂ + 1 - s₁) * b := by
    intro u hu
    rw [← Finset.card_filter]
    have heq_set : (VN.filter fun v ↦
        ∃ huv : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj u v,
          W₂.get u v huv ∈ newColors hs) =
        Finset.univ.filter fun v ↦
          ∃ huv : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj u v,
            W₂.get u v huv ∈ newColors hs := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, VN]
      refine ⟨fun h ↦ h.2, fun ⟨huv, hcol⟩ ↦ ⟨?_, huv, hcol⟩⟩
      by_contra hvN
      rw [mem_newVertices_iff, not_le] at hvN
      have huO : (u : ℕ) < n₁ := mem_oldVertices_iff.mp (Finset.mem_filter.mp hu).2
      let i : Fin n₁ := ⟨u.1, huO⟩
      let j : Fin n₁ := ⟨v.1, hvN⟩
      have hij : i ≠ j := fun h ↦ huv (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
      have hget := hext i j hij
      have hcast : W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
          W₂.get u v huv := rfl
      rw [hcast] at hget
      exact (Nat.not_lt.mpr (mem_newColors_iff.mp hcol)) (hget ▸ (W₁.get i j hij).isLt)
    rw [heq_set, card_allNewNbrs_eq hs hW₂ u]
  rw [Finset.sum_congr rfl hfib,
    ← Finset.sum_filter_add_sum_filter_not VO (· ∈ missingNewColorSet hs hW₂)]
  have hsum₁ : ∑ u ∈ VO.filter (· ∈ missingNewColorSet hs hW₂),
      (if u ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
        else (2 * t₂ + 1 - s₁) * b) =
      (oldVertices hn ∩ missingNewColorSet hs hW₂).ncard * ((2 * t₂ + 1 - s₁ - 1) * b) := by
    have hconst : ∑ u ∈ VO.filter (· ∈ missingNewColorSet hs hW₂),
        (if u ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
          else (2 * t₂ + 1 - s₁) * b) =
        ∑ _u ∈ VO.filter (· ∈ missingNewColorSet hs hW₂), ((2 * t₂ + 1 - s₁ - 1) * b) :=
      Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_filter.mp hu).2 h
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext u; simp [VO]
  have hsum₂ : ∑ u ∈ VO.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂),
      (if u ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
        else (2 * t₂ + 1 - s₁) * b) =
      (oldVertices hn \ missingNewColorSet hs hW₂).ncard * ((2 * t₂ + 1 - s₁) * b) := by
    have hconst : ∑ u ∈ VO.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂),
        (if u ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
          else (2 * t₂ + 1 - s₁) * b) =
        ∑ _u ∈ VO.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂), ((2 * t₂ + 1 - s₁) * b) :=
      Finset.sum_congr rfl fun u hu ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_filter.mp hu).2
    rw [hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext u; simp [VO]
  rw [hsum₁, hsum₂]; ring

/-- Upper bound on the number of cross-cut new-color edges `E_{C_N}(V_O, V_N)` counted from
`newVertices hn`. -/
theorem ncard_crossNewColorEdges_le {n₁ s₁ t₂ b : ℕ}
    (hn : n₁ ≤ 2 * t₂ * b + 1) (hs : s₁ ≤ 2 * t₂ + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂) :
    (crossNewColorEdges hn hs W₂).ncard ≤
      (newVertices hn ∩ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁ - 1) * b +
        (newVertices hn \ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁) * b := by
  classical
  let VO : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ oldVertices hn)
  let VN : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ newVertices hn)
  rw [ncard_crossNewColorEdges_eq_card_pairs hn hs W₂, Finset.card_filter,
    Finset.sum_product_right]
  have hfib : ∀ v ∈ VN,
      (∑ u ∈ VO, if ∃ huv : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj u v,
          W₂.get u v huv ∈ newColors hs then 1 else 0) ≤
        if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
        else (2 * t₂ + 1 - s₁) * b := by
    intro v _
    rw [← Finset.card_filter, ← card_allNewNbrs_eq hs hW₂ v]
    refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨_, huv, hcol⟩ := hu
    exact ⟨huv.symm, by rwa [SimpleGraph.EdgeLabeling.get_comm]⟩
  calc ∑ v ∈ VN, (∑ u ∈ VO, if ∃ huv : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))).Adj u v,
          W₂.get u v huv ∈ newColors hs then 1 else 0)
      ≤ ∑ v ∈ VN, (if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
          else (2 * t₂ + 1 - s₁) * b) := Finset.sum_le_sum hfib
    _ = (newVertices hn ∩ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁ - 1) * b +
          (newVertices hn \ missingNewColorSet hs hW₂).ncard * (2 * t₂ + 1 - s₁) * b := by
        rw [← Finset.sum_filter_add_sum_filter_not VN (· ∈ missingNewColorSet hs hW₂)]
        have hsum₁ : ∑ v ∈ VN.filter (· ∈ missingNewColorSet hs hW₂),
            (if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
              else (2 * t₂ + 1 - s₁) * b) =
            (newVertices hn ∩ missingNewColorSet hs hW₂).ncard * ((2 * t₂ + 1 - s₁ - 1) * b) := by
          have hconst : ∑ v ∈ VN.filter (· ∈ missingNewColorSet hs hW₂),
              (if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
                else (2 * t₂ + 1 - s₁) * b) =
              ∑ _v ∈ VN.filter (· ∈ missingNewColorSet hs hW₂), ((2 * t₂ + 1 - s₁ - 1) * b) :=
            Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun h ↦
              absurd (Finset.mem_filter.mp hv).2 h
          rw [hconst, Finset.sum_const, smul_eq_mul]
          congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [VN]
        have hsum₂ : ∑ v ∈ VN.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂),
            (if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
              else (2 * t₂ + 1 - s₁) * b) =
            (newVertices hn \ missingNewColorSet hs hW₂).ncard * ((2 * t₂ + 1 - s₁) * b) := by
          have hconst : ∑ v ∈ VN.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂),
              (if v ∈ missingNewColorSet hs hW₂ then (2 * t₂ + 1 - s₁ - 1) * b
                else (2 * t₂ + 1 - s₁) * b) =
              ∑ _v ∈ VN.filter (fun x ↦ ¬ x ∈ missingNewColorSet hs hW₂),
                ((2 * t₂ + 1 - s₁) * b) :=
            Finset.sum_congr rfl fun v hv ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_filter.mp hv).2
          rw [hconst, Finset.sum_const, smul_eq_mul]
          congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [VN]
        rw [hsum₁, hsum₂]; ring

/-- Immediate two-sided bound `n₁ * (m - 1) * b ≤ |E_{C_N}(V_O, V_N)| ≤ (n₂ - n₁) * m * b`
deduced from `ncard_crossNewColorEdges_eq` and `ncard_crossNewColorEdges_le`. -/
theorem ncard_crossNewColorEdges_bounds {n₁ s₁ t₂ b : ℕ}
    (hn : n₁ ≤ 2 * t₂ * b + 1) (hs : s₁ ≤ 2 * t₂ + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin s₁)}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hext : ∀ (i j : Fin n₁) (hij : i ≠ j),
      W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
        Fin.castLE hs (W₁.get i j hij)) :
    n₁ * (2 * t₂ + 1 - s₁ - 1) * b ≤ (crossNewColorEdges hn hs W₂).ncard ∧
      (crossNewColorEdges hn hs W₂).ncard ≤
        (2 * t₂ * b + 1 - n₁) * (2 * t₂ + 1 - s₁) * b := by
  have heq := ncard_crossNewColorEdges_eq hn hs hW₂ hext
  have hle := ncard_crossNewColorEdges_le hn hs hW₂
  have hpartO := Set.ncard_inter_add_ncard_sdiff_eq_ncard (oldVertices hn)
    (missingNewColorSet hs hW₂) (Set.toFinite _)
  rw [ncard_oldVertices] at hpartO
  have hpartN := Set.ncard_inter_add_ncard_sdiff_eq_ncard (newVertices hn)
    (missingNewColorSet hs hW₂) (Set.toFinite _)
  rw [ncard_newVertices] at hpartN
  let m := 2 * t₂ + 1 - s₁
  have hm : m - 1 ≤ m := Nat.sub_le m 1
  constructor
  · calc n₁ * (m - 1) * b
        = ((oldVertices hn ∩ missingNewColorSet hs hW₂).ncard +
            (oldVertices hn \ missingNewColorSet hs hW₂).ncard) * (m - 1) * b := by rw [hpartO]
      _ = (oldVertices hn ∩ missingNewColorSet hs hW₂).ncard * (m - 1) * b +
            (oldVertices hn \ missingNewColorSet hs hW₂).ncard * (m - 1) * b := by ring
      _ ≤ (oldVertices hn ∩ missingNewColorSet hs hW₂).ncard * (m - 1) * b +
            (oldVertices hn \ missingNewColorSet hs hW₂).ncard * m * b := by
          gcongr
      _ = (crossNewColorEdges hn hs W₂).ncard := heq.symm
  · calc (crossNewColorEdges hn hs W₂).ncard
        ≤ (newVertices hn ∩ missingNewColorSet hs hW₂).ncard * (m - 1) * b +
            (newVertices hn \ missingNewColorSet hs hW₂).ncard * m * b := hle
      _ ≤ (newVertices hn ∩ missingNewColorSet hs hW₂).ncard * m * b +
            (newVertices hn \ missingNewColorSet hs hW₂).ncard * m * b := by
          gcongr
      _ = ((newVertices hn ∩ missingNewColorSet hs hW₂).ncard +
            (newVertices hn \ missingNewColorSet hs hW₂).ncard) * m * b := by ring
      _ = (2 * t₂ * b + 1 - n₁) * m * b := by rw [hpartN]

/-- In any equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}` with `1 ≤ t₂` and odd
`1 ≤ b`, the set `missingNewColorSet hs hW₂` of vertices missing one of the `2(t₂ - t₁)` new
colors has even cardinality. -/
theorem even_ncard_missingNewColorSet {t₁ t₂ b : ℕ}
    (ht₂ : 1 ≤ t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hs : 2 * t₁ + 1 ≤ 2 * t₂ + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂) :
    Even (missingNewColorSet hs hW₂).ncard := by
  classical
  let CN : Finset (Fin (2 * t₂ + 1)) := Finset.univ.filter (· ∈ newColors hs)
  have hCN_card : CN.card = 2 * (t₂ - t₁) := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (CN : Set (Fin (2 * t₂ + 1))) = newColors hs := by ext c; simp [CN]
    rw [hcoe, ncard_newColors]; omega
  let missFib : Fin (2 * t₂ + 1) → Finset (Fin (2 * t₂ * b + 1)) := fun c ↦
    Finset.univ.filter fun v ↦ missingColorOf hW₂ v = c
  have hdisj : (CN : Set (Fin (2 * t₂ + 1))).PairwiseDisjoint missFib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    simp only [missFib, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hset : missingNewColorSet hs hW₂ =
      ((CN.biUnion missFib : Finset (Fin (2 * t₂ * b + 1))) : Set (Fin (2 * t₂ * b + 1))) := by
    ext v
    simp [missingNewColorSet_def, CN, missFib]
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  have hodd_each : ∀ c ∈ CN, (missFib c).card % 2 = 1 := fun c _ ↦ by
    have hcard_eq : (missFib c).card =
        {v : Fin (2 * t₂ * b + 1) | IsMissingColor W₂ v c}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v
      simp only [Finset.mem_coe, missFib, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, isMissingColor_iff_eq_missingColorOf hW₂ v c, eq_comm]
    rw [hcard_eq]
    exact Nat.odd_iff.mp
      (odd_ncard_missing_and_pos ht₂ hb hb_odd (Fintype.card_fin _) hW₂ c).1
  rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hodd_each, Finset.sum_const,
    smul_eq_mul, mul_one, hCN_card, Nat.mul_mod_right]

/-! ### Necessary inequality and corollaries -/

private theorem embed_necessity_ineq_of_extending {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hn : 2 * t₁ * b + 1 ≤ 2 * t₂ * b + 1)
    (hs : 2 * t₁ + 1 ≤ 2 * t₂ + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hext : ∀ (i j : Fin (2 * t₁ * b + 1)) (hij : i ≠ j),
      W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
        Fin.castLE hs (W₁.get i j hij)) :
    (2 * t₁ * b + 1) * ((2 * t₂ + 1 - (2 * t₁ + 1)) - 1) ≤
      ((2 * t₂ * b + 1) - (2 * t₁ * b + 1)) * (2 * t₂ + 1 - (2 * t₁ + 1)) - 1 := by
  let N := missingNewColorSet hs hW₂
  have hm_ge : 2 ≤ 2 * t₂ + 1 - (2 * t₁ + 1) := by omega
  have hstep_b : 2 * t₁ * b + 2 * b ≤ 2 * t₂ * b := by
    calc 2 * t₁ * b + 2 * b = 2 * (t₁ + 1) * b := by ring
      _ ≤ 2 * t₂ * b := by gcongr; omega
  have hndiff_pos : 1 ≤ (2 * t₂ * b + 1) - (2 * t₁ * b + 1) := by omega
  have heq := ncard_crossNewColorEdges_eq hn hs hW₂ hext
  have hle := ncard_crossNewColorEdges_le hn hs hW₂
  have hevenN : Even N.ncard :=
    even_ncard_missingNewColorSet (ht₁.trans ht.le) hb hb_odd hs hW₂
  have hpartO := Set.ncard_inter_add_ncard_sdiff_eq_ncard (oldVertices hn) N (Set.toFinite _)
  rw [ncard_oldVertices] at hpartO
  have hpartN := Set.ncard_inter_add_ncard_sdiff_eq_ncard (newVertices hn) N (Set.toFinite _)
  rw [ncard_newVertices] at hpartN
  have hpartAll : (oldVertices hn ∩ N).ncard + (newVertices hn ∩ N).ncard = N.ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard N (oldVertices hn) (Set.toFinite _)
    have hcomm : N ∩ oldVertices hn = oldVertices hn ∩ N := Set.inter_comm _ _
    have hdiff : N \ oldVertices hn = newVertices hn ∩ N := by
      ext v; simp [newVertices_def, and_comm]
    rwa [hcomm, hdiff] at h
  rcases Nat.even_or_odd (oldVertices hn ∩ N).ncard with hevenO | hoddO
  · -- Case 2 of the paper: `|V_O ∩ N|` is even, so `|V_O \ N| ≥ 1`.
    have hodd_diff : Odd (oldVertices hn \ N).ncard := by
      have hodd_n₁ : Odd (2 * t₁ * b + 1) := ⟨t₁ * b, by ring⟩
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      have heven_sum : Even ((oldVertices hn ∩ N).ncard + (oldVertices hn \ N).ncard) :=
        hevenO.add hnot
      rw [hpartO] at heven_sum
      exact (Nat.not_even_iff_odd.mpr hodd_n₁) heven_sum
    have hpos_diff : 1 ≤ (oldVertices hn \ N).ncard := by
      obtain ⟨k, hk⟩ := hodd_diff; omega
    let n₁ := 2 * t₁ * b + 1
    let n₂ := 2 * t₂ * b + 1
    let m := 2 * t₂ + 1 - (2 * t₁ + 1)
    have hlb : ((n₁ - 1) * (m - 1) + m) * b ≤ (crossNewColorEdges hn hs W₂).ncard := by
      rw [heq]
      have hsplit : (oldVertices hn ∩ N).ncard + ((oldVertices hn \ N).ncard - 1) = n₁ - 1 := by
        dsimp only [n₁]; omega
      calc ((n₁ - 1) * (m - 1) + m) * b
          = ((oldVertices hn ∩ N).ncard + ((oldVertices hn \ N).ncard - 1)) * (m - 1) * b +
              1 * m * b := by rw [hsplit]; ring
        _ = (oldVertices hn ∩ N).ncard * (m - 1) * b +
              ((oldVertices hn \ N).ncard - 1) * (m - 1) * b + 1 * m * b := by ring
        _ ≤ (oldVertices hn ∩ N).ncard * (m - 1) * b +
              ((oldVertices hn \ N).ncard - 1) * m * b + 1 * m * b := by
            have : m - 1 ≤ m := Nat.sub_le m 1
            gcongr
        _ = (oldVertices hn ∩ N).ncard * (m - 1) * b +
              ((oldVertices hn \ N).ncard - 1 + 1) * m * b := by ring
        _ = (oldVertices hn ∩ N).ncard * (m - 1) * b +
              (oldVertices hn \ N).ncard * m * b := by
            rw [Nat.sub_add_cancel hpos_diff]
    have hub : (crossNewColorEdges hn hs W₂).ncard ≤ (n₂ - n₁) * m * b :=
      (ncard_crossNewColorEdges_bounds hn hs hW₂ hext).2
    have hcancel : (n₁ - 1) * (m - 1) + m ≤ (n₂ - n₁) * m :=
      Nat.le_of_mul_le_mul_right (hlb.trans hub) hb
    have hlhs : (n₁ - 1) * (m - 1) + m = n₁ * (m - 1) + 1 := by
      have hn₁_pos : 1 ≤ n₁ := by dsimp only [n₁]; omega
      have hm_pos : 1 ≤ m := by dsimp only [m]; omega
      zify [hn₁_pos, hm_pos]; ring
    rw [hlhs] at hcancel
    exact Nat.le_sub_one_of_lt hcancel
  · -- Case 1 of the paper: `|V_O ∩ N|` is odd, so `|V_N ∩ N| ≥ 1`.
    have hoddN : Odd (newVertices hn ∩ N).ncard := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      exact (Nat.not_even_iff_odd.mpr (hoddO.add_even hnot)) (hpartAll ▸ hevenN)
    have hposN : 1 ≤ (newVertices hn ∩ N).ncard := by
      obtain ⟨k, hk⟩ := hoddN; omega
    let n₁ := 2 * t₁ * b + 1
    let n₂ := 2 * t₂ * b + 1
    let m := 2 * t₂ + 1 - (2 * t₁ + 1)
    have hlb : n₁ * (m - 1) * b ≤ (crossNewColorEdges hn hs W₂).ncard :=
      (ncard_crossNewColorEdges_bounds hn hs hW₂ hext).1
    have hub : (crossNewColorEdges hn hs W₂).ncard ≤
        ((m - 1) + (n₂ - n₁ - 1) * m) * b := by
      refine hle.trans ?_
      have hsplit : ((newVertices hn ∩ N).ncard - 1) + (newVertices hn \ N).ncard =
          n₂ - n₁ - 1 := by dsimp only [n₁, n₂]; omega
      calc (newVertices hn ∩ N).ncard * (m - 1) * b +
              (newVertices hn \ N).ncard * m * b
          = 1 * (m - 1) * b + ((newVertices hn ∩ N).ncard - 1) * (m - 1) * b +
              (newVertices hn \ N).ncard * m * b := by
            have h1 : (newVertices hn ∩ N).ncard = 1 + ((newVertices hn ∩ N).ncard - 1) := by
              omega
            conv_lhs => rw [h1]
            ring
        _ ≤ 1 * (m - 1) * b + ((newVertices hn ∩ N).ncard - 1) * m * b +
              (newVertices hn \ N).ncard * m * b := by
            have : m - 1 ≤ m := Nat.sub_le m 1
            gcongr
        _ = (1 * (m - 1) + (((newVertices hn ∩ N).ncard - 1) +
              (newVertices hn \ N).ncard) * m) * b := by ring
        _ = ((m - 1) + (n₂ - n₁ - 1) * m) * b := by rw [hsplit]; ring
    have hcancel : n₁ * (m - 1) ≤ (m - 1) + (n₂ - n₁ - 1) * m :=
      Nat.le_of_mul_le_mul_right (hlb.trans hub) hb
    have hrhs : (m - 1) + (n₂ - n₁ - 1) * m = (n₂ - n₁) * m - 1 := by
      have hm_pos : 1 ≤ m := by dsimp only [m]; omega
      have hdiff_pos : 1 ≤ n₂ - n₁ := hndiff_pos
      have hprod_pos : 1 ≤ (n₂ - n₁) * m := Nat.mul_pos hdiff_pos hm_pos
      zify [hdiff_pos, hprod_pos, hm_pos]; ring
    rwa [hrhs] at hcancel

/-- Arbitrary-carrier necessary inequality for embedding an equitable `(2t₁ + 1, 2t₁)`-coloring
`W₁` of a `(2t₁b + 1)`-vertex complete graph into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring `W₂`
of a `(2t₂b + 1)`-vertex complete graph: `n₁ * (m - 1) ≤ (n₂ - n₁) * m - 1`. -/
theorem embed_necessity_ineq_of_embedsInto {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hV₁ : Fintype.card V₁ = 2 * t₁ * b + 1)
    (hV₂ : Fintype.card V₂ = 2 * t₂ * b + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    {W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hemb : EmbedsInto W₁ W₂) :
    (2 * t₁ * b + 1) * ((2 * t₂ + 1 - (2 * t₁ + 1)) - 1) ≤
      ((2 * t₂ * b + 1) - (2 * t₁ * b + 1)) * (2 * t₂ + 1 - (2 * t₁ + 1)) - 1 := by
  have hC₁_card : Nat.card C₁ = 2 * t₁ + 1 := hW₁.natCard_eq
  have hC₂_card : Nat.card C₂ = 2 * t₂ + 1 := hW₂.natCard_eq
  have : Finite C₁ := Nat.finite_of_card_ne_zero (by omega)
  have : Finite C₂ := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype C₁ := Fintype.ofFinite C₁
  let _ : Fintype C₂ := Fintype.ofFinite C₂
  let eV₁ : Fin (2 * t₁ * b + 1) ≃ V₁ := (Fintype.equivFinOfCardEq hV₁).symm
  let eV₂ : V₂ ≃ Fin (2 * t₂ * b + 1) := Fintype.equivFinOfCardEq hV₂
  let eC₁ : C₁ ≃ Fin (2 * t₁ + 1) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hC₁_card)
  let eC₂ : C₂ ≃ Fin (2 * t₂ + 1) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hC₂_card)
  let φ₁ : (⊤ : SimpleGraph (Fin (2 * t₁ * b + 1))) ≃g (⊤ : SimpleGraph V₁) :=
    { toEquiv := eV₁, map_rel_iff' := by simp }
  let φ₂ : (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))) ≃g (⊤ : SimpleGraph V₂) :=
    { toEquiv := eV₂.symm, map_rel_iff' := by simp }
  let W₁' : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1)) :=
    (SimpleGraph.EdgeLabeling.pullback W₁ φ₁.toHom).compRight eC₁
  let W₂' : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1)) :=
    (SimpleGraph.EdgeLabeling.pullback W₂ φ₂.toHom).compRight eC₂
  have hW₂' : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂' :=
    (isEquitableSPEdgeColoring_compRight_equiv_iff _ eC₂).mpr
      ((isEquitableSPEdgeColoring_pullback_iso_iff W₂ φ₂).mpr hW₂)
  rw [embedsInto_iff] at hemb
  obtain ⟨ι, κ, emb⟩ := hemb
  rw [isColoringEmbedding_iff] at emb
  obtain ⟨⟨v₀, hv₀⟩, hpull⟩ := emb
  let ι' : (⊤ : SimpleGraph (Fin (2 * t₁ * b + 1))) ↪g
      (⊤ : SimpleGraph (Fin (2 * t₂ * b + 1))) :=
    (φ₁.toEmbedding.trans ι).trans φ₂.symm.toEmbedding
  let κ' : Fin (2 * t₁ + 1) ↪ Fin (2 * t₂ + 1) :=
    (eC₁.symm.toEmbedding.trans κ).trans eC₂.toEmbedding
  have hcan : CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁' := by
    rw [canEmbedTopEquitable_iff]
    refine ⟨W₂', hW₂', ?_⟩
    rw [embedsInto_iff]
    refine ⟨ι', κ', ?_⟩
    rw [isColoringEmbedding_iff]
    refine ⟨⟨φ₂.symm v₀, ?_⟩, SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_⟩
    · rintro ⟨a, ha⟩
      exact hv₀ ⟨φ₁ a, φ₂.symm.injective ha⟩
    · have hget := congrArg (fun M ↦ M.get (φ₁ x) (φ₁ y) (φ₁.map_adj_iff.mpr hxy)) hpull
      simp only [SimpleGraph.EdgeLabeling.get_pullback,
        SimpleGraph.EdgeLabeling.compRight_get] at hget
      have hlhs : (SimpleGraph.EdgeLabeling.pullback W₂' ι'.toHom).get x y hxy =
          eC₂ (W₂.get (φ₂ (φ₂.symm (ι (φ₁ x)))) (φ₂ (φ₂.symm (ι (φ₁ y))))
            (φ₂.map_adj_iff.mpr (φ₂.symm.map_adj_iff.mpr
              (ι.map_rel_iff.mpr (φ₁.map_adj_iff.mpr hxy))))) := rfl
      have hcongr : W₂.get (φ₂ (φ₂.symm (ι (φ₁ x)))) (φ₂ (φ₂.symm (ι (φ₁ y))))
          (φ₂.map_adj_iff.mpr (φ₂.symm.map_adj_iff.mpr
            (ι.map_rel_iff.mpr (φ₁.map_adj_iff.mpr hxy)))) =
          W₂.get (ι (φ₁ x)) (ι (φ₁ y)) (ι.map_rel_iff.mpr (φ₁.map_adj_iff.mpr hxy)) := by
        simp [SimpleGraph.EdgeLabeling.get_eq]
      have hrhs : (W₁'.compRight κ').get x y hxy =
          eC₂ (κ (eC₁.symm (eC₁ (W₁.get (φ₁ x) (φ₁ y) (φ₁.map_adj_iff.mpr hxy))))) := rfl
      rw [hlhs, hcongr, hget, hrhs, Equiv.symm_apply_apply]
  have hstep_b : 2 * t₁ * b + 2 * b ≤ 2 * t₂ * b := by
    calc 2 * t₁ * b + 2 * b = 2 * (t₁ + 1) * b := by ring
      _ ≤ 2 * t₂ * b := by gcongr; omega
  have hn_lt : 2 * t₁ * b + 1 < 2 * t₂ * b + 1 := by omega
  have hs_le : 2 * t₁ + 1 ≤ 2 * t₂ + 1 := by omega
  rw [canEmbedTopEquitable_iff_exists_extending hn_lt hs_le W₁'] at hcan
  obtain ⟨W₂'', hW₂'', hext⟩ := hcan
  exact embed_necessity_ineq_of_extending ht₁ ht hb hb_odd hn_lt.le hs_le hW₂'' hext

/-- Necessary inequality for embedding an equitable `(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of
`K_{2t₁b + 1}` into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`:
`n₁ * (m - 1) ≤ (n₂ - n₁) * m - 1`. -/
theorem embed_necessity_ineq {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    (hemb : CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁) :
    (2 * t₁ * b + 1) * ((2 * t₂ + 1 - (2 * t₁ + 1)) - 1) ≤
      ((2 * t₂ * b + 1) - (2 * t₁ * b + 1)) * (2 * t₂ + 1 - (2 * t₁ + 1)) - 1 := by
  rw [canEmbedTopEquitable_iff] at hemb
  obtain ⟨W₂, hW₂, hemb'⟩ := hemb
  exact embed_necessity_ineq_of_embedsInto ht₁ ht hb hb_odd
    (Fintype.card_fin _) (Fintype.card_fin _) hW₁ hW₂ hemb'

/-- Arbitrary-carrier `2 * t₁ ≤ t₂` necessity bound for embedding an equitable
`(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of a `(2t₁b + 1)`-vertex complete graph into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring `W₂` of a `(2t₂b + 1)`-vertex complete graph. -/
theorem two_mul_le_of_embedsInto {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hV₁ : Fintype.card V₁ = 2 * t₁ * b + 1)
    (hV₂ : Fintype.card V₂ = 2 * t₂ * b + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    {W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hemb : EmbedsInto W₁ W₂) :
    2 * t₁ ≤ t₂ := by
  have hineq := embed_necessity_ineq_of_embedsInto ht₁ ht hb hb_odd hV₁ hV₂ hW₁ hW₂ hemb
  by_contra hlt
  push Not at hlt
  have ht₁_ge : 2 ≤ t₁ := by omega
  let m : ℕ := 2 * t₂ + 1 - (2 * t₁ + 1)
  have hm_ge : 2 ≤ m := by omega
  have hm_le : m ≤ 2 * t₁ - 2 := by omega
  have hstep_b : 2 * t₁ * b + 2 * b ≤ 2 * t₂ * b := by
    calc 2 * t₁ * b + 2 * b = 2 * (t₁ + 1) * b := by ring
      _ ≤ 2 * t₂ * b := by gcongr; omega
  have hn_le : 2 * t₁ * b + 1 ≤ 2 * t₂ * b + 1 := by omega
  have hprod_pos : 1 ≤ (2 * t₂ * b + 1 - (2 * t₁ * b + 1)) * m :=
    Nat.mul_pos (by omega) (by omega)
  have hdiff_eq : 2 * t₂ * b + 1 - (2 * t₁ * b + 1) = b * m := by
    have h1 : 2 * t₂ * b + 1 - (2 * t₁ * b + 1) = 2 * (t₂ - t₁) * b := by
      zify [hn_le, ht.le]; ring
    have h2 : m = 2 * (t₂ - t₁) := by omega
    rw [h1, h2]; ring
  have hz : ((2 * t₁ * b + 1 : ℤ) * ((m : ℤ) - 1)) ≤
      (b : ℤ) * (m : ℤ) * (m : ℤ) - 1 := by
    have hineq' : (2 * t₁ * b + 1) * (m - 1) ≤ (b * m) * m - 1 := by
      rwa [hdiff_eq] at hineq
    have hbm_pos : 1 ≤ b * m * m := by rwa [← hdiff_eq]
    zify [show 1 ≤ m by omega, hbm_pos] at hineq'
    exact hineq'
  have hquad : (0 : ℤ) ≤ (b : ℤ) * (m : ℤ) ^ 2 - (2 * (t₁ : ℤ) * (b : ℤ) + 1) * (m : ℤ) +
      2 * (t₁ : ℤ) * (b : ℤ) := by linarith
  have hident : (b : ℤ) * (m : ℤ) ^ 2 - (2 * (t₁ : ℤ) * (b : ℤ) + 1) * (m : ℤ) +
      2 * (t₁ : ℤ) * (b : ℤ) =
      -(b : ℤ) * (2 * (t₁ : ℤ) - 2 - (m : ℤ)) * ((m : ℤ) - 1) -
        (b : ℤ) * ((m : ℤ) - 2) - (m : ℤ) := by ring
  have hnonneg₁ : (0 : ℤ) ≤ (b : ℤ) * (2 * (t₁ : ℤ) - 2 - (m : ℤ)) * ((m : ℤ) - 1) := by
    refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_ <;> omega
  have hnonneg₂ : (0 : ℤ) ≤ (b : ℤ) * ((m : ℤ) - 2) :=
    mul_nonneg (by positivity) (by omega)
  linarith [show (2 : ℤ) ≤ (m : ℤ) by omega]

/-- If an equitable `(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`, then `2 * t₁ ≤ t₂`. -/
theorem two_mul_le_of_canEmbed {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    (hemb : CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁) :
    2 * t₁ ≤ t₂ := by
  rw [canEmbedTopEquitable_iff] at hemb
  obtain ⟨W₂, hW₂, hemb'⟩ := hemb
  exact two_mul_le_of_embedsInto ht₁ ht hb hb_odd
    (Fintype.card_fin _) (Fintype.card_fin _) hW₁ hW₂ hemb'

/-- Arbitrary-carrier vertex-order necessity bound `2 * n₁ - 1 ≤ n₂` for embedding an equitable
`(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of a `(2t₁b + 1)`-vertex complete graph into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring `W₂` of a `(2t₂b + 1)`-vertex complete graph. -/
theorem two_mul_sub_one_le_of_embedsInto {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hV₁ : Fintype.card V₁ = 2 * t₁ * b + 1)
    (hV₂ : Fintype.card V₂ = 2 * t₂ * b + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    {W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hemb : EmbedsInto W₁ W₂) :
    2 * Fintype.card V₁ - 1 ≤ Fintype.card V₂ := by
  have ht₂ := two_mul_le_of_embedsInto ht₁ ht hb hb_odd hV₁ hV₂ hW₁ hW₂ hemb
  have hmul : 2 * (2 * t₁ * b) ≤ 2 * t₂ * b := by
    calc 2 * (2 * t₁ * b) = 2 * (2 * t₁) * b := by ring
      _ ≤ 2 * t₂ * b := by gcongr
  rw [hV₁, hV₂]
  omega

/-- If an equitable `(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`, then `2 * (2 * t₁ * b + 1) - 1 ≤ 2 * t₂ * b + 1`
(`2 * n₁ - 1 ≤ n₂`). -/
theorem two_mul_sub_one_le_of_canEmbed {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    (hemb : CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁) :
    2 * (2 * t₁ * b + 1) - 1 ≤ 2 * t₂ * b + 1 := by
  have ht₂ := two_mul_le_of_canEmbed ht₁ ht hb hb_odd hW₁ hemb
  have hmul : 2 * (2 * t₁ * b) ≤ 2 * t₂ * b := by
    calc 2 * (2 * t₁ * b) = 2 * (2 * t₁) * b := by ring
      _ ≤ 2 * t₂ * b := by gcongr
  omega

/-! ### Obstructions to single-method embeddings -/

/-- If all vertices in `newVertices hn` are missing the same color `c₀` under an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring `W₂` of `K_{2t₂b + 1}`, then `t₂ ≤ b * t₁`. -/
theorem le_mul_of_forall_newVertices_missing_same {t₁ t₂ b : ℕ}
    (ht₂ : 1 ≤ t₂) (hb : 1 ≤ b) (hb_odd : Odd b)
    (hn : 2 * t₁ * b + 1 ≤ 2 * t₂ * b + 1)
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hmiss : ∃ c₀ : Fin (2 * t₂ + 1), ∀ v ∈ newVertices hn, IsMissingColor W₂ v c₀) :
    t₂ ≤ b * t₁ := by
  obtain ⟨c₀, hc₀⟩ := hmiss
  have hsub : ({c₀}ᶜ : Set (Fin (2 * t₂ + 1))) ⊆ missingColorOf hW₂ '' oldVertices hn := by
    intro c hc
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hc
    have hpos := (odd_ncard_missing_and_pos ht₂ hb hb_odd (Fintype.card_fin _) hW₂ c).2
    have hne_zero : {u : Fin (2 * t₂ * b + 1) | IsMissingColor W₂ u c}.ncard ≠ 0 := by omega
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hne_zero
    have hv_miss : IsMissingColor W₂ v c := hv
    have hv_old : v ∈ oldVertices hn := by
      by_contra hv_not
      have hv_new : v ∈ newVertices hn := hv_not
      have hc_eq := eq_missingColorOf_of_isMissingColor hW₂ hv_miss
      have hc₀_eq := eq_missingColorOf_of_isMissingColor hW₂ (hc₀ v hv_new)
      exact hc (hc_eq.trans hc₀_eq.symm)
    exact ⟨v, hv_old, (eq_missingColorOf_of_isMissingColor hW₂ hv_miss).symm⟩
  have hcard_compl : ({c₀}ᶜ : Set (Fin (2 * t₂ + 1))).ncard = 2 * t₂ := by
    have h := Set.ncard_add_ncard_compl ({c₀} : Set (Fin (2 * t₂ + 1)))
    rw [Set.ncard_singleton, Nat.card_fin] at h; omega
  have hle : 2 * t₂ ≤ 2 * t₁ * b + 1 := by
    calc 2 * t₂
        = ({c₀}ᶜ : Set (Fin (2 * t₂ + 1))).ncard := hcard_compl.symm
      _ ≤ (missingColorOf hW₂ '' oldVertices hn).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (oldVertices hn).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = 2 * t₁ * b + 1 := ncard_oldVertices hn
  have heven_rhs : 2 * t₁ * b = 2 * (b * t₁) := by ring
  omega

/-- When `t₂ = 2 * t₁` and `W₂` extends `W₁` on `oldVertices hn` with colors in `oldColors hs`,
it is impossible for every vertex in `oldVertices hn` to miss a color in `oldColors hs`. -/
theorem not_forall_oldVertices_missing_oldColors_of_eq_two_mul {t₁ t₂ b : ℕ}
    (ht₁ : 1 ≤ t₁) (hb : 1 ≤ b) (ht₂ : t₂ = 2 * t₁)
    (hn : 2 * t₁ * b + 1 ≤ 2 * t₂ * b + 1)
    (hs : 2 * t₁ + 1 ≤ 2 * t₂ + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    {W₂ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₂ * b + 1)) (Fin (2 * t₂ + 1))}
    (hW₂ : IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂)
    (hext : ∀ (i j : Fin (2 * t₁ * b + 1)) (hij : i ≠ j),
      W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
        Fin.castLE hs (W₁.get i j hij)) :
    ¬ ∀ v ∈ oldVertices hn, ∃ c ∈ oldColors hs, IsMissingColor W₂ v c := by
  classical
  intro hall
  let k : Fin (2 * t₂ + 1) := ⟨2 * t₁ + 1, by omega⟩
  have hk_new : k ∈ newColors hs := by simp [k]
  let VO : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ oldVertices hn)
  let VN : Finset (Fin (2 * t₂ * b + 1)) := Finset.univ.filter (· ∈ newVertices hn)
  have hVO_card : VO.card = 2 * t₁ * b + 1 := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (VO : Set (Fin (2 * t₂ * b + 1))) = oldVertices hn := by ext v; simp [VO]
    rw [hcoe, ncard_oldVertices]
  have hVN_card : VN.card = 2 * t₁ * b := by
    rw [← Set.ncard_coe_finset]
    have hcoe : (VN : Set (Fin (2 * t₂ * b + 1))) = newVertices hn := by ext v; simp [VN]
    rw [hcoe, ncard_newVertices, ht₂]
    have h1 : 2 * (2 * t₁) * b = 2 * t₁ * b + 2 * t₁ * b := by ring
    omega
  let Q : Finset (Fin (2 * t₂ * b + 1) × Fin (2 * t₂ * b + 1)) :=
    (VO ×ˢ VN).filter fun p ↦ (W₂.labelGraph k).Adj p.1 p.2
  have hQ_eq : Q.card = (2 * t₁ * b + 1) * b := by
    rw [Finset.card_filter, Finset.sum_product]
    have hfib : ∀ u ∈ VO,
        (∑ v ∈ VN, if (W₂.labelGraph k).Adj u v then 1 else 0) = b := by
      intro u hu
      rw [← Finset.card_filter]
      have huO : u ∈ oldVertices hn := (Finset.mem_filter.mp hu).2
      obtain ⟨c, hcO, hc_miss⟩ := hall u huO
      have hk_inc : k ∈ W₂.incidentColorSet u := by
        rw [← not_not (a := k ∈ W₂.incidentColorSet u), ← isMissingColor_iff]
        intro hk_miss
        have hkc : k = c := (eq_missingColorOf_of_isMissingColor hW₂ hk_miss).trans
          (eq_missingColorOf_of_isMissingColor hW₂ hc_miss).symm
        exact (Nat.not_lt.mpr (mem_newColors_iff.mp hk_new)) (hkc ▸ mem_oldColors_iff.mp hcO)
      have heq_set : VN.filter (fun v ↦ (W₂.labelGraph k).Adj u v) =
          Finset.univ.filter (fun v ↦ (W₂.labelGraph k).Adj u v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, VN]
        refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
        rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨huv, hget_k⟩ := hadj
        by_contra hvN
        rw [mem_newVertices_iff, not_le] at hvN
        let i : Fin (2 * t₁ * b + 1) := ⟨u.1, mem_oldVertices_iff.mp huO⟩
        let j : Fin (2 * t₁ * b + 1) := ⟨v.1, hvN⟩
        have hij : i ≠ j := fun h ↦ huv (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
        have hget := hext i j hij
        have hcast : W₂.get (Fin.castLE hn i) (Fin.castLE hn j) (by simpa using hij) =
            W₂.get u v huv := rfl
        rw [hcast, SimpleGraph.EdgeLabeling.get_eq, hget_k] at hget
        exact (Nat.not_lt.mpr (mem_newColors_iff.mp hk_new))
          (hget ▸ (W₁.get i j hij).isLt)
      rw [heq_set]
      have hcard_inc : (Finset.univ.filter fun v ↦ (W₂.labelGraph k).Adj u v).card =
          colorIncidence W₂ u k := by
        rw [colorIncidence_def, ← Set.ncard_coe_finset]
        congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
      rw [hcard_inc, colorIncidence_eq_b_of_isEquitableSPEdgeColoring (Fintype.card_fin _)
        hW₂ u hk_inc]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hVO_card]
  have hQ_le : Q.card ≤ (2 * t₁ * b) * b := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ v ∈ VN,
        (∑ u ∈ VO, if (W₂.labelGraph k).Adj u v then 1 else 0) ≤ b := by
      intro v _
      rw [← Finset.card_filter]
      have hsub : VO.filter (fun u ↦ (W₂.labelGraph k).Adj u v) ⊆
          Finset.univ.filter (fun u ↦ (W₂.labelGraph k).Adj v u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2.symm
      have hcard_inc : (Finset.univ.filter fun u ↦ (W₂.labelGraph k).Adj v u).card =
          colorIncidence W₂ v k := by
        rw [colorIncidence_def, ← Set.ncard_coe_finset]
        congr 1; ext u; simp [SimpleGraph.mem_neighborSet]
      calc (VO.filter fun u ↦ (W₂.labelGraph k).Adj u v).card
          ≤ (Finset.univ.filter fun u ↦ (W₂.labelGraph k).Adj v u).card :=
            Finset.card_le_card hsub
        _ = colorIncidence W₂ v k := hcard_inc
        _ ≤ b := by
            rw [colorIncidence_eq_ite_isMissingColor (Fintype.card_fin _) hW₂ v k]
            split_ifs <;> omega
    calc ∑ v ∈ VN, (∑ u ∈ VO, if (W₂.labelGraph k).Adj u v then 1 else 0)
        ≤ ∑ _v ∈ VN, b := Finset.sum_le_sum hfib
      _ = (2 * t₁ * b) * b := by rw [Finset.sum_const, smul_eq_mul, hVN_card]
  have hcontr : (2 * t₁ * b + 1) * b ≤ (2 * t₁ * b) * b := hQ_eq ▸ hQ_le
  have : 2 * t₁ * b + 1 ≤ 2 * t₁ * b := Nat.le_of_mul_le_mul_right hcontr hb
  omega

end Papers.arxiv_2610_07546
