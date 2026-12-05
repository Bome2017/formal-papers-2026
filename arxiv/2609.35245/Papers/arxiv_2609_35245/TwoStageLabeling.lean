module

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Two-Stage Join-Graph Edge Labeling and Monotone Weight-Gap Bounds

Formalization of the edge-cardinality identities, Stage 1 vertex-sorting reduction, Stage 2
cross-edge labeling `Papers.arxiv_2609_35245.twoStageLabeling`, and Equations (2.1) and (2.2) from
Section 2 of Grégoire Beaudoire, Cédric Bentz, and Christophe Picouleau, *Antimagicness of join
graphs* (`cograph-4.tex`, lines 155–169).

## Main declarations

* `Papers.arxiv_2609_35245.ncard_edgeSet_sum`, `Papers.arxiv_2609_35245.edgeSetJoinEquiv`,
  `Papers.arxiv_2609_35245.ncard_edgeSet_join`, `Papers.arxiv_2609_35245.ncard_edgeSet_join_fin`
* `Papers.arxiv_2609_35245.exists_isBijectiveEdgeLabeling`,
  `Papers.arxiv_2609_35245.exists_sorted_fin_join_iso`
* `Papers.arxiv_2609_35245.twoStageLabeling`, `Papers.arxiv_2609_35245.twoStageLabeling_def`,
  `Papers.arxiv_2609_35245.twoStageLabeling_apply_inl_inl`,
  `Papers.arxiv_2609_35245.twoStageLabeling_apply_inr_inr`,
  `Papers.arxiv_2609_35245.twoStageLabeling_apply_inl_inr`,
  `Papers.arxiv_2609_35245.twoStageLabeling_apply_inr_inl`,
  `Papers.arxiv_2609_35245.isBijectiveEdgeLabeling_twoStageLabeling`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr`
* `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl_add_le`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl_succ_le`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inl_sub_ge_sq`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr_add_le`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr_succ_le`,
  `Papers.arxiv_2609_35245.inducedWeight_twoStageLabeling_inr_sub_ge_card`
* `Papers.arxiv_2609_35245.twoStageLabeling_witness_three_three`

## Source correspondence

Corresponds to `cograph-4.tex`, Section 2 (lines 151–169):
* Line 151 (`m_1 + m_2` and `n_1 n_2` cross edges): `ncard_edgeSet_sum`,
  `edgeSetJoinEquiv`, `ncard_edgeSet_join`, `ncard_edgeSet_join_fin`.
* Line 157 (Stage 1 bijective labeling and vertex-weight ordering):
  `exists_isBijectiveEdgeLabeling`, `exists_sorted_fin_join_iso`.
* Lines 160–161 (Stage 2 labeling `f`): `twoStageLabeling`, `twoStageLabeling_def`,
  `twoStageLabeling_apply_inl_inl`, `twoStageLabeling_apply_inr_inr`,
  `twoStageLabeling_apply_inl_inr`, `twoStageLabeling_apply_inr_inl`,
  `isBijectiveEdgeLabeling_twoStageLabeling`, `inducedWeight_twoStageLabeling_inl`,
  `inducedWeight_twoStageLabeling_inr`.
* Lines 162–165 (`\label{Equation_Sigma_Des_vi}`):
  `inducedWeight_twoStageLabeling_inl_add_le`, `inducedWeight_twoStageLabeling_inl_succ_le`,
  `inducedWeight_twoStageLabeling_inl_sub_ge_sq`.
* Lines 166–169 (`\label{Equation_Sigma_Des_wj}`):
  `inducedWeight_twoStageLabeling_inr_add_le`, `inducedWeight_twoStageLabeling_inr_succ_le`,
  `inducedWeight_twoStageLabeling_inr_sub_ge_card`.
-/

public section

namespace Papers.arxiv_2609_35245

open SimpleGraph

/-! ### 1. Edge-Set Cardinalities of Disjoint Sums and Complete Joins -/

section EdgeCardinalities

/-- The number of edges of a disjoint sum `G₁ ⊕g G₂` equals the sum of the edge counts of `G₁`
and `G₂`. -/
theorem ncard_edgeSet_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr edgeSetSumEquiv, Nat.card_sum]

/-- Canonical decomposition equivalence identifying edges of `G₁.join G₂` with either internal
edges of `G₁ ⊕g G₂` or ordered cross-vertex pairs in `V₁ × V₂`. -/
@[expose] def edgeSetJoinEquiv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).edgeSet ≃ (G₁ ⊕g G₂).edgeSet ⊕ (V₁ × V₂) where
  toFun := fun ⟨e, he⟩ ↦ e.fromRelNdrec (sym := (G₁.join G₂).symm) he (fun
    | .inl u, .inl v, h =>
        .inl ⟨s(.inl u, .inl v), (G₁ ⊕g G₂).mem_edgeSet.mpr (sum_adj_inl.mpr h)⟩
    | .inr u, .inr v, h =>
        .inl ⟨s(.inr u, .inr v), (G₁ ⊕g G₂).mem_edgeSet.mpr (sum_adj_inr.mpr h)⟩
    | .inl u, .inr w, _ => .inr (u, w)
    | .inr w, .inl u, _ => .inr (u, w)) (by
    rintro (_ | _) (_ | _) h <;> simp [Sym2.eq_swap])
  invFun
    | .inl ⟨e, he⟩ =>
        ⟨e, edgeSet_mono (fun x y h ↦ by rcases x with u | u <;> rcases y with v | v <;> simp_all)
          he⟩
    | .inr (u, w) => ⟨s(.inl u, .inr w), (G₁.join G₂).mem_edgeSet.mpr (join_adj_inl_inr u w)⟩
  left_inv := by
    rintro ⟨⟨u | u, v | v⟩, h⟩
    · rfl
    · rfl
    · exact Subtype.ext Sym2.eq_swap
    · rfl
  right_inv := by
    rintro (⟨⟨u | u, v | v⟩, h⟩ | ⟨u, w⟩)
    · rfl
    · exact absurd ((G₁ ⊕g G₂).mem_edgeSet.mp h) (not_adj_sum_inl_inr u v)
    · exact absurd ((G₁ ⊕g G₂).adj_symm ((G₁ ⊕g G₂).mem_edgeSet.mp h))
        (not_adj_sum_inl_inr v u)
    · rfl
    · rfl

@[simp]
theorem edgeSetJoinEquiv_apply_inl_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u₁ u₂ : V₁} (h : G₁.Adj u₁ u₂) :
    edgeSetJoinEquiv G₁ G₂ ⟨s(.inl u₁, .inl u₂), (G₁.join G₂).mem_edgeSet.mpr h⟩ =
      .inl ⟨s(.inl u₁, .inl u₂), (G₁ ⊕g G₂).mem_edgeSet.mpr (sum_adj_inl.mpr h)⟩ := rfl

@[simp]
theorem edgeSetJoinEquiv_apply_inr_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {w₁ w₂ : V₂} (h : G₂.Adj w₁ w₂) :
    edgeSetJoinEquiv G₁ G₂ ⟨s(.inr w₁, .inr w₂), (G₁.join G₂).mem_edgeSet.mpr h⟩ =
      .inl ⟨s(.inr w₁, .inr w₂), (G₁ ⊕g G₂).mem_edgeSet.mpr (sum_adj_inr.mpr h)⟩ := rfl

@[simp]
theorem edgeSetJoinEquiv_apply_inl_inr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u : V₁) (w : V₂) :
    edgeSetJoinEquiv G₁ G₂
        ⟨s(.inl u, .inr w), (G₁.join G₂).mem_edgeSet.mpr (join_adj_inl_inr u w)⟩ =
      .inr (u, w) := rfl

@[simp]
theorem edgeSetJoinEquiv_apply_inr_inl {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (w : V₂) (u : V₁) :
    edgeSetJoinEquiv G₁ G₂
        ⟨s(.inr w, .inl u), (G₁.join G₂).mem_edgeSet.mpr (join_adj_inr_inl w u)⟩ =
      .inr (u, w) := rfl

/-- The number of edges of a complete join `G₁.join G₂` equals `(G₁ ⊕g G₂).edgeSet.ncard` plus
`Nat.card V₁ * Nat.card V₂`. -/
theorem ncard_edgeSet_join {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).edgeSet.ncard =
      (G₁ ⊕g G₂).edgeSet.ncard + Nat.card V₁ * Nat.card V₂ := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (edgeSetJoinEquiv G₁ G₂), Nat.card_sum, Nat.card_prod]

/-- Specialization of `Papers.arxiv_2609_35245.ncard_edgeSet_join` to `Fin n₁` and `Fin n₂`. -/
theorem ncard_edgeSet_join_fin {n₁ n₂ : ℕ}
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)) :
    (H₁.join H₂).edgeSet.ncard = (H₁ ⊕g H₂).edgeSet.ncard + n₁ * n₂ := by
  simpa only [Nat.card_fin] using ncard_edgeSet_join H₁ H₂

end EdgeCardinalities

/-! ### 2. Stage 1 Bijective Labeling and Vertex-Sorting Reduction -/

section StageOne

/-- Every finite-edge simple graph admits a bijective `[1, |E(G)|]` edge labeling. -/
theorem exists_isBijectiveEdgeLabeling {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    ∃ f : G.EdgeLabeling ℕ, G.IsBijectiveEdgeLabeling f := by
  let φ : G.edgeSet ≃ Fin G.edgeSet.ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq G.edgeSet)
  let f : G.EdgeLabeling ℕ := fun e ↦ (φ e).1 + 1
  refine ⟨f, ?_⟩
  rw [isBijectiveEdgeLabeling_iff]
  refine ⟨fun e _ ↦ ⟨Nat.le_add_left 1 _, (φ e).isLt⟩,
    fun e₁ _ e₂ _ h ↦ φ.injective (Fin.ext (Nat.succ.inj h)), fun k hk ↦ ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  have hk12 : k - 1 < G.edgeSet.ncard := by omega
  refine ⟨φ.symm ⟨k - 1, hk12⟩, Set.mem_univ _, ?_⟩
  change (φ (φ.symm ⟨k - 1, hk12⟩)).1 + 1 = k
  rw [Equiv.apply_symm_apply]
  dsimp only
  omega

private lemma exists_sorted_fin_join_iso_fin {n₁ n₂ : ℕ}
    (K₁ : SimpleGraph (Fin n₁)) (K₂ : SimpleGraph (Fin n₂)) :
    ∃ (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
      (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ),
      (H₁ ⊕g H₂).IsBijectiveEdgeLabeling f₀ ∧
      Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)) ∧
      Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)) ∧
      Nonempty (H₁.join H₂ ≃g K₁.join K₂) := by
  obtain ⟨g₀, hg₀⟩ := exists_isBijectiveEdgeLabeling (K₁ ⊕g K₂)
  let w₁ : Fin n₁ → ℕ := fun i ↦ (K₁ ⊕g K₂).inducedWeight g₀ (.inl i)
  let w₂ : Fin n₂ → ℕ := fun j ↦ (K₁ ⊕g K₂).inducedWeight g₀ (.inr j)
  let σ₁ : Equiv.Perm (Fin n₁) := Tuple.sort w₁
  let σ₂ : Equiv.Perm (Fin n₂) := Tuple.sort w₂
  let H₁ : SimpleGraph (Fin n₁) := K₁.comap σ₁
  let H₂ : SimpleGraph (Fin n₂) := K₂.comap σ₂
  let φ₁ : H₁ ≃g K₁ := ⟨σ₁, Iff.rfl⟩
  let φ₂ : H₂ ≃g K₂ := ⟨σ₂, Iff.rfl⟩
  let φSum : H₁ ⊕g H₂ ≃g K₁ ⊕g K₂ := Iso.sumCongr φ₁ φ₂
  let f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ := g₀.pullback φSum.toHom
  refine ⟨H₁, H₂, f₀, φSum.isBijectiveEdgeLabeling_pullback hg₀, ?_, ?_,
    ⟨Iso.joinCongr φ₁ φ₂⟩⟩
  · intro i₁ i₂ hle
    change (H₁ ⊕g H₂).inducedWeight f₀ (.inl i₁) ≤ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i₂)
    rw [φSum.inducedWeight_pullback g₀ (.inl i₁), φSum.inducedWeight_pullback g₀ (.inl i₂)]
    exact Tuple.monotone_sort w₁ hle
  · intro j₁ j₂ hle
    change (H₁ ⊕g H₂).inducedWeight f₀ (.inr j₁) ≤ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j₂)
    rw [φSum.inducedWeight_pullback g₀ (.inr j₁), φSum.inducedWeight_pullback g₀ (.inr j₂)]
    exact Tuple.monotone_sort w₂ hle

/-- Stage 1 vertex-sorting reduction: for any finite graphs `G₁` and `G₂`, `G₁.join G₂` is
isomorphic to `H₁.join H₂` on `Fin (Nat.card V₁)` and `Fin (Nat.card V₂)` equipped with a
bijective Stage-1 edge labeling `f₀` of `H₁ ⊕g H₂` whose induced weights are nondecreasing on
both sides. -/
theorem exists_sorted_fin_join_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∃ (H₁ : SimpleGraph (Fin (Nat.card V₁))) (H₂ : SimpleGraph (Fin (Nat.card V₂)))
      (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ),
      (H₁ ⊕g H₂).IsBijectiveEdgeLabeling f₀ ∧
      Monotone (fun i : Fin (Nat.card V₁) ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)) ∧
      Monotone (fun j : Fin (Nat.card V₂) ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)) ∧
      Nonempty (H₁.join H₂ ≃g G₁.join G₂) := by
  let e₁ : Fin (Nat.card V₁) ≃ V₁ := (Finite.equivFin V₁).symm
  let e₂ : Fin (Nat.card V₂) ≃ V₂ := (Finite.equivFin V₂).symm
  let K₁ : SimpleGraph (Fin (Nat.card V₁)) := G₁.comap e₁
  let K₂ : SimpleGraph (Fin (Nat.card V₂)) := G₂.comap e₂
  let ψ₁ : K₁ ≃g G₁ := ⟨e₁, Iff.rfl⟩
  let ψ₂ : K₂ ≃g G₂ := ⟨e₂, Iff.rfl⟩
  obtain ⟨H₁, H₂, f₀, hf₀, hmono₁, hmono₂, ⟨φ⟩⟩ := exists_sorted_fin_join_iso_fin K₁ K₂
  exact ⟨H₁, H₂, f₀, hf₀, hmono₁, hmono₂, ⟨φ.trans (Iso.joinCongr ψ₁ ψ₂)⟩⟩

end StageOne

/-! ### 3. Stage 2 Labeling and Induced Weight Formulas -/

section StageTwo

/-- Stage 2 edge labeling of `H₁.join H₂`: agrees with `f₀` on edges of `H₁ ⊕g H₂` and labels
each cross edge `s(.inl i, .inr j)` by `(H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1`. -/
@[expose] noncomputable def twoStageLabeling {n₁ n₂ : ℕ}
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
    (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ) : (H₁.join H₂).EdgeLabeling ℕ :=
  fun e ↦ match edgeSetJoinEquiv H₁ H₂ e with
    | .inl e₀ => f₀ e₀
    | .inr (i, j) => (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1

/-- Definitional expansion of `Papers.arxiv_2609_35245.twoStageLabeling`. -/
theorem twoStageLabeling_def {n₁ n₂ : ℕ}
    (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
    (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ) (e : (H₁.join H₂).edgeSet) :
    twoStageLabeling H₁ H₂ f₀ e = match edgeSetJoinEquiv H₁ H₂ e with
      | .inl e₀ => f₀ e₀
      | .inr (i, j) => (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1 := rfl

@[simp]
theorem twoStageLabeling_apply_inl_inl {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} {i₁ i₂ : Fin n₁} (h : H₁.Adj i₁ i₂) :
    twoStageLabeling H₁ H₂ f₀ ⟨s(.inl i₁, .inl i₂), (H₁.join H₂).mem_edgeSet.mpr h⟩ =
      f₀ ⟨s(.inl i₁, .inl i₂), (H₁ ⊕g H₂).mem_edgeSet.mpr (sum_adj_inl.mpr h)⟩ := rfl

@[simp]
theorem twoStageLabeling_apply_inr_inr {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} {j₁ j₂ : Fin n₂} (h : H₂.Adj j₁ j₂) :
    twoStageLabeling H₁ H₂ f₀ ⟨s(.inr j₁, .inr j₂), (H₁.join H₂).mem_edgeSet.mpr h⟩ =
      f₀ ⟨s(.inr j₁, .inr j₂), (H₁ ⊕g H₂).mem_edgeSet.mpr (sum_adj_inr.mpr h)⟩ := rfl

@[simp]
theorem twoStageLabeling_apply_inl_inr {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (i : Fin n₁) (j : Fin n₂) :
    twoStageLabeling H₁ H₂ f₀
        ⟨s(.inl i, .inr j), (H₁.join H₂).mem_edgeSet.mpr (join_adj_inl_inr i j)⟩ =
      (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1 := rfl

@[simp]
theorem twoStageLabeling_apply_inr_inl {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (j : Fin n₂) (i : Fin n₁) :
    twoStageLabeling H₁ H₂ f₀
        ⟨s(.inr j, .inl i), (H₁.join H₂).mem_edgeSet.mpr (join_adj_inr_inl j i)⟩ =
      (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1 := rfl

private lemma fin_prod_bound {n₁ n₂ : ℕ} (i : Fin n₁) (j : Fin n₂) :
    i.val * n₂ + j.val + 1 ≤ n₁ * n₂ := by
  calc i.val * n₂ + j.val + 1
      ≤ i.val * n₂ + n₂ := by omega
    _ = (i.val + 1) * n₂ := by ring
    _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ i.isLt

/-- Extending a bijective Stage 1 edge labeling `f₀` of `H₁ ⊕g H₂` via `twoStageLabeling` yields a
bijective edge labeling of `H₁.join H₂`. -/
theorem isBijectiveEdgeLabeling_twoStageLabeling {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (hf₀ : (H₁ ⊕g H₂).IsBijectiveEdgeLabeling f₀) :
    (H₁.join H₂).IsBijectiveEdgeLabeling (twoStageLabeling H₁ H₂ f₀) := by
  let f₀' : (H₁ ⊕g H₂).edgeSet → ℕ := f₀
  let f₂' : (H₁.join H₂).edgeSet → ℕ := twoStageLabeling H₁ H₂ f₀
  have hf₂_inl : ∀ e e₀, edgeSetJoinEquiv H₁ H₂ e = .inl e₀ → f₂' e = f₀' e₀ := fun e e₀ h ↦ by
    change twoStageLabeling H₁ H₂ f₀ e = f₀ e₀
    rw [twoStageLabeling_def, h]
  have hf₂_inr : ∀ e i j, edgeSetJoinEquiv H₁ H₂ e = .inr (i, j) →
      f₂' e = (H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1 := fun e i j h ↦ by
    change twoStageLabeling H₁ H₂ f₀ e = _
    rw [twoStageLabeling_def, h]
  rw [isBijectiveEdgeLabeling_iff, ncard_edgeSet_join_fin]
  set m' := (H₁ ⊕g H₂).edgeSet.ncard
  refine ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ heq ↦ ?_, fun k hk ↦ ?_⟩
  · change f₂' e ∈ Set.Icc 1 (m' + n₁ * n₂)
    rcases h : edgeSetJoinEquiv H₁ H₂ e with e₀ | ⟨i, j⟩
    · rw [hf₂_inl e e₀ h]
      exact ⟨hf₀.one_le e₀, (hf₀.le_ncard_edgeSet e₀).trans (Nat.le_add_right _ _)⟩
    · rw [hf₂_inr e i j h]
      have hb := fin_prod_bound i j
      exact ⟨by omega, by dsimp [m']; omega⟩
  · apply (edgeSetJoinEquiv H₁ H₂).injective
    rcases h1 : edgeSetJoinEquiv H₁ H₂ e₁ with e₀ | ⟨i₁, j₁⟩ <;>
      rcases h2 : edgeSetJoinEquiv H₁ H₂ e₂ with e₀' | ⟨i₂, j₂⟩
    · have hval : f₀' e₀ = f₀' e₀' := by
        rw [← hf₂_inl e₁ e₀ h1, ← hf₂_inl e₂ e₀' h2]; exact heq
      exact congrArg Sum.inl (hf₀.injective hval)
    · exfalso
      have hval : f₀' e₀ = m' + i₂.val * n₂ + j₂.val + 1 := by
        rw [← hf₂_inl e₁ e₀ h1, ← hf₂_inr e₂ i₂ j₂ h2]; exact heq
      have hle := hf₀.le_ncard_edgeSet e₀
      change f₀' e₀ ≤ m' at hle
      omega
    · exfalso
      have hval : m' + i₁.val * n₂ + j₁.val + 1 = f₀' e₀' := by
        rw [← hf₂_inr e₁ i₁ j₁ h1, ← hf₂_inl e₂ e₀' h2]; exact heq
      have hle := hf₀.le_ncard_edgeSet e₀'
      change f₀' e₀' ≤ m' at hle
      omega
    · have hval : m' + i₁.val * n₂ + j₁.val + 1 = m' + i₂.val * n₂ + j₂.val + 1 := by
        rw [← hf₂_inr e₁ i₁ j₁ h1, ← hf₂_inr e₂ i₂ j₂ h2]; exact heq
      have hidx : i₁.val * n₂ + j₁.val = i₂.val * n₂ + j₂.val := by omega
      have hfp : finProdFinEquiv (i₁, j₁) = finProdFinEquiv (i₂, j₂) := by
        apply Fin.ext
        simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hidx
      exact congrArg Sum.inr (finProdFinEquiv.injective hfp)
  · by_cases hle : k ≤ m'
    · obtain ⟨e₀, he₀⟩ := hf₀.exists_edge_eq hk.1 hle
      refine ⟨(edgeSetJoinEquiv H₁ H₂).symm (.inl e₀), Set.mem_univ _, ?_⟩
      exact (hf₂_inl _ e₀ ((edgeSetJoinEquiv H₁ H₂).apply_symm_apply _)).trans he₀
    · have hk_gt : m' < k := lt_of_not_ge hle
      have hlt : k - m' - 1 < n₁ * n₂ := by have := hk.2; omega
      let p := finProdFinEquiv.symm ⟨k - m' - 1, hlt⟩
      have hp : finProdFinEquiv p = ⟨k - m' - 1, hlt⟩ := finProdFinEquiv.apply_symm_apply _
      have hval : p.1.val * n₂ + p.2.val = k - m' - 1 := by
        have := congrArg Fin.val hp
        simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using this
      refine ⟨(edgeSetJoinEquiv H₁ H₂).symm (.inr p), Set.mem_univ _, ?_⟩
      change f₂' ((edgeSetJoinEquiv H₁ H₂).symm (.inr p)) = k
      rw [hf₂_inr _ p.1 p.2 ((edgeSetJoinEquiv H₁ H₂).apply_symm_apply _)]
      dsimp only [m'] at hk_gt hlt hval ⊢
      omega

private lemma inducedWeight_eq_sum_dite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : G.EdgeLabeling ℕ) (v : V) :
    G.inducedWeight f v =
      ∑ w : V, if h : G.Adj v w then f ⟨s(v, w), G.mem_edgeSet.mpr h⟩ else 0 := by
  classical
  let f' : G.edgeSet → ℕ := f
  change G.inducedWeight f v =
    ∑ w : V, if h : G.Adj v w then f' ⟨s(v, w), G.mem_edgeSet.mpr h⟩ else 0
  rw [inducedWeight_eq_sum_neighborFinset]
  change ∑ w ∈ (G.neighborFinset v).attach,
      f' ⟨s(v, w.1), G.mem_edgeSet.mpr ((mem_neighborFinset G v w.1).mp w.2)⟩ = _
  have h1 :
      ∑ w ∈ (G.neighborFinset v).attach,
          f' ⟨s(v, w.1), G.mem_edgeSet.mpr ((mem_neighborFinset G v w.1).mp w.2)⟩ =
        ∑ w ∈ G.neighborFinset v,
          if h : G.Adj v w then f' ⟨s(v, w), G.mem_edgeSet.mpr h⟩ else 0 := by
    rw [← Finset.sum_attach (G.neighborFinset v)
      (fun w ↦ if h : G.Adj v w then f' ⟨s(v, w), G.mem_edgeSet.mpr h⟩ else 0)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hvw : G.Adj v w.1 := (mem_neighborFinset G v w.1).mp w.2
    simp [hvw]
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
  have hn : ¬ G.Adj v w := by simpa using hw
  simp [hn]

/-- Exact Stage 2 induced vertex weight for every vertex `.inl i` (`i : Fin n₁`). -/
theorem inducedWeight_twoStageLabeling_inl {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (i : Fin n₁) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i) =
      (H₁ ⊕g H₂).inducedWeight f₀ (.inl i) +
        ∑ j : Fin n₂, ((H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1) := by
  classical
  rw [inducedWeight_eq_sum_dite (H₁.join H₂), inducedWeight_eq_sum_dite (H₁ ⊕g H₂),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hzero :
      (∑ j : Fin n₂,
        if h : (H₁ ⊕g H₂).Adj (.inl i) (.inr j) then
          f₀ ⟨s(.inl i, .inr j), (H₁ ⊕g H₂).mem_edgeSet.mpr h⟩
        else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [hzero, add_zero]
  rfl

/-- Exact Stage 2 induced vertex weight for every vertex `.inr j` (`j : Fin n₂`). -/
theorem inducedWeight_twoStageLabeling_inr {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ} (j : Fin n₂) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j) =
      (H₁ ⊕g H₂).inducedWeight f₀ (.inr j) +
        ∑ i : Fin n₁, ((H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j.val + 1) := by
  classical
  rw [inducedWeight_eq_sum_dite (H₁.join H₂), inducedWeight_eq_sum_dite (H₁ ⊕g H₂),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hzero :
      (∑ i : Fin n₁,
        if h : (H₁ ⊕g H₂).Adj (.inr j) (.inl i) then
          f₀ ⟨s(.inr j, .inl i), (H₁ ⊕g H₂).mem_edgeSet.mpr h⟩
        else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hzero, zero_add, add_comm]
  rfl

end StageTwo

/-! ### 4. Monotone Weight-Gap Bounds: Equations (2.1) and (2.2) -/

section WeightGapBounds

/-- General Stage 2 weight-gap bound on the left part `H₁`: if Stage 1 weights on `H₁` are
monotone, then `i₁ ≤ i₂` implies a gap of at least `(i₂ - i₁) * n₂ ^ 2`. -/
theorem inducedWeight_twoStageLabeling_inl_add_le {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {i₁ i₂ : Fin n₁} (hle : i₁ ≤ i₂) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i₁) +
        (i₂.val - i₁.val) * n₂ ^ 2 ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i₂) := by
  rw [inducedWeight_twoStageLabeling_inl, inducedWeight_twoStageLabeling_inl]
  have h1 : (H₁ ⊕g H₂).inducedWeight f₀ (.inl i₁) ≤ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i₂) :=
    hmono hle
  have hsum :
      (∑ j : Fin n₂, ((H₁ ⊕g H₂).edgeSet.ncard + i₁.val * n₂ + j.val + 1)) +
          (i₂.val - i₁.val) * n₂ ^ 2 =
        ∑ j : Fin n₂, ((H₁ ⊕g H₂).edgeSet.ncard + i₂.val * n₂ + j.val + 1) := by
    have hconst :
        (i₂.val - i₁.val) * n₂ ^ 2 = ∑ _j : Fin n₂, (i₂.val - i₁.val) * n₂ := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle' : i₁.val ≤ i₂.val := hle
    have hmul : i₁.val * n₂ + (i₂.val - i₁.val) * n₂ = i₂.val * n₂ := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle']
    omega
  omega

/-- Consecutive Stage 2 weight-gap bound on `H₁`:
`σ(v_i) + n₂ ^ 2 ≤ σ(v_{i+1})`. -/
theorem inducedWeight_twoStageLabeling_inl_succ_le {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    {i : Fin n₁} (hi : i.val + 1 < n₁) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i) + n₂ ^ 2 ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl ⟨i.val + 1, hi⟩) := by
  simpa using inducedWeight_twoStageLabeling_inl_add_le hmono
    (show i ≤ ⟨i.val + 1, hi⟩ from Nat.le_succ i.val)

/-- Equation (2.1): for `3 ≤ n₂`, consecutive Stage 2 vertex weights in `H₁` satisfy
`9 ≤ n₂ ^ 2 ≤ σ(v_{i+1}) - σ(v_i)`. -/
theorem inducedWeight_twoStageLabeling_inl_sub_ge_sq {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun i : Fin n₁ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inl i)))
    (hn₂ : 3 ≤ n₂) {i : Fin n₁} (hi : i.val + 1 < n₁) :
    9 ≤ n₂ ^ 2 ∧ n₂ ^ 2 ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl ⟨i.val + 1, hi⟩) -
        (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl i) := by
  have h9 : 9 ≤ n₂ ^ 2 := by nlinarith
  have hle := inducedWeight_twoStageLabeling_inl_succ_le hmono hi
  exact ⟨h9, Nat.le_sub_of_add_le' hle⟩

/-- General Stage 2 weight-gap bound on the right part `H₂`: if Stage 1 weights on `H₂` are
monotone, then `j₁ ≤ j₂` implies a gap of at least `(j₂ - j₁) * n₁`. -/
theorem inducedWeight_twoStageLabeling_inr_add_le {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)))
    {j₁ j₂ : Fin n₂} (hle : j₁ ≤ j₂) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j₁) +
        (j₂.val - j₁.val) * n₁ ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j₂) := by
  rw [inducedWeight_twoStageLabeling_inr, inducedWeight_twoStageLabeling_inr]
  have h2 : (H₁ ⊕g H₂).inducedWeight f₀ (.inr j₁) ≤ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j₂) :=
    hmono hle
  have hsum :
      (∑ i : Fin n₁, ((H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j₁.val + 1)) +
          (j₂.val - j₁.val) * n₁ =
        ∑ i : Fin n₁, ((H₁ ⊕g H₂).edgeSet.ncard + i.val * n₂ + j₂.val + 1) := by
    have hconst : (j₂.val - j₁.val) * n₁ = ∑ _i : Fin n₁, (j₂.val - j₁.val) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle' : j₁.val ≤ j₂.val := hle
    omega
  omega

/-- Consecutive Stage 2 weight-gap bound on `H₂`:
`σ(w_j) + n₁ ≤ σ(w_{j+1})`. -/
theorem inducedWeight_twoStageLabeling_inr_succ_le {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)))
    {j : Fin n₂} (hj : j.val + 1 < n₂) :
    (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j) + n₁ ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr ⟨j.val + 1, hj⟩) := by
  simpa using inducedWeight_twoStageLabeling_inr_add_le hmono
    (show j ≤ ⟨j.val + 1, hj⟩ from Nat.le_succ j.val)

/-- Equation (2.2): for `3 ≤ n₁`, consecutive Stage 2 vertex weights in `H₂` satisfy
`3 ≤ n₁ ≤ σ(w_{j+1}) - σ(w_j)`. -/
theorem inducedWeight_twoStageLabeling_inr_sub_ge_card {n₁ n₂ : ℕ}
    {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
    {f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ}
    (hmono : Monotone (fun j : Fin n₂ ↦ (H₁ ⊕g H₂).inducedWeight f₀ (.inr j)))
    (hn₁ : 3 ≤ n₁) {j : Fin n₂} (hj : j.val + 1 < n₂) :
    3 ≤ n₁ ∧ n₁ ≤
      (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr ⟨j.val + 1, hj⟩) -
        (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr j) :=
  ⟨hn₁, Nat.le_sub_of_add_le' (inducedWeight_twoStageLabeling_inr_succ_le hmono hj)⟩

/-- Concrete intended-domain non-vacuity witness on `(pathGraph 3).join (pathGraph 3)`: produces
sorted isomorphic graphs `(H₁, H₂)` with Stage-1 bijective labeling `f₀`, verifies Stage-2
bijectivity on `H₁.join H₂`, and checks both Equation (2.1) and Equation (2.2). -/
theorem twoStageLabeling_witness_three_three :
    ∃ (H₁ : SimpleGraph (Fin 3)) (H₂ : SimpleGraph (Fin 3))
      (f₀ : (H₁ ⊕g H₂).EdgeLabeling ℕ),
      (H₁.join H₂).IsBijectiveEdgeLabeling (twoStageLabeling H₁ H₂ f₀) ∧
      9 ≤ (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl 1) -
        (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inl 0) ∧
      3 ≤ (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr 1) -
        (H₁.join H₂).inducedWeight (twoStageLabeling H₁ H₂ f₀) (.inr 0) ∧
      Nonempty (H₁.join H₂ ≃g (pathGraph 3).join (pathGraph 3)) := by
  obtain ⟨H₁, H₂, f₀, hf₀, hmono₁, hmono₂, hiso⟩ :=
    exists_sorted_fin_join_iso_fin (pathGraph 3) (pathGraph 3)
  have h21 := inducedWeight_twoStageLabeling_inl_sub_ge_sq hmono₁ le_rfl (i := 0) (by decide)
  have h22 := inducedWeight_twoStageLabeling_inr_sub_ge_card hmono₂ le_rfl (j := 0) (by decide)
  exact ⟨H₁, H₂, f₀, isBijectiveEdgeLabeling_twoStageLabeling hf₀,
    h21.1.trans h21.2, h22.1.trans h22.2, hiso⟩

end WeightGapBounds

end Papers.arxiv_2609_35245
