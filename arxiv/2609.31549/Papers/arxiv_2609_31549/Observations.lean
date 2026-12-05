module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Compactness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Shift-Chain Edge-Count Bounds, Coordinate Projections, and Uniformity Monotonicity

This module formalizes the foundational observations on shift-chains: strict vertex-sum
injectivity, the `[10, 4 * n - 6]` sum interval for `4`-edges, the `r * (n - r) + 1` edge-count
bound on both `TauCeti.UniformHypergraph` and `Hypergraph`, coordinate projections `coordProj`,
their bridge under `toHypergraph`, and uniformity monotonicity for `k`- and `2`-colorability.

## Main declarations

- **Vertex-sum bounds and edge-count bounds**:
  - `Papers.arxiv_2609_31549.UniformChain.EdgeLt.sum_val_lt`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.injOn_sum_val_add_one`: strict
    monotonicity and injectivity of vertex sums along shift-chains on `Fin n`.
  - `Papers.arxiv_2609_31549.UniformChain.sum_val_add_one_bounds`,
    `Papers.arxiv_2609_31549.UniformChain.sum_val_add_one_bounds_four`: `1`-indexed
    vertex-sum intervals `[r(r + 1) / 2, r n - r(r - 1) / 2]` and `[10, 4 n - 6]`.
  - `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.card_edges_le`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain.size_le`: sharp `r * (n - r) + 1`
    edge-count upper bound on shift-chains.
- **Coordinate projections and uniformity monotonicity**:
  - `Papers.arxiv_2609_31549.UniformChain.coordProj`,
    `Papers.arxiv_2609_31549.SetChain.coordProj`,
    `Papers.arxiv_2609_31549.UniformChain.toHypergraph_coordProj`: coordinate projections
    onto an index subset `I ⊆ Fin r` and their bridge under `toHypergraph`.
  - `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_of_le`,
    `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isTwoColorable_of_le`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_of_le`,
    `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isTwoColorable_of_le`: monotonicity of
    `k`- and `2`-colorability in the uniformity `r`.

## Source correspondence

Coverage of `main.tex`:
- Vertex-sum interval and `r(n - r) + 1` edge-count bound (`\label{sect:shift_chain_obs}` and
  `\label{sect:linear}`): `Papers.arxiv_2609_31549.UniformChain.sum_val_add_one_bounds`,
  `Papers.arxiv_2609_31549.UniformChain.sum_val_add_one_bounds_four`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.injOn_sum_val_add_one`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.card_edges_le`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.size_le`.
- Coordinate projections and uniformity monotonicity:
  `Papers.arxiv_2609_31549.UniformChain.coordProj`,
  `Papers.arxiv_2609_31549.SetChain.coordProj`,
  `Papers.arxiv_2609_31549.UniformChain.IsShiftChain.isColorable_of_le`,
  `Papers.arxiv_2609_31549.SetChain.IsShiftChain.isColorable_of_le`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_31549

open Hypergraph
open TauCeti (UniformHypergraph)

/-! ### Vertex-sum intervals and edge-count bounds for shift-chains -/

namespace UniformChain

section VertexSumAndEdgeBounds

private lemma sum_fin_eq_orderEmbOfFin {n r : ℕ} (e : Finset (Fin n)) (he : #e = r)
    (g : Fin n → ℕ) : ∑ v ∈ e, g v = ∑ i : Fin r, g (e.orderEmbOfFin he i) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ e he]
  rw [Finset.sum_map]
  rfl

/-- Under `EdgeLt` on `Fin n`, the `0`-indexed vertex sum strictly increases. -/
theorem EdgeLt.sum_val_lt {n r : ℕ} {e f : Finset (Fin n)} {he : #e = r} {hf : #f = r}
    (hlt : EdgeLt e f he hf) : ∑ v ∈ e, (v : ℕ) < ∑ v ∈ f, (v : ℕ) := by
  obtain ⟨hle, i₀, hi₀⟩ := edgeLt_iff_edgeLe_and_exists_lt.mp hlt
  rw [sum_fin_eq_orderEmbOfFin e he, sum_fin_eq_orderEmbOfFin f hf]
  exact Finset.sum_lt_sum (fun i _ ↦ Fin.le_def.mp (hle.orderEmbOfFin_le i))
    ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Under `EdgeLt` on `Fin n`, the `1`-indexed vertex sum strictly increases. -/
theorem EdgeLt.sum_val_add_one_lt {n r : ℕ} {e f : Finset (Fin n)} {he : #e = r} {hf : #f = r}
    (hlt : EdgeLt e f he hf) : ∑ v ∈ e, ((v : ℕ) + 1) < ∑ v ∈ f, ((v : ℕ) + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    he, hf]
  exact Nat.add_lt_add_right hlt.sum_val_lt _

/-- On a shift-chain over `Fin n`, the `0`-indexed vertex sum is injective on `H.edges`. -/
theorem IsShiftChain.injOn_sum_val {n r : ℕ} {H : UniformHypergraph r (Fin n)}
    (hH : IsShiftChain H) :
    Set.InjOn (fun e : Finset (Fin n) ↦ ∑ v ∈ e, (v : ℕ)) (H.edges : Set (Finset (Fin n))) :=
  fun _ he _ hf hsum ↦ (hH.edgeLt_or_eq_or_edgeLt he hf).elim
    (fun hlt ↦ absurd hsum (ne_of_lt hlt.sum_val_lt))
    (Or.elim · id fun hgt ↦ absurd hsum (ne_of_gt hgt.sum_val_lt))

/-- On a shift-chain over `Fin n`, the `1`-indexed vertex sum is injective on `H.edges`. -/
theorem IsShiftChain.injOn_sum_val_add_one {n r : ℕ} {H : UniformHypergraph r (Fin n)}
    (hH : IsShiftChain H) :
    Set.InjOn (fun e : Finset (Fin n) ↦ ∑ v ∈ e, ((v : ℕ) + 1))
      (H.edges : Set (Finset (Fin n))) :=
  fun _ he _ hf hsum ↦ (hH.edgeLt_or_eq_or_edgeLt he hf).elim
    (fun hlt ↦ absurd hsum (ne_of_lt hlt.sum_val_add_one_lt))
    (Or.elim · id fun hgt ↦ absurd hsum (ne_of_gt hgt.sum_val_add_one_lt))

private lemma two_mul_sum_fin_val (r : ℕ) : 2 * ∑ i : Fin r, (i : ℕ) = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_sum_fin_val_add_one (r : ℕ) :
    2 * ∑ i : Fin r, ((i : ℕ) + 1) = r * (r + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, mul_add, two_mul_sum_fin_val]
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]; ring

private lemma sum_fin_val_add_one (r : ℕ) : ∑ i : Fin r, ((i : ℕ) + 1) = r * (r + 1) / 2 := by
  have h := two_mul_sum_fin_val_add_one r; omega

private lemma upper_sum_eq_of_le {n r : ℕ} (hrn : r ≤ n) :
    r * (n - r) + r * (r + 1) / 2 = r * n - r * (r - 1) / 2 := by
  have ha : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
    rw [← sum_fin_val_add_one]; exact two_mul_sum_fin_val_add_one r
  have hb : 2 * (r * (r - 1) / 2) = r * (r - 1) := by have h := two_mul_sum_fin_val r; omega
  have hrr : r * (r + 1) + r * (r - 1) = 2 * (r * r) := by
    rcases r with _ | r
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  have hmul : r * n = r * (n - r) + r * r := by rw [← Nat.mul_add, Nat.sub_add_cancel hrn]
  omega

private lemma orderEmbOfFin_val_bounds {n r : ℕ} (u : Fin r ↪o Fin n) (hrn : r ≤ n)
    (i : Fin r) : (i : ℕ) ≤ (u i : ℕ) ∧ (u i : ℕ) ≤ n - r + (i : ℕ) := by
  constructor
  · obtain ⟨k, hk⟩ := i
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < r := Nat.lt_of_succ_lt hk
      have hlt : (u ⟨m, hm⟩ : ℕ) < (u ⟨m + 1, hk⟩ : ℕ) :=
        Fin.lt_def.mp (u.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
      have ihm : m ≤ (u ⟨m, hm⟩ : ℕ) := ih hm
      change m + 1 ≤ (u ⟨m + 1, hk⟩ : ℕ); omega
  · have hd : ∀ d : ℕ, ∀ (k : ℕ) (hk : k < r), k + d = r - 1 →
        (u ⟨k, hk⟩ : ℕ) ≤ n - r + k := by
      intro d
      induction d with
      | zero => intro k hk hkd; have hlt_n : (u ⟨k, hk⟩ : ℕ) < n := (u ⟨k, hk⟩).2; omega
      | succ d ih =>
        intro k hk hkd
        have hk1 : k + 1 < r := by omega
        have hstep : (u ⟨k + 1, hk1⟩ : ℕ) ≤ n - r + (k + 1) := ih (k + 1) hk1 (by omega)
        have hlt : (u ⟨k, hk⟩ : ℕ) < (u ⟨k + 1, hk1⟩ : ℕ) :=
          Fin.lt_def.mp (u.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
        omega
    exact hd (r - 1 - i.1) i.1 i.2 (by omega)

/-- **`1`-indexed vertex-sum interval for `r`-edges on `Fin n`.** -/
theorem sum_val_add_one_bounds {n r : ℕ} {e : Finset (Fin n)} (he : #e = r) :
    r * (r + 1) / 2 ≤ ∑ v ∈ e, ((v : ℕ) + 1) ∧
      ∑ v ∈ e, ((v : ℕ) + 1) ≤ r * n - r * (r - 1) / 2 := by
  have hrn : r ≤ n := he ▸ (Finset.card_le_univ e).trans_eq (Fintype.card_fin n)
  let u := e.orderEmbOfFin he
  rw [sum_fin_eq_orderEmbOfFin e he]
  have hlow : ∑ i : Fin r, ((i : ℕ) + 1) ≤ ∑ i : Fin r, ((u i : ℕ) + 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (orderEmbOfFin_val_bounds u hrn i).1 1
  have hhigh : ∑ i : Fin r, ((u i : ℕ) + 1) ≤ ∑ i : Fin r, (n - r + ((i : ℕ) + 1)) :=
    Finset.sum_le_sum fun i _ ↦ by have hb := (orderEmbOfFin_val_bounds u hrn i).2; omega
  have hrhs : ∑ i : Fin r, (n - r + ((i : ℕ) + 1)) = r * n - r * (r - 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sum_fin_val_add_one, upper_sum_eq_of_le hrn]
  rw [sum_fin_val_add_one] at hlow
  exact ⟨hlow, hhigh.trans_eq hrhs⟩

/-- **`1`-indexed vertex-sum interval for `4`-edges on `Fin n`: `[10, 4 * n - 6]`.** -/
theorem sum_val_add_one_bounds_four {n : ℕ} {e : Finset (Fin n)} (he : #e = 4) :
    10 ≤ ∑ v ∈ e, ((v : ℕ) + 1) ∧ ∑ v ∈ e, ((v : ℕ) + 1) ≤ 4 * n - 6 := by
  simpa using sum_val_add_one_bounds he

private lemma card_edges_le_fin {n r : ℕ} {H : UniformHypergraph r (Fin n)}
    (hH : IsShiftChain H) : #H.edges ≤ r * (n - r) + 1 := by
  by_cases hne : H.edges.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have hrn : r ≤ n :=
      (H.edge_card e₀ he₀) ▸ (Finset.card_le_univ e₀).trans_eq (Fintype.card_fin n)
    let s : Finset (Fin n) → ℕ := fun e ↦ ∑ v ∈ e, ((v : ℕ) + 1)
    let a := r * (r + 1) / 2
    let b := r * n - r * (r - 1) / 2
    have hsub : H.edges.image s ⊆ Finset.Icc a b := fun _ hx ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (sum_val_add_one_bounds (H.edge_card e he))
    calc #H.edges = #(H.edges.image s) :=
          (Finset.card_image_of_injOn hH.injOn_sum_val_add_one).symm
      _ ≤ #(Finset.Icc a b) := Finset.card_le_card hsub
      _ = r * (n - r) + 1 := by rw [Nat.card_Icc]; have h := upper_sum_eq_of_le hrn; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Shift-chain edge-count bound (`TauCeti.UniformHypergraph`).** Every `r`-shift-chain `H` on
a finite linearly ordered vertex type `V` satisfies `#H.edges ≤ r * (Fintype.card V - r) + 1`. -/
theorem IsShiftChain.card_edges_le {V : Type*} [Fintype V] [LinearOrder V] {r : ℕ}
    {H : UniformHypergraph r V} (hH : IsShiftChain H) :
    #H.edges ≤ r * (Fintype.card V - r) + 1 := by
  let emb : Fin (Fintype.card V) ↪o V :=
    (Finset.univ : Finset V).orderEmbOfFin Finset.card_univ
  have hsurj : Function.Surjective emb := fun v ↦ by
    have hv : v ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin, Finset.coe_univ]
      exact Set.mem_univ v
    exact hv
  let φ : Fin (Fintype.card V) ≃o V :=
    { toEquiv := Equiv.ofBijective emb ⟨emb.injective, hsurj⟩, map_rel_iff' := emb.le_iff_le }
  calc #H.edges = #(H.mapEquiv φ.symm.toEquiv).edges :=
        (H.card_edges_mapEquiv φ.symm.toEquiv).symm
    _ ≤ r * (Fintype.card V - r) + 1 :=
      card_edges_le_fin ((isShiftChain_mapEquiv_orderIso_iff φ.symm H).mpr hH)

end VertexSumAndEdgeBounds

end UniformChain

namespace SetChain

/-- **Shift-chain hyperedge-count bound (`Hypergraph`).** Every `r`-shift-chain `H : Hypergraph V`
with finite `V(H)` satisfies `H.size ≤ r * (H.order - r) + 1`. -/
theorem IsShiftChain.size_le {V : Type*} [LinearOrder V] {H : Hypergraph V} {r : ℕ}
    (hH : IsShiftChain H r) (hV : V(H).Finite) : H.size ≤ r * (H.order - r) + 1 := by
  let F : Finset (Set V) := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
  have hF : (F : Set (Set V)) ⊆ E(H) := by simp [F]
  obtain ⟨n, H₀, φ, _, hrange, hcard, hH₀, _⟩ := exists_fin_shiftChain_of_finset_subset hH hF
  have hn_le : n ≤ H.order := by
    have hsub : Set.range φ ⊆ V(H) := by
      rw [hrange]
      exact Set.iUnion₂_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hF he)
    calc n = (Set.range φ).ncard := by
          rw [Set.ncard_range_of_injective φ.injective, Nat.card_eq_fintype_card,
            Fintype.card_fin]
      _ ≤ V(H).ncard := Set.ncard_le_ncard hsub hV
      _ = H.order := rfl
  have hsize : H.size = #F := by
    rw [size_def, Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet hV)]
  calc H.size = #H₀.edges := hsize.trans hcard.symm
    _ ≤ r * (n - r) + 1 := by simpa [Fintype.card_fin] using hH₀.card_edges_le
    _ ≤ r * (H.order - r) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le_sub_right hn_le r)) 1

end SetChain

/-! ### Coordinate projections and uniformity monotonicity -/

namespace UniformChain

section CoordProj

variable {V : Type*} [LinearOrder V] {r r' : ℕ}

/-- Coordinate projection `coordProj H I hI` of `H` onto `I : Finset (Fin r)` (`#I = r'`). -/
@[expose]
def coordProj (H : UniformHypergraph r V) (I : Finset (Fin r)) (hI : #I = r') :
    UniformHypergraph r' V where
  edges := H.edges.attach.image fun e ↦
    I.map (e.1.orderEmbOfFin (H.edge_card e.1 e.2)).toEmbedding
  edge_card := fun _ he' ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he'
    rw [Finset.card_map, hI]

lemma coordProj_def (H : UniformHypergraph r V) (I : Finset (Fin r)) (hI : #I = r') :
    (coordProj H I hI).edges = H.edges.attach.image fun e ↦
      I.map (e.1.orderEmbOfFin (H.edge_card e.1 e.2)).toEmbedding := rfl

@[simp, grind =]
theorem mem_coordProj_edges_iff {H : UniformHypergraph r V} {I : Finset (Fin r)}
    {hI : #I = r'} {e' : Finset V} :
    e' ∈ (coordProj H I hI).edges ↔
      ∃ (e : Finset V) (he : e ∈ H.edges),
        I.map (e.orderEmbOfFin (H.edge_card e he)).toEmbedding = e' := by
  simp only [coordProj_def, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

private lemma map_orderEmbOfFin_subset (e : Finset V) (he : #e = r) (I : Finset (Fin r)) :
    I.map (e.orderEmbOfFin he).toEmbedding ⊆ e := fun _ hv ↦ by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.orderEmbOfFin_mem e he i

/-- Coordinate projection preserves `UniformChain.IsShiftChain`. -/
theorem IsShiftChain.coordProj {H : UniformHypergraph r V} (hH : IsShiftChain H)
    (I : Finset (Fin r)) (hI : #I = r') : IsShiftChain (UniformChain.coordProj H I hI) := by
  rw [isShiftChain_iff]
  intro e₁' he₁' e₂' he₂'
  obtain ⟨e₁, he₁, rfl⟩ := mem_coordProj_edges_iff.mp he₁'
  obtain ⟨e₂, he₂, rfl⟩ := mem_coordProj_edges_iff.mp he₂'
  have h1 := orderEmbOfFin_map_orderEmbedding (e₁.orderEmbOfFin (H.edge_card e₁ he₁)) hI
    ((UniformChain.coordProj H I hI).edge_card _ he₁')
  have h2 := orderEmbOfFin_map_orderEmbedding (e₂.orderEmbOfFin (H.edge_card e₂ he₂)) hI
    ((UniformChain.coordProj H I hI).edge_card _ he₂')
  exact (hH.edgeLe_or_edgeLe he₁ he₂).imp
    (fun hle ↦ edgeLe_iff.mpr fun j ↦ by
      rw [h1, h2]; exact hle.orderEmbOfFin_le (I.orderEmbOfFin hI j))
    (fun hge ↦ edgeLe_iff.mpr fun j ↦ by
      rw [h1, h2]; exact hge.orderEmbOfFin_le (I.orderEmbOfFin hI j))

/-- Any proper coloring of `(coordProj H I hI).toHypergraph` is a proper coloring of
`H.toHypergraph`. -/
theorem isProperColoring_of_coordProj {C : Type*} {H : UniformHypergraph r V}
    {I : Finset (Fin r)} {hI : #I = r'} {c : V → C}
    (hc : (coordProj H I hI).toHypergraph.IsProperColoring c) :
    H.toHypergraph.IsProperColoring c := by
  rw [isProperColoring_def] at hc ⊢
  rw [H.toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  let e' := I.map (e.orderEmbOfFin (H.edge_card e he)).toEmbedding
  have he' : (e' : Set V) ∈ (coordProj H I hI).toHypergraph.edgeSet :=
    (coordProj H I hI).coe_mem_toHypergraph_edgeSet.mpr (mem_coordProj_edges_iff.mpr ⟨e, he, rfl⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := hc (e' : Set V) he'
  have hsub : (e' : Set V) ⊆ (e : Set V) :=
    Finset.coe_subset.mpr (map_orderEmbOfFin_subset e (H.edge_card e he) I)
  exact ⟨u, hsub hu, v, hsub hv, huv⟩

/-- Proper `k`-colorability lifts from `coordProj H I hI` to `H`. -/
theorem isColorable_of_coordProj {H : UniformHypergraph r V} {I : Finset (Fin r)} {hI : #I = r'}
    {k : ℕ} (hc : IsColorable (coordProj H I hI).toHypergraph k) :
    IsColorable H.toHypergraph k := by
  obtain ⟨c, hc⟩ := isColorable_iff.mp hc
  exact isColorable_iff.mpr ⟨c, isProperColoring_of_coordProj hc⟩

/-- Proper `2`-colorability lifts from `coordProj H I hI` to `H`. -/
theorem isTwoColorable_of_coordProj {H : UniformHypergraph r V} {I : Finset (Fin r)}
    {hI : #I = r'} (hc : (coordProj H I hI).toHypergraph.IsTwoColorable) :
    H.toHypergraph.IsTwoColorable :=
  let ⟨c, hc⟩ := hc; ⟨c, isProperColoring_of_coordProj hc⟩

/-- **Uniformity monotonicity for `k`-colorability (`TauCeti.UniformHypergraph`).** -/
theorem IsShiftChain.isColorable_of_le {r₀ r k : ℕ} (hr : r₀ ≤ r)
    (h₀ : ∀ H₀ : UniformHypergraph r₀ V, IsShiftChain H₀ → IsColorable H₀.toHypergraph k)
    {H : UniformHypergraph r V} (hH : IsShiftChain H) : IsColorable H.toHypergraph k := by
  let I : Finset (Fin r) := Finset.univ.map (Fin.castLEOrderEmb hr).toEmbedding
  exact isColorable_of_coordProj
    (h₀ (UniformChain.coordProj H I (by simp [I])) (IsShiftChain.coordProj hH I (by simp [I])))

/-- **Uniformity monotonicity for `2`-colorability (`TauCeti.UniformHypergraph`).** -/
theorem IsShiftChain.isTwoColorable_of_le {r₀ r : ℕ} (hr : r₀ ≤ r)
    (h₀ : ∀ H₀ : UniformHypergraph r₀ V,
      IsShiftChain H₀ → H₀.toHypergraph.IsTwoColorable)
    {H : UniformHypergraph r V} (hH : IsShiftChain H) : H.toHypergraph.IsTwoColorable := by
  let I : Finset (Fin r) := Finset.univ.map (Fin.castLEOrderEmb hr).toEmbedding
  exact isTwoColorable_of_coordProj
    (h₀ (UniformChain.coordProj H I (by simp [I])) (IsShiftChain.coordProj hH I (by simp [I])))

end CoordProj

end UniformChain

namespace SetChain

section SetCoordProj

variable {V : Type*} [LinearOrder V]

/-- Coordinate projection `coordProj H r I` keeping `V(H)` and projecting `r`-edges onto `I`. -/
@[expose]
def coordProj (H : Hypergraph V) (r : ℕ) (I : Finset (Fin r)) : Hypergraph V where
  vertexSet := V(H)
  edgeSet :=
    {e' : Set V | ∃ e ∈ E(H), ∃ u : Fin r ↪o V, Set.range u = e ∧ u '' (I : Set (Fin r)) = e'}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, u, rfl, rfl⟩
    exact (Set.image_subset_range u (I : Set (Fin r))).trans
      (H.subset_vertexSet_of_mem_edgeSet he)

lemma coordProj_def (H : Hypergraph V) (r : ℕ) (I : Finset (Fin r)) :
    coordProj H r I =
      { vertexSet := V(H)
        edgeSet := {e' : Set V |
          ∃ e ∈ E(H), ∃ u : Fin r ↪o V, Set.range u = e ∧ u '' (I : Set (Fin r)) = e'}
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, u, hru, hiu⟩ ↦
          hiu ▸ (Set.image_subset_range u (I : Set (Fin r))).trans
            (hru.symm ▸ H.subset_vertexSet_of_mem_edgeSet he) } := rfl

@[simp]
theorem coordProj_vertexSet (H : Hypergraph V) (r : ℕ) (I : Finset (Fin r)) :
    V(coordProj H r I) = V(H) := rfl

@[simp, grind =]
theorem mem_coordProj_edgeSet_iff {H : Hypergraph V} {r : ℕ} {I : Finset (Fin r)}
    {e' : Set V} :
    e' ∈ E(coordProj H r I) ↔
      ∃ e ∈ E(H), ∃ u : Fin r ↪o V, Set.range u = e ∧ u '' (I : Set (Fin r)) = e' := by
  rfl

/-- Every coordinate projection `coordProj H r I` is `#I`-uniform. -/
theorem isUniform_coordProj (H : Hypergraph V) (r : ℕ) (I : Finset (Fin r)) :
    (coordProj H r I).IsUniform #I := by
  rw [isUniform_def]
  rintro _ ⟨_, _, u, -, rfl⟩
  exact ⟨I.finite_toSet.image u,
    by rw [Set.ncard_image_of_injective _ u.injective, Set.ncard_coe_finset]⟩

/-- Coordinate projection preserves `SetChain.IsShiftChain`. -/
theorem IsShiftChain.coordProj {H : Hypergraph V} {r : ℕ} (hH : IsShiftChain H r)
    (I : Finset (Fin r)) : IsShiftChain (SetChain.coordProj H r I) #I := by
  rw [isShiftChain_iff]
  refine ⟨isUniform_coordProj H r I, ?_⟩
  rintro _ ⟨_, he₁, u₁, rfl, rfl⟩ _ ⟨_, he₂, u₂, rfl, rfl⟩
  let w : Fin #I ↪o Fin r := I.orderEmbOfFin rfl
  have hw₁ : Set.range (w.trans u₁) = u₁ '' (I : Set (Fin r)) := by
    rw [RelEmbedding.coe_trans, Set.range_comp, Finset.range_orderEmbOfFin]
  have hw₂ : Set.range (w.trans u₂) = u₂ '' (I : Set (Fin r)) := by
    rw [RelEmbedding.coe_trans, Set.range_comp, Finset.range_orderEmbOfFin]
  rcases hH.edgeLe_or_edgeLe he₁ he₂ with h12 | h21
  · obtain ⟨u₁', u₂', hu₁', hu₂', hle⟩ := edgeLe_iff.mp h12
    have eq₁ : u₁' = u₁ := orderEmb_eq_of_range_eq hu₁'
    have eq₂ : u₂' = u₂ := orderEmb_eq_of_range_eq hu₂'
    exact Or.inl (edgeLe_iff.mpr ⟨w.trans u₁, w.trans u₂, hw₁, hw₂,
      fun j ↦ eq₁ ▸ eq₂ ▸ hle (w j)⟩)
  · obtain ⟨u₂', u₁', hu₂', hu₁', hge⟩ := edgeLe_iff.mp h21
    have eq₁ : u₁' = u₁ := orderEmb_eq_of_range_eq hu₁'
    have eq₂ : u₂' = u₂ := orderEmb_eq_of_range_eq hu₂'
    exact Or.inr (edgeLe_iff.mpr ⟨w.trans u₂, w.trans u₁, hw₂, hw₁,
      fun j ↦ eq₁ ▸ eq₂ ▸ hge (w j)⟩)

/-- On an `r`-uniform hypergraph `H`, proper colorings lift from `coordProj H r I` to `H`. -/
theorem isProperColoring_of_coordProj {C : Type*} {H : Hypergraph V} {r : ℕ}
    (hu : H.IsUniform r) {I : Finset (Fin r)} {c : V → C}
    (hc : (coordProj H r I).IsProperColoring c) : H.IsProperColoring c := by
  rw [isProperColoring_def] at hc ⊢
  intro e he
  have hfin : e.Finite := hu.finite_of_mem he
  have hs : #hfin.toFinset = r := by rw [← Set.ncard_eq_toFinset_card e hfin, hu.ncard_eq he]
  let u : Fin r ↪o V := hfin.toFinset.orderEmbOfFin hs
  have hru : Set.range u = e := by rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hc (u '' (I : Set (Fin r))) (mem_coordProj_edgeSet_iff.mpr ⟨e, he, u, hru, rfl⟩)
  have hsub : u '' (I : Set (Fin r)) ⊆ e := hru ▸ Set.image_subset_range u _
  exact ⟨x, hsub hx, y, hsub hy, hxy⟩

/-- On an `r`-uniform hypergraph `H`, proper `k`-colorability lifts from `coordProj H r I`. -/
theorem isColorable_of_coordProj {H : Hypergraph V} {r k : ℕ} (hu : H.IsUniform r)
    {I : Finset (Fin r)} (hc : IsColorable (coordProj H r I) k) : IsColorable H k := by
  obtain ⟨c, hc⟩ := isColorable_iff.mp hc
  exact isColorable_iff.mpr ⟨c, isProperColoring_of_coordProj hu hc⟩

/-- On an `r`-uniform hypergraph `H`, proper `2`-colorability lifts from `coordProj H r I`. -/
theorem isTwoColorable_of_coordProj {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    {I : Finset (Fin r)} (hc : (coordProj H r I).IsTwoColorable) : H.IsTwoColorable :=
  let ⟨c, hc⟩ := hc; ⟨c, isProperColoring_of_coordProj hu hc⟩

/-- **Uniformity monotonicity for `k`-colorability (`Hypergraph`).** -/
theorem IsShiftChain.isColorable_of_le {r₀ r k : ℕ} (hr : r₀ ≤ r)
    (h₀ : ∀ H₀ : Hypergraph V, IsShiftChain H₀ r₀ → IsColorable H₀ k)
    {H : Hypergraph V} (hH : IsShiftChain H r) : IsColorable H k := by
  let I : Finset (Fin r) := Finset.univ.map (Fin.castLEOrderEmb hr).toEmbedding
  have hI : #I = r₀ := by simp [I]
  exact isColorable_of_coordProj hH.isUniform
    (h₀ (SetChain.coordProj H r I) (hI ▸ IsShiftChain.coordProj hH I))

/-- **Uniformity monotonicity for `2`-colorability (`Hypergraph`).** -/
theorem IsShiftChain.isTwoColorable_of_le {r₀ r : ℕ} (hr : r₀ ≤ r)
    (h₀ : ∀ H₀ : Hypergraph V, IsShiftChain H₀ r₀ → H₀.IsTwoColorable)
    {H : Hypergraph V} (hH : IsShiftChain H r) : H.IsTwoColorable := by
  let I : Finset (Fin r) := Finset.univ.map (Fin.castLEOrderEmb hr).toEmbedding
  have hI : #I = r₀ := by simp [I]
  exact isTwoColorable_of_coordProj hH.isUniform
    (h₀ (SetChain.coordProj H r I) (hI ▸ IsShiftChain.coordProj hH I))

end SetCoordProj

end SetChain

namespace UniformChain

@[simp]
theorem toHypergraph_coordProj {V : Type*} [LinearOrder V] {r r' : ℕ}
    (H : UniformHypergraph r V) (I : Finset (Fin r)) (hI : #I = r') :
    (coordProj H I hI).toHypergraph = SetChain.coordProj H.toHypergraph r I := by
  ext x
  · simp
  · simp only [UniformHypergraph.toHypergraph_edgeSet, mem_coordProj_edges_iff,
      SetChain.mem_coordProj_edgeSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨(e : Set V), ⟨e, he, rfl⟩, e.orderEmbOfFin (H.edge_card e he),
        Finset.range_orderEmbOfFin e (H.edge_card e he), by simp [Finset.coe_map]⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, u, hru, rfl⟩
      have hu : u = e.orderEmbOfFin (H.edge_card e he) :=
        SetChain.orderEmb_eq_of_range_eq
          (hru.trans (Finset.range_orderEmbOfFin e (H.edge_card e he)).symm)
      subst hu
      exact ⟨I.map (e.orderEmbOfFin (H.edge_card e he)).toEmbedding, ⟨e, he, rfl⟩,
        by simp [Finset.coe_map]⟩

end UniformChain

end Papers.arxiv_2609_31549
