module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Spanners, Point Graphs, and Analytic Bounds

Foundational definitions and preliminary bounds for bichromatic and multipartite geometric
spanners:

* `walkWeight`, `IsWeightedSpanner`, `IsEuclideanSpanner`: weighted walk lengths and `t`-spanner
  predicates on `SimpleGraph` and `PseudoMetricSpace`, with walk-to-path reduction
  `walkWeight_toPath_le` and `IsWeightedSpanner.exists_path`.
* `bipartitePointGraph`, `multipartitePointGraph`: complete bipartite and `k`-partite graphs on
  finite point sets, finite `edgeSet` instances, and `card_edgeFinset_bipartitePointGraph_le`.
* `IsSteinerSpanner`, `IsBipartiteSteinerSpanner`: Steiner `t`-spanner and bipartite Steiner
  `t`-spanner predicates under an embedding `ι : V ↪ Vhat`, with stretch monotonicity lemmas.
* `sqrt_add_sq_le`, `sqrt_add_sq_le_scaled`: quadratic upper bounds on `Real.sqrt (x ^ 2 + y ^ 2)`.
* `three_lt_one_add_inv_pow`, `rpow_inv_add_two_lt`: scale-factor growth bounds for `1 ≤ μ ≤ 14`.
* `bose_lower_bound`: the `Ω(n ^ 2)` edge lower bound for bichromatic `(3 - ε)`-spanners in the
  Euclidean plane.
-/

public section

namespace Papers.arxiv_2607_10062

section WalkWeight

/-- Total weight of a walk in a simple graph with respect to a vertex-pair weight `w`. -/
@[expose] def walkWeight {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := m) _ q => w u m + walkWeight w q

@[simp]
theorem walkWeight_nil {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    walkWeight w (.nil : G.Walk u u) = 0 :=
  rfl

@[simp]
theorem walkWeight_cons {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    {u m v : V} (h : G.Adj u m) (q : G.Walk m v) :
    walkWeight w (.cons h q) = w u m + walkWeight w q :=
  rfl

@[simp]
theorem walkWeight_append {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    {u m v : V} (p : G.Walk u m) (q : G.Walk m v) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp]
theorem walkWeight_reverse {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [SimpleGraph.Walk.reverse_cons, ih, hw, add_comm]

@[simp]
theorem walkWeight_mapLe {V : Type*} {H₁ H₂ : SimpleGraph V} (w : V → V → ℝ)
    (h : H₁ ≤ H₂) {u v : V} (p : H₁.Walk u v) :
    walkWeight w (p.mapLe h) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons hadj p ih => simp [ih]

@[simp]
theorem walkWeight_nonneg {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    0 ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons hadj p ih => exact add_nonneg (hw _ _) ih

private theorem walkWeight_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons u m v hadj q ih =>
    simp only [SimpleGraph.Walk.bypass, walkWeight_cons]
    split_ifs with hs
    · have hspec : (q.bypass.takeUntil u hs).append (q.bypass.dropUntil u hs) = q.bypass :=
        SimpleGraph.Walk.take_spec q.bypass hs
      have hsum : walkWeight w (q.bypass.takeUntil u hs) +
          walkWeight w (q.bypass.dropUntil u hs) = walkWeight w q.bypass := by
        rw [← walkWeight_append, hspec]
      have hnonneg : 0 ≤ walkWeight w (q.bypass.takeUntil u hs) :=
        walkWeight_nonneg w hw _
      have hle_bypass : walkWeight w (q.bypass.dropUntil u hs) ≤ walkWeight w q.bypass := by
        linarith
      exact le_trans hle_bypass (le_add_of_nonneg_of_le (hw u m) ih)
    · simp only [walkWeight_cons]
      gcongr

@[simp]
theorem walkWeight_toPath_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) {u v : V} (p : G.Walk u v) :
    walkWeight w p.toPath.val ≤ walkWeight w p :=
  walkWeight_bypass_le w hw p

end WalkWeight

section Spanners

/-- A subgraph `H` of `G` is a `t`-spanner with respect to edge weight `w` if every edge `{u, v}`
of `G` contains a `u`-`v` walk in `H` of total weight at most `t * w u v`. -/
@[expose] def IsWeightedSpanner {V : Type*} (G H : SimpleGraph V) (w : V → V → ℝ) (t : ℝ) : Prop :=
  H ≤ G ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ p : H.Walk u v, walkWeight w p ≤ t * w u v

theorem isWeightedSpanner_def {V : Type*} (G H : SimpleGraph V) (w : V → V → ℝ) (t : ℝ) :
    IsWeightedSpanner G H w t =
      (H ≤ G ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ p : H.Walk u v, walkWeight w p ≤ t * w u v) :=
  rfl

theorem isWeightedSpanner_iff {V : Type*} (G H : SimpleGraph V) (w : V → V → ℝ) (t : ℝ) :
    IsWeightedSpanner G H w t ↔
      H ≤ G ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ p : H.Walk u v, walkWeight w p ≤ t * w u v :=
  Iff.rfl

theorem IsWeightedSpanner.mono_stretch {V : Type*} {G H : SimpleGraph V} {w : V → V → ℝ}
    {t₁ t₂ : ℝ} (hsp : IsWeightedSpanner G H w t₁) (ht : t₁ ≤ t₂)
    (hw : ∀ x y, 0 ≤ w x y) :
    IsWeightedSpanner G H w t₂ := by
  refine ⟨hsp.1, fun u v huv => ?_⟩
  obtain ⟨p, hp⟩ := hsp.2 huv
  exact ⟨p, le_trans hp (mul_le_mul_of_nonneg_right ht (hw u v))⟩

theorem IsWeightedSpanner.mono_graph {V : Type*} {G H₁ H₂ : SimpleGraph V}
    {w : V → V → ℝ} {t : ℝ} (hsp : IsWeightedSpanner G H₁ w t)
    (hH : H₁ ≤ H₂) (hG : H₂ ≤ G) :
    IsWeightedSpanner G H₂ w t := by
  refine ⟨hG, fun u v huv => ?_⟩
  obtain ⟨p, hp⟩ := hsp.2 huv
  exact ⟨p.mapLe hH, by simpa using hp⟩

theorem IsWeightedSpanner.exists_path {V : Type*} {G H : SimpleGraph V} {w : V → V → ℝ}
    {t : ℝ} (hsp : IsWeightedSpanner G H w t) (hw : ∀ x y, 0 ≤ w x y)
    {u v : V} (huv : G.Adj u v) :
    ∃ p : H.Path u v, walkWeight w p.val ≤ t * w u v := by
  classical
  obtain ⟨p, hp⟩ := hsp.2 huv
  exact ⟨p.toPath, le_trans (walkWeight_toPath_le w hw p) hp⟩

/-- A Euclidean `t`-spanner `H` of `G` in a pseudometric space is a weighted `t`-spanner with
respect to `dist`. -/
@[expose]
def IsEuclideanSpanner {V : Type*} [PseudoMetricSpace V] (G H : SimpleGraph V) (t : ℝ) : Prop :=
  IsWeightedSpanner G H dist t

theorem isEuclideanSpanner_def {V : Type*} [PseudoMetricSpace V] (G H : SimpleGraph V)
    (t : ℝ) :
    IsEuclideanSpanner G H t = IsWeightedSpanner G H dist t :=
  rfl

theorem isEuclideanSpanner_iff {V : Type*} [PseudoMetricSpace V] (G H : SimpleGraph V)
    (t : ℝ) :
    IsEuclideanSpanner G H t ↔ IsWeightedSpanner G H dist t :=
  Iff.rfl

theorem IsEuclideanSpanner.mono_stretch {V : Type*} [PseudoMetricSpace V]
    {G H : SimpleGraph V} {t₁ t₂ : ℝ} (hsp : IsEuclideanSpanner G H t₁) (ht : t₁ ≤ t₂) :
    IsEuclideanSpanner G H t₂ :=
  IsWeightedSpanner.mono_stretch hsp ht fun _ _ => dist_nonneg

theorem IsEuclideanSpanner.mono_graph {V : Type*} [PseudoMetricSpace V]
    {G H₁ H₂ : SimpleGraph V} {t : ℝ} (hsp : IsEuclideanSpanner G H₁ t)
    (hH : H₁ ≤ H₂) (hG : H₂ ≤ G) :
    IsEuclideanSpanner G H₂ t :=
  IsWeightedSpanner.mono_graph hsp hH hG

theorem IsEuclideanSpanner.exists_path {V : Type*} [PseudoMetricSpace V]
    {G H : SimpleGraph V} {t : ℝ} (hsp : IsEuclideanSpanner G H t)
    {u v : V} (huv : G.Adj u v) :
    ∃ p : H.Path u v, walkWeight dist p.val ≤ t * dist u v :=
  IsWeightedSpanner.exists_path hsp (fun _ _ => dist_nonneg) huv

end Spanners

section PointGraphs

/-- The complete bipartite graph between finite point sets `R` and `B`. -/
@[expose] def bipartitePointGraph {V : Type*} (R B : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

@[simp]
theorem bipartitePointGraph_adj {V : Type*} (R B : Finset V) (u v : V) :
    (bipartitePointGraph R B).Adj u v ↔ u ≠ v ∧ ((u ∈ R ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ R)) :=
  Iff.rfl

/-- The complete `k`-partite graph on a family of finite point sets `P : Fin k → Finset V`. -/
@[expose]
def multipartitePointGraph {V : Type*} {k : ℕ} (P : Fin k → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ α β : Fin k, α ≠ β ∧ u ∈ P α ∧ v ∈ P β
  symm := ⟨fun _ _ ⟨hne, α, β, hαβ, hu, hv⟩ => ⟨hne.symm, β, α, hαβ.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

@[simp]
theorem multipartitePointGraph_adj {V : Type*} {k : ℕ} (P : Fin k → Finset V) (u v : V) :
    (multipartitePointGraph P).Adj u v ↔
      u ≠ v ∧ ∃ α β : Fin k, α ≠ β ∧ u ∈ P α ∧ v ∈ P β :=
  Iff.rfl

theorem bipartitePointGraph_eq_multipartitePointGraph {V : Type*} (R B : Finset V) :
    bipartitePointGraph R B = multipartitePointGraph ![R, B] := by
  ext u v
  simp only [bipartitePointGraph_adj, multipartitePointGraph_adj, Fin.exists_fin_two]
  aesop

/-- Finiteness instance for `(bipartitePointGraph R B).edgeSet`. -/
noncomputable scoped instance fintypeEdgeSetBipartitePointGraph {V : Type*} (R B : Finset V) :
    Fintype (bipartitePointGraph R B).edgeSet := by
  classical
  refine (((R ×ˢ B).image fun p : V × V => s(p.1, p.2)).finite_toSet.subset ?_).fintype
  rintro ⟨u, v⟩ huv
  simp only [SimpleGraph.mem_edgeSet, bipartitePointGraph_adj] at huv
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    Finset.mem_coe, Prod.exists]
  rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
  · exact ⟨v, u, ⟨hv, hu⟩, Sym2.eq_swap⟩

theorem card_edgeFinset_bipartitePointGraph_le {V : Type*} (R B : Finset V)
    [Fintype (bipartitePointGraph R B).edgeSet] :
    (bipartitePointGraph R B).edgeFinset.card ≤ R.card * B.card := by
  classical
  have hsub : (bipartitePointGraph R B).edgeFinset ⊆
      (R ×ˢ B).image (fun p : V × V => s(p.1, p.2)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, bipartitePointGraph_adj] at he
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
      · exact ⟨v, u, ⟨hv, hu⟩, Sym2.eq_swap⟩
  calc
    (bipartitePointGraph R B).edgeFinset.card
      ≤ ((R ×ˢ B).image (fun p : V × V => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (R ×ˢ B).card := Finset.card_image_le
    _ = R.card * B.card := Finset.card_product R B

theorem card_edgeFinset_bipartitePointGraph_eq {V : Type*} {R B : Finset V}
    (hdisj : Disjoint R B) [Fintype (bipartitePointGraph R B).edgeSet] :
    (bipartitePointGraph R B).edgeFinset.card = R.card * B.card := by
  classical
  have heq : (bipartitePointGraph R B).edgeFinset =
      (R ×ˢ B).image (fun p : V × V => s(p.1, p.2)) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    induction e with
    | h u v =>
      simp only [SimpleGraph.mem_edgeSet, bipartitePointGraph_adj, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
        · exact ⟨v, u, ⟨hv, hu⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, hab⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun huv => Finset.disjoint_left.mp hdisj ha (huv ▸ hb), Or.inl ⟨ha, hb⟩⟩
        · exact ⟨fun huv => Finset.disjoint_left.mp hdisj ha (huv ▸ hb), Or.inr ⟨hb, ha⟩⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hsym
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h₁.2 (Finset.disjoint_left.mp hdisj h₂.1)

/-- Finiteness instance for `(multipartitePointGraph P).edgeSet`. -/
noncomputable scoped instance fintypeEdgeSetMultipartitePointGraph {V : Type*} {k : ℕ}
    (P : Fin k → Finset V) :
    Fintype (multipartitePointGraph P).edgeSet := by
  classical
  let U := Finset.univ.biUnion P
  refine (((U ×ˢ U).image fun p : V × V => s(p.1, p.2)).finite_toSet.subset ?_).fintype
  rintro ⟨u, v⟩ huv
  simp only [SimpleGraph.mem_edgeSet, multipartitePointGraph_adj] at huv
  obtain ⟨_, α, β, _, hu, hv⟩ := huv
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    Finset.mem_coe, Prod.exists, U, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨u, v, ⟨⟨α, hu⟩, ⟨β, hv⟩⟩, rfl⟩

theorem card_edgeFinset_multipartitePointGraph_le {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → Finset V) [Fintype (multipartitePointGraph P).edgeSet] :
    (multipartitePointGraph P).edgeFinset.card ≤ (Finset.univ.biUnion P).card ^ 2 := by
  classical
  let U := Finset.univ.biUnion P
  have hsub : (multipartitePointGraph P).edgeFinset ⊆
      (U ×ˢ U).image (fun p : V × V => s(p.1, p.2)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, multipartitePointGraph_adj] at he
      obtain ⟨_, α, β, _, hu, hv⟩ := he
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, U,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨u, v, ⟨⟨α, hu⟩, ⟨β, hv⟩⟩, rfl⟩
  calc
    (multipartitePointGraph P).edgeFinset.card
      ≤ ((U ×ˢ U).image (fun p : V × V => s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ U).card := Finset.card_image_le
    _ = U.card ^ 2 := by rw [Finset.card_product, sq]

end PointGraphs

section SteinerSpanners

/-- A weighted graph `(H, wH)` on `Vhat` is a Steiner `t`-spanner of `(G, wG)` on terminal set
`S` via embedding `ι : V ↪ Vhat` if `wH` is nonnegative and symmetric, every terminal `H`-walk
has weight at least some terminal `G`-walk, and every terminal `G`-walk is approximated within
factor `t` in `H`. -/
@[expose] def IsSteinerSpanner {V Vhat : Type*} (G : SimpleGraph V) (wG : V → V → ℝ) (S : Set V)
    (H : SimpleGraph Vhat) (wH : Vhat → Vhat → ℝ) (ι : V ↪ Vhat) (t : ℝ) : Prop :=
  (∀ x y, 0 ≤ wH x y) ∧ (∀ x y, wH x y = wH y x) ∧
    (∀ ⦃a b : V⦄, a ∈ S → b ∈ S → ∀ p : H.Walk (ι a) (ι b),
      ∃ q : G.Walk a b, walkWeight wG q ≤ walkWeight wH p) ∧
    (∀ ⦃a b : V⦄, a ∈ S → b ∈ S → ∀ q : G.Walk a b,
      ∃ p : H.Walk (ι a) (ι b), walkWeight wH p ≤ t * walkWeight wG q)

theorem IsSteinerSpanner.mono_stretch {V Vhat : Type*} {G : SimpleGraph V} {wG : V → V → ℝ}
    {S : Set V} {H : SimpleGraph Vhat} {wH : Vhat → Vhat → ℝ} {ι : V ↪ Vhat} {t₁ t₂ : ℝ}
    (hsp : IsSteinerSpanner G wG S H wH ι t₁) (ht : t₁ ≤ t₂) (hwG : ∀ x y, 0 ≤ wG x y) :
    IsSteinerSpanner G wG S H wH ι t₂ := by
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, fun a b ha hb q => ?_⟩
  obtain ⟨p, hp⟩ := hsp.2.2.2 ha hb q
  exact ⟨p, le_trans hp (mul_le_mul_of_nonneg_right ht (walkWeight_nonneg wG hwG q))⟩

/-- A bipartite Steiner `t`-spanner on `(R, B)` embeds `R` into `Rhat`, `B` into `Bhat` with
`Rhat` and `Bhat` disjoint, restricts `H` to `bipartitePointGraph Rhat Bhat`, and is a Steiner
`t`-spanner of `(bipartitePointGraph R B, dist)` on `R ∪ B`. -/
@[expose] def IsBipartiteSteinerSpanner {V Vhat : Type*} [PseudoMetricSpace V] (R B : Finset V)
    (H : SimpleGraph Vhat) (wH : Vhat → Vhat → ℝ) (ι : V ↪ Vhat)
    (Rhat Bhat : Finset Vhat) (t : ℝ) : Prop :=
  Disjoint Rhat Bhat ∧ R.map ι ⊆ Rhat ∧ B.map ι ⊆ Bhat ∧ H ≤ bipartitePointGraph Rhat Bhat ∧
    IsSteinerSpanner (bipartitePointGraph R B) dist ((R : Set V) ∪ (B : Set V)) H wH ι t

theorem IsBipartiteSteinerSpanner.mono_stretch {V Vhat : Type*} [PseudoMetricSpace V]
    {R B : Finset V} {H : SimpleGraph Vhat} {wH : Vhat → Vhat → ℝ} {ι : V ↪ Vhat}
    {Rhat Bhat : Finset Vhat} {t₁ t₂ : ℝ}
    (hsp : IsBipartiteSteinerSpanner R B H wH ι Rhat Bhat t₁) (ht : t₁ ≤ t₂) :
    IsBipartiteSteinerSpanner R B H wH ι Rhat Bhat t₂ :=
  ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1,
    hsp.2.2.2.2.mono_stretch ht fun _ _ => dist_nonneg⟩

end SteinerSpanners

section AnalyticBounds

/-- Scaled quadratic upper bound on the Euclidean hypotenuse `Real.sqrt (x ^ 2 + y ^ 2)`. -/
theorem sqrt_add_sq_le_scaled {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y ^ 2 / (2 * a) := by
  rw [Real.sqrt_le_iff]
  have hx0 : 0 ≤ x := le_trans ha.le hx
  have hy2 : 0 ≤ y ^ 2 := by
    rw [sq]
    exact mul_nonneg hy hy
  refine ⟨by positivity, ?_⟩
  have hdiff : (x + y ^ 2 / (2 * a)) ^ 2 - (x ^ 2 + y ^ 2) =
      y ^ 2 * (x - a) / a + (y ^ 2 / (2 * a)) ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ y ^ 2 * (x - a) / a :=
    div_nonneg (mul_nonneg hy2 (sub_nonneg.mpr hx)) ha.le
  have h2 : 0 ≤ (y ^ 2 / (2 * a)) ^ 2 := sq_nonneg _
  linarith

/-- Quadratic upper bound `Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y ^ 2 / 2` for `1 ≤ x` and `0 ≤ y`. -/
theorem sqrt_add_sq_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y ^ 2 / 2 := by
  simpa using sqrt_add_sq_le_scaled one_pos hx hy

theorem three_lt_one_add_inv_pow {μ : ℕ} (hμ_lo : 1 ≤ μ) (hμ_hi : μ ≤ 14) :
    (3 : ℝ) < (1 + 1 / (μ : ℝ)) ^ (μ + 2) := by
  interval_cases μ <;> norm_num

theorem rpow_inv_add_two_lt {μ : ℕ} (hμ_lo : 1 ≤ μ) (hμ_hi : μ ≤ 14) :
    (3 : ℝ) ^ ((1 : ℝ) / ((μ : ℝ) + 2)) < 1 + 1 / (μ : ℝ) := by
  have hpow : (3 : ℝ) < (1 + 1 / (μ : ℝ)) ^ (μ + 2) :=
    three_lt_one_add_inv_pow hμ_lo hμ_hi
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / ((μ : ℝ) + 2) := by positivity
  have hrpow := Real.rpow_lt_rpow (by norm_num) hpow hexp_pos
  have hbase_nonneg : (0 : ℝ) ≤ 1 + 1 / (μ : ℝ) := by positivity
  have hne : ((μ : ℝ) + 2) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg] at hrpow
  push_cast at hrpow
  rwa [mul_one_div_cancel hne, Real.rpow_one] at hrpow

end AnalyticBounds

section BoseLowerBound

private def axisPt (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, 0]

private theorem axisPt_injective : Function.Injective axisPt := by
  intro x y h
  have h0 : axisPt x 0 = axisPt y 0 := congrArg (fun p => p 0) h
  simpa [axisPt] using h0

private theorem dist_axisPt (x y : ℝ) : dist (axisPt x) (axisPt y) = |x - y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [axisPt, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem three_le_length_of_bipartite_walk {V : Type*} {R B : Finset V}
    (hdisj : Disjoint R B) {H : SimpleGraph V} (hH : H ≤ bipartitePointGraph R B)
    {u v : V} (hu : u ∈ R) (hv : v ∈ B) (hnot : ¬ H.Adj u v) (p : H.Walk u v) :
    3 ≤ p.length := by
  match p with
  | .nil =>
    exact absurd hu (Finset.disjoint_right.mp hdisj hv)
  | .cons h₁ .nil =>
    exact absurd h₁ hnot
  | .cons (v := m) h₁ (.cons h₂ .nil) =>
    have hadj₁ := (bipartitePointGraph_adj R B _ _).mp (hH h₁)
    have hm : m ∈ B := by
      rcases hadj₁.2 with ⟨_, hm⟩ | ⟨huB, _⟩
      · exact hm
      · exact absurd hu (Finset.disjoint_right.mp hdisj huB)
    have hadj₂ := (bipartitePointGraph_adj R B _ _).mp (hH h₂)
    have hvR : v ∈ R := by
      rcases hadj₂.2 with ⟨hmR, _⟩ | ⟨_, hvR⟩
      · exact absurd hmR (Finset.disjoint_right.mp hdisj hm)
      · exact hvR
    exact absurd hvR (Finset.disjoint_right.mp hdisj hv)
  | .cons _ (.cons _ (.cons _ q)) =>
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem length_mul_le_walkWeight {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    (c : ℝ) (hc : ∀ ⦃x y : V⦄, G.Adj x y → c ≤ w x y) {u v : V} (p : G.Walk u v) :
    (p.length : ℝ) * c ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkWeight_cons]
    linarith [hc hadj]

private theorem bose_lower_bound_small {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ R B : Finset (EuclideanSpace ℝ (Fin 2)),
      Disjoint R B ∧ R.card = (n + 1) / 2 ∧ B.card = n / 2 ∧ R.card + B.card = n ∧
        ∀ H : SimpleGraph (EuclideanSpace ℝ (Fin 2)),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 - ε) →
            H = bipartitePointGraph R B ∧
              ∀ [Fintype H.edgeSet], H.edgeFinset.card = R.card * B.card := by
  classical
  let c : ℝ := ε / (6 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c := by positivity
  let fR : ℕ → EuclideanSpace ℝ (Fin 2) := fun i => axisPt ((i : ℝ) * c)
  let fB : ℕ → EuclideanSpace ℝ (Fin 2) := fun j => axisPt (1 + (j : ℝ) * c)
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range ((n + 1) / 2)).image fR
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range (n / 2)).image fB
  have hfR_inj : Function.Injective fR := by
    intro i₁ i₂ h
    have hmul : (i₁ : ℝ) * c = (i₂ : ℝ) * c := axisPt_injective h
    exact Nat.cast_injective (mul_right_cancel₀ hc_pos.ne' hmul)
  have hfB_inj : Function.Injective fB := by
    intro j₁ j₂ h
    have hadd : 1 + (j₁ : ℝ) * c = 1 + (j₂ : ℝ) * c := axisPt_injective h
    exact Nat.cast_injective (mul_right_cancel₀ hc_pos.ne' (add_left_cancel hadd))
  have hR_card : R.card = (n + 1) / 2 := by
    rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_range]
  have hB_card : B.card = n / 2 := by
    rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_range]
  have hRB_card : R.card + B.card = n := by
    rw [hR_card, hB_card]
    omega
  have hnc : (n : ℝ) * c = ε / 6 := by
    dsimp [c]
    field_simp
  have hR_bounds : ∀ u ∈ R, ∃ x, u = axisPt x ∧ 0 ≤ x ∧ x ≤ ε / 6 := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    rw [Finset.mem_range] at hi
    have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i ≤ n)
    refine ⟨(i : ℝ) * c, rfl, by positivity, ?_⟩
    calc
      (i : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right hin hc_pos.le
      _ = ε / 6 := hnc
  have hB_bounds : ∀ v ∈ B, ∃ y, v = axisPt y ∧ 1 ≤ y ∧ y ≤ 1 + ε / 6 := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [Finset.mem_range] at hj
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
    refine ⟨1 + (j : ℝ) * c, rfl, by linarith [mul_nonneg (Nat.cast_nonneg j) hc_pos.le], ?_⟩
    have hjc : (j : ℝ) * c ≤ ε / 6 := by
      calc
        (j : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right hjn hc_pos.le
        _ = ε / 6 := hnc
    linarith
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro p hpR hpB
    obtain ⟨x, rfl, _, hx⟩ := hR_bounds p hpR
    obtain ⟨y, hy_eq, hy, _⟩ := hB_bounds (axisPt x) hpB
    have hxy : x = y := axisPt_injective hy_eq
    linarith
  have hdist_RB : ∀ u ∈ R, ∀ v ∈ B, 1 - ε / 6 ≤ dist u v ∧ dist u v ≤ 1 + ε / 6 := by
    intro u hu v hv
    obtain ⟨x, rfl, hx0, hx1⟩ := hR_bounds u hu
    obtain ⟨y, rfl, hy0, hy1⟩ := hB_bounds v hv
    rw [dist_axisPt]
    have hxy : x ≤ y := by linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    constructor <;> linarith
  refine ⟨R, B, hdisj, hR_card, hB_card, hRB_card, fun H hsp => ?_⟩
  have hEq : H = bipartitePointGraph R B := by
    refine le_antisymm hsp.1 ?_
    intro u v huv
    rw [bipartitePointGraph_adj] at huv
    by_contra hnot
    have hpair : ∃ r ∈ R, ∃ b ∈ B,
        (∃ p : H.Walk r b, walkWeight dist p ≤ (3 - ε) * dist r b) ∧ ¬ H.Adj r b := by
      rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
      · exact ⟨u, huR, v, hvB, hsp.2 ((bipartitePointGraph_adj R B u v).mpr huv), hnot⟩
      · have huv' : (bipartitePointGraph R B).Adj v u :=
          (bipartitePointGraph_adj R B v u).mpr ⟨huv.1.symm, Or.inl ⟨hvR, huB⟩⟩
        exact ⟨v, hvR, u, huB, hsp.2 huv', fun hvu => hnot ((H.adj_comm v u).mp hvu)⟩
    obtain ⟨r, hrR, b, hbB, ⟨p, hp⟩, hnot_rb⟩ := hpair
    have hlen : 3 ≤ p.length :=
      three_le_length_of_bipartite_walk hdisj hsp.1 hrR hbB hnot_rb p
    have hadj_lb : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, H.Adj x y → 1 - ε / 6 ≤ dist x y := by
      intro x y hxy
      have hxy' := (bipartitePointGraph_adj R B x y).mp (hsp.1 hxy)
      rcases hxy'.2 with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
      · exact (hdist_RB x hxR y hyB).1
      · rw [dist_comm]
        exact (hdist_RB y hyR x hxB).1
    have hwalk_lb : 3 * (1 - ε / 6) ≤ walkWeight dist p := by
      have hlenR : (3 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hlen
      have h1 : (3 : ℝ) * (1 - ε / 6) ≤ (p.length : ℝ) * (1 - ε / 6) :=
        mul_le_mul_of_nonneg_right hlenR (by linarith)
      exact le_trans h1 (length_mul_le_walkWeight dist (1 - ε / 6) hadj_lb p)
    have hwalk_ub : walkWeight dist p ≤ (3 - ε) * (1 + ε / 6) := by
      have h3 : 0 ≤ 3 - ε := by linarith
      exact le_trans hp (mul_le_mul_of_nonneg_left (hdist_RB r hrR b hbB).2 h3)
    have hquad : 3 * (1 - ε / 6) ≤ (3 - ε) * (1 + ε / 6) := le_trans hwalk_lb hwalk_ub
    nlinarith [sq_pos_of_pos hε₀]
  refine ⟨hEq, fun [Fintype H.edgeSet] => ?_⟩
  subst hEq
  exact card_edgeFinset_bipartitePointGraph_eq hdisj

/-- Bose et al. lower bound: for any `ε > 0` and `n ≥ 2`, there exist disjoint `R, B` in `ℝ²`
of sizes `⌈n/2⌉` and `⌊n/2⌋` whose complete bipartite graph has no proper `(3 - ε)`-spanner. -/
theorem bose_lower_bound {ε : ℝ} (hε₀ : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    ∃ R B : Finset (EuclideanSpace ℝ (Fin 2)),
      Disjoint R B ∧ R.card = (n + 1) / 2 ∧ B.card = n / 2 ∧ R.card + B.card = n ∧
        ∀ H : SimpleGraph (EuclideanSpace ℝ (Fin 2)),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 - ε) →
            H = bipartitePointGraph R B ∧
              ∀ [Fintype H.edgeSet], H.edgeFinset.card = R.card * B.card := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨R, B, hdisj, hRc, hBc, hRBc, hmain⟩ := bose_lower_bound_small hε'0 hε'1 hn
  exact ⟨R, B, hdisj, hRc, hBc, hRBc, fun H hsp =>
    hmain H (hsp.mono_stretch (by linarith [min_le_left ε (1 / 2)]))⟩

end BoseLowerBound

end Papers.arxiv_2607_10062

end
