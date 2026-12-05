module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.MetricDefs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: LSO-Based Spanners Are Not Light

This module formalizes Appendix A (`sec:LSO`) of Sujoy Bhore, Jonathan Conroy, and Arnold
Filtser, *Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490`):

* **Definition A.1 (`def:LSO`)**: `(τ, ρ)`-locality-sensitive orderings `IsLSO` on a finite
  metric point set `P` and the induced consecutive-pair spanner `lsoSpanner`.
* `pathPoints Φ` representing `{1, 2, ..., 2^Φ} ⊂ ℝ` and exact MST weight
  `mstWeight_pathPoints : mstWeight (pathPoints Φ) = 2 ^ Φ - 1`.
* **Lemma A.2 (`lem:LSO`)**: `lso_spanner_weight_lower_bound` (`w(H_LSO) ≥ ((1 - 2ε)/2) · Φ · 2^Φ`)
  and `lso_spanner_lightness_lower_bound` (logarithmic lightness `Ω(Φ)`), plus the concrete
  non-vacuity witness `exists_lso_pathPoints`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_23490

/-! ### Definition A.1 (`def:LSO`): `(τ, ρ)`-Locality-Sensitive Orderings -/

section LSODefs

variable {X : Type*} [MetricSpace X]

/-- Ordered interval-partition condition for `x ⪯_σ y`: the points between `x` and `y` in `σ`
split into two consecutive intervals `I_x ⊆ B(x, ρ · dist x y)` and
`I_y ⊆ B(y, ρ · dist x y)`. -/
@[expose] def IsLSOOrderedPair {P : Finset X} (ρ : ℝ) (σ : P ≃ Fin P.card) (x y : P) : Prop :=
  (σ x : ℕ) ≤ (σ y : ℕ) ∧
    ∃ m : ℕ, (σ x : ℕ) ≤ m ∧ m ≤ (σ y : ℕ) ∧
      (∀ z : P, (σ x : ℕ) ≤ (σ z : ℕ) → (σ z : ℕ) ≤ m →
        dist x.1 z.1 ≤ ρ * dist x.1 y.1) ∧
      (∀ z : P, m < (σ z : ℕ) → (σ z : ℕ) ≤ (σ y : ℕ) →
        dist y.1 z.1 ≤ ρ * dist x.1 y.1)

/-- **Definition A.1 (`def:LSO`)**: A collection `Os` of linear orderings `P ≃ Fin P.card` on a
finite metric point set `P` is a `(τ, ρ)`-LSO if `|Os| ≤ τ` and for every `x, y ∈ P`, there is
`σ ∈ Os` such that (w.l.o.g. `x ⪯_σ y` or `y ⪯_σ x`) the interval between `x` and `y` splits into
two consecutive intervals inside `B(x, ρ · dist x y)` and `B(y, ρ · dist x y)`. -/
@[expose] def IsLSO (P : Finset X) (τ : ℕ) (ρ : ℝ) (Os : Finset (P ≃ Fin P.card)) : Prop :=
  Os.card ≤ τ ∧
    ∀ x y : P, ∃ σ ∈ Os, IsLSOOrderedPair ρ σ x y ∨ IsLSOOrderedPair ρ σ y x

/-- The LSO-based spanner `H_LSO` obtained by connecting every two points of `P` that are
consecutive in at least one ordering `σ ∈ Os` (Appendix A). -/
@[expose] def lsoSpanner (P : Finset X) (Os : Finset (P ≃ Fin P.card)) : SimpleGraph X where
  Adj u v :=
    ∃ (hu : u ∈ P) (hv : v ∈ P) (σ : P ≃ Fin P.card), σ ∈ Os ∧
      ((σ ⟨u, hu⟩ : ℕ) + 1 = (σ ⟨v, hv⟩ : ℕ) ∨ (σ ⟨v, hv⟩ : ℕ) + 1 = (σ ⟨u, hu⟩ : ℕ))
  symm := ⟨fun _ _ ⟨hu, hv, σ, hσ, h⟩ ↦ ⟨hv, hu, σ, hσ, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, _, h⟩ ↦ by rcases h with h | h <;> omega⟩

/-- Key consequence of `IsLSO`: for any distinct `x, y ∈ P` and `ρ < 1`, there exist adjacent
points `x', y'` in `lsoSpanner P Os` with `dist x x' ≤ ρ · dist x y` and
`dist y y' ≤ ρ · dist x y`. -/
theorem exists_lso_bridge_edge {P : Finset X} {τ : ℕ} {ρ : ℝ} {Os : Finset (P ≃ Fin P.card)}
    (hlso : IsLSO P τ ρ Os) (hρ : ρ < 1) {x y : P} (hxy : x ≠ y) :
    ∃ x' y' : P, (lsoSpanner P Os).Adj x'.1 y'.1 ∧
      dist x.1 x'.1 ≤ ρ * dist x.1 y.1 ∧ dist y.1 y'.1 ≤ ρ * dist x.1 y.1 := by
  have hpos : 0 < dist x.1 y.1 := dist_pos.mpr (fun h ↦ hxy (Subtype.ext h))
  have extract : ∀ (a b : P) (σ : P ≃ Fin P.card), σ ∈ Os → a ≠ b →
      IsLSOOrderedPair ρ σ a b →
      ∃ a' b' : P, (lsoSpanner P Os).Adj a'.1 b'.1 ∧
        dist a.1 a'.1 ≤ ρ * dist a.1 b.1 ∧ dist b.1 b'.1 ≤ ρ * dist a.1 b.1 := by
    intro a b σ hσ hab ⟨hle, m, hxm, hmy, hIx, hIy⟩
    have hlt_my : m < (σ b : ℕ) := by
      by_contra hge
      have hmeq : m = (σ b : ℕ) := by omega
      have hbad := hIx b hle (by omega)
      have hab_pos : 0 < dist a.1 b.1 := dist_pos.mpr (fun h ↦ hab (Subtype.ext h))
      nlinarith
    have hm_lt : m < P.card := lt_trans hlt_my (σ b).2
    have hm1_lt : m + 1 < P.card := Nat.succ_le_of_lt hlt_my |>.trans_lt (σ b).2
    let a' : P := σ.symm ⟨m, hm_lt⟩
    let b' : P := σ.symm ⟨m + 1, hm1_lt⟩
    have ha' : (σ a' : ℕ) = m := by simp [a']
    have hb' : (σ b' : ℕ) = m + 1 := by simp [b']
    refine ⟨a', b', ⟨a'.2, b'.2, σ, hσ, Or.inl (by rw [ha', hb'])⟩, ?_, ?_⟩
    · exact hIx a' (by omega) (by omega)
    · exact hIy b' (by omega) (by omega)
  obtain ⟨σ, hσ, hord | hord⟩ := hlso.2 x y
  · exact extract x y σ hσ hxy hord
  · obtain ⟨y', x', hadj, hy', hx'⟩ := extract y x σ hσ hxy.symm hord
    rw [dist_comm y.1 x.1] at hy' hx'
    exact ⟨x', y', hadj.symm, hx', hy'⟩

end LSODefs

/-! ### Path Point Set `{1, 2, ..., 2^Φ}` and Lemma A.2 (`lem:LSO`) -/

section PathLowerBound

/-- The point set `P_Φ = {1, 2, ..., 2^Φ} ⊂ ℝ` used in Lemma A.2 (`lem:LSO`). -/
noncomputable def pathPoints (Φ : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ Φ)).image fun j ↦ ((j + 1 : ℕ) : ℝ)

theorem mem_pathPoints_of_range {Φ j : ℕ} (hj : j < 2 ^ Φ) :
    ((j + 1 : ℕ) : ℝ) ∈ pathPoints Φ :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

theorem mem_pathPoints_of_Icc {Φ m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ Φ) :
    (m : ℝ) ∈ pathPoints Φ := by
  have hm : m = (m - 1) + 1 := by omega
  rw [hm]
  exact mem_pathPoints_of_range (by omega)

theorem card_pathPoints (Φ : ℕ) : (pathPoints Φ).card = 2 ^ Φ := by
  unfold pathPoints
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    have h' : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := h
    have : a + 1 = b + 1 := Nat.cast_injective h'
    omega

theorem pathPoints_nonempty (Φ : ℕ) : (pathPoints Φ).Nonempty :=
  Finset.card_pos.mp (by rw [card_pathPoints]; positivity)

/-- Every two distinct points in `pathPoints Φ` have distance at least `1`. -/
theorem one_le_dist_of_mem_pathPoints {Φ : ℕ} {a b : ℝ}
    (ha : a ∈ pathPoints Φ) (hb : b ∈ pathPoints Φ) (hne : a ≠ b) :
    1 ≤ dist a b := by
  unfold pathPoints at ha hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  have hij : i ≠ j := fun h ↦ hne (by rw [h])
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hij with h | h
  · have hnat : i + 1 + 1 ≤ j + 1 := by omega
    have hle : ((i + 1 : ℕ) : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [abs_of_neg (by linarith)]
    linarith
  · have hnat : j + 1 + 1 ≤ i + 1 := by omega
    have hle : ((j + 1 : ℕ) : ℝ) + 1 ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [abs_of_pos (by linarith)]
    linarith

/-- The MST weight of `pathPoints Φ = {1, 2, ..., 2^Φ}` equals `2 ^ Φ - 1`. -/
theorem mstWeight_pathPoints (Φ : ℕ) : mstWeight (pathPoints Φ) = (2 : ℝ) ^ Φ - 1 := by
  classical
  let P := pathPoints Φ
  have hcard : Fintype.card P = 2 ^ Φ := by simpa [Fintype.card_coe] using card_pathPoints Φ
  have hne : P.Nonempty := pathPoints_nonempty Φ
  have : Nonempty P := hne.to_subtype
  let wP : Sym2 P → ℝ := fun e ↦ distWeight (Sym2.map Subtype.val e)
  refine le_antisymm ?_ ?_
  · -- Upper bound via the canonical path tree on `Fin (2 ^ Φ)`.
    let eFin : Fin (2 ^ Φ) ≃ P :=
      { toFun := fun i ↦ ⟨((i.1 + 1 : ℕ) : ℝ), mem_pathPoints_of_range i.2⟩
        invFun := fun x ↦
          ⟨(Finset.mem_image.mp x.2).choose,
            Finset.mem_range.mp (Finset.mem_image.mp x.2).choose_spec.1⟩
        left_inv := fun i ↦ by
          ext
          dsimp
          have hspec := (Finset.mem_image.mp (mem_pathPoints_of_range i.2)).choose_spec.2
          have : (Finset.mem_image.mp (mem_pathPoints_of_range i.2)).choose + 1 = i.1 + 1 := by
            exact_mod_cast hspec
          omega
        right_inv := fun x ↦ by
          ext
          exact (Finset.mem_image.mp x.2).choose_spec.2 }
    let Gpath : SimpleGraph (Fin (2 ^ Φ)) :=
      { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩ }
    have hpath_conn : Gpath.Connected := by
      have h0 : ∀ n (hn : n < 2 ^ Φ), Gpath.Reachable ⟨0, by positivity⟩ ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ n ih =>
          intro hn
          have hadj : Gpath.Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ := Or.inl rfl
          exact (ih (by omega)).trans hadj.reachable
      exact SimpleGraph.Connected.mk fun a b ↦ (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
    have hpath_edges_card : Gpath.edgeFinset.card = 2 ^ Φ - 1 := by
      let f : Fin (2 ^ Φ - 1) → Sym2 (Fin (2 ^ Φ)) :=
        fun i ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
      have hbij : Gpath.edgeFinset = Finset.univ.image f := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
            Finset.mem_univ, true_and, f]
          constructor
          · rintro (h | h)
            · refine ⟨⟨u.1, by omega⟩, ?_⟩
              apply Sym2.eq_iff.mpr; left; exact ⟨Fin.ext rfl, Fin.ext h⟩
            · refine ⟨⟨v.1, by omega⟩, ?_⟩
              apply Sym2.eq_iff.mpr; right; exact ⟨Fin.ext rfl, Fin.ext h⟩
          · rintro ⟨i, hi⟩
            rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have h1' := congrArg Fin.val h1
              have h2' := congrArg Fin.val h2
              dsimp at h1' h2'
              omega
            · right
              have h1' := congrArg Fin.val h1
              have h2' := congrArg Fin.val h2
              dsimp at h1' h2'
              omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have h1' := congrArg Fin.val h1
          dsimp at h1'
          exact Fin.ext h1'
        · have h1' := congrArg Fin.val h1
          have h2' := congrArg Fin.val h2
          dsimp at h1' h2'
          omega
    have hpath_tree : Gpath.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hpath_conn, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hcard_eq : Fintype.card Gpath.edgeSet = Gpath.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset, Set.toFinset_card]
      rw [hcard_eq, hpath_edges_card]
      have hpos : 1 ≤ 2 ^ Φ := Nat.one_le_pow Φ 2 (by norm_num)
      omega
    let T : SimpleGraph P := Gpath.map eFin.toEmbedding
    have hT_iso : Gpath ≃g T := SimpleGraph.Iso.map eFin Gpath
    have hT_tree : T.IsTree := hT_iso.isTree_iff.mp hpath_tree
    have hT_st : SimpleGraph.IsSpanningTree (⊤ : SimpleGraph P) T := ⟨le_top, hT_tree⟩
    have hle := mstWeight_le_of_isSpanningTree hT_st
    refine hle.trans ?_
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have h1 : ∀ e ∈ T.edgeFinset, wP e = 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        obtain ⟨_, a, b, hab, ha, hb⟩ := he
        have hau : u.1 = ((a.1 + 1 : ℕ) : ℝ) := by
          have := congrArg Subtype.val ha; simpa [eFin] using this.symm
        have hbv : v.1 = ((b.1 + 1 : ℕ) : ℝ) := by
          have := congrArg Subtype.val hb; simpa [eFin] using this.symm
        change dist u.1 v.1 = 1
        rw [hau, hbv, Real.dist_eq]
        rcases hab with h | h
        · rw [← h]; push_cast; norm_num
        · rw [← h]; push_cast; norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hTcard : T.edgeFinset.card = 2 ^ Φ - 1 := by
      have htree_card := hT_tree.card_edgeFinset
      rw [hcard] at htree_card
      omega
    rw [hTcard, Nat.cast_sub (Nat.one_le_pow Φ 2 (by norm_num))]
    norm_num
  · -- Lower bound: every spanning tree has `2^Φ - 1` edges, each of length `≥ 1`.
    obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (SimpleGraph.connected_top (V := P)) wP
    rw [← edgeWeightSum_eq_mstWeight_of_isMST hT, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have h1 : ∀ e ∈ T.edgeFinset, (1 : ℝ) ≤ wP e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hne : u.1 ≠ v.1 := fun h ↦ T.ne_of_adj he (Subtype.ext h)
        exact one_le_dist_of_mem_pathPoints u.2 v.2 hne
    have hsum : (T.edgeFinset.card : ℝ) ≤ ∑ e ∈ T.edgeFinset, wP e := by
      calc
        (T.edgeFinset.card : ℝ) = ∑ _e ∈ T.edgeFinset, (1 : ℝ) := by simp
        _ ≤ ∑ e ∈ T.edgeFinset, wP e := Finset.sum_le_sum h1
    have hTcard : T.edgeFinset.card = 2 ^ Φ - 1 := by
      have htree_card := hT.1.2.card_edgeFinset
      rw [hcard] at htree_card
      omega
    rw [hTcard, Nat.cast_sub (Nat.one_le_pow Φ 2 (by norm_num))] at hsum
    simpa using hsum

/-- Index set of consecutive net-point pairs `(i, q)` with `0 ≤ i < Φ` and `1 ≤ q < 2^(Φ - i)`. -/
private def lsoPairIndex (Φ : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range Φ).sigma fun i ↦ Finset.Ico 1 (2 ^ (Φ - i))

/-- Sum of `2^i` over all pairs `(i, q)` with `0 ≤ i < Φ` and `1 ≤ q < 2^(Φ - i)` equals
`(Φ - 1) * 2^Φ + 1`. -/
private theorem sum_lsoPairIndex_two_pow (Φ : ℕ) :
    ∑ p ∈ lsoPairIndex Φ, (2 : ℝ) ^ p.1 = ((Φ : ℝ) - 1) * (2 : ℝ) ^ Φ + 1 := by
  unfold lsoPairIndex
  rw [Finset.sum_sigma]
  have hinner : ∀ i ∈ Finset.range Φ,
      ∑ _q ∈ Finset.Ico 1 (2 ^ (Φ - i)), (2 : ℝ) ^ i = (2 : ℝ) ^ Φ - (2 : ℝ) ^ i := by
    intro i hi
    have hiΦ : i < Φ := Finset.mem_range.mp hi
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hpos : 1 ≤ 2 ^ (Φ - i) := Nat.one_le_pow _ 2 (by norm_num)
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_mul, one_mul,
      ← pow_add, Nat.sub_add_cancel hiΦ.le]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 : ℝ) ^ i = (2 : ℝ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hgeom Φ]
  ring

/-- **Lemma A.2 (`lem:LSO`, weight lower bound)**: For any `Φ ≥ 1`, `ε ∈ (0, 1/6)`, and any
`(τ, ε)`-LSO `Os` on `pathPoints Φ = {1, 2, ..., 2^Φ}`, the consecutive-pair spanner `H_LSO` has
total weight at least `((1 - 2ε) / 2) · Φ · 2^Φ` (and at least `(1 - 2ε) · ((Φ - 1) · 2^Φ + 1)`). -/
theorem lso_spanner_weight_lower_bound {Φ τ : ℕ} {ε : ℝ}
    (hΦ : 1 ≤ Φ) (hε0 : 0 < ε) (hε6 : ε < 1 / 6)
    {Os : Finset (pathPoints Φ ≃ Fin (pathPoints Φ).card)}
    (hlso : IsLSO (pathPoints Φ) τ ε Os) :
    ((1 - 2 * ε) / 2) * (Φ : ℝ) * (2 : ℝ) ^ Φ ≤
      geoEdgeWeightSum (lsoSpanner (pathPoints Φ) Os) := by
  classical
  let H := lsoSpanner (pathPoints Φ) Os
  have hH_sub : H.edgeSet ⊆ (pathPoints Φ ×ˢ pathPoints Φ).image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨hu, hv, _⟩ := he
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
  have hH_fin : H.edgeSet.Finite := (Finset.finite_toSet _).subset hH_sub
  have : Fintype H.edgeSet := hH_fin.fintype
  -- For `Φ = 1`, `pathPoints 1 = {1, 2}` has the single edge `s(1, 2)` of weight `1`.
  by_cases hΦ1 : Φ = 1
  · subst hΦ1
    have h1mem : (1 : ℝ) ∈ pathPoints 1 := by
      simpa using mem_pathPoints_of_Icc (Φ := 1) (m := 1) le_rfl (by norm_num)
    have h2mem : (2 : ℝ) ∈ pathPoints 1 := by
      simpa using mem_pathPoints_of_Icc (Φ := 1) (m := 2) (by norm_num) (by norm_num)
    obtain ⟨x', y', hadj, hx', hy'⟩ :=
      exists_lso_bridge_edge hlso (by linarith)
        (show (⟨1, h1mem⟩ : pathPoints 1) ≠ ⟨2, h2mem⟩ by intro h; norm_num at h)
    have he_mem : s(x'.1, y'.1) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hge1 : (1 : ℝ) ≤ distWeight s(x'.1, y'.1) :=
      one_le_dist_of_mem_pathPoints x'.2 y'.2 (H.ne_of_adj hadj)
    rw [geoEdgeWeightSum_eq_edgeWeightSum, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsum_ge : distWeight s(x'.1, y'.1) ≤ ∑ e ∈ H.edgeFinset, distWeight e :=
      Finset.single_le_sum (fun e _ ↦ distWeight_nonneg e) he_mem
    have htarget : ((1 - 2 * ε) / 2) * (1 : ℝ) * (2 : ℝ) ^ 1 ≤ 1 := by norm_num; linarith
    simpa using htarget.trans (hge1.trans hsum_ge)
  · have hΦ2 : 2 ≤ Φ := by omega
    -- For every `(i, q) ∈ lsoPairIndex Φ`, extract the bridge edge `e_{i,q} ∈ H.edgeFinset`.
    have hex : ∀ p ∈ lsoPairIndex Φ,
        ∃ x' y' : pathPoints Φ,
          H.Adj x'.1 y'.1 ∧
          dist ((p.2 * 2 ^ p.1 : ℕ) : ℝ) x'.1 ≤ ε * (2 : ℝ) ^ p.1 ∧
          dist (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) y'.1 ≤ ε * (2 : ℝ) ^ p.1 := by
      intro p hp
      obtain ⟨hi, hq⟩ := Finset.mem_sigma.mp hp
      have hiΦ : p.1 < Φ := Finset.mem_range.mp hi
      obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
      have hx_le : p.2 * 2 ^ p.1 ≤ 2 ^ Φ := by
        calc
          p.2 * 2 ^ p.1 ≤ 2 ^ (Φ - p.1) * 2 ^ p.1 := Nat.mul_le_mul_right _ hq2.le
          _ = 2 ^ Φ := by rw [← pow_add, Nat.sub_add_cancel hiΦ.le]
      have hy_le : (p.2 + 1) * 2 ^ p.1 ≤ 2 ^ Φ := by
        calc
          (p.2 + 1) * 2 ^ p.1 ≤ 2 ^ (Φ - p.1) * 2 ^ p.1 :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq2)
          _ = 2 ^ Φ := by rw [← pow_add, Nat.sub_add_cancel hiΦ.le]
      have hx_ge : 1 ≤ p.2 * 2 ^ p.1 :=
        Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
      have hy_ge : 1 ≤ (p.2 + 1) * 2 ^ p.1 :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero (by positivity))
      let x : pathPoints Φ := ⟨((p.2 * 2 ^ p.1 : ℕ) : ℝ), mem_pathPoints_of_Icc hx_ge hx_le⟩
      let y : pathPoints Φ := ⟨(((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ), mem_pathPoints_of_Icc hy_ge hy_le⟩
      have hdist_xy : dist x.1 y.1 = (2 : ℝ) ^ p.1 := by
        change |((p.2 * 2 ^ p.1 : ℕ) : ℝ) - (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ)| = (2 : ℝ) ^ p.1
        push_cast
        have : (p.2 : ℝ) * (2 : ℝ) ^ p.1 - ((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1 = -((2 : ℝ) ^ p.1) := by
          ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      have hxy : x ≠ y := by
        intro h
        have h0 : dist x.1 y.1 = 0 := by rw [h, dist_self]
        rw [hdist_xy] at h0
        linarith [show (0 : ℝ) < (2 : ℝ) ^ p.1 by positivity]
      obtain ⟨x', y', hadj, hx', hy'⟩ := exists_lso_bridge_edge hlso (by linarith) hxy
      rw [hdist_xy] at hx' hy'
      exact ⟨x', y', hadj, hx', hy'⟩
    choose fx fy hadj_f hfx hfy using hex
    let edgeOf : (p : Σ _ : ℕ, ℕ) → p ∈ lsoPairIndex Φ → Sym2 ℝ :=
      fun p hp ↦ s((fx p hp).1, (fy p hp).1)
    have hedge_bounds : ∀ p (hp : p ∈ lsoPairIndex Φ),
        (1 - 2 * ε) * (2 : ℝ) ^ p.1 ≤ distWeight (edgeOf p hp) ∧
          distWeight (edgeOf p hp) ≤ (1 + 2 * ε) * (2 : ℝ) ^ p.1 := by
      intro p hp
      change (1 - 2 * ε) * (2 : ℝ) ^ p.1 ≤ dist (fx p hp).1 (fy p hp).1 ∧
        dist (fx p hp).1 (fy p hp).1 ≤ (1 + 2 * ε) * (2 : ℝ) ^ p.1
      have hx := hfx p hp
      have hy := hfy p hp
      have hxy :
          dist ((p.2 * 2 ^ p.1 : ℕ) : ℝ) (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) = (2 : ℝ) ^ p.1 := by
        rw [Real.dist_eq]; push_cast
        have : (p.2 : ℝ) * (2 : ℝ) ^ p.1 - ((p.2 : ℝ) + 1) * (2 : ℝ) ^ p.1 = -((2 : ℝ) ^ p.1) := by
          ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      have h1 : dist ((p.2 * 2 ^ p.1 : ℕ) : ℝ) (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) ≤
          dist ((p.2 * 2 ^ p.1 : ℕ) : ℝ) (fx p hp).1 + dist (fx p hp).1 (fy p hp).1 +
            dist (fy p hp).1 (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) :=
        (dist_triangle _ (fy p hp).1 _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
      rw [dist_comm (fy p hp).1] at h1
      have h2 : dist (fx p hp).1 (fy p hp).1 ≤
          dist (fx p hp).1 ((p.2 * 2 ^ p.1 : ℕ) : ℝ) +
            dist ((p.2 * 2 ^ p.1 : ℕ) : ℝ) (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) +
            dist (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) (fy p hp).1 :=
        (dist_triangle _ (((p.2 + 1) * 2 ^ p.1 : ℕ) : ℝ) _).trans
          (add_le_add (dist_triangle _ _ _) le_rfl)
      rw [dist_comm (fx p hp).1 ((p.2 * 2 ^ p.1 : ℕ) : ℝ)] at h2
      constructor <;> linarith
    -- Prove injectivity of `edgeOf` on `lsoPairIndex Φ` (lines 790-805 of `main.tex`).
    have hinj : ∀ p (hp : p ∈ lsoPairIndex Φ) p' (hp' : p' ∈ lsoPairIndex Φ),
        edgeOf p hp = edgeOf p' hp' → p = p' := by
      intro p hp p' hp' heq
      by_cases hi : p.1 = p'.1
      · by_cases hq : p.2 = p'.2
        · cases p; cases p'; simp_all
        · exfalso
          have hlt_order : ∀ (a b : Σ _ : ℕ, ℕ) (ha : a ∈ lsoPairIndex Φ)
              (hb : b ∈ lsoPairIndex Φ), a.1 = b.1 → a.2 < b.2 →
              edgeOf a ha ≠ edgeOf b hb := by
            intro a b ha hb hab1 hab2 heq_ab
            have hfx_a := hfx a ha
            have hfy_a := hfy a ha
            have hfx_b := hfx b hb
            have hfy_b := hfy b hb
            rw [Real.dist_eq, abs_le] at hfx_a hfy_a hfx_b hfy_b
            have hpow : (0 : ℝ) < (2 : ℝ) ^ a.1 := by positivity
            have hax_lt_ay : (fx a ha).1 < (fy a ha).1 := by
              push_cast at hfx_a hfy_a
              nlinarith
            have hbx_lt_by : (fx b hb).1 < (fy b hb).1 := by
              rw [← hab1] at hfx_b hfy_b
              push_cast at hfx_b hfy_b
              nlinarith
            have heq_x : (fx a ha).1 = (fx b hb).1 := by
              rcases Sym2.eq_iff.mp heq_ab with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact h1
              · linarith
            rw [← hab1] at hfx_b
            push_cast at hfx_a hfx_b
            have hq_le : (a.2 : ℝ) + 1 ≤ (b.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab2
            nlinarith
          rcases lt_or_gt_of_ne hq with hlt | hgt
          · exact hlt_order p p' hp hp' hi hlt heq
          · exact hlt_order p' p hp' hp hi.symm hgt heq.symm
      · exfalso
        have hlt_scale : ∀ (a b : Σ _ : ℕ, ℕ) (ha : a ∈ lsoPairIndex Φ)
            (hb : b ∈ lsoPairIndex Φ), a.1 < b.1 → edgeOf a ha ≠ edgeOf b hb := by
          intro a b ha hb hlt heq_ab
          have hwa := (hedge_bounds a ha).2
          have hwb := (hedge_bounds b hb).1
          rw [heq_ab] at hwa
          have hpow : 2 * (2 : ℝ) ^ a.1 ≤ (2 : ℝ) ^ b.1 := by
            have h1 : a.1 + 1 ≤ b.1 := Nat.succ_le_of_lt hlt
            have h2 : (2 : ℝ) ^ (a.1 + 1) ≤ (2 : ℝ) ^ b.1 :=
              pow_le_pow_right₀ (by norm_num) h1
            rw [pow_succ] at h2
            linarith
          have hpos : (0 : ℝ) < (2 : ℝ) ^ a.1 := by positivity
          nlinarith
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · exact hlt_scale p p' hp hp' hlt heq
        · exact hlt_scale p' p hp' hp hgt heq.symm
    -- Sum edge weights over the embedded image inside `H.edgeFinset`.
    let emb : { p // p ∈ lsoPairIndex Φ } ↪ Sym2 ℝ :=
      ⟨fun q ↦ edgeOf q.1 q.2, fun a b h ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2 h)⟩
    have himg_sub : (lsoPairIndex Φ).attach.map emb ⊆ H.edgeFinset := by
      intro e he
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp he
      exact SimpleGraph.mem_edgeFinset.mpr (hadj_f q.1 q.2)
    rw [geoEdgeWeightSum_eq_edgeWeightSum, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hsum1 : ∑ e ∈ (lsoPairIndex Φ).attach.map emb, distWeight e ≤
        ∑ e ∈ H.edgeFinset, distWeight e :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ ↦ distWeight_nonneg e
    rw [Finset.sum_map] at hsum1
    have hsum2 : (1 - 2 * ε) * ∑ p ∈ lsoPairIndex Φ, (2 : ℝ) ^ p.1 ≤
        ∑ q ∈ (lsoPairIndex Φ).attach, distWeight (emb q) := by
      rw [Finset.mul_sum,
        ← Finset.sum_attach (lsoPairIndex Φ) (fun p ↦ (1 - 2 * ε) * (2 : ℝ) ^ p.1)]
      exact Finset.sum_le_sum fun q _ ↦ (hedge_bounds q.1 q.2).1
    rw [sum_lsoPairIndex_two_pow Φ] at hsum2
    have hhalf : ((1 - 2 * ε) / 2) * (Φ : ℝ) * (2 : ℝ) ^ Φ ≤
        (1 - 2 * ε) * (((Φ : ℝ) - 1) * (2 : ℝ) ^ Φ + 1) := by
      have hΦ2r : (2 : ℝ) ≤ (Φ : ℝ) := by exact_mod_cast hΦ2
      have h12e : 0 < 1 - 2 * ε := by linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ Φ := by positivity
      have hΦhalf : (Φ : ℝ) / 2 ≤ (Φ : ℝ) - 1 := by linarith
      have hprod : ((Φ : ℝ) / 2) * (2 : ℝ) ^ Φ ≤ ((Φ : ℝ) - 1) * (2 : ℝ) ^ Φ + 1 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod h12e.le
      linarith
    exact hhalf.trans (hsum2.trans hsum1)

/-- **Lemma A.2 (`lem:LSO`, logarithmic lightness)**: For `Φ ≥ 1`, `ε ∈ (0, 1/6)`, any
`(τ, ε)`-LSO spanner on `{1, ..., 2^Φ}` has lightness at least `((1 - 2ε) / 2) · Φ`. -/
theorem lso_spanner_lightness_lower_bound {Φ τ : ℕ} {ε : ℝ}
    (hΦ : 1 ≤ Φ) (hε0 : 0 < ε) (hε6 : ε < 1 / 6)
    {Os : Finset (pathPoints Φ ≃ Fin (pathPoints Φ).card)}
    (hlso : IsLSO (pathPoints Φ) τ ε Os) :
    (((1 - 2 * ε) / 2) * (Φ : ℝ)) * mstWeight (pathPoints Φ) ≤
      geoEdgeWeightSum (lsoSpanner (pathPoints Φ) Os) := by
  have hw := lso_spanner_weight_lower_bound hΦ hε0 hε6 hlso
  rw [mstWeight_pathPoints]
  have h1 : 0 ≤ ((1 - 2 * ε) / 2) * (Φ : ℝ) := by
    have : 0 ≤ 1 - 2 * ε := by linarith
    positivity
  have h2 : (((1 - 2 * ε) / 2) * (Φ : ℝ)) * ((2 : ℝ) ^ Φ - 1) ≤
      ((1 - 2 * ε) / 2) * (Φ : ℝ) * (2 : ℝ) ^ Φ := by
    nlinarith
  exact h2.trans hw

/-- Concrete non-vacuity witness for Definition A.1 and Lemma A.2: for every `Φ ≥ 1` and `ε ≥ 0`,
there exists a genuine `((2 ^ Φ) ^ 2, ε)`-LSO on `pathPoints Φ`. -/
theorem exists_lso_pathPoints {Φ : ℕ} (hΦ : 1 ≤ Φ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ Os : Finset (pathPoints Φ ≃ Fin (pathPoints Φ).card),
      IsLSO (pathPoints Φ) ((2 ^ Φ) ^ 2) ε Os := by
  classical
  let P := pathPoints Φ
  have hcard_ge2 : 2 ≤ P.card := by
    rw [card_pathPoints]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Φ := Nat.pow_le_pow_right (by norm_num) hΦ
  let e0 : P ≃ Fin P.card := Fintype.equivFinOfCardEq (by simp)
  -- For any ordered pair `(a, b) : P × P`, build a bijection placing `a` at `0` and `b` at `1`
  -- (when `a ≠ b`), making `[a, b]_σ = {a, b}`.
  let mkOrd : P × P → (P ≃ Fin P.card) := fun ab ↦
    let σ₁ : P ≃ Fin P.card := e0.trans (Equiv.swap (e0 ab.1) ⟨0, by omega⟩)
    if ab.1 = ab.2 then e0
    else σ₁.trans (Equiv.swap (σ₁ ab.2) ⟨1, by omega⟩)
  let Os : Finset (P ≃ Fin P.card) := (Finset.univ : Finset (P × P)).image mkOrd
  refine ⟨Os, ?_, ?_⟩
  · calc
      Os.card ≤ (Finset.univ : Finset (P × P)).card := Finset.card_image_le
      _ = P.card * P.card := by simp [Fintype.card_prod]
      _ = (2 ^ Φ) ^ 2 := by rw [card_pathPoints, sq]
  · intro x y
    refine ⟨mkOrd (x, y), Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩, Or.inl ?_⟩
    by_cases hxy : x = y
    · subst hxy
      refine ⟨le_rfl, (mkOrd (x, x) x : ℕ), le_rfl, le_rfl, ?_, ?_⟩
      · intro z h1 h2
        have hzeq : z = x := (mkOrd (x, x)).injective (Fin.ext (by omega))
        subst hzeq; simp
      · intro z h1 h2; omega
    · let σ₁ : P ≃ Fin P.card := e0.trans (Equiv.swap (e0 x) ⟨0, by omega⟩)
      have hσ₁x : σ₁ x = ⟨0, by omega⟩ := by simp [σ₁]
      have hσ₁y_ne : σ₁ y ≠ ⟨0, by omega⟩ := fun h ↦ hxy (σ₁.injective (hσ₁x.trans h.symm))
      have hmk : mkOrd (x, y) = σ₁.trans (Equiv.swap (σ₁ y) ⟨1, by omega⟩) := by
        simp [mkOrd, hxy, σ₁]
      have hx0 : (mkOrd (x, y) x : ℕ) = 0 := by
        rw [hmk, Equiv.trans_apply, hσ₁x]
        have hne1 : (⟨0, by omega⟩ : Fin P.card) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        rw [Equiv.swap_apply_of_ne_of_ne hσ₁y_ne.symm hne1]
      have hy1 : (mkOrd (x, y) y : ℕ) = 1 := by
        rw [hmk, Equiv.trans_apply, Equiv.swap_apply_left]
      refine ⟨by omega, 0, by omega, by omega, ?_, ?_⟩
      · intro z h1 h2
        have hzeq : z = x := (mkOrd (x, y)).injective (Fin.ext (by omega))
        subst hzeq
        rw [dist_self]
        exact mul_nonneg hε dist_nonneg
      · intro z h1 h2
        have hzeq : z = y := (mkOrd (x, y)).injective (Fin.ext (by omega))
        subst hzeq
        rw [dist_self]
        exact mul_nonneg hε dist_nonneg

end PathLowerBound

end Papers.arxiv_2603_23490
