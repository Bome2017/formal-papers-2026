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
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Edge Lower Bound for Steiner `(2 - ε)`-Spanners

This module formalizes Section 4.1 (`ssec:SteinerLB`, Theorem `thm:SteinerLB`) of
"Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`):

* **Lower bound point configuration**: `steinerLBRed` places `m` points inside
  `(-ε / 8, 0) × {0}`, and `steinerLBBlue` places `m` points inside `(1, 1 + ε / 8) × {0}`.
  Every red-blue pair has Euclidean distance strictly in `(1, 1 + ε / 4)`, and every walk in the
  complete bipartite graph `bipartitePointGraph R B` between distinct points of the same color has
  weight strictly greater than `2` (`two_lt_walkWeight_steinerLB_same_color`).
* **Steiner `(2 - ε)`-spanner lower bound (`thm:SteinerLB`)**:
  `exists_steiner_two_sub_eps_lower_bound` proves that for `c = 1 / 4`, every `0 < ε < 1 / 9`,
  and every even `n ≥ 2`, any Steiner `(2 - ε)`-spanner of `bipartitePointGraph R B` has at least
  `c * n ^ 2` edges.

## Main declarations

* `Papers.arxiv_2607_10062.steinerLBRed`, `Papers.arxiv_2607_10062.steinerLBBlue`
* `Papers.arxiv_2607_10062.disjoint_steinerLB`,
  `Papers.arxiv_2607_10062.card_steinerLBRed`,
  `Papers.arxiv_2607_10062.card_steinerLBBlue`,
  `Papers.arxiv_2607_10062.card_steinerLB_union`
* `Papers.arxiv_2607_10062.one_lt_dist_steinerLB`,
  `Papers.arxiv_2607_10062.dist_steinerLB_lt`,
  `Papers.arxiv_2607_10062.two_lt_walkWeight_steinerLB_same_color`
* `Papers.arxiv_2607_10062.exists_steiner_two_sub_eps_lower_bound`

## Source correspondence

* Section 4.1 (`ssec:SteinerLB`): `steinerLBRed`, `steinerLBBlue`, and
  `exists_steiner_two_sub_eps_lower_bound` (`thm:SteinerLB`).
-/

public section

namespace Papers.arxiv_2607_10062

section PointConfiguration

/-- Red point set of size `m` inside `(-ε / 8, 0) × {0}` for the Steiner lower bound. -/
@[expose]
noncomputable def steinerLBRed (ε : ℝ) (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image fun i : ℕ =>
    mkR2 (-ε / 8 + ((i : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ)))) 0

/-- Blue point set of size `m` inside `(1, 1 + ε / 8) × {0}` for the Steiner lower bound. -/
@[expose]
noncomputable def steinerLBBlue (ε : ℝ) (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image fun j : ℕ =>
    mkR2 (1 + ((j : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ)))) 0

private theorem steinerLB_offset_bounds {ε : ℝ} (hε : 0 < ε) {m i : ℕ} (hm : 1 ≤ m)
    (hi : i < m) :
    0 < ((i : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) ∧
      ((i : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) < ε / 8 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstep_pos : 0 < ε / (8 * (m : ℝ)) := by positivity
  have hi_le : i + 1 ≤ m := hi
  have hi_lt : (i : ℝ) + 1 / 2 < (m : ℝ) := by
    have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi_le
    linarith
  refine ⟨by positivity, ?_⟩
  calc
    ((i : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) < (m : ℝ) * (ε / (8 * (m : ℝ))) :=
      mul_lt_mul_of_pos_right hi_lt hstep_pos
    _ = ε / 8 := by field_simp

/-- Coordinate bounds for points in `steinerLBRed ε m`. -/
theorem steinerLBRed_coords {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ steinerLBRed ε m) :
    -ε / 8 < r 0 ∧ r 0 < 0 ∧ r 1 = 0 := by
  rw [steinerLBRed, Finset.mem_image] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  rw [Finset.mem_range] at hi
  obtain ⟨hlo, hhi⟩ := steinerLB_offset_bounds hε hm hi
  rw [mkR2_apply_zero, mkR2_apply_one]
  exact ⟨by linarith, by linarith, rfl⟩

/-- Coordinate bounds for points in `steinerLBBlue ε m`. -/
theorem steinerLBBlue_coords {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ steinerLBBlue ε m) :
    1 < b 0 ∧ b 0 < 1 + ε / 8 ∧ b 1 = 0 := by
  rw [steinerLBBlue, Finset.mem_image] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  rw [Finset.mem_range] at hj
  obtain ⟨hlo, hhi⟩ := steinerLB_offset_bounds hε hm hj
  rw [mkR2_apply_zero, mkR2_apply_one]
  exact ⟨by linarith, by linarith, rfl⟩

/-- Disjointness of `steinerLBRed ε m` and `steinerLBBlue ε m`. -/
theorem disjoint_steinerLB {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    Disjoint (steinerLBRed ε m) (steinerLBBlue ε m) := by
  rw [Finset.disjoint_left]
  intro p hpR hpB
  have hr := steinerLBRed_coords hε hm hpR
  have hb := steinerLBBlue_coords hε hm hpB
  linarith

/-- Exact cardinality of `steinerLBRed ε m`. -/
theorem card_steinerLBRed {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    (steinerLBRed ε m).card = m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_ne : ε / (8 * (m : ℝ)) ≠ 0 := div_ne_zero hε.ne' (mul_ne_zero (by norm_num) hm_ne)
  have hinj : Function.Injective (fun i : ℕ =>
      mkR2 (-ε / 8 + ((i : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ)))) 0) := by
    intro i₁ i₂ h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp only [mkR2_apply_zero] at h0
    have hmul : ((i₁ : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) =
        ((i₂ : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) := by linarith
    have hadd : (i₁ : ℝ) + 1 / 2 = (i₂ : ℝ) + 1 / 2 := mul_right_cancel₀ hstep_ne hmul
    exact Nat.cast_injective (add_right_cancel hadd)
  rw [steinerLBRed, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Exact cardinality of `steinerLBBlue ε m`. -/
theorem card_steinerLBBlue {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    (steinerLBBlue ε m).card = m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_ne : ε / (8 * (m : ℝ)) ≠ 0 := div_ne_zero hε.ne' (mul_ne_zero (by norm_num) hm_ne)
  have hinj : Function.Injective (fun j : ℕ =>
      mkR2 (1 + ((j : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ)))) 0) := by
    intro j₁ j₂ h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp only [mkR2_apply_zero] at h0
    have hmul : ((j₁ : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) =
        ((j₂ : ℝ) + 1 / 2) * (ε / (8 * (m : ℝ))) := by linarith
    have hadd : (j₁ : ℝ) + 1 / 2 = (j₂ : ℝ) + 1 / 2 := mul_right_cancel₀ hstep_ne hmul
    exact Nat.cast_injective (add_right_cancel hadd)
  rw [steinerLBBlue, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Total cardinality `2 * m` of `steinerLBRed ε m ∪ steinerLBBlue ε m`. -/
theorem card_steinerLB_union {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    (steinerLBRed ε m ∪ steinerLBBlue ε m).card = 2 * m := by
  rw [Finset.card_union_of_disjoint (disjoint_steinerLB hε hm),
    card_steinerLBRed hε hm, card_steinerLBBlue hε hm]
  omega

private theorem dist_eq_sub_of_axis {r b : EuclideanSpace ℝ (Fin 2)}
    (hr1 : r 1 = 0) (hb1 : b 1 = 0) (hrb : r 0 ≤ b 0) :
    dist r b = b 0 - r 0 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hr1, hb1, dist_self, zero_pow two_ne_zero,
    add_zero, Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hrb)]

/-- Every red-blue pair `(r, b)` in the Steiner lower bound configuration has `1 < dist r b`. -/
theorem one_lt_dist_steinerLB {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ steinerLBRed ε m) (hb : b ∈ steinerLBBlue ε m) :
    1 < dist r b := by
  obtain ⟨_, hr0, hr1⟩ := steinerLBRed_coords hε hm hr
  obtain ⟨hb0, _, hb1⟩ := steinerLBBlue_coords hε hm hb
  rw [dist_eq_sub_of_axis hr1 hb1 (by linarith)]
  linarith

/-- Every red-blue pair `(r, b)` in the Steiner lower bound configuration satisfies
`dist r b < 1 + ε / 4`. -/
theorem dist_steinerLB_lt {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ steinerLBRed ε m) (hb : b ∈ steinerLBBlue ε m) :
    dist r b < 1 + ε / 4 := by
  obtain ⟨hr0, hr0', hr1⟩ := steinerLBRed_coords hε hm hr
  obtain ⟨hb0, hb0', hb1⟩ := steinerLBBlue_coords hε hm hb
  rw [dist_eq_sub_of_axis hr1 hb1 (by linarith)]
  linarith

private theorem one_lt_dist_of_bipartite_adj {V : Type*} [PseudoMetricSpace V]
    {R B : Finset V} (hdist : ∀ r ∈ R, ∀ b ∈ B, 1 < dist r b) {u v : V}
    (hadj : (bipartitePointGraph R B).Adj u v) : 1 < dist u v := by
  rw [bipartitePointGraph_adj] at hadj
  rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hdist u hu v hv
  · rw [dist_comm]
    exact hdist v hv u hu

private theorem two_lt_walkWeight_of_same_color {V : Type*} [PseudoMetricSpace V]
    {R B : Finset V} (hdisj : Disjoint R B) (hdist : ∀ r ∈ R, ∀ b ∈ B, 1 < dist r b)
    {x y : V} (hxy : x ≠ y) (hsame : (x ∈ R ∧ y ∈ R) ∨ (x ∈ B ∧ y ∈ B))
    (q : (bipartitePointGraph R B).Walk x y) :
    2 < walkWeight dist q := by
  match q with
  | .nil =>
    exact absurd rfl hxy
  | .cons hadj .nil =>
    exfalso
    rw [bipartitePointGraph_adj] at hadj
    rcases hadj.2 with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
    · rcases hsame with ⟨_, hyR⟩ | ⟨hxB, _⟩
      · exact Finset.disjoint_left.mp hdisj hyR hyB
      · exact Finset.disjoint_left.mp hdisj hxR hxB
    · rcases hsame with ⟨hxR, _⟩ | ⟨_, hyB⟩
      · exact Finset.disjoint_left.mp hdisj hxR hxB
      · exact Finset.disjoint_left.mp hdisj hyR hyB
  | .cons (v := m) h₁ (.cons (v := m') h₂ q') =>
    have hd1 : 1 < dist x m := one_lt_dist_of_bipartite_adj hdist h₁
    have hd2 : 1 < dist m m' := one_lt_dist_of_bipartite_adj hdist h₂
    have hnn : 0 ≤ walkWeight dist q' := walkWeight_nonneg dist (fun _ _ => dist_nonneg) q'
    simp only [walkWeight_cons]
    linarith

/-- Any walk in `bipartitePointGraph (steinerLBRed ε m) (steinerLBBlue ε m)` between distinct
vertices of the same color has total Euclidean weight strictly greater than `2`. -/
theorem two_lt_walkWeight_steinerLB_same_color {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hsame : (x ∈ steinerLBRed ε m ∧ y ∈ steinerLBRed ε m) ∨
      (x ∈ steinerLBBlue ε m ∧ y ∈ steinerLBBlue ε m))
    (q : (bipartitePointGraph (steinerLBRed ε m) (steinerLBBlue ε m)).Walk x y) :
    2 < walkWeight dist q :=
  two_lt_walkWeight_of_same_color (disjoint_steinerLB hε hm)
    (fun _ hr _ hb => one_lt_dist_steinerLB hε hm hr hb) hxy hsame q

end PointConfiguration

section WalkSplitting

private def walkFirstEdge? {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Option (Sym2 V)
  | _, _, .nil => none
  | u, _, .cons (v := m) _ _ => some s(u, m)

private def walkLastEdge? {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → Option (Sym2 V)
  | _, _, .nil => none
  | u, v, .cons _ .nil => some s(u, v)
  | _, _, .cons _ (.cons h q) => walkLastEdge? (.cons h q)

private theorem start_mem_of_walkFirstEdge? {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : walkFirstEdge? w = some e) : u ∈ e := by
  cases w with
  | nil => simp [walkFirstEdge?] at he
  | cons _ _ =>
    simp only [walkFirstEdge?, Option.some.injEq] at he
    subst he
    simp

private theorem end_mem_of_walkLastEdge? {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : walkLastEdge? w = some e) : v ∈ e := by
  induction w with
  | nil => simp [walkLastEdge?] at he
  | cons _ q ih =>
    cases q with
    | nil =>
      simp only [walkLastEdge?, Option.some.injEq] at he
      subst he
      simp
    | cons _ _ => exact ih he

private theorem exists_shared_vertex_of_edge_cover {V : Type*} {G : SimpleGraph V}
    {Q₁ Q₂ : Sym2 V → Prop} {u v : V} (w : G.Walk u v) (hw : ¬ w.Nil)
    (hcov : ∀ e ∈ w.edges, Q₁ e ∨ Q₂ e)
    (hhead : ∀ e, walkFirstEdge? w = some e → ¬ Q₂ e)
    (hlast : ∀ e, walkLastEdge? w = some e → ¬ Q₁ e) :
    ∃ x ∈ w.support, ∃ e₁ ∈ w.edges, ∃ e₂ ∈ w.edges,
      x ∈ e₁ ∧ x ∈ e₂ ∧ Q₁ e₁ ∧ Q₂ e₂ := by
  induction w with
  | nil => exact absurd .nil hw
  | @cons u m v hadj q ih =>
    have hq1 : Q₁ s(u, m) := by
      have hmem : s(u, m) ∈ (SimpleGraph.Walk.cons hadj q).edges := by simp
      have hnot : ¬ Q₂ s(u, m) := hhead s(u, m) rfl
      exact (hcov s(u, m) hmem).resolve_right hnot
    cases q with
    | nil =>
      exact absurd hq1 (hlast s(u, m) rfl)
    | @cons _ m' _ hadj' q' =>
      by_cases hm' : Q₂ s(m, m')
      · refine ⟨m, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
          s(u, m), List.mem_cons_self, s(m, m'), List.mem_cons_of_mem _ List.mem_cons_self,
          by simp, by simp, hq1, hm'⟩
      · have hcov' : ∀ e ∈ (SimpleGraph.Walk.cons hadj' q').edges, Q₁ e ∨ Q₂ e :=
          fun e he => hcov e (List.mem_cons_of_mem _ he)
        have hhead' : ∀ e, walkFirstEdge? (SimpleGraph.Walk.cons hadj' q') = some e → ¬ Q₂ e := by
          intro e he
          simp only [walkFirstEdge?, Option.some.injEq] at he
          subst he
          exact hm'
        have hlast' : ∀ e, walkLastEdge? (SimpleGraph.Walk.cons hadj' q') = some e → ¬ Q₁ e :=
          hlast
        obtain ⟨x, hx, e₁, he₁, e₂, he₂, hxe₁, hxe₂, hQ₁, hQ₂⟩ :=
          ih SimpleGraph.Walk.not_nil_cons hcov' hhead' hlast'
        exact ⟨x, List.mem_cons_of_mem _ hx, e₁, List.mem_cons_of_mem _ he₁,
          e₂, List.mem_cons_of_mem _ he₂, hxe₁, hxe₂, hQ₁, hQ₂⟩

private theorem disjoint_terminal_walks_disjoint_support {V Vhat : Type*}
    {R B : Finset V} {ι : V ↪ Vhat} {H : SimpleGraph Vhat} {wH : Vhat → Vhat → ℝ}
    (hwsym : ∀ x y, wH x y = wH y x)
    (hR : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ p : H.Walk (ι r₁) (ι r₂), 2 < walkWeight wH p)
    (hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ p : H.Walk (ι b₁) (ι b₂), 2 < walkWeight wH p)
    {r₁ r₂ : V} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hr12 : r₁ ≠ r₂)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb12 : b₁ ≠ b₂)
    {P₁ : H.Walk (ι r₁) (ι b₁)} {P₂ : H.Walk (ι r₂) (ι b₂)}
    (hP₁ : walkWeight wH P₁ < 2) (hP₂ : walkWeight wH P₂ < 2)
    {v : Vhat} (hv₁ : v ∈ P₁.support) (hv₂ : v ∈ P₂.support) : False := by
  classical
  let P₁m := P₁.takeUntil v hv₁
  let P₁p := P₁.dropUntil v hv₁
  let P₂m := P₂.takeUntil v hv₂
  let P₂p := P₂.dropUntil v hv₂
  have h1_sum : walkWeight wH P₁m + walkWeight wH P₁p = walkWeight wH P₁ := by
    rw [← walkWeight_append, SimpleGraph.Walk.take_spec P₁ hv₁]
  have h2_sum : walkWeight wH P₂m + walkWeight wH P₂p = walkWeight wH P₂ := by
    rw [← walkWeight_append, SimpleGraph.Walk.take_spec P₂ hv₂]
  have hR_walk : 2 < walkWeight wH (P₁m.append P₂m.reverse) :=
    hR r₁ hr₁ r₂ hr₂ hr12 (P₁m.append P₂m.reverse)
  have hB_walk : 2 < walkWeight wH (P₁p.reverse.append P₂p) :=
    hB b₁ hb₁ b₂ hb₂ hb12 (P₁p.reverse.append P₂p)
  rw [walkWeight_append, walkWeight_reverse wH hwsym] at hR_walk hB_walk
  linarith

private theorem bipartite_short_walks_edge_bound {V Vhat : Type*}
    {R B : Finset V} (hdisj : Disjoint R B) (ι : V ↪ Vhat)
    {H : SimpleGraph Vhat} [Fintype H.edgeSet] {wH : Vhat → Vhat → ℝ}
    (hw0 : ∀ x y, 0 ≤ wH x y) (hwsym : ∀ x y, wH x y = wH y x)
    (hR : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ p : H.Walk (ι r₁) (ι r₂), 2 < walkWeight wH p)
    (hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ p : H.Walk (ι b₁) (ι b₂), 2 < walkWeight wH p)
    (P : ∀ r ∈ R, ∀ b ∈ B, H.Walk (ι r) (ι b))
    (hP : ∀ r hr b hb, walkWeight wH (P r hr b hb) < 2) :
    R.card * B.card ≤ H.edgeFinset.card := by
  classical
  let inStarR : V → Sym2 Vhat → Prop := fun r e =>
    ∃ b₁, ∃ hb₁ : b₁ ∈ B, ∃ b₂, ∃ hb₂ : b₂ ∈ B, ∃ hr : r ∈ R,
      b₁ ≠ b₂ ∧ e ∈ (P r hr b₁ hb₁).edges ∧ e ∈ (P r hr b₂ hb₂).edges
  let inStarB : V → Sym2 Vhat → Prop := fun b e =>
    ∃ r₁, ∃ hr₁ : r₁ ∈ R, ∃ r₂, ∃ hr₂ : r₂ ∈ R, ∃ hb : b ∈ B,
      r₁ ≠ r₂ ∧ e ∈ (P r₁ hr₁ b hb).edges ∧ e ∈ (P r₂ hr₂ b hb).edges
  have hexcl : ∀ r (hr : r ∈ R) b (hb : b ∈ B),
      ∃ e ∈ (P r hr b hb).edges, ¬ inStarR r e ∧ ¬ inStarB b e := by
    intro r hr b hb
    by_contra hnone
    have hcov : ∀ e ∈ (P r hr b hb).edges, inStarR r e ∨ inStarB b e := by
      intro e he
      by_contra hnot
      exact hnone ⟨e, he, not_or.mp hnot⟩
    have hhead : ∀ e, walkFirstEdge? (P r hr b hb) = some e → ¬ inStarB b e := by
      intro e he hstar
      have hre : ι r ∈ e := start_mem_of_walkFirstEdge? (P r hr b hb) he
      obtain ⟨r₁, hr₁, r₂, hr₂, _, hr12, he₁, he₂⟩ := hstar
      have hother : ∃ r', ∃ hr' : r' ∈ R, r' ≠ r ∧ e ∈ (P r' hr' b hb).edges := by
        by_cases h1 : r₁ = r
        · exact ⟨r₂, hr₂, h1 ▸ hr12.symm, he₂⟩
        · exact ⟨r₁, hr₁, h1, he₁⟩
      obtain ⟨r', hr', hr'ne, he'⟩ := hother
      have hsupp : ι r ∈ (P r' hr' b hb).support :=
        SimpleGraph.Walk.mem_support_of_mem_edges he' hre
      let W := (P r' hr' b hb).takeUntil (ι r) hsupp
      have hW_le : walkWeight wH W ≤ walkWeight wH (P r' hr' b hb) := by
        have hspec : walkWeight wH W + walkWeight wH ((P r' hr' b hb).dropUntil (ι r) hsupp) =
            walkWeight wH (P r' hr' b hb) := by
          rw [← walkWeight_append, SimpleGraph.Walk.take_spec]
        linarith [walkWeight_nonneg wH hw0 ((P r' hr' b hb).dropUntil (ι r) hsupp)]
      exact absurd (lt_of_le_of_lt hW_le (hP r' hr' b hb)) (not_lt_of_gt (hR r' hr' r hr hr'ne W))
    have hlast : ∀ e, walkLastEdge? (P r hr b hb) = some e → ¬ inStarR r e := by
      intro e he hstar
      have hbe : ι b ∈ e := end_mem_of_walkLastEdge? (P r hr b hb) he
      obtain ⟨b₁, hb₁, b₂, hb₂, _, hb12, he₁, he₂⟩ := hstar
      have hother : ∃ b', ∃ hb' : b' ∈ B, b' ≠ b ∧ e ∈ (P r hr b' hb').edges := by
        by_cases h1 : b₁ = b
        · exact ⟨b₂, hb₂, h1 ▸ hb12.symm, he₂⟩
        · exact ⟨b₁, hb₁, h1, he₁⟩
      obtain ⟨b', hb', hb'ne, he'⟩ := hother
      have hsupp : ι b ∈ (P r hr b' hb').support :=
        SimpleGraph.Walk.mem_support_of_mem_edges he' hbe
      let W := (P r hr b' hb').dropUntil (ι b) hsupp
      have hW_le : walkWeight wH W ≤ walkWeight wH (P r hr b' hb') := by
        have hspec : walkWeight wH ((P r hr b' hb').takeUntil (ι b) hsupp) + walkWeight wH W =
            walkWeight wH (P r hr b' hb') := by
          rw [← walkWeight_append, SimpleGraph.Walk.take_spec]
        linarith [walkWeight_nonneg wH hw0 ((P r hr b' hb').takeUntil (ι b) hsupp)]
      exact absurd (lt_of_le_of_lt hW_le (hP r hr b' hb'))
        (not_lt_of_gt (hB b hb b' hb' hb'ne.symm W))
    have hne : ι r ≠ ι b := fun h =>
      Finset.disjoint_left.mp hdisj (ι.injective h ▸ hr) hb
    obtain ⟨x, _, e₁, _, e₂, _, hxe₁, hxe₂, hQ₁, hQ₂⟩ :=
      exists_shared_vertex_of_edge_cover (P r hr b hb)
        (SimpleGraph.Walk.not_nil_of_ne hne) hcov hhead hlast
    obtain ⟨b₁, hb₁, b₂, hb₂, _, hb12, he₁a, he₁b⟩ := hQ₁
    obtain ⟨r₁, hr₁, r₂, hr₂, _, hr12, he₂a, he₂b⟩ := hQ₂
    have hb_other : ∃ b', ∃ hb' : b' ∈ B, b ≠ b' ∧ e₁ ∈ (P r hr b' hb').edges := by
      by_cases h1 : b = b₁
      · exact ⟨b₂, hb₂, h1.symm ▸ hb12, he₁b⟩
      · exact ⟨b₁, hb₁, h1, he₁a⟩
    have hr_other : ∃ r', ∃ hr' : r' ∈ R, r ≠ r' ∧ e₂ ∈ (P r' hr' b hb).edges := by
      by_cases h1 : r = r₁
      · exact ⟨r₂, hr₂, h1.symm ▸ hr12, he₂b⟩
      · exact ⟨r₁, hr₁, h1, he₂a⟩
    obtain ⟨b', hb', hbb', he₁'⟩ := hb_other
    obtain ⟨r', hr', hrr', he₂'⟩ := hr_other
    exact disjoint_terminal_walks_disjoint_support hwsym hR hB hr hr' hrr' hb' hb hbb'.symm
      (hP r hr b' hb') (hP r' hr' b hb)
      (SimpleGraph.Walk.mem_support_of_mem_edges he₁' hxe₁)
      (SimpleGraph.Walk.mem_support_of_mem_edges he₂' hxe₂)
  let f : {x // x ∈ R} × {y // y ∈ B} → Sym2 Vhat :=
    fun p => Classical.choose (hexcl p.1.1 p.1.2 p.2.1 p.2.2)
  have hf_mem : ∀ p, f p ∈ H.edgeFinset := by
    intro p
    rw [SimpleGraph.mem_edgeFinset]
    exact SimpleGraph.Walk.edges_subset_edgeSet _
      (Classical.choose_spec (hexcl p.1.1 p.1.2 p.2.1 p.2.2)).1
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨b₂, hb₂⟩⟩ hfeq
    have hsp₁ := Classical.choose_spec (hexcl r₁ hr₁ b₁ hb₁)
    have hsp₂ := Classical.choose_spec (hexcl r₂ hr₂ b₂ hb₂)
    change f (⟨r₁, hr₁⟩, ⟨b₁, hb₁⟩) = f (⟨r₂, hr₂⟩, ⟨b₂, hb₂⟩) at hfeq
    have hmem₂ : f (⟨r₁, hr₁⟩, ⟨b₁, hb₁⟩) ∈ (P r₂ hr₂ b₂ hb₂).edges := by
      rw [hfeq]; exact hsp₂.1
    by_cases hr12 : r₁ = r₂
    · subst hr12
      by_cases hb12 : b₁ = b₂
      · subst hb12
        rfl
      · exfalso
        exact hsp₁.2.1 ⟨b₁, hb₁, b₂, hb₂, hr₁, hb12, hsp₁.1, hmem₂⟩
    · by_cases hb12 : b₁ = b₂
      · subst hb12
        exfalso
        exact hsp₁.2.2 ⟨r₁, hr₁, r₂, hr₂, hb₁, hr12, hsp₁.1, hmem₂⟩
      · exfalso
        let e := f (⟨r₁, hr₁⟩, ⟨b₁, hb₁⟩)
        have he_mem : e.out.1 ∈ e := Sym2.out_fst_mem e
        have hs₁ : e.out.1 ∈ (P r₁ hr₁ b₁ hb₁).support :=
          SimpleGraph.Walk.mem_support_of_mem_edges hsp₁.1 he_mem
        have hs₂ : e.out.1 ∈ (P r₂ hr₂ b₂ hb₂).support :=
          SimpleGraph.Walk.mem_support_of_mem_edges hmem₂ he_mem
        exact disjoint_terminal_walks_disjoint_support hwsym hR hB hr₁ hr₂ hr12 hb₁ hb₂ hb12
          (hP r₁ hr₁ b₁ hb₁) (hP r₂ hr₂ b₂ hb₂) hs₁ hs₂
  calc
    R.card * B.card = (R.attach ×ˢ B.attach).card := by
      rw [Finset.card_product, Finset.card_attach, Finset.card_attach]
    _ ≤ H.edgeFinset.card :=
      Finset.card_le_card_of_injOn f (fun p _ => hf_mem p) (hf_inj.injOn)

end WalkSplitting

section LowerBoundTheorem

/-- Quadratic edge lower bound for Steiner `(2 - ε)`-spanners of complete bipartite graphs on
bichromatic planar point sets: there exists `c > 0` (`c = 1 / 4`) such that for every
`0 < ε < 1 / 9` and every even `n ≥ 2`, there exist disjoint point sets `R, B ⊆ ℝ²` with
`|R ∪ B| = n` whose Steiner `(2 - ε)`-spanners all have at least `c * n ^ 2` edges. -/
theorem exists_steiner_two_sub_eps_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 9 → ∀ {n : ℕ}, Even n → 2 ≤ n →
        ∃ R B : Finset (EuclideanSpace ℝ (Fin 2)),
          Disjoint R B ∧ (R ∪ B).card = n ∧
          ∀ {Vhat : Type*} (H : SimpleGraph Vhat) [Fintype H.edgeSet]
            (wH : Vhat → Vhat → ℝ) (ι : EuclideanSpace ℝ (Fin 2) ↪ Vhat),
            IsSteinerSpanner (bipartitePointGraph R B) dist
                ((R : Set (EuclideanSpace ℝ (Fin 2))) ∪
                  (B : Set (EuclideanSpace ℝ (Fin 2)))) H wH ι (2 - ε) →
              c * (n : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun {ε} hε0 hε1 {n} hn_even hn_ge => ?_⟩
  obtain ⟨m, rfl⟩ := hn_even
  have hm : 1 ≤ m := by omega
  let R := steinerLBRed ε m
  let B := steinerLBBlue ε m
  have hdisj : Disjoint R B := disjoint_steinerLB hε0 hm
  have hcard : (R ∪ B).card = m + m := by
    rw [card_steinerLB_union hε0 hm]
    omega
  refine ⟨R, B, hdisj, hcard, fun {Vhat} H _ wH ι hsp => ?_⟩
  have hR_walk : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ p : H.Walk (ι r₁) (ι r₂), 2 < walkWeight wH p := by
    intro r₁ hr₁ r₂ hr₂ hr12 p
    obtain ⟨q, hq⟩ := hsp.2.2.1 (Set.mem_union_left _ hr₁) (Set.mem_union_left _ hr₂) p
    exact lt_of_lt_of_le (two_lt_walkWeight_steinerLB_same_color hε0 hm hr12 (Or.inl ⟨hr₁, hr₂⟩) q)
      hq
  have hB_walk : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ p : H.Walk (ι b₁) (ι b₂), 2 < walkWeight wH p := by
    intro b₁ hb₁ b₂ hb₂ hb12 p
    obtain ⟨q, hq⟩ := hsp.2.2.1 (Set.mem_union_right _ hb₁) (Set.mem_union_right _ hb₂) p
    exact lt_of_lt_of_le (two_lt_walkWeight_steinerLB_same_color hε0 hm hb12 (Or.inr ⟨hb₁, hb₂⟩) q)
      hq
  have hex_short : ∀ r ∈ R, ∀ b ∈ B, ∃ p : H.Walk (ι r) (ι b), walkWeight wH p < 2 := by
    intro r hr b hb
    have hne : r ≠ b := fun h => Finset.disjoint_left.mp hdisj (h ▸ hr) hb
    have hadj : (bipartitePointGraph R B).Adj r b :=
      (bipartitePointGraph_adj R B r b).mpr ⟨hne, Or.inl ⟨hr, hb⟩⟩
    obtain ⟨p, hp⟩ := hsp.2.2.2 (Set.mem_union_left _ hr) (Set.mem_union_right _ hb) hadj.toWalk
    have hq_wt : walkWeight dist hadj.toWalk = dist r b := by
      rw [SimpleGraph.Adj.toWalk, walkWeight_cons, walkWeight_nil, add_zero]
    rw [hq_wt] at hp
    have hdist_lt : dist r b < 1 + ε / 4 := dist_steinerLB_lt hε0 hm hr hb
    have h2e : 0 < 2 - ε := by linarith
    have hprod_lt : (2 - ε) * dist r b < (2 - ε) * (1 + ε / 4) :=
      mul_lt_mul_of_pos_left hdist_lt h2e
    have hbound : (2 - ε) * (1 + ε / 4) < 2 := by nlinarith [sq_pos_of_pos hε0]
    exact ⟨p, lt_of_le_of_lt hp (lt_trans hprod_lt hbound)⟩
  let P : ∀ r ∈ R, ∀ b ∈ B, H.Walk (ι r) (ι b) := fun r hr b hb =>
    Classical.choose (hex_short r hr b hb)
  have hP : ∀ r hr b hb, walkWeight wH (P r hr b hb) < 2 := fun r hr b hb =>
    Classical.choose_spec (hex_short r hr b hb)
  have hcard_le : R.card * B.card ≤ H.edgeFinset.card :=
    bipartite_short_walks_edge_bound hdisj ι hsp.1 hsp.2.1 hR_walk hB_walk P hP
  rw [card_steinerLBRed hε0 hm, card_steinerLBBlue hε0 hm] at hcard_le
  have hcard_real : ((m : ℝ) * (m : ℝ)) ≤ (H.edgeFinset.card : ℝ) := by
    exact_mod_cast hcard_le
  have heq : (1 / 4 : ℝ) * (((m + m : ℕ) : ℝ) ^ 2) = (m : ℝ) * (m : ℝ) := by
    push_cast
    ring
  linarith

end LowerBoundTheorem

end Papers.arxiv_2607_10062

end
