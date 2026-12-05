module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "On degeneration of
   tetrahedra under longest-edge n-section refinement", arXiv:2609.29153,
   https://arxiv.org/abs/2609.29153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29153.Refinement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Diameter Decay and Scale-Dependent Degeneration Bounds

Formalizes the uniform diameter contraction bound for arbitrary longest-edge `n`-section trees,
vanishing discretization parameter for the classical LE `n`-section algorithm, and the
scale-dependent lower bounds on descendant volume and inradius-to-diameter ratio under standard
Lean axioms.

## Main declarations

- `gamma`, `inv_lt_gamma`, `gamma_pos`, `gamma_lt_one`
- `edgeNSectionChild_edgeLength_le`, `isLEChild_maxEdgeLength_le`, `longEdges`,
  `isLEChild_longEdges_card_lt`
- `IsLEDescendantIn`, `isLEDescendantIn_six_maxEdgeLength`,
  `isLEDescendantIn_maxEdgeLength_le_pow`, `exists_ancestor_of_isClassicalLESequence`,
  `hasVanishingMeshSize_classicalLESequence`, `tendsto_maxEdgeLength_zero_of_isLEDescendantSeq`
- `beta`, `three_lt_beta`, `isLEDescendantIn_volume_ge`,
  `isLEDescendantIn_inradius_div_maxEdgeLength_ge`, `exists_uniform_scale_inradius_bound`

## Source correspondence

- `LE-n-Section-Tets-ARXIV.tex` (`arXiv:2609.29153`):
  - Section 7: uniform diameter decay and
    vanishing mesh size for the classical LE `n`-section algorithm
  - Section 8:
    scale-dependent volume and inradius bounds and finite-mesh minimum-constant corollary

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29153

open Filter Topology
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### 1. Diameter Contraction Factor -/

/-- Diameter contraction factor `γ_n = √(1 - (n - 1) / n²)` for longest-edge `n`-section. -/
@[expose] noncomputable def gamma (n : ℕ) : ℝ :=
  Real.sqrt (1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2)

/-- Definitional expansion of `gamma`. -/
theorem gamma_def (n : ℕ) :
    gamma n = Real.sqrt (1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) := rfl

theorem gamma_sq {n : ℕ} (hn : 2 ≤ n) :
    gamma n ^ 2 = 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ 1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hn_pos)]
    nlinarith
  rw [gamma_def, Real.sq_sqrt hnonneg]

theorem inv_lt_gamma {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / n < gamma n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gamma_def]
  refine Real.lt_sqrt_of_sq_lt ?_
  have hdiff :
      (1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) - ((1 : ℝ) / n) ^ 2 = 1 - 1 / (n : ℝ) := by
    field_simp [hn0]
    ring
  have h1n : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_ge
  linarith

theorem gamma_pos {n : ℕ} (hn : 2 ≤ n) : 0 < gamma n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (one_div_pos.mpr hn_pos).trans (inv_lt_gamma hn)

theorem gamma_lt_one {n : ℕ} (hn : 2 ≤ n) : gamma n < 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [gamma_def, Real.sqrt_lt' one_pos, one_pow]
  have hsub_pos : 0 < ((n : ℝ) - 1) / (n : ℝ) ^ 2 :=
    div_pos (by linarith) (sq_pos_of_pos hn_pos)
  linarith

/-! ### 2. Single-Step Edge Length Bound and Long-Edge Counting -/

private lemma dist_subdivPoint_le (S : Tet) {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) {u v w : Vec3} (huv : dist u v = S.maxEdgeLength)
    (huw : dist u w ≤ S.maxEdgeLength) (hvw : dist v w ≤ S.maxEdgeLength) :
    dist (subdivPoint u v n j) w ≤ gamma n * S.maxEdgeLength := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j + 1 ≤ n)
  let t : ℝ := (j : ℝ) / n
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) hn_pos.le
  have ht1 : t ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
  have hquad : ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ t * (1 - t) := by
    have hdiff : t * (1 - t) - ((n : ℝ) - 1) / (n : ℝ) ^ 2 =
        ((j : ℝ) - 1) * ((n : ℝ) - 1 - j) / (n : ℝ) ^ 2 := by
      dsimp [t]; field_simp [hn0]; ring
    have hnn : 0 ≤ ((j : ℝ) - 1) * ((n : ℝ) - 1 - j) / (n : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith
  have huw_sq : dist u w ^ 2 ≤ S.maxEdgeLength ^ 2 := pow_le_pow_left₀ dist_nonneg huw 2
  have hvw_sq : dist v w ^ 2 ≤ S.maxEdgeLength ^ 2 := pow_le_pow_left₀ dist_nonneg hvw 2
  have hstew : dist (subdivPoint u v n j) w ^ 2 =
      (1 - t) * dist u w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist u v ^ 2 := by
    rw [subdivPoint_def]; exact dist_sq_lineMap_right u v w t
  have hsq_le : dist (subdivPoint u v n j) w ^ 2 ≤ (gamma n * S.maxEdgeLength) ^ 2 := by
    calc
      dist (subdivPoint u v n j) w ^ 2
        = (1 - t) * dist u w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist u v ^ 2 := hstew
      _ ≤ (1 - t) * S.maxEdgeLength ^ 2 + t * S.maxEdgeLength ^ 2 -
            t * (1 - t) * S.maxEdgeLength ^ 2 := by
          rw [huv]
          have h1 := mul_le_mul_of_nonneg_left huw_sq (sub_nonneg.mpr ht1)
          have h2 := mul_le_mul_of_nonneg_left hvw_sq ht0
          linarith
      _ = (1 - t * (1 - t)) * S.maxEdgeLength ^ 2 := by ring
      _ ≤ (1 - ((n : ℝ) - 1) / (n : ℝ) ^ 2) * S.maxEdgeLength ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (gamma n * S.maxEdgeLength) ^ 2 := by rw [mul_pow, gamma_sq hn]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (gamma_pos hn).le S.maxEdgeLength_nonneg)).mp hsq_le

private lemma edge_opposite_mem_and_ne (S : Tet) {u v x w : Vec3}
    (hx : x ∈ Set.range S.points) (hw : w ∈ Set.range S.points)
    (hxw : x ≠ w) (hwu : w ≠ u) (hwv : w ≠ v) :
    s(x, w) ∈ tetEdges S ∧ s(x, w) ≠ s(u, v) := by
  obtain ⟨ix, rfl⟩ := hx
  obtain ⟨iw, rfl⟩ := hw
  refine ⟨mem_tetEdges_of_ne (fun h ↦ hxw (by rw [h])), fun heq ↦ ?_⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hwv h2
  · exact hwu h2

private lemma range_mem_of_mem_tetEdges {S : Tet} {u v : Vec3} (huv : s(u, v) ∈ tetEdges S) :
    u ∈ Set.range S.points ∧ v ∈ Set.range S.points := by
  obtain ⟨i, j, _, heq⟩ := mem_tetEdges_iff.mp huv
  rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩

private lemma otherVertices_mem_range {S : Tet} {u v : Vec3} (huv : s(u, v) ∈ tetEdges S) :
    otherVertex0 S huv ∈ Set.range S.points ∧ otherVertex1 S huv ∈ Set.range S.points := by
  obtain ⟨a, b, hab, heq⟩ := mem_tetEdges_iff.mp huv
  have huv_pair : (S.points a = u ∧ S.points b = v) ∨ (S.points a = v ∧ S.points b = u) :=
    Sym2.eq_iff.mp heq.symm
  have hfind : ∃ i j : Fin 4, i < j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  obtain ⟨i, j, hij, hia, hib, hja, hjb⟩ := hfind
  have hne : ∀ {x y : Fin 4}, x ≠ y → S.points x ≠ S.points y :=
    fun h ↦ S.independent.injective.ne h
  have hpts : S.points i ≠ u ∧ S.points i ≠ v ∧ S.points j ≠ u ∧ S.points j ≠ v := by
    rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne hia, hne hib, hne hja, hne hjb⟩
    · exact ⟨hne hib, hne hia, hne hjb, hne hja⟩
  obtain ⟨h0, h1⟩ := otherVertices_eq_of_lt huv hij hpts.1 hpts.2.1 hpts.2.2.1 hpts.2.2.2
  exact ⟨⟨i, h0.symm⟩, ⟨j, h1.symm⟩⟩

private lemma edge_subdiv_left_le (S : Tet) {n : ℕ} (hn : 2 ≤ n) (u v w : Vec3)
    (hu : u ∈ Set.range S.points) (hv : v ∈ Set.range S.points) (hw : w ∈ Set.range S.points)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv_len : dist u v = S.maxEdgeLength) (r : Fin n) :
    edgeLength s(subdivPoint u v n r.val, w) ≤ gamma n * S.maxEdgeLength ∨
      (s(subdivPoint u v n r.val, w) ∈ tetEdges S ∧ s(subdivPoint u v n r.val, w) ≠ s(u, v)) := by
  obtain ⟨iu, rfl⟩ := hu; obtain ⟨iv, rfl⟩ := hv; obtain ⟨iw, rfl⟩ := hw
  by_cases hr0 : r.val = 0
  · right; rw [hr0, subdivPoint_zero]
    exact edge_opposite_mem_and_ne S ⟨iu, rfl⟩ ⟨iw, rfl⟩ hwu.symm hwu hwv
  · left; rw [edgeLength_mk]
    exact dist_subdivPoint_le S hn (by omega) (by omega) huv_len
      (S.dist_points_le_maxEdgeLength iu iw) (S.dist_points_le_maxEdgeLength iv iw)

private lemma edge_subdiv_right_le (S : Tet) {n : ℕ} (hn : 2 ≤ n) (u v w : Vec3)
    (hu : u ∈ Set.range S.points) (hv : v ∈ Set.range S.points) (hw : w ∈ Set.range S.points)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv_len : dist u v = S.maxEdgeLength) (r : Fin n) :
    edgeLength s(subdivPoint u v n (r.val + 1), w) ≤ gamma n * S.maxEdgeLength ∨
      (s(subdivPoint u v n (r.val + 1), w) ∈ tetEdges S ∧
        s(subdivPoint u v n (r.val + 1), w) ≠ s(u, v)) := by
  obtain ⟨iu, rfl⟩ := hu; obtain ⟨iv, rfl⟩ := hv; obtain ⟨iw, rfl⟩ := hw
  by_cases hrn : r.val + 1 = n
  · right; rw [hrn, subdivPoint_self _ _ (by omega)]
    exact edge_opposite_mem_and_ne S ⟨iv, rfl⟩ ⟨iw, rfl⟩ hwv.symm hwu hwv
  · left; rw [edgeLength_mk]
    exact dist_subdivPoint_le S hn (by omega) (by omega) huv_len
      (S.dist_points_le_maxEdgeLength iu iw) (S.dist_points_le_maxEdgeLength iv iw)

/-- Every edge of an `n`-section child of `S` along a longest edge `s(u, v)` either has length
at most `γ_n * h_S` or is inherited from `S` strictly differently from `s(u, v)`. -/
theorem edgeNSectionChild_edgeLength_le (S : Tet) {n : ℕ} (hn : 2 ≤ n) (u v : Vec3)
    (huv : s(u, v) ∈ tetEdges S) (hlong : IsLongestEdge S s(u, v)) (r : Fin n)
    {e : Sym2 Vec3} (he : e ∈ tetEdges (edgeNSectionChild S n hn u v huv r)) :
    edgeLength e ≤ gamma n * S.maxEdgeLength ∨ (e ∈ tetEdges S ∧ e ≠ s(u, v)) := by
  obtain ⟨hu_rng, hv_rng⟩ := range_mem_of_mem_tetEdges huv
  obtain ⟨hc0_rng, hc1_rng⟩ := otherVertices_mem_range huv
  have huv_len : dist u v = S.maxEdgeLength := by simpa [edgeLength_mk] using hlong.2
  rcases edgeNSectionChild_tetEdges_subset S n hn u v huv r e he with
    rfl | rfl | rfl | rfl | rfl | rfl
  · left
    rw [edgeLength_mk, dist_subdivPoint u v (by omega)]
    have hdiff : |((r.val : ℝ) - ((r.val + 1 : ℕ) : ℝ))| = 1 := by push_cast; norm_num
    rw [hdiff, huv_len]
    exact mul_le_mul_of_nonneg_right (inv_lt_gamma hn).le S.maxEdgeLength_nonneg
  · exact edge_subdiv_left_le S hn u v _ hu_rng hv_rng hc0_rng
      (otherVertex0_ne_u S huv) (otherVertex0_ne_v S huv) huv_len r
  · exact edge_subdiv_left_le S hn u v _ hu_rng hv_rng hc1_rng
      (otherVertex1_ne_u S huv) (otherVertex1_ne_v S huv) huv_len r
  · exact edge_subdiv_right_le S hn u v _ hu_rng hv_rng hc0_rng
      (otherVertex0_ne_u S huv) (otherVertex0_ne_v S huv) huv_len r
  · exact edge_subdiv_right_le S hn u v _ hu_rng hv_rng hc1_rng
      (otherVertex1_ne_u S huv) (otherVertex1_ne_v S huv) huv_len r
  · right
    exact edge_opposite_mem_and_ne S hc0_rng hc1_rng (otherVertex0_ne_otherVertex1 S huv)
      (otherVertex1_ne_u S huv) (otherVertex1_ne_v S huv)

theorem isLEChild_maxEdgeLength_le {n : ℕ} {hn : 2 ≤ n} {S T' : Tet}
    (h : IsLEChild n hn S T') : T'.maxEdgeLength ≤ S.maxEdgeLength := by
  rw [← T'.diam_closedSimplex_eq_maxEdgeLength, ← S.diam_closedSimplex_eq_maxEdgeLength]
  exact Metric.diam_mono (isLEChild_closedSimplex_subset h) S.isCompact_closedSimplex.isBounded

/-- Edges of `T` strictly longer than threshold `L`. -/
noncomputable def longEdges (L : ℝ) (T : Tet) : Finset (Sym2 Vec3) :=
  let := Classical.decPred (fun e : Sym2 Vec3 ↦ L < edgeLength e)
  (tetEdges T).filter (fun e ↦ L < edgeLength e)

theorem mem_longEdges_iff {L : ℝ} {T : Tet} {e : Sym2 Vec3} :
    e ∈ longEdges L T ↔ e ∈ tetEdges T ∧ L < edgeLength e := by
  classical
  simp [longEdges]

theorem longEdges_subset_tetEdges (L : ℝ) (T : Tet) :
    longEdges L T ⊆ tetEdges T := fun _ he ↦ (mem_longEdges_iff.mp he).1

theorem card_longEdges_le_six (L : ℝ) (T : Tet) : (longEdges L T).card ≤ 6 :=
  (Finset.card_le_card (longEdges_subset_tetEdges L T)).trans (card_tetEdges_le_six T)

theorem isLEChild_longEdges_card_le_sub_one {n : ℕ} {hn : 2 ≤ n} {S T' : Tet} {M : ℝ}
    (h : IsLEChild n hn S T') (hM : S.maxEdgeLength ≤ M) :
    (longEdges (gamma n * M) T').card ≤ (longEdges (gamma n * M) S).card - 1 := by
  classical
  obtain ⟨u, v, huv, hlong, hmem⟩ := h
  obtain ⟨r, rfl⟩ := mem_edgeNSection_iff.mp hmem
  have hsub :
      longEdges (gamma n * M) (edgeNSectionChild S n hn u v huv r) ⊆
        (longEdges (gamma n * M) S).erase s(u, v) := by
    intro e he
    obtain ⟨he_tet, he_len⟩ := mem_longEdges_iff.mp he
    rcases edgeNSectionChild_edgeLength_le S hn u v huv hlong r he_tet with hle | ⟨heS, hne⟩
    · have hgm : gamma n * S.maxEdgeLength ≤ gamma n * M :=
        mul_le_mul_of_nonneg_left hM (gamma_pos hn).le
      linarith
    · exact Finset.mem_erase.mpr ⟨hne, mem_longEdges_iff.mpr ⟨heS, he_len⟩⟩
  by_cases hne : (longEdges (gamma n * M) S).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨he₀_tet, he₀_len⟩ := mem_longEdges_iff.mp he₀
    have huv_mem : s(u, v) ∈ longEdges (gamma n * M) S := by
      refine mem_longEdges_iff.mpr ⟨huv, ?_⟩
      calc
        gamma n * M < edgeLength e₀ := he₀_len
        _ ≤ S.maxEdgeLength := edgeLength_le_maxEdgeLength he₀_tet
        _ = edgeLength s(u, v) := hlong.2.symm
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem huv_mem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.erase_empty] at hsub
    have hemp : longEdges (gamma n * M) (edgeNSectionChild S n hn u v huv r) = ∅ :=
      Finset.subset_empty.mp hsub
    simp [hemp]

theorem isLEChild_longEdges_card_lt {n : ℕ} {hn : 2 ≤ n} {S T' : Tet} {M : ℝ}
    (h : IsLEChild n hn S T') (hM : S.maxEdgeLength ≤ M)
    (hne : (longEdges (gamma n * M) S).Nonempty) :
    (longEdges (gamma n * M) T').card < (longEdges (gamma n * M) S).card := by
  have hle := isLEChild_longEdges_card_le_sub_one h hM
  have hpos : 0 < (longEdges (gamma n * M) S).card := Finset.Nonempty.card_pos hne
  omega

theorem isLEChild_longEdges_empty {n : ℕ} {hn : 2 ≤ n} {S T' : Tet} {M : ℝ}
    (h : IsLEChild n hn S T') (hM : S.maxEdgeLength ≤ M)
    (hemp : longEdges (gamma n * M) S = ∅) :
    longEdges (gamma n * M) T' = ∅ := by
  have hle := isLEChild_longEdges_card_le_sub_one h hM
  rw [hemp, Finset.card_empty] at hle
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)

/-! ### 3. Depth-k Descendants and Uniform Diameter Decay -/

/-- `T` is a depth-`k` descendant of `T₀` under longest-edge `n`-section. -/
inductive IsLEDescendantIn (n : ℕ) (hn : 2 ≤ n) : ℕ → Tet → Tet → Prop
  | zero (T : Tet) : IsLEDescendantIn n hn 0 T T
  | succ {k : ℕ} {T₀ S T' : Tet} :
      IsLEDescendantIn n hn k T₀ S → IsLEChild n hn S T' → IsLEDescendantIn n hn (k + 1) T₀ T'

theorem isLEDescendantIn_trans {n : ℕ} {hn : 2 ≤ n} {k m : ℕ} {T₀ T₁ T₂ : Tet}
    (h₁ : IsLEDescendantIn n hn k T₀ T₁) (h₂ : IsLEDescendantIn n hn m T₁ T₂) :
    IsLEDescendantIn n hn (k + m) T₀ T₂ := by
  induction h₂ with
  | zero => exact h₁
  | succ _ hchild ih => exact IsLEDescendantIn.succ (ih h₁) hchild

theorem isLEDescendantIn_add {n : ℕ} {hn : 2 ≤ n} {k₁ k₂ : ℕ} {T₀ T₂ : Tet}
    (h : IsLEDescendantIn n hn (k₁ + k₂) T₀ T₂) :
    ∃ T₁ : Tet, IsLEDescendantIn n hn k₁ T₀ T₁ ∧ IsLEDescendantIn n hn k₂ T₁ T₂ := by
  induction k₂ generalizing T₂ with
  | zero => exact ⟨T₂, h, IsLEDescendantIn.zero T₂⟩
  | succ m ih =>
    cases h with
    | succ hprev hchild =>
      obtain ⟨T₁, h₁, h₂⟩ := ih hprev
      exact ⟨T₁, h₁, IsLEDescendantIn.succ h₂ hchild⟩

theorem isLEDescendantIn_maxEdgeLength_le {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) : T.maxEdgeLength ≤ T₀.maxEdgeLength := by
  induction h with
  | zero => exact le_rfl
  | succ _ hchild ih => exact (isLEChild_maxEdgeLength_le hchild).trans ih

theorem isLEDescendantIn_volume {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) : T.volume = T₀.volume / (n : ℝ) ^ k := by
  induction h with
  | zero => simp
  | succ _ hchild ih => rw [isLEChild_volume hchild, ih, div_div, ← pow_succ]

theorem isLEDescendantIn_closedSimplex_subset {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) : T.closedSimplex ⊆ T₀.closedSimplex := by
  induction h with
  | zero => exact Set.Subset.rfl
  | succ _ hchild ih => exact (isLEChild_closedSimplex_subset hchild).trans ih

theorem isLEDescendantIn_of_isLEDescendantSeq {n : ℕ} {hn : 2 ≤ n} {seq : ℕ → Tet}
    (hseq : IsLEDescendantSeq n hn seq) :
    ∀ k : ℕ, IsLEDescendantIn n hn k (seq 0) (seq k)
  | 0 => IsLEDescendantIn.zero (seq 0)
  | k + 1 => IsLEDescendantIn.succ (isLEDescendantIn_of_isLEDescendantSeq hseq k) (hseq k)

private lemma isLEDescendantIn_longEdges_card_le {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) :
    (longEdges (gamma n * T₀.maxEdgeLength) T).card ≤
      (longEdges (gamma n * T₀.maxEdgeLength) T₀).card - k := by
  induction h with
  | zero => simp
  | succ hprev hchild ih =>
    have hle := isLEChild_longEdges_card_le_sub_one hchild
      (isLEDescendantIn_maxEdgeLength_le hprev)
    omega

/-- After six longest-edge `n`-section steps, every edge has length at most `γ_n * h_{T₀}`. -/
theorem isLEDescendantIn_six_maxEdgeLength {n : ℕ} {hn : 2 ≤ n} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn 6 T₀ T) :
    T.maxEdgeLength ≤ gamma n * T₀.maxEdgeLength := by
  have hcard : (longEdges (gamma n * T₀.maxEdgeLength) T).card = 0 := by
    have h1 := isLEDescendantIn_longEdges_card_le h
    have h2 := card_longEdges_le_six (gamma n * T₀.maxEdgeLength) T₀
    omega
  have hemp : longEdges (gamma n * T₀.maxEdgeLength) T = ∅ := Finset.card_eq_zero.mp hcard
  rw [maxEdgeLength_eq_sup'_tetEdges, Finset.sup'_le_iff]
  intro e he
  by_contra hlt
  push Not at hlt
  have hmem : e ∈ longEdges (gamma n * T₀.maxEdgeLength) T := mem_longEdges_iff.mpr ⟨he, hlt⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty e hmem

/-- **Uniform diameter decay**: every depth-`k` descendant `T` of `T₀` satisfies
`h_T ≤ γ_n ^ ⌊k / 6⌋ * h_{T₀}`. -/
theorem isLEDescendantIn_maxEdgeLength_le_pow {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) :
    T.maxEdgeLength ≤ gamma n ^ (k / 6) * T₀.maxEdgeLength := by
  induction k using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases hk : k < 6
    · rw [Nat.div_eq_of_lt hk, pow_zero, one_mul]
      exact isLEDescendantIn_maxEdgeLength_le h
    · have hk6 : 6 ≤ k := by omega
      have hsplit : k = (k - 6) + 6 := (Nat.sub_add_cancel hk6).symm
      rw [hsplit] at h
      obtain ⟨S, h₁, h₂⟩ := isLEDescendantIn_add h
      have h6 : T.maxEdgeLength ≤ gamma n * S.maxEdgeLength :=
        isLEDescendantIn_six_maxEdgeLength h₂
      have hprev : S.maxEdgeLength ≤ gamma n ^ ((k - 6) / 6) * T₀.maxEdgeLength :=
        ih (k - 6) (by omega) h₁
      have hdiv : (k - 6) / 6 + 1 = k / 6 := by omega
      calc
        T.maxEdgeLength ≤ gamma n * S.maxEdgeLength := h6
        _ ≤ gamma n * (gamma n ^ ((k - 6) / 6) * T₀.maxEdgeLength) :=
            mul_le_mul_of_nonneg_left hprev (gamma_pos hn).le
        _ = gamma n ^ ((k - 6) / 6 + 1) * T₀.maxEdgeLength := by
            rw [pow_succ', mul_assoc]
        _ = gamma n ^ (k / 6) * T₀.maxEdgeLength := by rw [hdiv]

theorem exists_parent_isLEChild_of_classicalStep {n : ℕ} {hn : 2 ≤ n} {G G' : Finset Tet}
    (hstep : IsClassicalLERefinementStep n hn G G') {T' : Tet} (hT' : T' ∈ G') :
    ∃ T ∈ G, IsLEChild n hn T T' := by
  classical
  rcases hstep with ⟨choice, hlong, rfl⟩
  rw [Finset.mem_biUnion] at hT'
  rcases hT' with ⟨T, hT, hmem⟩
  have he : s((choice T).1, (choice T).2) ∈ tetEdges T := (hlong T hT).1
  rw [dite_eq_left he] at hmem
  exact ⟨T, hT, (choice T).1, (choice T).2, he, (hlong T hT).2, hmem⟩

theorem isNestedPartitionSeq_classicalLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {G : ℕ → Finset Tet} (hseq : IsClassicalLESequence n hn Ω G) :
    IsNestedPartitionSeq G := by
  intro j T' hT'
  obtain ⟨T, hT, hchild⟩ := exists_parent_isLEChild_of_classicalStep (hseq.2 j) hT'
  exact ⟨T, hT, isLEChild_closedSimplex_subset hchild⟩

theorem exists_ancestor_of_isClassicalLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {G : ℕ → Finset Tet} (hseq : IsClassicalLESequence n hn Ω G) :
    ∀ k : ℕ, ∀ T ∈ G k, ∃ T₀ ∈ G 0, IsLEDescendantIn n hn k T₀ T := by
  intro k
  induction k with
  | zero =>
    intro T hT
    exact ⟨T, hT, IsLEDescendantIn.zero T⟩
  | succ k ih =>
    intro T hT
    obtain ⟨S, hS, hchild⟩ := exists_parent_isLEChild_of_classicalStep (hseq.2 k) hT
    obtain ⟨T₀, hT₀, hdesc⟩ := ih S hS
    exact ⟨T₀, hT₀, IsLEDescendantIn.succ hdesc hchild⟩

private lemma tendsto_gamma_pow_div_six {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ gamma n ^ (k / 6)) atTop (nhds 0) := by
  have hpow : Tendsto (fun q : ℕ ↦ gamma n ^ q) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (gamma_pos hn).le (gamma_lt_one hn)
  have hdiv : Tendsto (fun k : ℕ ↦ k / 6) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨6 * b, fun k hk ↦ ?_⟩
    omega
  exact hpow.comp hdiv

/-- **Vanishing mesh size for classical LE `n`-section**: every sequence generated by the
classical LE `n`-section algorithm has `h(𝒢_k) → 0`. -/
theorem hasVanishingMeshSize_classicalLESequence {n : ℕ} {hn : 2 ≤ n} {Ω : Set Vec3}
    {G : ℕ → Finset Tet} (hseq : IsClassicalLESequence n hn Ω G) :
    HasVanishingMeshSize G := by
  have hbound : ∀ k : ℕ, meshSize (G k) ≤ gamma n ^ (k / 6) * meshSize (G 0) := by
    intro k
    by_cases hne : (G k).Nonempty
    · rw [meshSize_le_iff hne]
      intro T hT
      obtain ⟨T₀, hT₀, hdesc⟩ := exists_ancestor_of_isClassicalLESequence hseq k T hT
      calc
        T.maxEdgeLength ≤ gamma n ^ (k / 6) * T₀.maxEdgeLength :=
            isLEDescendantIn_maxEdgeLength_le_pow hdesc
        _ ≤ gamma n ^ (k / 6) * meshSize (G 0) :=
            mul_le_mul_of_nonneg_left (le_meshSize hT₀) (pow_nonneg (gamma_pos hn).le _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, meshSize_empty]
      exact mul_nonneg (pow_nonneg (gamma_pos hn).le _) (meshSize_nonneg _)
  have htend :
      Tendsto (fun k : ℕ ↦ gamma n ^ (k / 6) * meshSize (G 0)) atTop (nhds 0) := by
    simpa using (tendsto_gamma_pow_div_six hn).mul_const (meshSize (G 0))
  rw [hasVanishingMeshSize_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun k ↦ meshSize_nonneg _) hbound

/-- Every infinite LE `n`-section descendant branch has diameters tending to `0`. -/
theorem tendsto_maxEdgeLength_zero_of_isLEDescendantSeq {n : ℕ} {hn : 2 ≤ n}
    {seq : ℕ → Tet} (hseq : IsLEDescendantSeq n hn seq) :
    Tendsto (fun k ↦ (seq k).maxEdgeLength) atTop (nhds 0) := by
  have htend :
      Tendsto (fun k : ℕ ↦ gamma n ^ (k / 6) * (seq 0).maxEdgeLength) atTop (nhds 0) := by
    simpa using (tendsto_gamma_pow_div_six hn).mul_const (seq 0).maxEdgeLength
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun k ↦ (seq k).maxEdgeLength_nonneg)
    (fun k ↦ isLEDescendantIn_maxEdgeLength_le_pow (isLEDescendantIn_of_isLEDescendantSeq hseq k))

/-! ### 4. Scale-Dependent Volume and Inradius Bounds -/

/-- Scale-dependent degeneration exponent `β_n = 6 log n / (-log γ_n)`. -/
@[expose] noncomputable def beta (n : ℕ) : ℝ :=
  6 * Real.log n / (-Real.log (gamma n))

/-- Definitional expansion of `beta`. -/
theorem beta_def (n : ℕ) : beta n = 6 * Real.log n / (-Real.log (gamma n)) := rfl

private lemma neg_log_gamma_pos_and_lt {n : ℕ} (hn : 2 ≤ n) :
    0 < -Real.log (gamma n) ∧ -Real.log (gamma n) < Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_neg : Real.log (gamma n) < 0 := Real.log_neg (gamma_pos hn) (gamma_lt_one hn)
  have hlt_log : Real.log ((1 : ℝ) / n) < Real.log (gamma n) :=
    Real.log_lt_log (one_div_pos.mpr hn_pos) (inv_lt_gamma hn)
  rw [one_div, Real.log_inv] at hlt_log
  exact ⟨by linarith, by linarith⟩

theorem six_lt_beta {n : ℕ} (hn : 2 ≤ n) : 6 < beta n := by
  obtain ⟨hden_pos, hlt⟩ := neg_log_gamma_pos_and_lt hn
  have h1 : 1 < Real.log n / (-Real.log (gamma n)) := (one_lt_div hden_pos).mpr hlt
  rw [beta_def, mul_div_assoc]
  linarith

theorem three_lt_beta {n : ℕ} (hn : 2 ≤ n) : 3 < beta n :=
  lt_trans (by norm_num) (six_lt_beta hn)

theorem beta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < beta n :=
  lt_trans (by norm_num) (three_lt_beta hn)

/-- **Scale-dependent volume bound**: every depth-`k` descendant `T` of `T₀` satisfies
`|T| ≥ (|T₀| / n⁶) * (h_T / h_{T₀})^{β_n}`. -/
theorem isLEDescendantIn_volume_ge {n : ℕ} {hn : 2 ≤ n} {k : ℕ} {T₀ T : Tet}
    (h : IsLEDescendantIn n hn k T₀ T) :
    T₀.volume / (n : ℝ) ^ 6 * (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n ≤ T.volume := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hT_pos : 0 < T.maxEdgeLength := T.maxEdgeLength_pos
  have hT0_pos : 0 < T₀.maxEdgeLength := T₀.maxEdgeLength_pos
  have hr_pos : 0 < T.maxEdgeLength / T₀.maxEdgeLength := div_pos hT_pos hT0_pos
  have hγ_pos : 0 < gamma n := gamma_pos hn
  have hγ_le_one : gamma n ≤ 1 := (gamma_lt_one hn).le
  have hk_div : (k : ℝ) / 6 - 1 ≤ ((k / 6 : ℕ) : ℝ) := by
    have hnat : k < 6 * (k / 6) + 6 := by omega
    have hreal : (k : ℝ) < 6 * ((k / 6 : ℕ) : ℝ) + 6 := by exact_mod_cast hnat
    linarith
  have hr_le : T.maxEdgeLength / T₀.maxEdgeLength ≤ gamma n ^ ((k : ℝ) / 6 - 1) := by
    calc
      T.maxEdgeLength / T₀.maxEdgeLength
        ≤ gamma n ^ (k / 6) := (div_le_iff₀ hT0_pos).mpr (isLEDescendantIn_maxEdgeLength_le_pow h)
      _ = gamma n ^ ((k / 6 : ℕ) : ℝ) := (Real.rpow_natCast (gamma n) (k / 6)).symm
      _ ≤ gamma n ^ ((k : ℝ) / 6 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_le_one hk_div
  have hpow_le :
      (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n ≤
        (gamma n ^ ((k : ℝ) / 6 - 1)) ^ beta n :=
    Real.rpow_le_rpow hr_pos.le hr_le (beta_pos hn).le
  have hlog_ne : Real.log (gamma n) ≠ 0 := by
    linarith [(neg_log_gamma_pos_and_lt hn).1]
  have hexp_eq : (gamma n ^ ((k : ℝ) / 6 - 1)) ^ beta n = (n : ℝ) ^ 6 / (n : ℝ) ^ k := by
    rw [← Real.rpow_mul hγ_pos.le, Real.rpow_def_of_pos hγ_pos]
    have harg :
        Real.log (gamma n) * (((k : ℝ) / 6 - 1) * beta n) =
          Real.log n * ((6 : ℝ) - (k : ℝ)) := by
      rw [beta_def]
      field_simp [hlog_ne]
      ring
    rw [harg, ← Real.rpow_def_of_pos hn_pos, Real.rpow_sub hn_pos]
    norm_cast
  have hrpow_le : (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n ≤ (n : ℝ) ^ 6 / (n : ℝ) ^ k :=
    hpow_le.trans_eq hexp_eq
  calc
    T₀.volume / (n : ℝ) ^ 6 * (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n
      ≤ T₀.volume / (n : ℝ) ^ 6 * ((n : ℝ) ^ 6 / (n : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hrpow_le (div_nonneg T₀.volume_pos.le (by positivity))
    _ = T₀.volume / (n : ℝ) ^ k := by field_simp [hn0]
    _ = T.volume := (isLEDescendantIn_volume h).symm

/-- **Scale-dependent inradius bound**: every depth-`k` descendant `T` of `T₀` satisfies
`r_T / h_T ≥ (3 |T₀| / (2 n⁶ h_{T₀}³)) * (h_T / h_{T₀})^{β_n - 3}`. -/
theorem isLEDescendantIn_inradius_div_maxEdgeLength_ge {n : ℕ} {hn : 2 ≤ n} {k : ℕ}
    {T₀ T : Tet} (h : IsLEDescendantIn n hn k T₀ T) :
    3 * T₀.volume / (2 * (n : ℝ) ^ 6 * T₀.maxEdgeLength ^ 3) *
        (T.maxEdgeLength / T₀.maxEdgeLength) ^ (beta n - 3) ≤
      T.inradius / T.maxEdgeLength := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hT_pos : 0 < T.maxEdgeLength := T.maxEdgeLength_pos
  have hT0_pos : 0 < T₀.maxEdgeLength := T₀.maxEdgeLength_pos
  have hr_pos : 0 < T.maxEdgeLength / T₀.maxEdgeLength := div_pos hT_pos hT0_pos
  have hvol := isLEDescendantIn_volume_ge h
  have hmul :
      3 * (T₀.volume / (n : ℝ) ^ 6 * (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n) /
          (2 * T.maxEdgeLength ^ 3) ≤
        3 * T.volume / (2 * T.maxEdgeLength ^ 3) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol (by norm_num)) (by positivity)
  have heq :
      3 * T₀.volume / (2 * (n : ℝ) ^ 6 * T₀.maxEdgeLength ^ 3) *
          (T.maxEdgeLength / T₀.maxEdgeLength) ^ (beta n - 3) =
        3 * (T₀.volume / (n : ℝ) ^ 6 * (T.maxEdgeLength / T₀.maxEdgeLength) ^ beta n) /
          (2 * T.maxEdgeLength ^ 3) := by
    rw [Real.rpow_sub hr_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_pow]
    field_simp [hn0, hT_pos.ne', hT0_pos.ne']
  exact heq.trans_le (hmul.trans (inradius_div_maxEdgeLength_ge T))

/-- **Finite-mesh minimum-constant corollary**: for any nonempty finite initial collection `T₀` of
tetrahedra, there exists `c > 0` such that every depth-`k` descendant `T` of any `S ∈ T₀`
satisfies `r_T / h_T ≥ c * h_T^{β_n - 3}`. -/
theorem exists_uniform_scale_inradius_bound {n : ℕ} (hn : 2 ≤ n) {T₀ : Finset Tet}
    (hT₀ : T₀.Nonempty) :
    ∃ c > 0, ∀ k : ℕ, ∀ S ∈ T₀, ∀ T : Tet, IsLEDescendantIn n hn k S T →
      c * T.maxEdgeLength ^ (beta n - 3) ≤ T.inradius / T.maxEdgeLength := by
  let cOf : Tet → ℝ := fun S ↦ 3 * S.volume / (2 * (n : ℝ) ^ 6 * S.maxEdgeLength ^ beta n)
  have hcOf_pos (S : Tet) : 0 < cOf S := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hpow : 0 < S.maxEdgeLength ^ beta n := Real.rpow_pos_of_pos S.maxEdgeLength_pos _
    exact div_pos (mul_pos (by norm_num) S.volume_pos) (by positivity)
  refine ⟨T₀.inf' hT₀ cOf, (Finset.lt_inf'_iff hT₀).mpr fun S _ ↦ hcOf_pos S, ?_⟩
  intro k S hS T hdesc
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hS_pos : 0 < S.maxEdgeLength := S.maxEdgeLength_pos
  have hT_pos : 0 < T.maxEdgeLength := T.maxEdgeLength_pos
  have heq :
      cOf S * T.maxEdgeLength ^ (beta n - 3) =
        3 * S.volume / (2 * (n : ℝ) ^ 6 * S.maxEdgeLength ^ 3) *
          (T.maxEdgeLength / S.maxEdgeLength) ^ (beta n - 3) := by
    rw [Real.div_rpow hT_pos.le hS_pos.le]
    have hsplit :
        S.maxEdgeLength ^ beta n = S.maxEdgeLength ^ 3 * S.maxEdgeLength ^ (beta n - 3) := by
      rw [← Real.rpow_natCast S.maxEdgeLength 3, ← Real.rpow_add hS_pos]
      congr 1; ring
    have hrpow_ne : S.maxEdgeLength ^ (beta n - 3) ≠ 0 := (Real.rpow_pos_of_pos hS_pos _).ne'
    dsimp [cOf]
    rw [hsplit]
    field_simp [hn0, hS_pos.ne', hrpow_ne]
  calc
    T₀.inf' hT₀ cOf * T.maxEdgeLength ^ (beta n - 3)
      ≤ cOf S * T.maxEdgeLength ^ (beta n - 3) :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le cOf hS) (Real.rpow_nonneg hT_pos.le _)
    _ = 3 * S.volume / (2 * (n : ℝ) ^ 6 * S.maxEdgeLength ^ 3) *
          (T.maxEdgeLength / S.maxEdgeLength) ^ (beta n - 3) := heq
    _ ≤ T.inradius / T.maxEdgeLength :=
          isLEDescendantIn_inradius_div_maxEdgeLength_ge hdesc

end Papers.arxiv_2609_29153
