module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.BlowupSegments
public import Papers.arxiv_2607_24738.EdgeCounting
public import Papers.arxiv_2607_24738.OneFatEnd

/-!
# Structural Properties of Two-End Antipath Blow-ups

Complete proof under standard Lean axioms of Lemma 2.3 (, items `(a)`–`(j)`)
and its reverse-digraph duals (`lines 296–298`) from Gao–Lo (`arXiv:2607.24738v1`).

## Main declarations

- `Papers.arxiv_2607_24738.IsLeftSurplus.bounds`,
  `Papers.arxiv_2607_24738.IsRightSurplus.bounds`
- `Papers.arxiv_2607_24738.lem_property_a`: `N^+(V₀) ⊆ blowupMidFinset v`
- `Papers.arxiv_2607_24738.lem_property_b`: no triple cross-arcs for distinct `x, x' ∈ V₀`
- `Papers.arxiv_2607_24738.lem_property_c` (and projections `lem_property_c_bounds`,
  `lem_property_c_card_inNeighbors`, `lem_property_c_existsUnique_inNeighbor`,
  `lem_property_c_adj_next`, `lem_property_c_outNeighbors_subset`, `lem_property_c_not_adj_prev`,
  `lem_property_c_arcCountBetween`): structural characterization of `V₀`-surplus indices
- `Papers.arxiv_2607_24738.lem_property_d`, `Papers.arxiv_2607_24738.lem_property_d_add`:
  preceding-pair saturation for `V₀`-surplus indices
- `Papers.arxiv_2607_24738.lem_property_e`, `Papers.arxiv_2607_24738.lem_property_e_pred`:
  non-adjacency of consecutive `V₀`-surplus indices
- `Papers.arxiv_2607_24738.lem_property_f_arc`: no arc `v_{2j} → v_{2i}` when `i` is
  `V₀`-surplus and `v_{2j+1} ∈ N^+(V₀)` (paper item `(f)`, )
- `Papers.arxiv_2607_24738.lem_property_g_surplus_indep`: independence of `{v_{2i} : i surplus}`
  (paper item `(g)`, )
- `Papers.arxiv_2607_24738.leftSurplusIndices`, `Papers.arxiv_2607_24738.rightSurplusIndices`,
  `Papers.arxiv_2607_24738.lem_property_h_inNeighbors`,
  `Papers.arxiv_2607_24738.lem_property_h_inNeighbors_of_subset`,
  `Papers.arxiv_2607_24738.lem_property_h_inNeighbors_ge_four`:
  external in-neighborhood lower bound `#I + 3` (paper item `(h)`, )
- `Papers.arxiv_2607_24738.lem_property_i_not_adj_right`: no arcs from `v_{2i-2}, v_{2i}` to
  `V_last` (paper item `(i)`, )
- `Papers.arxiv_2607_24738.lem_property_j`: no `v_{2j} ∈ N^+(v_{2i}) ∩ N^+(v_{2i'})` when
  `v_{2j+1} ∈ N^+(V₀)`
- Reverse-digraph duals: `Papers.arxiv_2607_24738.lem_property_a_right`,
  `Papers.arxiv_2607_24738.lem_property_c_right_bounds`,
  `Papers.arxiv_2607_24738.lem_property_c_right_existsUnique_outNeighbor`,
  `Papers.arxiv_2607_24738.lem_property_c_right`,
  `Papers.arxiv_2607_24738.lem_property_h_outNeighbors_right`,
  `Papers.arxiv_2607_24738.lem_property_h_outNeighbors_right_ge_four`,
  `Papers.arxiv_2607_24738.lem_property_i_not_adj_left`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 2, Lemma 2.3 (, lines 256–883) and reverse-digraph duals
    (`lines 296–298`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Section 1: Index Bounds and Modular Splicing Helpers -/

section Helpers

variable {V : Type*}

/-- Extract `1 ≤ i ∧ i + 1 ≤ ℓ` from `IsLeftSurplus D V₀ v i`. -/
theorem IsLeftSurplus.bounds {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V} {v : Fin (2 * ℓ) → V}
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) : 1 ≤ i ∧ i + 1 ≤ ℓ := by
  classical exact (isLeftSurplus_iff.mp hi).1

/-- Extract `1 ≤ i ∧ i + 1 ≤ ℓ` from `IsRightSurplus D v V_last i`. -/
theorem IsRightSurplus.bounds {D : Digraph V} {ℓ : ℕ} {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    {i : ℕ} (hi : IsRightSurplus D v V_last i) : 1 ≤ i ∧ i + 1 ≤ ℓ := by
  classical exact (isRightSurplus_iff.mp hi).1

private lemma exists_ne_of_two_le_card {s : Finset V} (hs : 2 ≤ #s) (a : V) :
    ∃ b ∈ s, b ≠ a := by
  classical
  have hpos : 0 < #(s.erase a) := by
    have := Finset.pred_card_le_card_erase (s := s) (a := a)
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩

private lemma contra_antipath_succ {D : Digraph V} {ℓ : ℕ} {b : Bool} {L : List V}
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hL : D.IsAlternatingList b L)
    (hlen : L.length = 2 * ℓ + 3) : False :=
  hmax.not_containsAntipath_succ
    ((by simp [hlen] : L.length - 1 = 2 * ℓ + 2) ▸ hL.containsAntipath)

private lemma contra_anticycle [Fintype V] {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented)
    (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) {L : List V} (hL : D.IsAlternatingList true L)
    (hlen : L.length = 2 * ℓ + 2) (hclose : D.Adj (L.head hL.ne_nil) (L.getLast hL.ne_nil)) :
    False := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  exact hmax.not_containsAnticycle_two_mul_add_two hD hk hpseudo hlt
    (containsAnticycle_of_isAlternatingList (show 2 ≤ ℓ + 1 by omega) hL hlen hclose)

private lemma mem_blowupMidFinset_of_adj_head_list [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    {v : Fin (2 * ℓ) → V} {L : List V} (hL : D.IsAlternatingList true L)
    (hlen : L.length = 2 * ℓ + 2) {x y w : V}
    (hsub : ∀ z ∈ L, z ∈ blowupMidFinset v ∨ z = x ∨ z = y)
    (hlast : L.getLast hL.ne_nil = y) (hnotx : ¬ D.Adj (L.head hL.ne_nil) x)
    (hadj : D.Adj (L.head hL.ne_nil) w) : w ∈ blowupMidFinset v := by
  have hwL : w ∈ L := by
    by_contra hwn
    exact contra_antipath_succ hmax (hL.cons (b := false) hwn (by simpa using hadj))
      (by simp [hlen])
  rcases hsub w hwL with hmid | rfl | rfl
  · exact hmid
  · exact absurd hadj hnotx
  · exact (contra_anticycle hD hk hpseudo hmax hlt hL hlen (hlast ▸ hadj)).elim

private lemma midSeg_append_rightEnd {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hℓ : 1 ≤ ℓ) {a : ℕ} (ha1 : 1 ≤ a) (ha_odd : a % 2 = 1) (ha_le : a ≤ 2 * ℓ)
    {y : V} (hy : y ∈ V_last) :
    D.IsAlternatingList false (midSeg v a (2 * ℓ) ++ [y]) ∧
      (midSeg v a (2 * ℓ) ++ [y]).length = 2 * ℓ + 2 - a ∧
      (∀ hne, (midSeg v a (2 * ℓ) ++ [y]).head hne = v ⟨a - 1, by omega⟩) ∧
      (∀ z ∈ midSeg v a (2 * ℓ) ++ [y], z ∈ midSeg v a (2 * ℓ) ∨ z = y) := by
  have hseg := hblow.isAlternatingList_midSeg_odd ha_odd ha_le le_rfl
  have hlen : (midSeg v a (2 * ℓ)).length = 2 * ℓ + 1 - a := length_midSeg ha1 le_rfl
  have heven : (midSeg v a (2 * ℓ)).length % 2 = 0 := by rw [hlen]; omega
  have hynot : y ∉ midSeg v a (2 * ℓ) := hblow.notMem_midSeg_of_mem_right hy a (2 * ℓ)
  have harc : D.Adj ((midSeg v a (2 * ℓ)).getLast hseg.ne_nil) y := by
    rw [getLast_midSeg le_rfl]; exact hblow.adj_last_right hℓ hy
  have hres := isAlternatingList_append_singleton_of_even hseg heven hynot (by simpa using harc)
  refine ⟨hres, by rw [List.length_append, hlen, List.length_singleton]; omega, fun _ ↦ ?_,
    fun z hz ↦ by simpa [List.mem_append, List.mem_singleton] using hz⟩
  rw [List.head_append_of_ne_nil hseg.ne_nil, head_midSeg]

private lemma leftEnd_append_midSeg {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hℓ : 1 ≤ ℓ) {b : ℕ} (hb1 : 1 ≤ b) (hb_le : b ≤ 2 * ℓ) {x : V} (hx : x ∈ V₀) :
    D.IsAlternatingList true ([x] ++ midSeg v 1 b) ∧
      ([x] ++ midSeg v 1 b).length = b + 1 ∧
      (∀ hne, ([x] ++ midSeg v 1 b).head hne = x) ∧
      (∀ hne, ([x] ++ midSeg v 1 b).getLast hne = v ⟨b - 1, by omega⟩) ∧
      (∀ z ∈ [x] ++ midSeg v 1 b, z ∈ midSeg v 1 b ∨ z = x) := by
  have hseg := hblow.isAlternatingList_midSeg_odd (a := 1) (b := b) rfl hb1 hb_le
  have hxnot : x ∉ midSeg v 1 b := hblow.notMem_midSeg_of_mem_left hx 1 b
  have harc : D.Adj x ((midSeg v 1 b).head hseg.ne_nil) := by
    rw [head_midSeg]; exact hblow.adj_left_first hℓ hx
  have hres : D.IsAlternatingList true ([x] ++ midSeg v 1 b) :=
    by simpa using hseg.cons (b := true) hxnot (by simpa using harc)
  refine ⟨hres, by simp [length_midSeg le_rfl hb_le], fun _ ↦ rfl, fun _ ↦ ?_,
    fun z hz ↦ by simpa [or_comm] using hz⟩
  rw [List.getLast_append_of_ne_nil _ hseg.ne_nil, getLast_midSeg hb_le]

private lemma rightEnd_append_midSegRev {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hℓ : 1 ≤ ℓ) {a : ℕ} (ha1 : 1 ≤ a) (ha_le : a ≤ 2 * ℓ) {y : V} (hy : y ∈ V_last) :
    D.IsAlternatingList false ([y] ++ midSegRev v (2 * ℓ) a) ∧
      ([y] ++ midSegRev v (2 * ℓ) a).length = 2 * ℓ + 2 - a ∧
      (∀ hne, ([y] ++ midSegRev v (2 * ℓ) a).head hne = y) ∧
      (∀ hne, ([y] ++ midSegRev v (2 * ℓ) a).getLast hne = v ⟨a - 1, by omega⟩) ∧
      (∀ z ∈ [y] ++ midSegRev v (2 * ℓ) a, z ∈ midSegRev v (2 * ℓ) a ∨ z = y) := by
  have hseg := hblow.isAlternatingList_midSegRev_even ha1 ha_le le_rfl (Nat.mul_mod_right 2 ℓ)
  have hynot : y ∉ midSegRev v (2 * ℓ) a := hblow.notMem_midSegRev_of_mem_right hy (2 * ℓ) a
  have harc : D.Adj ((midSegRev v (2 * ℓ) a).head hseg.ne_nil) y := by
    rw [head_midSegRev le_rfl]; exact hblow.adj_last_right hℓ hy
  have hres : D.IsAlternatingList false ([y] ++ midSegRev v (2 * ℓ) a) :=
    by simpa using hseg.cons (b := false) hynot (by simpa using harc)
  refine ⟨hres, by
      rw [List.singleton_append, List.length_cons, length_midSegRev ha1 le_rfl]; omega,
    fun _ ↦ rfl, fun _ ↦ ?_, fun z hz ↦ by simpa [or_comm] using hz⟩
  rw [List.getLast_append_of_ne_nil _ hseg.ne_nil, getLast_midSegRev]

/-- The finite set of `V₀`-surplus indices in `Finset.Icc 1 (ℓ - 1)`. -/
noncomputable def leftSurplusIndices (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V)
    (v : Fin (2 * ℓ) → V) : Finset ℕ := by
  classical exact (Finset.Icc 1 (ℓ - 1)).filter (IsLeftSurplus D V₀ v)

/-- Definitional unfolding of `leftSurplusIndices`. -/
lemma leftSurplusIndices_def (D : Digraph V) {ℓ : ℕ} (V₀ : Finset V) (v : Fin (2 * ℓ) → V) :
    leftSurplusIndices D V₀ v = by
      classical exact (Finset.Icc 1 (ℓ - 1)).filter (IsLeftSurplus D V₀ v) := (rfl)

@[simp, grind =] theorem mem_leftSurplusIndices {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {i : ℕ} :
    i ∈ leftSurplusIndices D V₀ v ↔ 1 ≤ i ∧ i ≤ ℓ - 1 ∧ IsLeftSurplus D V₀ v i := by
  classical
  simp [leftSurplusIndices_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The finite set of `V_last`-surplus indices in `Finset.Icc 1 (ℓ - 1)`. -/
noncomputable def rightSurplusIndices (D : Digraph V) {ℓ : ℕ} (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) : Finset ℕ := by
  classical exact (Finset.Icc 1 (ℓ - 1)).filter (IsRightSurplus D v V_last)

/-- Definitional unfolding of `rightSurplusIndices`. -/
lemma rightSurplusIndices_def (D : Digraph V) {ℓ : ℕ} (v : Fin (2 * ℓ) → V)
    (V_last : Finset V) :
    rightSurplusIndices D v V_last = by
      classical exact (Finset.Icc 1 (ℓ - 1)).filter (IsRightSurplus D v V_last) := (rfl)

@[simp, grind =] theorem mem_rightSurplusIndices {D : Digraph V} {ℓ : ℕ}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} {j : ℕ} :
    j ∈ rightSurplusIndices D v V_last ↔ 1 ≤ j ∧ j ≤ ℓ - 1 ∧ IsRightSurplus D v V_last j := by
  classical
  simp [rightSurplusIndices_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma mem_midSeg_mono {ℓ : ℕ} {v : Fin (2 * ℓ) → V} {a' a b b' : ℕ} {z : V}
    (ha' : 1 ≤ a') (haa : a' ≤ a) (hbb : b ≤ b') (hb' : b' ≤ 2 * ℓ) (hz : z ∈ midSeg v a b) :
    z ∈ midSeg v a' b' := by
  obtain ⟨t, ht, rfl⟩ := (mem_midSeg_iff (by omega) (by omega)).mp hz
  exact (mem_midSeg_iff ha' hb').mpr ⟨t, ⟨by omega, by omega⟩, rfl⟩

private lemma mem_midSegRev_mono {ℓ : ℕ} {v : Fin (2 * ℓ) → V} {a' a b b' : ℕ} {z : V}
    (ha' : 1 ≤ a') (haa : a' ≤ a) (hbb : b ≤ b') (hb' : b' ≤ 2 * ℓ) (hz : z ∈ midSegRev v b a) :
    z ∈ midSeg v a' b' :=
  mem_midSeg_mono ha' haa hbb hb' (mem_midSegRev.mp hz)

private lemma append_midSeg_rightEnd_contra {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V}
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {m : ℕ} (hm : m + 1 ≤ ℓ) {P : List V} (hP : D.IsAlternatingList false P)
    (hP_len : P.length = 2 * m + 2)
    (hP_sub : ∀ z ∈ P, z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀)
    {x : V} (hP_last : P.getLast hP.ne_nil = x) (hx_adj : D.Adj x (v ⟨2 * m, by omega⟩)) :
    False := by
  obtain ⟨y, hy⟩ := hblow.right_nonempty
  obtain ⟨hT, hT_len, hT_head, hT_sub⟩ :=
    midSeg_append_rightEnd hblow hℓ (a := 2 * m + 1) (by omega) (by omega) (by omega) hy
  have hdisj : List.Disjoint P (midSeg v (2 * m + 1) (2 * ℓ) ++ [y]) := by
    intro z hzP hzT
    rcases hT_sub z hzT with hz_seg | rfl
    · rcases hP_sub z hzP with hz_mid | hzV₀
      · exact disjoint_midSeg_midSeg hblow.injective_mid (by omega) hz_mid hz_seg
      · exact hblow.notMem_midSeg_of_mem_left hzV₀ (2 * m + 1) (2 * ℓ) hz_seg
    · rcases hP_sub z hzP with hz_mid | hzV₀
      · exact hblow.notMem_midSeg_of_mem_right hy 1 (2 * m) hz_mid
      · exact Finset.disjoint_left.mp hblow.disjoint_ends hzV₀ hy
  have hfinal := isAlternatingList_append_false_of_even hP hT (by rw [hP_len]; omega) hdisj (by
    rw [hP_last, hT_head]; exact hx_adj)
  exact contra_antipath_succ hmax hfinal (by rw [List.length_append, hP_len, hT_len]; omega)

private lemma midSegRev_leftEnd_midSeg {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {a₁ b₁ a₂ b₂ : ℕ} (ha1 : 1 ≤ a₁) (ha1_odd : a₁ % 2 = 1) (hb1_odd : b₁ % 2 = 1)
    (hab1 : a₁ ≤ b₁) (hb1 : b₁ ≤ 2 * ℓ)
    (ha2 : 1 ≤ a₂) (ha2_odd : a₂ % 2 = 1) (hab2 : a₂ ≤ b₂) (hb2 : b₂ ≤ 2 * ℓ)
    (hdisj_idx : b₁ < a₂ ∨ b₂ < a₁) {x : V} (hx : x ∈ V₀)
    (harc1 : D.Adj x (v ⟨a₁ - 1, by omega⟩)) (harc2 : D.Adj x (v ⟨a₂ - 1, by omega⟩)) :
    D.IsAlternatingList false ((midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂) ∧
      ((midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂).length =
        (b₁ + 1 - a₁) + (b₂ + 1 - a₂) + 1 ∧
      (∀ hne, ((midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂).getLast hne =
        v ⟨b₂ - 1, by omega⟩) ∧
      (∀ z ∈ (midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂,
        z ∈ midSeg v a₁ b₁ ∨ z ∈ midSeg v a₂ b₂ ∨ z = x) := by
  have hS1 := hblow.isAlternatingList_midSegRev_odd ha1 hab1 hb1 hb1_odd
  have hS1_len : (midSegRev v b₁ a₁).length = b₁ + 1 - a₁ := length_midSegRev ha1 hb1
  have hS1_odd : (midSegRev v b₁ a₁).length % 2 = 1 := by rw [hS1_len]; omega
  have hx_not1 : x ∉ midSegRev v b₁ a₁ := hblow.notMem_midSegRev_of_mem_left hx b₁ a₁
  have hP1 := isAlternatingList_append_singleton_of_odd hS1 hS1_odd hx_not1
    (by rw [getLast_midSegRev]; simpa using harc1)
  have hP1_len : (midSegRev v b₁ a₁ ++ [x]).length = b₁ + 2 - a₁ := by
    rw [List.length_append, hS1_len, List.length_singleton]; omega
  have hS2 := hblow.isAlternatingList_midSeg_odd ha2_odd hab2 hb2
  have hS2_len : (midSeg v a₂ b₂).length = b₂ + 1 - a₂ := length_midSeg ha2 hb2
  have hdisj : List.Disjoint (midSegRev v b₁ a₁ ++ [x]) (midSeg v a₂ b₂) := by
    intro z hz1 hz2
    rcases List.mem_append.mp hz1 with h | h
    · exact disjoint_midSegRev_midSeg hblow.injective_mid hdisj_idx h hz2
    · rw [List.mem_singleton.mp h] at hz2
      exact hblow.notMem_midSeg_of_mem_left hx a₂ b₂ hz2
  have hres := isAlternatingList_append_false_of_even hP1 hS2 (by rw [hP1_len]; omega) hdisj
    (by rw [List.getLast_append_singleton, head_midSeg]; exact harc2)
  refine ⟨hres, by rw [List.length_append, hP1_len, hS2_len]; omega, fun _ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSeg hb2]
  · simp only [List.mem_append, List.mem_singleton, mem_midSegRev] at hz; tauto

private lemma cons_midSegRev_even_odd {D : Digraph V} {ℓ : ℕ} {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {a b j : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hb_le : b ≤ ℓ) (hj1 : 1 ≤ j) (hj_le : j ≤ ℓ)
    (hj_out : j ≤ a ∨ b < j)
    (hadj : D.Adj (v ⟨2 * b - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩)) :
    D.IsAlternatingList false ([v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1)) ∧
      ([v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1)).length =
        2 * (b - a) + 1 ∧
      (∀ hne : _ ≠ [],
        ([v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1)).head hne =
          v ⟨2 * j - 1, by omega⟩) ∧
      (∀ hne : _ ≠ [],
        ([v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1)).getLast hne =
          v ⟨2 * a, by omega⟩) ∧
      (∀ z ∈ [v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1),
        z ∈ midSeg v (2 * a + 1) (2 * b) ∨ z = v ⟨2 * j - 1, by omega⟩) := by
  have hS := hblow.isAlternatingList_midSegRev_even (a := 2 * a + 1) (b := 2 * b) (by omega)
    (by omega) (by omega) (Nat.mul_mod_right 2 b)
  have hnot : v ⟨2 * j - 1, by omega⟩ ∉ midSegRev v (2 * b) (2 * a + 1) :=
    notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega)
      (by rcases hj_out with h | h <;> [left; right] <;> omega)
  have hcons := hS.cons (b := false) hnot (by rw [head_midSegRev (by omega)]; simpa using hadj)
  refine ⟨by simpa using hcons, ?_, fun _ ↦ rfl, fun _ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [List.singleton_append, List.length_cons, length_midSegRev (by omega) (by omega)]; omega
  · rw [List.getLast_append_of_ne_nil _ hS.ne_nil, getLast_midSegRev]; congr 1
  · simpa [List.mem_append, List.mem_singleton, mem_midSegRev, or_comm] using hz

end Helpers

/-! ### Section 2: Lemma 2.3 Items (a)–(e) -/

section LemmaPropertyAE

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

/-- Lemma 2.3(a): every out-neighbor of a vertex in `V₀` lies in `blowupMidFinset v`. -/
theorem lem_property_a (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {x : V} (hx : x ∈ V₀) {w : V} (hxw : D.Adj x w) :
    w ∈ blowupMidFinset v := by
  obtain ⟨y, hy⟩ := hblow.right_nonempty
  let L := [x] ++ List.ofFn v ++ [y]
  have hL := hblow.isAlternatingList_of_mem hx hy
  have hlen : L.length = 2 * ℓ + 2 := by simp [L]
  have hsub : ∀ z ∈ L, z ∈ blowupMidFinset v ∨ z = x ∨ z = y := fun z hz ↦ by
    simp only [L, List.mem_append, List.mem_singleton, List.mem_ofFn] at hz
    rcases hz with (rfl | ⟨j, rfl⟩) | rfl
    · exact .inr (.inl rfl)
    · exact .inl (mem_blowupMidFinset.mpr ⟨j, rfl⟩)
    · exact .inr (.inr rfl)
  have hhead : L.head hL.ne_nil = x := rfl
  have hlast : L.getLast hL.ne_nil = y := by
    dsimp only [L]; rw [List.getLast_append_singleton]
  have hnotx : ¬ D.Adj (L.head hL.ne_nil) x := by rw [hhead]; exact hD.isLoopless.not_adj_self x
  exact mem_blowupMidFinset_of_adj_head_list hD hk hpseudo hmax hlt hL hlen hsub hlast hnotx
    (by simpa [hhead] using hxw)

omit [Fintype V] in
private lemma lem_property_b_contra_of_prefix (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ) {x x' : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀)
    (hx_next : D.Adj x (v ⟨2 * i, by omega⟩)) {P₁ : List V} (hP1 : D.IsAlternatingList false P₁)
    (hP1_len : P₁.length = 2 * i + 1) (hx_not : x ∉ P₁)
    (hP1_sub : ∀ z ∈ P₁, z ∈ midSeg v 1 (2 * i) ∨ z = x')
    (harc : D.Adj x (P₁.getLast hP1.ne_nil)) : False := by
  obtain ⟨y, hy⟩ := hblow.right_nonempty
  have hP2 := isAlternatingList_append_singleton_of_odd hP1 (by rw [hP1_len]; omega) hx_not
    (by simpa using harc)
  have hP2_len : (P₁ ++ [x]).length = 2 * i + 2 := by
    rw [List.length_append, hP1_len, List.length_singleton]
  obtain ⟨hT, hT_len, hT_head, hT_sub⟩ :=
    midSeg_append_rightEnd hblow hℓ (a := 2 * i + 1) (by omega) (by omega) (by omega) hy
  have hdisj2T : List.Disjoint (P₁ ++ [x]) (midSeg v (2 * i + 1) (2 * ℓ) ++ [y]) := by
    intro z hz1 hz2
    rcases hT_sub z hz2 with hz_seg | rfl
    · rcases List.mem_append.mp hz1 with hzP | hzx
      · rcases hP1_sub z hzP with hz_mid | rfl
        · exact disjoint_midSeg_midSeg hblow.injective_mid (by omega) hz_mid hz_seg
        · exact hblow.notMem_midSeg_of_mem_left hx' (2 * i + 1) (2 * ℓ) hz_seg
      · rw [List.mem_singleton.mp hzx] at hz_seg
        exact hblow.notMem_midSeg_of_mem_left hx (2 * i + 1) (2 * ℓ) hz_seg
    · rcases List.mem_append.mp hz1 with hzP | hzx
      · rcases hP1_sub z hzP with hz_mid | rfl
        · exact hblow.notMem_midSeg_of_mem_right hy 1 (2 * i) hz_mid
        · exact Finset.disjoint_left.mp hblow.disjoint_ends hx' hy
      · exact Finset.disjoint_left.mp hblow.disjoint_ends (List.mem_singleton.mp hzx ▸ hx) hy
  have hfinal := isAlternatingList_append_false_of_even hP2 hT (by rw [hP2_len]; omega) hdisj2T
    (by rw [List.getLast_append_singleton, hT_head]; exact hx_next)
  exact contra_antipath_succ hmax hfinal (by rw [List.length_append, hP2_len, hT_len]; omega)

omit [Fintype V] in
private lemma lem_property_b_pair_seg_contra (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    {x x' : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hne : x ≠ x')
    (hx_next : D.Adj x (v ⟨2 * i, by omega⟩))
    (hx'_even : D.Adj x' (v ⟨2 * i - 1, by omega⟩))
    {S : List V} (hS : D.IsAlternatingList false S) (hS_len : S.length = 2 * i - 1)
    (hv_not : v ⟨2 * i - 1, by omega⟩ ∉ S) (hx'_not : x' ∉ S) (hx_not : x ∉ S)
    (hS_sub : ∀ z ∈ S, z ∈ midSeg v 1 (2 * i - 1))
    (harc_head : D.Adj x' (S.head hS.ne_nil)) (harc_last : D.Adj x (S.getLast hS.ne_nil)) :
    False := by
  have hv2i_ne_x' : v ⟨2 * i - 1, by omega⟩ ≠ x' :=
    fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx')
  have hP0 := isAlternatingList_pair (b := false) hv2i_ne_x' hx'_even
  have hdisj : List.Disjoint [v ⟨2 * i - 1, by omega⟩, x'] S := fun z hz1 hz2 ↦ by
    rcases by simpa using hz1 with rfl | rfl
    · exact hv_not hz2
    · exact hx'_not hz2
  have hP1 := isAlternatingList_append_false_of_even hP0 hS (by simp) hdisj
    (by simpa using harc_head)
  have hP1_len : ([v ⟨2 * i - 1, by omega⟩, x'] ++ S).length = 2 * i + 1 := by
    rw [List.length_append, hS_len]; simp; omega
  have hx_notP : x ∉ [v ⟨2 * i - 1, by omega⟩, x'] ++ S := by
    rw [List.mem_append, List.mem_cons, List.mem_singleton]
    rintro ((h | rfl) | h)
    · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx)
    · exact hne rfl
    · exact hx_not h
  have hP1_sub : ∀ z ∈ [v ⟨2 * i - 1, by omega⟩, x'] ++ S, z ∈ midSeg v 1 (2 * i) ∨ z = x' := by
    intro z hz
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
    rcases hz with (rfl | rfl) | h
    · exact .inl ((mem_midSeg_iff (by omega) (by omega)).mpr ⟨2 * i, ⟨by omega, le_rfl⟩, rfl⟩)
    · exact .inr rfl
    · exact .inl (mem_midSeg_mono (by omega) le_rfl (by omega) (by omega) (hS_sub z h))
  exact lem_property_b_contra_of_prefix hmax hblow hℓ hi1 hiℓ hx hx' hx_next hP1 hP1_len hx_notP
    hP1_sub (by rw [List.getLast_append_of_ne_nil _ hS.ne_nil]; exact harc_last)

omit [Fintype V] in
private lemma lem_property_b_case2 (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    {x x' : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hne : x ≠ x')
    (hx_next : D.Adj x (v ⟨2 * i, by omega⟩))
    (hx'_even : D.Adj x' (v ⟨2 * i - 1, by omega⟩))
    (hx_even : D.Adj x (v ⟨2 * i - 1, by omega⟩)) : False := by
  have hS1 := hblow.isAlternatingList_midSegRev_odd (a := 1) (b := 2 * i - 1) (by omega)
    (by omega) (by omega) (by omega)
  have hS1_len : (midSegRev v (2 * i - 1) 1).length = 2 * i - 1 :=
    length_midSegRev (by omega) (by omega)
  have hx'_ne_v : x' ≠ v ⟨2 * i - 1, by omega⟩ :=
    fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx')
  have hpair := isAlternatingList_pair (b := true) hx'_ne_v hx'_even
  have hdisj : List.Disjoint (midSegRev v (2 * i - 1) 1) [x', v ⟨2 * i - 1, by omega⟩] := by
    intro z hz1 hz2
    rcases by simpa using hz2 with rfl | rfl
    · exact hblow.notMem_midSegRev_of_mem_left hx' (2 * i - 1) 1 hz1
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega)
        (.inr (by omega)) hz1
  have hP1 := isAlternatingList_append_false_of_odd hS1 hpair (by rw [hS1_len]; omega) hdisj
    (by rw [getLast_midSegRev]; exact hblow.adj_left_first hℓ hx')
  have hP1_len : (midSegRev v (2 * i - 1) 1 ++ [x', v ⟨2 * i - 1, by omega⟩]).length =
      2 * i + 1 := by
    rw [List.length_append, hS1_len]; simp; omega
  have hx_not : x ∉ midSegRev v (2 * i - 1) 1 ++ [x', v ⟨2 * i - 1, by omega⟩] := fun hz ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h
    · exact hblow.notMem_midSegRev_of_mem_left hx (2 * i - 1) 1 h
    · exact hne h
    · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx)
  have hP1_sub : ∀ z ∈ midSegRev v (2 * i - 1) 1 ++ [x', v ⟨2 * i - 1, by omega⟩],
      z ∈ midSeg v 1 (2 * i) ∨ z = x' := fun z hz ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | rfl | rfl
    · exact .inl (mem_midSegRev_mono (by omega) le_rfl (by omega) (by omega) h)
    · exact .inr rfl
    · exact .inl ((mem_midSeg_iff (by omega) (by omega)).mpr ⟨2 * i, ⟨by omega, le_rfl⟩, rfl⟩)
  exact lem_property_b_contra_of_prefix hmax hblow hℓ hi1 hiℓ hx hx' hx_next hP1 hP1_len hx_not
    hP1_sub (by rw [List.getLast_append_of_ne_nil _ hpair.ne_nil]; exact hx_even)

/-- Lemma 2.3(b): if `x → v_{2i+1}` and `x' → v_{2i}` for distinct `x, x' ∈ V₀`, then none of
`x → v_{2i-1}`, `x → v_{2i}`, `x' → v_{2i-1}` occur. -/
theorem lem_property_b (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i + 1 ≤ ℓ)
    {x x' : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hne : x ≠ x')
    (hx_next : D.Adj x (v ⟨2 * i, by omega⟩))
    (hx'_even : D.Adj x' (v ⟨2 * i - 1, by omega⟩)) :
    ¬ D.Adj x (v ⟨2 * i - 2, by omega⟩) ∧
      ¬ D.Adj x (v ⟨2 * i - 1, by omega⟩) ∧
      ¬ D.Adj x' (v ⟨2 * i - 2, by omega⟩) := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  refine ⟨fun hx_prev ↦ ?_,
    lem_property_b_case2 hmax hblow hℓ hi1 hiℓ hx hx' hne hx_next hx'_even,
    fun hx'_prev ↦ ?_⟩
  · have hS := hblow.isAlternatingList_midSeg_odd (a := 1) (b := 2 * i - 1) rfl (by omega)
      (by omega)
    exact lem_property_b_pair_seg_contra hmax hblow hℓ hi1 hiℓ hx hx' hne hx_next hx'_even hS
      (length_midSeg (by omega) (by omega))
      (notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) (.inr (by omega)))
      (hblow.notMem_midSeg_of_mem_left hx' 1 (2 * i - 1))
      (hblow.notMem_midSeg_of_mem_left hx 1 (2 * i - 1)) (fun _ hz ↦ hz)
      (by rw [head_midSeg]; exact hblow.adj_left_first hℓ hx')
      (by rw [getLast_midSeg (by omega)]; exact hx_prev)
  · have hS := hblow.isAlternatingList_midSegRev_odd (a := 1) (b := 2 * i - 1) (by omega)
      (by omega) (by omega) (by omega)
    exact lem_property_b_pair_seg_contra hmax hblow hℓ hi1 hiℓ hx hx' hne hx_next hx'_even hS
      (length_midSegRev (by omega) (by omega))
      (notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega)
        (.inr (by omega)))
      (hblow.notMem_midSegRev_of_mem_left hx' (2 * i - 1) 1)
      (hblow.notMem_midSegRev_of_mem_left hx (2 * i - 1) 1) (fun _ hz ↦ mem_midSegRev.mp hz)
      (by rw [head_midSegRev (by omega)]; exact hx'_prev)
      (by rw [getLast_midSegRev]; exact hblow.adj_left_first hℓ hx)

omit [Fintype V] in
private lemma exists_common_out_of_leftSurplus {V₀ : Finset V}
    {v : Fin (2 * ℓ) → V} {V_last : Finset V} (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    ∃ x_i ∈ V₀, D.Adj x_i (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) ∧
      D.Adj x_i (v ⟨2 * i, by have := hi.bounds; omega⟩) := by
  classical
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨_, hcount⟩ := isLeftSurplus_iff.mp hi
  have hne : v ⟨2 * i - 1, by omega⟩ ≠ v ⟨2 * i, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  rw [arcCountBetween_pair_right _ _ hne] at hcount
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint (inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) V₀)
      (inNeighborsIn D (v ⟨2 * i, by omega⟩) V₀) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    obtain ⟨hxV, h1⟩ := mem_inNeighborsIn.mp hx1
    obtain ⟨_, h2⟩ := mem_inNeighborsIn.mp hx2
    exact hnone x hxV h1 h2
  have hle : #(inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) V₀) +
      #(inNeighborsIn D (v ⟨2 * i, by omega⟩) V₀) ≤ #V₀ := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset inNeighborsIn_subset inNeighborsIn_subset)
  omega

/-- Lemma 2.3(c), uniqueness of `V₀`-in-neighbor of `v_{2i}`: if `i` is `V₀`-surplus, then
`#(inNeighborsIn D (v ⟨2 * i - 1, _⟩) V₀) = 1`. -/
theorem lem_property_c_card_inNeighbors (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    #(inNeighborsIn D (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) V₀) = 1 := by
  classical
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨x_i, hx_i, hx_even, hx_next⟩ := exists_common_out_of_leftSurplus hblow hi
  have hsub : inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) V₀ = {x_i} := by
    ext x
    simp only [mem_inNeighborsIn, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hadj⟩ ↦ ?_, ?_⟩
    · by_contra hne
      have hbad := (lem_property_b hD hpseudo hmax hlt hblow hi1 hiℓ hx_i hx (Ne.symm hne)
        hx_next hadj).2.1
      exact hbad hx_even
    · rintro rfl; exact ⟨hx_i, hx_even⟩
  rw [hsub, Finset.card_singleton]

/-- Lemma 2.3(c), existence and uniqueness of `x_i ∈ V₀` with `x_i → v_{2i}`. -/
theorem lem_property_c_existsUnique_inNeighbor (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    ∃! x ∈ V₀, D.Adj x (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) := by
  have hcard := lem_property_c_card_inNeighbors hD hpseudo hmax hlt hblow hi
  obtain ⟨x_i, hsub⟩ := Finset.card_eq_one.mp hcard
  refine ⟨x_i, mem_inNeighborsIn.mp (hsub ▸ Finset.mem_singleton_self x_i), fun y hy ↦ ?_⟩
  exact Finset.mem_singleton.mp (hsub ▸ mem_inNeighborsIn.mpr hy)

/-- Lemma 2.3(c), arc-count equality `arcCountBetween D V₀ {v_{2i}, v_{2i+1}} = #V₀ + 1`. -/
theorem lem_property_c_arcCountBetween [DecidableEq V] (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    arcCountBetween D V₀
      {v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩} =
      #V₀ + 1 := by
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨_, hge⟩ := isLeftSurplus_iff.mp hi
  have hne : v ⟨2 * i - 1, by omega⟩ ≠ v ⟨2 * i, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hcard1 := lem_property_c_card_inNeighbors hD hpseudo hmax hlt hblow hi
  have hcard2 : #(inNeighborsIn D (v ⟨2 * i, by omega⟩) V₀) ≤ #V₀ := card_inNeighborsIn_le
  rw [arcCountBetween_pair_right _ _ hne] at hge ⊢
  omega

/-- Lemma 2.3(c), saturation `V₀ ⊆ N^-(v_{2i+1})`: every `x ∈ V₀` satisfies `x → v_{2i+1}`. -/
theorem lem_property_c_adj_next (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    ∀ x ∈ V₀, D.Adj x (v ⟨2 * i, by have := hi.bounds; omega⟩) := by
  classical
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  have hcard1 := lem_property_c_card_inNeighbors hD hpseudo hmax hlt hblow hi
  have harc := lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow hi
  have hne : v ⟨2 * i - 1, by omega⟩ ≠ v ⟨2 * i, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  rw [arcCountBetween_pair_right _ _ hne, hcard1] at harc
  have heq : inNeighborsIn D (v ⟨2 * i, by omega⟩) V₀ = V₀ :=
    Finset.eq_of_subset_of_card_le inNeighborsIn_subset (by omega)
  intro x hx
  exact (mem_inNeighborsIn.mp (heq ▸ hx)).2

/-- Lemma 2.3(c), exclusion of `v_{2i-1}`: no vertex in `V₀` beats `v_{2i-1}`. -/
theorem lem_property_c_not_adj_prev (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    ∀ x ∈ V₀, ¬ D.Adj x (v ⟨2 * i - 2, by have := hi.bounds; omega⟩) := by
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨x_i, hx_i, hx_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi).exists
  have hnext := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi
  intro x hx
  by_cases hne : x = x_i
  · subst hne
    obtain ⟨x', hx', hne'⟩ := exists_ne_of_two_le_card hV₀ x
    exact (lem_property_b hD hpseudo hmax hlt hblow hi1 hiℓ hx' hx_i hne' (hnext x' hx')
      hx_even).2.2
  · exact (lem_property_b hD hpseudo hmax hlt hblow hi1 hiℓ hx hx_i hne (hnext x hx)
      hx_even).1

/-- Lemma 2.3(c), lower index bound `2 ≤ i ∧ i + 1 ≤ ℓ` for any `V₀`-surplus index `i`. -/
theorem lem_property_c_bounds (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) : 2 ≤ i ∧ i + 1 ≤ ℓ := by
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  have hnot := lem_property_c_not_adj_prev hD hpseudo hmax hlt hblow hV₀ hi
  obtain ⟨x, hx⟩ := hblow.left_nonempty
  have hne1 : i ≠ 1 := by
    rintro rfl
    exact hnot x hx (by simpa using hblow.adj_left_first hℓ hx)
  exact ⟨by omega, hiℓ⟩

/-- Lemma 2.3(c), out-neighborhood containment `N^+(v_{2i}) ⊆ blowupMidFinset v`. -/
theorem lem_property_c_outNeighbors_subset (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    ∀ w, D.Adj (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) w → w ∈ blowupMidFinset v := by
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨x_i, hx_i, hx_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi).exists
  have hnext := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi
  obtain ⟨y, hy⟩ := hblow.right_nonempty
  have hS1 := hblow.isAlternatingList_midSegRev_even (a := 1) (b := 2 * i) (by omega)
    (by omega) (by omega) (Nat.mul_mod_right 2 i)
  have hS1_len : (midSegRev v (2 * i) 1).length = 2 * i := length_midSegRev (by omega) (by omega)
  have hx_not1 : x_i ∉ midSegRev v (2 * i) 1 := hblow.notMem_midSegRev_of_mem_left hx_i (2 * i) 1
  have hP1 := isAlternatingList_append_singleton_of_even hS1 (by rw [hS1_len]; omega) hx_not1 (by
    rw [getLast_midSegRev]; simpa using hblow.adj_left_first hℓ hx_i)
  let P₁ := midSegRev v (2 * i) 1 ++ [x_i]
  let T := midSeg v (2 * i + 1) (2 * ℓ) ++ [y]
  have hP1_len : P₁.length = 2 * i + 1 := by
    rw [List.length_append, hS1_len, List.length_singleton]
  obtain ⟨hT, hT_len, hT_head, hT_sub⟩ :=
    midSeg_append_rightEnd hblow hℓ (a := 2 * i + 1) (by omega) (by omega) (by omega) hy
  have hdisj1T : List.Disjoint P₁ T := fun z hz1 hz2 ↦ by
    rcases hT_sub z hz2 with hz_seg | rfl <;> rcases List.mem_append.mp hz1 with h | h
    · exact disjoint_midSegRev_midSeg hblow.injective_mid (by omega) h hz_seg
    · exact hblow.notMem_midSeg_of_mem_left hx_i (2 * i + 1) (2 * ℓ)
        (List.mem_singleton.mp h ▸ hz_seg)
    · exact hblow.notMem_midSegRev_of_mem_right hy (2 * i) 1 h
    · exact Finset.disjoint_left.mp hblow.disjoint_ends (List.mem_singleton.mp h ▸ hx_i) hy
  have hL := isAlternatingList_append_true_of_odd hP1 hT (by rw [hP1_len]; omega) hdisj1T (by
    rw [List.getLast_append_singleton, hT_head]; exact hnext x_i hx_i)
  have hlen : (P₁ ++ T).length = 2 * ℓ + 2 := by rw [List.length_append, hP1_len, hT_len]; omega
  have hhead : (P₁ ++ T).head hL.ne_nil = v ⟨2 * i - 1, by omega⟩ := by
    rw [List.head_append_of_ne_nil hP1.ne_nil, List.head_append_of_ne_nil hS1.ne_nil,
      head_midSegRev (by omega)]
  have hlast : (P₁ ++ T).getLast hL.ne_nil = y := by
    rw [List.getLast_append_of_ne_nil _ hT.ne_nil, List.getLast_append_singleton]
  have hsub : ∀ z ∈ P₁ ++ T, z ∈ blowupMidFinset v ∨ z = x_i ∨ z = y := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact .inl (mem_blowupMidFinset_of_mem_midSegRev h1)
      · exact .inr (.inl (List.mem_singleton.mp h1))
    · rcases hT_sub z h with h1 | rfl
      · exact .inl (mem_blowupMidFinset_of_mem_midSeg h1)
      · exact .inr (.inr rfl)
  intro w hw
  have hnotx : ¬ D.Adj ((P₁ ++ T).head hL.ne_nil) x_i := by
    rw [hhead]; exact fun h ↦ hD hx_even h
  rw [← hhead] at hw
  exact mem_blowupMidFinset_of_adj_head_list hD hk hpseudo hmax hlt hL hlen hsub hlast hnotx hw

/-- Lemma 2.3(c): bundled characterization of a `V₀`-surplus index `i` when `2 ≤ #V₀`. -/
theorem lem_property_c [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    (2 ≤ i ∧ i + 1 ≤ ℓ) ∧
      #(inNeighborsIn D (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) V₀) = 1 ∧
      (∀ x ∈ V₀, D.Adj x (v ⟨2 * i, by have := hi.bounds; omega⟩)) ∧
      (∀ w, D.Adj (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) w → w ∈ blowupMidFinset v) ∧
      (∀ x ∈ V₀, ¬ D.Adj x (v ⟨2 * i - 2, by have := hi.bounds; omega⟩)) ∧
      arcCountBetween D V₀
        {v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩} =
        #V₀ + 1 :=
  ⟨lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi,
   lem_property_c_card_inNeighbors hD hpseudo hmax hlt hblow hi,
   lem_property_c_adj_next hD hpseudo hmax hlt hblow hi,
   lem_property_c_outNeighbors_subset hD hk hpseudo hmax hlt hblow hi,
   lem_property_c_not_adj_prev hD hpseudo hmax hlt hblow hV₀ hi,
   lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow hi⟩

/-- Lemma 2.3(d), pair-sum form: if `i` is `V₀`-surplus (`2 ≤ #V₀`) and the two consecutive
pairs `{v_{2i-2}, v_{2i-1}}` and `{v_{2i}, v_{2i+1}}` receive at least `2 * #V₀ + 1` arcs from
`V₀`, then the count equals `2 * #V₀ + 1` and `V₀ ⊆ N^-(v_{2i-2})`. -/
theorem lem_property_d_add [DecidableEq V] (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i)
    (hsum : 2 * #V₀ + 1 ≤
      arcCountBetween D V₀
        {v ⟨2 * i - 3, by have := hi.bounds; omega⟩, v ⟨2 * i - 2, by have := hi.bounds; omega⟩} +
      arcCountBetween D V₀
        {v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩}) :
    (arcCountBetween D V₀
        {v ⟨2 * i - 3, by have := hi.bounds; omega⟩, v ⟨2 * i - 2, by have := hi.bounds; omega⟩} +
      arcCountBetween D V₀
        {v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩} =
      2 * #V₀ + 1) ∧
      ∀ x ∈ V₀, D.Adj x (v ⟨2 * i - 3, by have := hi.bounds; omega⟩) := by
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  have harc := lem_property_c_arcCountBetween hD hpseudo hmax hlt hblow hi
  have hnot := lem_property_c_not_adj_prev hD hpseudo hmax hlt hblow hV₀ hi
  have hne1 : v ⟨2 * i - 3, by omega⟩ ≠ v ⟨2 * i - 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val (hblow.injective_mid h); dsimp at this; omega
  have hzero : #(inNeighborsIn D (v ⟨2 * i - 2, by omega⟩) V₀) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; obtain ⟨hxV, hadj⟩ := mem_inNeighborsIn.mp hx
    exact hnot x hxV hadj
  have hpair1 : arcCountBetween D V₀ {v ⟨2 * i - 3, by omega⟩, v ⟨2 * i - 2, by omega⟩} =
      #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) := by
    rw [arcCountBetween_pair_right _ _ hne1, hzero, add_zero]
  have hle : #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) ≤ #V₀ := card_inNeighborsIn_le
  rw [hpair1, harc] at hsum ⊢
  have heq_card : #(inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀) = #V₀ := by omega
  have heq_set : inNeighborsIn D (v ⟨2 * i - 3, by omega⟩) V₀ = V₀ :=
    Finset.eq_of_subset_of_card_le inNeighborsIn_subset (by omega)
  refine ⟨by omega, fun x hx ↦ (mem_inNeighborsIn.mp (heq_set ▸ hx)).2⟩

/-- Lemma 2.3(d): 4-vertex form matching . -/
theorem lem_property_d [DecidableEq V] (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i)
    (hsum : 2 * #V₀ + 1 ≤ arcCountBetween D V₀
      {v ⟨2 * i - 3, by have := hi.bounds; omega⟩, v ⟨2 * i - 2, by have := hi.bounds; omega⟩,
       v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩}) :
    arcCountBetween D V₀
      {v ⟨2 * i - 3, by have := hi.bounds; omega⟩, v ⟨2 * i - 2, by have := hi.bounds; omega⟩,
       v ⟨2 * i - 1, by have := hi.bounds; omega⟩, v ⟨2 * i, by have := hi.bounds; omega⟩} =
      2 * #V₀ + 1 ∧
      ∀ x ∈ V₀, D.Adj x (v ⟨2 * i - 3, by have := hi.bounds; omega⟩) := by
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  let P₁ : Finset V := {v ⟨2 * i - 3, by omega⟩, v ⟨2 * i - 2, by omega⟩}
  let P₂ : Finset V := {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩}
  have hunion : ({v ⟨2 * i - 3, by omega⟩, v ⟨2 * i - 2, by omega⟩,
      v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} : Finset V) = P₁ ∪ P₂ := by
    ext x; simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  have hdisj : Disjoint P₁ P₂ := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      have hval := congrArg Fin.val (hblow.injective_mid h) <;> dsimp at hval <;> omega
  rw [hunion, arcCountBetween_union_right _ _ hdisj] at hsum ⊢
  exact lem_property_d_add hD hpseudo hmax hlt hblow hV₀ hi hsum

/-- Lemma 2.3(e): no two consecutive integers `i` and `i + 1` are both `V₀`-surplus. -/
theorem lem_property_e (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀) (i : ℕ) :
    ¬ (IsLeftSurplus D V₀ v i ∧ IsLeftSurplus D V₀ v (i + 1)) := by
  classical
  rintro ⟨hi, hi1⟩
  obtain ⟨hi_1, hi_ℓ⟩ := hi.bounds
  obtain ⟨_, hi1_ℓ⟩ := hi1.bounds
  have hge1 : #V₀ + 1 ≤ arcCountBetween D V₀
      {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := (isLeftSurplus_iff.mp hi).2
  have hge2 : #V₀ + 1 ≤ arcCountBetween D V₀
      {v ⟨2 * (i + 1) - 1, by omega⟩, v ⟨2 * (i + 1), by omega⟩} := (isLeftSurplus_iff.mp hi1).2
  have hpair_eq : ({v ⟨2 * (i + 1) - 3, by omega⟩, v ⟨2 * (i + 1) - 2, by omega⟩} : Finset V) =
      {v ⟨2 * i - 1, by omega⟩, v ⟨2 * i, by omega⟩} := by
    rw [show v ⟨2 * (i + 1) - 3, by omega⟩ = v ⟨2 * i - 1, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega)),
      show v ⟨2 * (i + 1) - 2, by omega⟩ = v ⟨2 * i, by omega⟩ from
        congrArg v (Fin.ext (by dsimp; omega))]
  have hsum := lem_property_d_add hD hpseudo hmax hlt hblow hV₀ hi1 (by rw [hpair_eq]; omega)
  rw [hpair_eq] at hsum
  omega

/-- Lemma 2.3(e), predecessor form: if `i` is `V₀`-surplus then `i - 1` is not `V₀`-surplus. -/
theorem lem_property_e_pred (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) : ¬ IsLeftSurplus D V₀ v (i - 1) := by
  have hi2 := (lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi).1
  intro hpred
  exact lem_property_e hD hpseudo hmax hlt hblow hV₀ (i - 1)
    ⟨hpred, (show i - 1 + 1 = i by omega) ▸ hi⟩

end LemmaPropertyAE

/-! ### Section 3: Lemma 2.3 Items (f)–(j) -/

section LemmaPropertyFJ

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

omit [Fintype V] in
private lemma lem_property_f_pair_contra (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i m : ℕ} (hi1 : 1 ≤ i) (hi_le : i ≤ m) (hmℓ : m + 1 ≤ ℓ)
    {Q₁ : List V} (hQ1 : D.IsAlternatingList false Q₁) (hQ1_len : Q₁.length = 2 * m)
    (hQ1_sub : ∀ z ∈ Q₁, z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀)
    (hv_notQ : v ⟨2 * i - 1, by omega⟩ ∉ Q₁)
    {x_i : V} (hx_i : x_i ∈ V₀) (hxi_notQ : x_i ∉ Q₁)
    (hji_adj : D.Adj (Q₁.getLast hQ1.ne_nil) (v ⟨2 * i - 1, by omega⟩))
    (hx_i_even : D.Adj x_i (v ⟨2 * i - 1, by omega⟩))
    (hx_next_m : D.Adj x_i (v ⟨2 * m, by omega⟩)) : False := by
  have hv_ne_xi : v ⟨2 * i - 1, by omega⟩ ≠ x_i :=
    fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)
  have hpair := isAlternatingList_pair (b := false) hv_ne_xi hx_i_even
  have hdisj : List.Disjoint Q₁ [v ⟨2 * i - 1, by omega⟩, x_i] := fun z hz1 hz2 ↦ by
    rcases by simpa using hz2 with rfl | rfl
    · exact hv_notQ hz1
    · exact hxi_notQ hz1
  have hP := isAlternatingList_append_false_of_even hQ1 hpair (by rw [hQ1_len]; omega) hdisj
    (by simpa using hji_adj)
  have hP_len : (Q₁ ++ [v ⟨2 * i - 1, by omega⟩, x_i]).length = 2 * m + 2 := by
    rw [List.length_append, hQ1_len]; simp
  have hP_last : (Q₁ ++ [v ⟨2 * i - 1, by omega⟩, x_i]).getLast hP.ne_nil = x_i := by
    rw [List.getLast_append_of_ne_nil _ hpair.ne_nil]; rfl
  have hP_sub : ∀ z ∈ Q₁ ++ [v ⟨2 * i - 1, by omega⟩, x_i], z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀ := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hQ1_sub z h
    · rcases by simpa using h with rfl | rfl
      · exact .inl ((mem_midSeg_iff (by omega) (by omega)).mpr ⟨2 * i, ⟨by omega, by omega⟩, rfl⟩)
      · exact .inr hx_i
  exact append_midSeg_rightEnd_contra hmax hblow hℓ hmℓ hP hP_len hP_sub hP_last hx_next_m

omit [Fintype V] in
private lemma lem_property_f_xi_first_splice (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i m a₁ b₁ a₂ b₂ : ℕ} (hi1 : 1 ≤ i) (hi_m : i ≤ m) (hmℓ : m + 1 ≤ ℓ)
    (ha1 : 1 ≤ a₁) (hb1_odd : b₁ % 2 = 1) (hab1 : a₁ ≤ b₁) (hb1_m : b₁ ≤ 2 * m)
    (ha2 : 1 ≤ a₂) (hb2_even : b₂ % 2 = 0) (hab2 : a₂ ≤ b₂) (hb2_m : b₂ ≤ 2 * m)
    (hdisj_seg : b₁ < a₂ ∨ b₂ < a₁) (hi_not1 : 2 * i < a₁ ∨ b₁ < 2 * i)
    (hi_not2 : 2 * i < a₂ ∨ b₂ < 2 * i)
    (hlen_eq : (b₁ + 1 - a₁) + (b₂ + 1 - a₂) + 3 = 2 * m + 2)
    {x x_i : V} (hx : x ∈ V₀) (hx_i : x_i ∈ V₀) (hne : x ≠ x_i)
    (hxi_a1 : D.Adj x_i (v ⟨a₁ - 1, by omega⟩))
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩))
    (hb2_2i : D.Adj (v ⟨b₂ - 1, by omega⟩) (v ⟨2 * i - 1, by omega⟩))
    (hx_a2 : D.Adj x (v ⟨a₂ - 1, by omega⟩))
    (hx_m : D.Adj x (v ⟨2 * m, by omega⟩)) : False := by
  have hS1 := hblow.isAlternatingList_midSegRev_odd ha1 hab1 (by omega) hb1_odd
  have hS1_len : (midSegRev v b₁ a₁).length = b₁ + 1 - a₁ := length_midSegRev ha1 (by omega)
  have hxi_ne_v : x_i ≠ v ⟨2 * i - 1, by omega⟩ :=
    fun h ↦ hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)
  have hpair := isAlternatingList_pair (b := true) hxi_ne_v hxi_2i
  have hdisj1 : List.Disjoint (midSegRev v b₁ a₁) [x_i, v ⟨2 * i - 1, by omega⟩] := by
    intro z hz1 hz2
    rcases by simpa using hz2 with rfl | rfl
    · exact hblow.notMem_midSegRev_of_mem_left hx_i b₁ a₁ hz1
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega) hi_not1 hz1
  have hP1 := isAlternatingList_append_false_of_odd hS1 hpair (by rw [hS1_len]; omega) hdisj1
    (by rw [getLast_midSegRev]; simpa using hxi_a1)
  have hP1_len : (midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩]).length =
      (b₁ + 1 - a₁) + 2 := by
    rw [List.length_append, hS1_len]; simp
  have hS2 := hblow.isAlternatingList_midSegRev_even ha2 hab2 (by omega) hb2_even
  have hS2_len : (midSegRev v b₂ a₂).length = b₂ + 1 - a₂ := length_midSegRev ha2 (by omega)
  have hdisj2 : List.Disjoint (midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩])
      (midSegRev v b₂ a₂) := by
    intro z hz1 hz2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1
    rcases hz1 with h | rfl | rfl
    · exact disjoint_midSegRev_midSegRev hblow.injective_mid hdisj_seg h hz2
    · exact hblow.notMem_midSegRev_of_mem_left hx_i b₂ a₂ hz2
    · exact notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega) hi_not2 hz2
  have hP2 := isAlternatingList_append_false_of_odd hP1 hS2 (by rw [hP1_len]; omega) hdisj2 (by
    rw [List.getLast_append_of_ne_nil _ hpair.ne_nil, head_midSegRev (by omega)]; exact hb2_2i)
  have hP2_len : ((midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩]) ++
      midSegRev v b₂ a₂).length = (b₁ + 1 - a₁) + (b₂ + 1 - a₂) + 2 := by
    rw [List.length_append, hP1_len, hS2_len]; omega
  have hx_not : x ∉ (midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩]) ++
      midSegRev v b₂ a₂ := fun hz ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (h | h | h) | h
    · exact hblow.notMem_midSegRev_of_mem_left hx b₁ a₁ h
    · exact hne h
    · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx)
    · exact hblow.notMem_midSegRev_of_mem_left hx b₂ a₂ h
  have hP3 := isAlternatingList_append_singleton_of_odd hP2 (by rw [hP2_len]; omega) hx_not (by
    rw [List.getLast_append_of_ne_nil _ hS2.ne_nil, getLast_midSegRev]; simpa using hx_a2)
  have hP3_len : (((midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩]) ++
      midSegRev v b₂ a₂) ++ [x]).length = 2 * m + 2 := by
    rw [List.length_append, hP2_len, List.length_singleton]; omega
  have hP3_sub : ∀ z ∈ ((midSegRev v b₁ a₁ ++ [x_i, v ⟨2 * i - 1, by omega⟩]) ++
      midSegRev v b₂ a₂) ++ [x], z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀ := fun z hz ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hm | rfl | rfl) | hm) | rfl
    · exact .inl (mem_midSegRev_mono (by omega) ha1 hb1_m (by omega) hm)
    · exact .inr hx_i
    · exact .inl ((mem_midSeg_iff (by omega) (by omega)).mpr ⟨2 * i, ⟨by omega, by omega⟩, rfl⟩)
    · exact .inl (mem_midSegRev_mono (by omega) ha2 hb2_m (by omega) hm)
    · exact .inr hx
  exact append_midSeg_rightEnd_contra hmax hblow hℓ hmℓ hP3 hP3_len hP3_sub
    (by rw [List.getLast_append_singleton]) hx_m

omit [Fintype V] in
private lemma lem_property_f_x_first_splice (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i m a₁ b₁ a₂ b₂ : ℕ} (hi1 : 1 ≤ i) (hi_m : i ≤ m) (hmℓ : m + 1 ≤ ℓ)
    (ha1 : 1 ≤ a₁) (ha1_odd : a₁ % 2 = 1) (hb1_odd : b₁ % 2 = 1) (hab1 : a₁ ≤ b₁)
    (hb1_m : b₁ ≤ 2 * m)
    (ha2 : 1 ≤ a₂) (ha2_odd : a₂ % 2 = 1) (hab2 : a₂ ≤ b₂) (hb2_m : b₂ ≤ 2 * m)
    (hdisj_seg : b₁ < a₂ ∨ b₂ < a₁) (hi_not1 : 2 * i < a₁ ∨ b₁ < 2 * i)
    (hi_not2 : 2 * i < a₂ ∨ b₂ < 2 * i)
    (hlen_eq : (b₁ + 1 - a₁) + (b₂ + 1 - a₂) + 1 = 2 * m)
    {x x_i : V} (hx : x ∈ V₀) (hx_i : x_i ∈ V₀) (hne : x ≠ x_i)
    (hx_a1 : D.Adj x (v ⟨a₁ - 1, by omega⟩)) (hx_a2 : D.Adj x (v ⟨a₂ - 1, by omega⟩))
    (hb2_2i : D.Adj (v ⟨b₂ - 1, by omega⟩) (v ⟨2 * i - 1, by omega⟩))
    (hxi_2i : D.Adj x_i (v ⟨2 * i - 1, by omega⟩))
    (hxi_m : D.Adj x_i (v ⟨2 * m, by omega⟩)) : False := by
  obtain ⟨hQ1, hQ1_len, hQ1_last, hQ1_sub⟩ := midSegRev_leftEnd_midSeg hblow ha1 ha1_odd hb1_odd
    hab1 (by omega) ha2 ha2_odd hab2 (by omega) hdisj_seg hx hx_a1 hx_a2
  have hQ1_sub' : ∀ z ∈ (midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂,
      z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀ := fun z hz ↦ by
    rcases hQ1_sub z hz with hm | hm | rfl
    · exact .inl (mem_midSeg_mono (by omega) ha1 hb1_m (by omega) hm)
    · exact .inl (mem_midSeg_mono (by omega) ha2 hb2_m (by omega) hm)
    · exact .inr hx
  have hv_not : v ⟨2 * i - 1, by omega⟩ ∉ (midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂ :=
    fun hz ↦ by
      rcases hQ1_sub _ hz with hm | hm | h_eq
      · exact notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) hi_not1 hm
      · exact notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) hi_not2 hm
      · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h_eq ▸ hx)
  have hxi_not : x_i ∉ (midSegRev v b₁ a₁ ++ [x]) ++ midSeg v a₂ b₂ := fun hz ↦ by
    rcases hQ1_sub x_i hz with hm | hm | h_eq
    · exact hblow.notMem_midSeg_of_mem_left hx_i a₁ b₁ hm
    · exact hblow.notMem_midSeg_of_mem_left hx_i a₂ b₂ hm
    · exact hne h_eq.symm
  exact lem_property_f_pair_contra hmax hblow hℓ hi1 hi_m hmℓ hQ1 (by omega) hQ1_sub' hv_not hx_i
    hxi_not (by rw [hQ1_last]; exact hb2_2i) hxi_2i hxi_m

/-- Lemma 2.3(f) (TeX ): if `i` is `V₀`-surplus (`2 ≤ #V₀`),
`1 ≤ j ≤ ℓ - 1`, and `v_{2j+1} ∈ N^+(V₀)`, then
`¬ D.Adj (v ⟨2 * j - 1, _⟩) (v ⟨2 * i - 1, _⟩)`. -/
theorem lem_property_f_arc (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i j : ℕ} (hi : IsLeftSurplus D V₀ v i) (hj1 : 1 ≤ j) (hjℓ : j + 1 ≤ ℓ)
    {x₀ : V} (hx₀ : x₀ ∈ V₀) (hx₀_adj : D.Adj x₀ (v ⟨2 * j, by omega⟩)) :
    ¬ D.Adj (v ⟨2 * j - 1, by omega⟩) (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) := by
  intro hadj
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  obtain ⟨x_i, hx_i, hx_i_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi).exists
  have hnext := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hEq : x₀ = x_i
    · obtain ⟨x, hx, hne⟩ := exists_ne_of_two_le_card hV₀ x_i
      exact lem_property_f_x_first_splice hmax hblow hℓ (i := i) (m := j) (a₁ := 1)
        (b₁ := 2 * i - 1) (a₂ := 2 * i + 1) (b₂ := 2 * j) (by omega) (le_of_lt hij) hjℓ
        (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
        (.inl (by omega)) (.inr (by omega)) (.inl (by omega)) (by omega) hx hx_i hne
        (hblow.adj_left_first hℓ hx) (hnext x hx) hadj hx_i_even (hEq ▸ hx₀_adj)
    · exact lem_property_f_xi_first_splice hmax hblow hℓ (i := i) (m := j) (a₁ := 1)
        (b₁ := 2 * i - 1) (a₂ := 2 * i + 1) (b₂ := 2 * j) (by omega) (le_of_lt hij) hjℓ
        (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.mul_mod_right 2 j)
        (by omega) le_rfl (.inl (by omega)) (.inr (by omega)) (.inl (by omega)) (by omega)
        hx₀ hx_i hEq (hblow.adj_left_first hℓ hx_i) hx_i_even hadj (hnext x₀ hx₀) hx₀_adj
  · exact hD.isLoopless.not_adj_self _ hadj
  · by_cases hEq : x₀ = x_i
    · obtain ⟨x, hx, hne⟩ := exists_ne_of_two_le_card hV₀ x_i
      exact lem_property_f_xi_first_splice hmax hblow hℓ (i := i) (m := i) (a₁ := 2 * j + 1)
        (b₁ := 2 * i - 1) (a₂ := 1) (b₂ := 2 * j) (by omega) le_rfl hiℓ (by omega) (by omega)
        (by omega) (by omega) (by omega) (Nat.mul_mod_right 2 j) (by omega) (by omega)
        (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) hx hx_i hne
        (by simpa using (hEq ▸ hx₀_adj)) hx_i_even hadj (hblow.adj_left_first hℓ hx) (hnext x hx)
    · exact lem_property_f_x_first_splice hmax hblow hℓ (i := i) (m := i) (a₁ := 2 * j + 1)
        (b₁ := 2 * i - 1) (a₂ := 1) (b₂ := 2 * j) (by omega) le_rfl hiℓ (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) rfl (by omega) (by omega) (.inr (by omega))
        (.inr (by omega)) (.inr (by omega)) (by omega) hx₀ hx_i hEq
        (by simpa using hx₀_adj) (hblow.adj_left_first hℓ hx₀) hadj hx_i_even (hnext x_i hx_i)

/-- Lemma 2.3(g) (TeX ): if `i` and `i'` are `V₀`-surplus (`2 ≤ #V₀`),
then `¬ D.Adj (v ⟨2 * i - 1, _⟩) (v ⟨2 * i' - 1, _⟩)`. -/
theorem lem_property_g_surplus_indep (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i i' : ℕ} (hi : IsLeftSurplus D V₀ v i) (hi' : IsLeftSurplus D V₀ v i') :
    ¬ D.Adj (v ⟨2 * i - 1, by have := hi.bounds; omega⟩)
      (v ⟨2 * i' - 1, by have := hi'.bounds; omega⟩) := by
  obtain ⟨hi1, hiℓ⟩ := hi.bounds
  obtain ⟨x, hx⟩ := hblow.left_nonempty
  exact lem_property_f_arc hD hpseudo hmax hlt hblow hV₀ hi' hi1 hiℓ hx
    (lem_property_c_adj_next hD hpseudo hmax hlt hblow hi x hx)

/-- Lemma 2.3(h) (TeX ), subset form: for any finite set `I` of
`V₀`-surplus indices (`2 ≤ #V₀`) and any `V₀`-surplus index `i`,
`#I + 3 ≤ #(inNeighborsIn D (v ⟨2 * i - 1, _⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v))`. -/
theorem lem_property_h_inNeighbors_of_subset [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {I : Finset ℕ} (hI : ∀ j ∈ I, IsLeftSurplus D V₀ v j)
    {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    #I + 3 ≤ #(inNeighborsIn D (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  let v2i := v ⟨2 * i - 1, by omega⟩
  let V₂I : Finset V := I.attach.image fun j ↦
    v ⟨2 * j.1 - 1, by have := (hI j.1 j.2).bounds; omega⟩
  have hV₂I_sub : V₂I ⊆ blowupMidFinset v := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact mem_blowupMidFinset.mpr ⟨_, rfl⟩
  have hV₂I_card : #V₂I = #I := by
    rw [← Finset.card_attach (s := I)]
    refine Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext ?_
    have ha := (hI a.1 a.2).bounds; have hb := (hI b.1 b.2).bounds
    have hval := congrArg Fin.val (hblow.injective_mid hab); dsimp at hval; omega
  have hV₂I_le : #I ≤ 2 * ℓ :=
    hV₂I_card ▸ hblow.card_blowupMidFinset ▸ Finset.card_le_card hV₂I_sub
  have hout_V₂I : outNeighborsIn D v2i V₂I = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      obtain ⟨hzV, hadj⟩ := mem_outNeighborsIn.mp hz
      rcases Finset.mem_image.mp hzV with ⟨j, _, rfl⟩
      exact lem_property_g_surplus_indep hD hpseudo hmax hlt hblow hV₀ hi (hI j.1 j.2) hadj
  have hin_V₂I : #(inNeighborsIn D v2i V₂I) = 0 :=
    Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      obtain ⟨hzV, hadj⟩ := mem_inNeighborsIn.mp hz
      rcases Finset.mem_image.mp hzV with ⟨j, _, rfl⟩
      exact lem_property_g_surplus_indep hD hpseudo hmax hlt hblow hV₀ (hI j.1 j.2) hi hadj
  have hout_eq : #(outNeighborsIn D v2i (blowupMidFinset v \ V₂I)) = D.outDegree v2i :=
    card_outNeighborsIn_eq_outDegree_of_subset fun w hw ↦ Finset.mem_sdiff.mpr
      ⟨lem_property_c_outNeighbors_subset hD hk hpseudo hmax hlt hblow hi w hw, fun hwV ↦ by
        have hmem : w ∈ outNeighborsIn D v2i V₂I := mem_outNeighborsIn.mpr ⟨hwV, hw⟩
        rw [hout_V₂I] at hmem; exact Finset.notMem_empty w hmem⟩
  have hk_out : k ≤ D.outDegree v2i :=
    le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo
      (hblow.adj_even_next (by omega) (by omega))
  obtain ⟨_, _, hx_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi).exists
  have hk_in : k ≤ D.inDegree v2i := le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo hx_even
  have hmaster := inDegree_add_card_outNeighborsIn_le hD v2i (blowupMidFinset v) V₂I
  rw [hout_eq, hin_V₂I, Finset.card_sdiff_of_subset hV₂I_sub, hblow.card_blowupMidFinset,
    hV₂I_card] at hmaster
  have hpart : inNeighborsIn D v2i Finset.univ \ blowupMidFinset v =
      inNeighborsIn D v2i V₀ ∪ (inNeighborsIn D v2i Finset.univ \ (V₀ ∪ blowupMidFinset v)) := by
    ext u; simp only [Finset.mem_union, Finset.mem_sdiff, mem_inNeighborsIn, Finset.mem_univ,
      true_and, not_or]
    exact ⟨fun ⟨ha, hm⟩ ↦ if h0 : u ∈ V₀ then .inl ⟨h0, ha⟩ else .inr ⟨ha, h0, hm⟩,
      fun h ↦ h.elim (fun ⟨h0, ha⟩ ↦ ⟨ha, Finset.disjoint_left.mp hblow.disjoint_left_mid h0⟩)
        fun ⟨ha, _, hm⟩ ↦ ⟨ha, hm⟩⟩
  have hdisj_part : Disjoint (inNeighborsIn D v2i V₀)
      (inNeighborsIn D v2i Finset.univ \ (V₀ ∪ blowupMidFinset v)) :=
    Finset.disjoint_left.mpr fun _ hu1 hu2 ↦
      (Finset.mem_sdiff.mp hu2).2 (Finset.mem_union_left _ (mem_inNeighborsIn.mp hu1).1)
  have hcard_part : #(inNeighborsIn D v2i Finset.univ \ blowupMidFinset v) =
      1 + #(inNeighborsIn D v2i Finset.univ \ (V₀ ∪ blowupMidFinset v)) := by
    rw [hpart, Finset.card_union_of_disjoint hdisj_part,
      lem_property_c_card_inNeighbors hD hpseudo hmax hlt hblow hi]
  dsimp only [v2i] at *; omega

/-- Lemma 2.3(h) (TeX ): if `i` is `V₀`-surplus (`2 ≤ #V₀`), then
`#(leftSurplusIndices D V₀ v) + 3` is at most
`#(inNeighborsIn D (v ⟨2 * i - 1, _⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v))`. -/
theorem lem_property_h_inNeighbors [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    #(leftSurplusIndices D V₀ v) + 3 ≤
      #(inNeighborsIn D (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) Finset.univ \
        (V₀ ∪ blowupMidFinset v)) :=
  lem_property_h_inNeighbors_of_subset hD hk hpseudo hmax hlt hblow hV₀
    (fun _ hj ↦ (mem_leftSurplusIndices.mp hj).2.2) hi

/-- Lemma 2.3(h), `≥ 4` specialization for a single `V₀`-surplus index `i`. -/
theorem lem_property_h_inNeighbors_ge_four [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) :
    4 ≤ #(inNeighborsIn D (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) Finset.univ \
      (V₀ ∪ blowupMidFinset v)) := by
  simpa using lem_property_h_inNeighbors_of_subset hD hk hpseudo hmax hlt hblow hV₀ (I := {i})
    (fun j hj ↦ (Finset.mem_singleton.mp hj) ▸ hi) hi

/-- Lemma 2.3(i) (TeX ): if `i` is `V₀`-surplus (`2 ≤ #V₀`), then for
every `y ∈ V_last`, `¬ D.Adj (v ⟨2 * i - 3, _⟩) y ∧ ¬ D.Adj (v ⟨2 * i - 1, _⟩) y`. -/
theorem lem_property_i_not_adj_right (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV₀ : 2 ≤ #V₀) {i : ℕ} (hi : IsLeftSurplus D V₀ v i) {y : V} (hy : y ∈ V_last) :
    ¬ D.Adj (v ⟨2 * i - 3, by have := hi.bounds; omega⟩) y ∧
      ¬ D.Adj (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) y := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  have hnext := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi
  obtain ⟨x_i, hx_i, hx_i_even⟩ :=
    (lem_property_c_existsUnique_inNeighbor hD hpseudo hmax hlt hblow hi).exists
  constructor
  · intro hadj
    let S := inNeighborsIn D (v ⟨2 * i - 1, by omega⟩) Finset.univ \ (V₀ ∪ blowupMidFinset v)
    have h4 : 4 ≤ #S := lem_property_h_inNeighbors_ge_four hD hk hpseudo hmax hlt hblow hV₀ hi
    have herase : 0 < #(S.erase y) := by
      have := Finset.pred_card_le_card_erase (s := S) (a := y); omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp herase
    obtain ⟨hz_ne_y, hzS⟩ := Finset.mem_erase.mp hz
    obtain ⟨hz_in, hz_not⟩ := Finset.mem_sdiff.mp hzS
    have hz_adj : D.Adj z (v ⟨2 * i - 1, by omega⟩) := (mem_inNeighborsIn.mp hz_in).2
    have hz_notV₀ : z ∉ V₀ := fun h ↦ hz_not (Finset.mem_union_left _ h)
    have hz_notMid : z ∉ blowupMidFinset v := fun h ↦ hz_not (Finset.mem_union_right _ h)
    obtain ⟨x, hx, hx_ne_xi⟩ := exists_ne_of_two_le_card hV₀ x_i
    obtain ⟨hL1, hL1_len, _, hL1_last, hL1_sub⟩ :=
      leftEnd_append_midSeg hblow hℓ (b := 2 * i - 2) (by omega) (by omega) hx
    obtain ⟨hR1, hR1_len, hR1_head, hR1_last, hR1_sub⟩ :=
      rightEnd_append_midSegRev hblow hℓ (a := 2 * i + 1) (by omega) (by omega) hy
    have hdisj1 : List.Disjoint ([x] ++ midSeg v 1 (2 * i - 2))
        ([y] ++ midSegRev v (2 * ℓ) (2 * i + 1)) := fun w hw1 hw2 ↦ by
      rcases hL1_sub w hw1 with hw_mid | rfl <;> rcases hR1_sub w hw2 with hw_rev | rfl
      · exact disjoint_midSeg_midSegRev hblow.injective_mid (by omega) hw_mid hw_rev
      · exact hblow.notMem_midSeg_of_mem_right hy 1 (2 * i - 2) hw_mid
      · exact hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i + 1) hw_rev
      · exact Finset.disjoint_left.mp hblow.disjoint_ends hx hy
    have hP1 := isAlternatingList_append_true_of_odd hL1 hR1 (by rw [hL1_len]; omega) hdisj1
      (by rw [hL1_last, hR1_head]; exact hadj)
    have hP1_len : (([x] ++ midSeg v 1 (2 * i - 2)) ++
        ([y] ++ midSegRev v (2 * ℓ) (2 * i + 1))).length = 2 * ℓ := by
      rw [List.length_append, hL1_len, hR1_len]; omega
    have hv_ne_z : v ⟨2 * i - 1, by omega⟩ ≠ z := fun h ↦
      hz_notMid (h ▸ mem_blowupMidFinset.mpr ⟨⟨2 * i - 1, by omega⟩, rfl⟩)
    have htriple : D.IsAlternatingList true [x_i, v ⟨2 * i - 1, by omega⟩, z] :=
      (isAlternatingList_pair (b := false) hv_ne_z hz_adj).cons (b := true)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h)
          · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ (h ▸ hx_i)
          · exact hz_notV₀ (h ▸ hx_i))
        (by simpa using hx_i_even)
    have hdisj2 : List.Disjoint
        (([x] ++ midSeg v 1 (2 * i - 2)) ++ ([y] ++ midSegRev v (2 * ℓ) (2 * i + 1)))
        [x_i, v ⟨2 * i - 1, by omega⟩, z] := fun w hw1 hw2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
      rcases List.mem_append.mp hw1 with h | h
      · rcases hL1_sub w h with hm | h_eq
        · rcases hw2 with rfl | rfl | rfl
          · exact hblow.notMem_midSeg_of_mem_left hx_i 1 (2 * i - 2) hm
          · exact notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega)
              (.inr (by omega)) hm
          · exact hz_notMid (mem_blowupMidFinset_of_mem_midSeg hm)
        · rcases hw2 with hw_eq | hw_eq | hw_eq
          · exact hx_ne_xi (h_eq.symm.trans hw_eq)
          · exact hblow.notMem_left_mid ⟨2 * i - 1, by omega⟩ ((h_eq.symm.trans hw_eq) ▸ hx)
          · exact hz_notV₀ ((h_eq.symm.trans hw_eq) ▸ hx)
      · rcases hR1_sub w h with hm | h_eq
        · rcases hw2 with rfl | rfl | rfl
          · exact hblow.notMem_midSegRev_of_mem_left hx_i (2 * ℓ) (2 * i + 1) hm
          · exact notMem_midSegRev_of_not_interval hblow.injective_mid (by omega) (by omega)
              (.inl (by omega)) hm
          · exact hz_notMid (mem_blowupMidFinset_of_mem_midSegRev hm)
        · rcases hw2 with hw_eq | hw_eq | hw_eq
          · exact Finset.disjoint_left.mp hblow.disjoint_ends hx_i (hw_eq ▸ h_eq ▸ hy)
          · exact hblow.notMem_right_mid ⟨2 * i - 1, by omega⟩ (hw_eq ▸ h_eq ▸ hy)
          · exact hz_ne_y (hw_eq.symm.trans h_eq)
    have hP1_last : (([x] ++ midSeg v 1 (2 * i - 2)) ++
        ([y] ++ midSegRev v (2 * ℓ) (2 * i + 1))).getLast hP1.ne_nil =
        v ⟨2 * i, by omega⟩ := by
      rw [List.getLast_append_of_ne_nil _ hR1.ne_nil, hR1_last]; congr 1
    have hfinal := isAlternatingList_append_true_of_even hP1 htriple
      (by rw [hP1_len]; omega) hdisj2 (by rw [hP1_last]; exact hnext x_i hx_i)
    exact contra_antipath_succ hmax hfinal (by rw [List.length_append, hP1_len]; simp)
  · intro hadj
    obtain ⟨x, hx⟩ := hblow.left_nonempty
    let L₂ := [x] ++ midSeg v 1 (2 * i)
    let R₂ := [y] ++ midSegRev v (2 * ℓ) (2 * i + 1)
    obtain ⟨hL1, hL1_len, hL1_head, hL1_last, _⟩ :=
      leftEnd_append_midSeg hblow hℓ (b := 2 * i) (by omega) (by omega) hx
    obtain ⟨hR1, hR1_len, hR1_head, hR1_last, hR1_sub⟩ :=
      rightEnd_append_midSegRev hblow hℓ (a := 2 * i + 1) (by omega) (by omega) hy
    have hdisj : List.Disjoint L₂ R₂ := fun w hw1 hw2 ↦ by
      rcases hR1_sub w hw2 with hw_rev | rfl <;> rcases List.mem_cons.mp hw1 with rfl | hm
      · exact hblow.notMem_midSegRev_of_mem_left hx (2 * ℓ) (2 * i + 1) hw_rev
      · exact disjoint_midSeg_midSegRev hblow.injective_mid (by omega) hm hw_rev
      · exact Finset.disjoint_left.mp hblow.disjoint_ends hx hy
      · exact hblow.notMem_midSeg_of_mem_right hy 1 (2 * i) hm
    have hL := isAlternatingList_append_true_of_odd hL1 hR1 (by rw [hL1_len]; omega) hdisj
      (by rw [hL1_last, hR1_head]; exact hadj)
    have hL_len : (L₂ ++ R₂).length = 2 * ℓ + 2 := by
      rw [List.length_append, hL1_len, hR1_len]; omega
    have hclose : D.Adj ((L₂ ++ R₂).head hL.ne_nil) ((L₂ ++ R₂).getLast hL.ne_nil) := by
      rw [List.head_append_of_ne_nil hL1.ne_nil, hL1_head,
        List.getLast_append_of_ne_nil _ hR1.ne_nil, hR1_last]
      exact hnext x hx
    exact contra_anticycle hD hk hpseudo hmax hlt hL hL_len hclose

omit [Fintype V] in
private lemma lem_property_j_splice (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {a₁ b₁ a₂ b₂ a b j m : ℕ}
    (ha1 : 1 ≤ a₁) (ha1_odd : a₁ % 2 = 1) (hb1_odd : b₁ % 2 = 1) (hab1 : a₁ ≤ b₁)
    (hb1_m : b₁ ≤ 2 * m)
    (ha2 : 1 ≤ a₂) (ha2_odd : a₂ % 2 = 1) (hab2 : a₂ ≤ b₂) (hb2_m : b₂ ≤ 2 * m)
    (hdisj_seg : b₁ < a₂ ∨ b₂ < a₁)
    (ha : 1 ≤ a) (hab : a < b) (hb_m : b ≤ m) (hj1 : 1 ≤ j) (hj_m : j ≤ m)
    (hj_out : j ≤ a ∨ b < j) (hm_le : m + 1 ≤ ℓ)
    (hdisj_ab1 : b₁ < 2 * a + 1 ∨ 2 * b < a₁) (hdisj_ab2 : b₂ < 2 * a + 1 ∨ 2 * b < a₂)
    (hj_out1 : 2 * j < a₁ ∨ b₁ < 2 * j) (hj_out2 : 2 * j < a₂ ∨ b₂ < 2 * j)
    (hlen_eq : (b₁ + 1 - a₁) + (b₂ + 1 - a₂) + 1 + 2 * (b - a) + 2 = 2 * m + 2)
    {u₁ u₂ : V} (hu1 : u₁ ∈ V₀) (hu2 : u₂ ∈ V₀) (hne : u₁ ≠ u₂)
    (hu1_a1 : D.Adj u₁ (v ⟨a₁ - 1, by omega⟩)) (hu1_a2 : D.Adj u₁ (v ⟨a₂ - 1, by omega⟩))
    (hb2_j : D.Adj (v ⟨b₂ - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩))
    (hb_j : D.Adj (v ⟨2 * b - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩))
    (hu2_a : D.Adj u₂ (v ⟨2 * a, by omega⟩)) (hu2_m : D.Adj u₂ (v ⟨2 * m, by omega⟩)) :
    False := by
  obtain ⟨hQ1, hQ1_len, hQ1_last, hQ1_sub⟩ := midSegRev_leftEnd_midSeg hblow ha1 ha1_odd hb1_odd
    hab1 (by omega) ha2 ha2_odd hab2 (by omega) hdisj_seg hu1 hu1_a1 hu1_a2
  obtain ⟨hM, hM_len, hM_head, hM_last, hM_sub⟩ :=
    cons_midSegRev_even_odd hblow ha hab (by omega) hj1 (by omega) hj_out hb_j
  let Q₁ := (midSegRev v b₁ a₁ ++ [u₁]) ++ midSeg v a₂ b₂
  let M := [v ⟨2 * j - 1, by omega⟩] ++ midSegRev v (2 * b) (2 * a + 1)
  have hdisj : List.Disjoint Q₁ M := fun z hzQ hzM ↦ by
    rcases hQ1_sub z hzQ with hm | hm | h_u1 <;> rcases hM_sub z hzM with hm' | h_vj
    · exact disjoint_midSeg_midSeg hblow.injective_mid hdisj_ab1 hm hm'
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) hj_out1
        (h_vj ▸ hm)
    · exact disjoint_midSeg_midSeg hblow.injective_mid hdisj_ab2 hm hm'
    · exact notMem_midSeg_of_not_interval hblow.injective_mid (by omega) (by omega) hj_out2
        (h_vj ▸ hm)
    · exact hblow.notMem_midSeg_of_mem_left hu1 (2 * a + 1) (2 * b) (h_u1 ▸ hm')
    · exact hblow.notMem_left_mid ⟨2 * j - 1, by omega⟩ (h_vj ▸ h_u1 ▸ hu1)
  have hP := isAlternatingList_append_false_of_even hQ1 hM (by rw [hQ1_len]; omega) hdisj
    (by rw [hQ1_last, hM_head]; exact hb2_j)
  have hP_len : (Q₁ ++ M).length = 2 * m + 1 := by
    rw [List.length_append, hQ1_len, hM_len]; omega
  have hu2_not : u₂ ∉ Q₁ ++ M := fun hmem ↦ by
    rcases List.mem_append.mp hmem with hQ | hM'
    · rcases hQ1_sub u₂ hQ with hm | hm | heq
      · exact hblow.notMem_midSeg_of_mem_left hu2 a₁ b₁ hm
      · exact hblow.notMem_midSeg_of_mem_left hu2 a₂ b₂ hm
      · exact hne heq.symm
    · rcases hM_sub u₂ hM' with hm | heq
      · exact hblow.notMem_midSeg_of_mem_left hu2 (2 * a + 1) (2 * b) hm
      · exact hblow.notMem_left_mid ⟨2 * j - 1, by omega⟩ (heq ▸ hu2)
  have hP2 := isAlternatingList_append_singleton_of_odd hP (by rw [hP_len]; omega) hu2_not (by
    rw [List.getLast_append_of_ne_nil _ hM.ne_nil, hM_last]; exact hu2_a)
  have hP2_len : ((Q₁ ++ M) ++ [u₂]).length = 2 * m + 2 := by
    rw [List.length_append, hP_len, List.length_singleton]
  have hP2_sub : ∀ z ∈ (Q₁ ++ M) ++ [u₂],
      z ∈ midSeg v 1 (2 * m) ∨ z ∈ V₀ := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · rcases List.mem_append.mp h with hzQ | hzM
      · rcases hQ1_sub z hzQ with hm | hm | rfl
        · exact .inl (mem_midSeg_mono (by omega) ha1 hb1_m (by omega) hm)
        · exact .inl (mem_midSeg_mono (by omega) ha2 hb2_m (by omega) hm)
        · exact .inr hu1
      · rcases hM_sub z hzM with hm | rfl
        · exact .inl (mem_midSeg_mono (by omega) (by omega) (by omega) (by omega) hm)
        · exact .inl ((mem_midSeg_iff (by omega) (by omega)).mpr
            ⟨2 * j, ⟨by omega, by omega⟩, rfl⟩)
    · exact .inr (List.mem_singleton.mp h ▸ hu2)
  exact append_midSeg_rightEnd_contra hmax hblow hℓ hm_le hP2 hP2_len hP2_sub
    (by rw [List.getLast_append_singleton]) hu2_m

omit [Fintype V] in
private lemma lem_property_j_lt (hD : D.IsOriented) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hℓ : 1 ≤ ℓ)
    {i i' j : ℕ} (hi2 : 2 ≤ i) (hii' : i < i') (hi'ℓ : i' + 1 ≤ ℓ)
    (hj1 : 1 ≤ j) (hjℓ : j + 1 ≤ ℓ) {x x' : V} (hx : x ∈ V₀) (hx' : x' ∈ V₀) (hne : x ≠ x')
    (hx_next_i : D.Adj x (v ⟨2 * i, by omega⟩)) (hx'_next_i : D.Adj x' (v ⟨2 * i, by omega⟩))
    (hx_next_i' : D.Adj x (v ⟨2 * i', by omega⟩))
    (hx'_next_i' : D.Adj x' (v ⟨2 * i', by omega⟩))
    (hx_next_j : D.Adj x (v ⟨2 * j, by omega⟩))
    (h1 : D.Adj (v ⟨2 * i - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩))
    (h2 : D.Adj (v ⟨2 * i' - 1, by omega⟩) (v ⟨2 * j - 1, by omega⟩)) : False := by
  have hji : j ≠ i := by rintro rfl; exact hD.isLoopless.not_adj_self _ h1
  have hji' : j ≠ i' := by rintro rfl; exact hD.isLoopless.not_adj_self _ h2
  rcases lt_or_gt_of_ne hji' with hj_lt_i' | hi'_lt_j
  · rcases lt_or_gt_of_ne hji with hj_lt_i | hi_lt_j
    · exact lem_property_j_splice hmax hblow hℓ (a₁ := 1) (b₁ := 2 * j - 1) (a₂ := 2 * j + 1)
        (b₂ := 2 * i) (a := i) (b := i') (j := j) (m := i') (by omega) rfl (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (.inl (by omega)) (by omega) hii'
        le_rfl hj1 (le_of_lt hj_lt_i') (.inl (by omega)) hi'ℓ (.inl (by omega)) (.inl (by omega))
        (.inr (by omega)) (.inl (by omega)) (by omega) hx hx' hne (hblow.adj_left_first hℓ hx)
        hx_next_j h1 h2 hx'_next_i hx'_next_i'
    · exact lem_property_j_splice hmax hblow hℓ (a₁ := 2 * i + 1) (b₁ := 2 * j - 1) (a₂ := 1)
        (b₂ := 2 * i) (a := j) (b := i') (j := j) (m := i') (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl (by omega) (by omega) (.inr (by omega)) hj1
        hj_lt_i' le_rfl hj1 (le_of_lt hj_lt_i') (.inl le_rfl) hi'ℓ (.inl (by omega))
        (.inl (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) hx' hx hne.symm
        (by simpa using hx'_next_i) (hblow.adj_left_first hℓ hx') h1 h2 hx_next_j hx_next_i'
  · exact lem_property_j_splice hmax hblow hℓ (a₁ := 2 * i' + 1) (b₁ := 2 * j - 1) (a₂ := 1)
      (b₂ := 2 * i) (a := i) (b := i') (j := j) (m := j) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) rfl (by omega) (by omega) (.inr (by omega)) (by omega)
      hii' (le_of_lt hi'_lt_j) hj1 le_rfl (.inr hi'_lt_j) hjℓ (.inr (by omega))
      (.inl (by omega)) (.inr (by omega)) (.inr (by omega)) (by omega) hx' hx hne.symm
      (by simpa using hx'_next_i') (hblow.adj_left_first hℓ hx') h1 h2 hx_next_i hx_next_j

/-- Lemma 2.3(j): if `i` and `i'` are distinct `V₀`-surplus indices (`2 ≤ #V₀`), `1 ≤ j ≤ ℓ - 1`,
and `v_{2j+1} ∈ N^+(V₀)`, then `¬ (D.Adj (v ⟨2 * i - 1, _⟩) (v ⟨2 * j - 1, _⟩) ∧
D.Adj (v ⟨2 * i' - 1, _⟩) (v ⟨2 * j - 1, _⟩))`. -/
theorem lem_property_j (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV₀ : 2 ≤ #V₀)
    {i i' j : ℕ} (hi : IsLeftSurplus D V₀ v i) (hi' : IsLeftSurplus D V₀ v i')
    (hii' : i ≠ i') (hj1 : 1 ≤ j) (hjℓ : j + 1 ≤ ℓ)
    {x₀ : V} (hx₀ : x₀ ∈ V₀) (hx₀_adj : D.Adj x₀ (v ⟨2 * j, by omega⟩)) :
    ¬ (D.Adj (v ⟨2 * i - 1, by have := hi.bounds; omega⟩) (v ⟨2 * j - 1, by omega⟩) ∧
      D.Adj (v ⟨2 * i' - 1, by have := hi'.bounds; omega⟩) (v ⟨2 * j - 1, by omega⟩)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  obtain ⟨hi2, hiℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi
  obtain ⟨hi'2, hi'ℓ⟩ := lem_property_c_bounds hD hpseudo hmax hlt hblow hV₀ hi'
  have hnext_i := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi
  have hnext_i' := lem_property_c_adj_next hD hpseudo hmax hlt hblow hi'
  obtain ⟨x', hx', hne⟩ := exists_ne_of_two_le_card hV₀ x₀
  rcases lt_or_gt_of_ne hii' with hlt_ii' | hgt_ii'
  · exact lem_property_j_lt hD hmax hblow hℓ hi2 hlt_ii' hi'ℓ hj1 hjℓ hx₀ hx' hne.symm
      (hnext_i x₀ hx₀) (hnext_i x' hx') (hnext_i' x₀ hx₀) (hnext_i' x' hx') hx₀_adj h1 h2
  · exact lem_property_j_lt hD hmax hblow hℓ hi'2 hgt_ii' hiℓ hj1 hjℓ hx₀ hx' hne.symm
      (hnext_i' x₀ hx₀) (hnext_i' x' hx') (hnext_i x₀ hx₀) (hnext_i x' hx') hx₀_adj h2 h1

end LemmaPropertyFJ

/-! ### Section 4: Reverse-Digraph Duals for `V_last` (`2 ≤ #V_last`) -/

section ReverseDuals

variable {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
  {V₀ : Finset V} {v : Fin (2 * ℓ) → V} {V_last : Finset V}

omit [Fintype V] in
private lemma rev_val_eq {ℓ : ℕ} (v : Fin (2 * ℓ) → V) (a b : ℕ) (ha : a < 2 * ℓ) (hb : b < 2 * ℓ)
    (hsum : a + b + 1 = 2 * ℓ) : (v ∘ Fin.rev) ⟨a, ha⟩ = v ⟨b, hb⟩ := by
  simp only [comp_apply, Fin.rev]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Reverse dual of Lemma 2.3(a): every in-neighbor of a vertex in `V_last` lies in
`blowupMidFinset v`. -/
theorem lem_property_a_right (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {y : V} (hy : y ∈ V_last) {u : V} (huy : D.Adj u y) :
    u ∈ blowupMidFinset v :=
  (blowupMidFinset_comp_rev v) ▸
    lem_property_a (isOriented_reverse_iff.mpr hD) hk
      (by simpa [minPseudoSemidegree_reverse] using hpseudo)
      (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hy (by simpa using huy)

/-- Reverse dual of Lemma 2.3(c), bounds: any `V_last`-surplus index `j` (`2 ≤ #V_last`)
satisfies `1 ≤ j ∧ j + 2 ≤ ℓ`. -/
theorem lem_property_c_right_bounds (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last) (hV_last : 2 ≤ #V_last)
    {j : ℕ} (hj : IsRightSurplus D v V_last j) : 1 ≤ j ∧ j + 2 ≤ ℓ := by
  obtain ⟨hj1, hjℓ⟩ := hj.bounds
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 hjℓ).mp hj
  have hrev := lem_property_c_bounds (isOriented_reverse_iff.mpr hD)
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hj'
  exact ⟨hj1, by omega⟩

/-- Reverse dual of Lemma 2.3(c), existence and uniqueness of `y_j ∈ V_last` with
`v_{2j+1} → y_j`. -/
theorem lem_property_c_right_existsUnique_outNeighbor (hD : D.IsOriented)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    {j : ℕ} (hj : IsRightSurplus D v V_last j) :
    ∃! y ∈ V_last, D.Adj (v ⟨2 * j, by have := hj.bounds; omega⟩) y := by
  obtain ⟨hj1, hjℓ⟩ := hj.bounds
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 hjℓ).mp hj
  have hu := lem_property_c_existsUnique_inNeighbor (isOriented_reverse_iff.mpr hD)
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hj'
  rwa [rev_val_eq v (2 * (ℓ - j) - 1) (2 * j) (by omega) (by omega) (by omega)] at hu

/-- Reverse dual of Lemma 2.3(c): structural characterization of a `V_last`-surplus index `j`
when `2 ≤ #V_last`. -/
theorem lem_property_c_right [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV_last : 2 ≤ #V_last) {j : ℕ} (hj : IsRightSurplus D v V_last j) :
    (1 ≤ j ∧ j + 2 ≤ ℓ) ∧
      #(outNeighborsIn D (v ⟨2 * j, by have := hj.bounds; omega⟩) V_last) = 1 ∧
      (∀ y ∈ V_last, D.Adj (v ⟨2 * j - 1, by have := hj.bounds; omega⟩) y) ∧
      (∀ u, D.Adj u (v ⟨2 * j, by have := hj.bounds; omega⟩) → u ∈ blowupMidFinset v) ∧
      (∀ y ∈ V_last, ¬ D.Adj (v ⟨2 * j + 1, by have := hj.bounds; omega⟩) y) ∧
      arcCountBetween D
        {v ⟨2 * j - 1, by have := hj.bounds; omega⟩, v ⟨2 * j, by have := hj.bounds; omega⟩}
        V_last = #V_last + 1 := by
  obtain ⟨hj1, hjℓ⟩ := hj.bounds
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 hjℓ).mp hj
  have hc := lem_property_c (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hj'
  rcases hc with ⟨⟨hb1, _⟩, hcard, hadj, hout, hnot, harc⟩
  have h1 := rev_val_eq v (2 * (ℓ - j) - 1) (2 * j) (by omega) (by omega) (by omega)
  have h2 := rev_val_eq v (2 * (ℓ - j)) (2 * j - 1) (by omega) (by omega) (by omega)
  have h3 := rev_val_eq v (2 * (ℓ - j) - 2) (2 * j + 1) (by omega) (by omega) (by omega)
  rw [h1, inNeighborsIn_reverse] at hcard
  rw [h2] at hadj; rw [h1, blowupMidFinset_comp_rev] at hout; rw [h3] at hnot
  rw [h1, h2, Finset.pair_comm, arcCountBetween_reverse] at harc
  exact ⟨⟨hj1, by omega⟩, hcard, hadj, hout, hnot, harc⟩

/-- Reverse dual of Lemma 2.3(h): if `j` is `V_last`-surplus (`2 ≤ #V_last`), then
`#(rightSurplusIndices D v V_last) + 3` is at most
`#(outNeighborsIn D (v ⟨2 * j, _⟩) Finset.univ \ (V_last ∪ blowupMidFinset v))`. -/
theorem lem_property_h_outNeighbors_right [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV_last : 2 ≤ #V_last) {j : ℕ} (hj : IsRightSurplus D v V_last j) :
    #(rightSurplusIndices D v V_last) + 3 ≤
      #(outNeighborsIn D (v ⟨2 * j, by have := hj.bounds; omega⟩) Finset.univ \
        (V_last ∪ blowupMidFinset v)) := by
  obtain ⟨hj1, hjℓ⟩ := hj.bounds
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 hjℓ).mp hj
  have hcard : #(rightSurplusIndices D v V_last) =
      #(leftSurplusIndices D.reverse V_last (v ∘ Fin.rev)) := by
    refine Finset.card_bij (fun a _ ↦ ℓ - a) ?_ ?_ ?_
    · intro a ha; rw [mem_rightSurplusIndices] at ha
      exact mem_leftSurplusIndices.mpr ⟨by omega, by omega,
        (isRightSurplus_iff_isLeftSurplus_reverse ha.1 (by omega)).mp ha.2.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_rightSurplusIndices] at ha₁ ha₂; omega
    · intro b hb; rw [mem_leftSurplusIndices] at hb
      exact ⟨ℓ - b, mem_rightSurplusIndices.mpr ⟨by omega, by omega,
        (isRightSurplus_iff_isLeftSurplus_reverse (by omega) (by omega)).mpr
          (by simpa [show ℓ - (ℓ - b) = b by omega] using hb.2.2)⟩, by omega⟩
  have h := lem_property_h_inNeighbors (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hj'
  rw [rev_val_eq v (2 * (ℓ - j) - 1) (2 * j) (by omega) (by omega) (by omega),
    inNeighborsIn_reverse, blowupMidFinset_comp_rev] at h
  omega

/-- Reverse dual of Lemma 2.3(h), `≥ 4` specialization for a single `V_last`-surplus index `j`. -/
theorem lem_property_h_outNeighbors_right_ge_four [DecidableEq V] (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV_last : 2 ≤ #V_last) {j : ℕ} (hj : IsRightSurplus D v V_last j) :
    4 ≤ #(outNeighborsIn D (v ⟨2 * j, by have := hj.bounds; omega⟩) Finset.univ \
      (V_last ∪ blowupMidFinset v)) := by
  obtain ⟨hj1, hjℓ⟩ := hj.bounds
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 hjℓ).mp hj
  have h := lem_property_h_inNeighbors_ge_four (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hj'
  rwa [rev_val_eq v (2 * (ℓ - j) - 1) (2 * j) (by omega) (by omega) (by omega),
    inNeighborsIn_reverse, blowupMidFinset_comp_rev] at h

/-- Reverse dual of Lemma 2.3(i): if `j` is `V_last`-surplus (`2 ≤ #V_last`), then for every
`x ∈ V₀`, `¬ D.Adj x (v ⟨2 * j, _⟩) ∧ ¬ D.Adj x (v ⟨2 * j + 2, _⟩)`. -/
theorem lem_property_i_not_adj_left (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (hblow : IsTwoEndAntipathBlowup D ℓ V₀ v V_last)
    (hV_last : 2 ≤ #V_last) {j : ℕ} (hj : IsRightSurplus D v V_last j)
    {x : V} (hx : x ∈ V₀) :
    ¬ D.Adj x (v ⟨2 * j, by have := hj.bounds; omega⟩) ∧
      ¬ D.Adj x (v ⟨2 * j + 2, by
        have := (lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last hj).2
        omega⟩) := by
  obtain ⟨hj1, hj2⟩ := lem_property_c_right_bounds hD hpseudo hmax hlt hblow hV_last hj
  have hj' := (isRightSurplus_iff_isLeftSurplus_reverse hj1 (by omega)).mp hj
  have hnot := lem_property_i_not_adj_right (isOriented_reverse_iff.mpr hD) hk
    (by simpa [minPseudoSemidegree_reverse] using hpseudo)
    (isMaxAntipathLength_reverse_iff.mpr hmax) hlt hblow.reverse hV_last hj' hx
  rw [rev_val_eq v (2 * (ℓ - j) - 3) (2 * j + 2) (by omega) (by omega) (by omega),
    rev_val_eq v (2 * (ℓ - j) - 1) (2 * j) (by omega) (by omega) (by omega)] at hnot
  exact ⟨hnot.2, hnot.1⟩

end ReverseDuals

end Papers.arxiv_2607_24738
