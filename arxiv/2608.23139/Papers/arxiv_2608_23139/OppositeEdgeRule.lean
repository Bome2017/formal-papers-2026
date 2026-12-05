module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Korotov, "The longest-edge bisection
   algorithm may produce degenerating tetrahedra", arXiv:2608.23139,
   https://arxiv.org/abs/2608.23139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23139.Family

import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Opposite-Edge Tie-Breaking Rule and Apollonius New-Edge Bound

Formalizes the deterministic opposite-edge tie-breaking rule and the Apollonius `(√3 / 2) * c`
new-edge bound from Section 4 of Sergey Korotov, *"The longest-edge bisection algorithm may
produce degenerating tetrahedra"* (`arXiv:2608.23139`).

## Main declarations

* **Deterministic opposite-edge tie-breaking rule**:
  `Papers.arxiv_2608_23139.oppositeEdgeLength`,
  `Papers.arxiv_2608_23139.IsSelectedByOppositeEdgeRule`,
  `Papers.arxiv_2608_23139.familyO_opposite_edge_strict_gt`,
  `Papers.arxiv_2608_23139.isSelectedByOppositeEdgeRule_familyE_iff`,
  `Papers.arxiv_2608_23139.isSelectedByOppositeEdgeRule_familyO_iff`,
  `Papers.arxiv_2608_23139.bisectOrbit_follows_oppositeEdgeRule`,
  `Papers.arxiv_2608_23139.bisectOrbit_oppositeEdgeRule_unique`.
* **Apollonius `(√3 / 2) * c` bound**:
  `Papers.arxiv_2608_23139.dist_midpoint_le_sqrt_three_div_two_mul`,
  `Papers.arxiv_2608_23139.dist_left_midpoint_le_sqrt_three_div_two_mul`,
  `Papers.arxiv_2608_23139.dist_midpoint_right_le_sqrt_three_div_two_mul`.

## Source correspondence

* Section 4 (`main.tex`): `oppositeEdgeLength`, `IsSelectedByOppositeEdgeRule`,
  `familyO_opposite_edge_strict_gt`, `isSelectedByOppositeEdgeRule_familyE_iff`,
  `isSelectedByOppositeEdgeRule_familyO_iff`, `bisectOrbit_follows_oppositeEdgeRule`,
  `bisectOrbit_oppositeEdgeRule_unique`, `dist_midpoint_le_sqrt_three_div_two_mul`,
  `dist_left_midpoint_le_sqrt_three_div_two_mul`, `dist_midpoint_right_le_sqrt_three_div_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23139

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Deterministic Opposite-Edge Tie-Breaking Rule -/

section OppositeEdgeTieBreaker

/-- Length of the edge opposite edge `{i, j}` in a `3`-simplex `T` (returning `0` when `i = j`). -/
noncomputable def oppositeEdgeLength (T : Affine.Simplex ℝ Euc3 3) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else ((Finset.univ \ ({i, j} : Finset (Fin 4))) ×ˢ
      (Finset.univ \ ({i, j} : Finset (Fin 4)))).sup'
    (by
      have hpos : 0 < (Finset.univ \ ({i, j} : Finset (Fin 4))).card := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) {i, j}
        have hinter : (Finset.univ ∩ ({i, j} : Finset (Fin 4))).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := Fintype.card_fin 4
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨(p, p), Finset.mem_product.mpr ⟨hp, hp⟩⟩)
    (fun p ↦ dist (T.points p.1) (T.points p.2))

theorem oppositeEdgeLength_def (T : Affine.Simplex ℝ Euc3 3) (i j : Fin 4) :
    oppositeEdgeLength T i j =
      if i = j then 0
      else ((Finset.univ \ ({i, j} : Finset (Fin 4))) ×ˢ
          (Finset.univ \ ({i, j} : Finset (Fin 4)))).sup'
        (by
          have hpos : 0 < (Finset.univ \ ({i, j} : Finset (Fin 4))).card := by
            have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) {i, j}
            have hinter : (Finset.univ ∩ ({i, j} : Finset (Fin 4))).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
            have huniv : (Finset.univ : Finset (Fin 4)).card = 4 := Fintype.card_fin 4
            omega
          obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
          exact ⟨(p, p), Finset.mem_product.mpr ⟨hp, hp⟩⟩)
        (fun p ↦ dist (T.points p.1) (T.points p.2)) := rfl

@[simp, grind =]
theorem oppositeEdgeLength_self (T : Affine.Simplex ℝ Euc3 3) (i : Fin 4) :
    oppositeEdgeLength T i i = 0 := by simp [oppositeEdgeLength_def]

/-- Symmetry of the opposite-edge length `oppositeEdgeLength T i j = oppositeEdgeLength T j i`. -/
theorem oppositeEdgeLength_comm (T : Affine.Simplex ℝ Euc3 3) (i j : Fin 4) :
    oppositeEdgeLength T i j = oppositeEdgeLength T j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [oppositeEdgeLength_def, hij, Ne.symm hij, ↓reduceIte, Finset.pair_comm i j]

private lemma oppositeEdgeLength_congr_pair (T : Affine.Simplex ℝ Euc3 3)
    {i j i' j' : Fin 4} (hij : i ≠ j) (hij' : i' ≠ j')
    (hpair : ({i, j} : Finset (Fin 4)) = {i', j'}) :
    oppositeEdgeLength T i j = oppositeEdgeLength T i' j' := by
  simp [oppositeEdgeLength_def, hij, hij', hpair]

/-- For distinct `i, j` and complementary vertices `p, q`, `oppositeEdgeLength T i j` equals
`dist (T.points p) (T.points q)`. -/
theorem oppositeEdgeLength_eq_dist (T : Affine.Simplex ℝ Euc3 3) {i j p q : Fin 4}
    (hij : i ≠ j) (hp : p ∉ ({i, j} : Finset (Fin 4))) (hq : q ∉ ({i, j} : Finset (Fin 4)))
    (hpq : p ≠ q) :
    oppositeEdgeLength T i j = dist (T.points p) (T.points q) := by
  have hs_sub : ({p, q} : Finset (Fin 4)) ⊆ Finset.univ \ ({i, j} : Finset (Fin 4)) := by
    intro x hx; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxq
    · exact hp
    · rw [Finset.mem_singleton.mp hxq]; exact hq
  have hs_card : (Finset.univ \ ({i, j} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
  have hs_eq : Finset.univ \ ({i, j} : Finset (Fin 4)) = {p, q} :=
    (Finset.eq_of_subset_of_card_le hs_sub (by rw [hs_card, Finset.card_pair hpq])).symm
  have hpq_mem : (p, q) ∈ (Finset.univ \ ({i, j} : Finset (Fin 4))) ×ˢ
      (Finset.univ \ ({i, j} : Finset (Fin 4))) :=
    Finset.mem_product.mpr ⟨by rw [hs_eq]; simp, by rw [hs_eq]; simp⟩
  simp only [oppositeEdgeLength_def, hij, ↓reduceIte]
  refine le_antisymm ?_
    (Finset.le_sup' (fun r : Fin 4 × Fin 4 ↦ dist (T.points r.1) (T.points r.2)) hpq_mem)
  rw [Finset.sup'_le_iff]; rintro ⟨a, b⟩ hab; rw [Finset.mem_product, hs_eq] at hab
  rcases Finset.mem_insert.mp hab.1 with hap | hap <;>
    rcases Finset.mem_insert.mp hab.2 with hbq | hbq
  · rw [hap, hbq, dist_self]; exact dist_nonneg
  · rw [hap, Finset.mem_singleton.mp hbq]
  · rw [Finset.mem_singleton.mp hap, hbq, dist_comm]
  · rw [Finset.mem_singleton.mp hap, Finset.mem_singleton.mp hbq, dist_self]; exact dist_nonneg

@[simp, grind =]
theorem oppositeEdgeLength_map_isometry (T : Affine.Simplex ℝ Euc3 3) (f : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (i j : Fin 4) :
    oppositeEdgeLength (T.map f.toAffineMap f.injective) i j = oppositeEdgeLength T i j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [oppositeEdgeLength_def, hij, ↓reduceIte]
    exact congrArg (Finset.sup' _ _) (funext fun r ↦ f.dist_map (T.points r.1) (T.points r.2))

/-- Deterministic opposite-edge tie-breaking selection rule on a `3`-simplex `T`: edge `{i, j}`
(`i ≠ j`) attains `T.maxEdgeLength` and maximizes the length of its opposite edge among all
longest edges of `T`. -/
def IsSelectedByOppositeEdgeRule (T : Affine.Simplex ℝ Euc3 3) (i j : Fin 4) : Prop :=
  i ≠ j ∧ dist (T.points i) (T.points j) = T.maxEdgeLength ∧
    ∀ i' j' : Fin 4, i' ≠ j' → dist (T.points i') (T.points j') = T.maxEdgeLength →
      oppositeEdgeLength T i' j' ≤ oppositeEdgeLength T i j

theorem isSelectedByOppositeEdgeRule_def (T : Affine.Simplex ℝ Euc3 3) (i j : Fin 4) :
    IsSelectedByOppositeEdgeRule T i j =
      (i ≠ j ∧ dist (T.points i) (T.points j) = T.maxEdgeLength ∧
        ∀ i' j' : Fin 4, i' ≠ j' → dist (T.points i') (T.points j') = T.maxEdgeLength →
          oppositeEdgeLength T i' j' ≤ oppositeEdgeLength T i j) := rfl

/-- Symmetry of the opposite-edge selection rule in the vertex pair `(i, j)`. -/
theorem IsSelectedByOppositeEdgeRule.symm {T : Affine.Simplex ℝ Euc3 3} {i j : Fin 4}
    (h : IsSelectedByOppositeEdgeRule T i j) : IsSelectedByOppositeEdgeRule T j i := by
  rcases h with ⟨hij, hlen, hmax⟩
  refine ⟨hij.symm, by rw [dist_comm, hlen], fun i' j' hij' hlen' ↦ ?_⟩
  rw [oppositeEdgeLength_comm T j i]; exact hmax i' j' hij' hlen'

/-- Invariance of `IsSelectedByOppositeEdgeRule` under affine isometry equivalences of `ℝ³`. -/
theorem isSelectedByOppositeEdgeRule_map_isometry_iff (T : Affine.Simplex ℝ Euc3 3)
    (f : Euc3 ≃ᵃⁱ[ℝ] Euc3) (i j : Fin 4) :
    IsSelectedByOppositeEdgeRule (T.map f.toAffineMap f.injective) i j ↔
      IsSelectedByOppositeEdgeRule T i j := by
  have hdist : ∀ a b : Fin 4,
      dist ((T.map f.toAffineMap f.injective).points a)
        ((T.map f.toAffineMap f.injective).points b) = dist (T.points a) (T.points b) :=
    fun a b ↦ f.dist_map (T.points a) (T.points b)
  constructor <;> rintro ⟨hij, hlen, hmax⟩ <;> refine ⟨hij, ?_, fun i' j' hij' hlen' ↦ ?_⟩
  · rwa [hdist, Affine.Simplex.maxEdgeLength_map_isometry] at hlen
  · have h := hmax i' j' hij' (by rwa [hdist, Affine.Simplex.maxEdgeLength_map_isometry])
    rwa [oppositeEdgeLength_map_isometry, oppositeEdgeLength_map_isometry] at h
  · rwa [hdist, Affine.Simplex.maxEdgeLength_map_isometry]
  · have h := hmax i' j' hij' (by rwa [hdist, Affine.Simplex.maxEdgeLength_map_isometry] at hlen')
    rwa [oppositeEdgeLength_map_isometry, oppositeEdgeLength_map_isometry]

/-- In `O(a)` (`a > 0`), the edge `MC` opposite `BD` is strictly longer than the edge `MB`
opposite `DC`: `|MB|^2 < |MC|^2`. -/
theorem familyO_opposite_edge_strict_gt {a : ℝ} (ha : 0 < a) :
    dist ((familyO ha).points 0) ((familyO ha).points 1) ^ 2 <
      dist ((familyO ha).points 0) ((familyO ha).points 3) ^ 2 := by
  obtain ⟨h01, _, h03, _, _, _⟩ := familyO_edge_sq ha; linarith

/-- Distance form of `familyO_opposite_edge_strict_gt`: `|MB| < |MC|` in `O(a)` for `a > 0`. -/
theorem familyO_opposite_edge_dist_lt {a : ℝ} (ha : 0 < a) :
    dist ((familyO ha).points 0) ((familyO ha).points 1) <
      dist ((familyO ha).points 0) ((familyO ha).points 3) :=
  (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (familyO_opposite_edge_strict_gt ha)

private lemma ne_of_pair_eq_distinct {i j p q : Fin 4} (hpq : p ≠ q)
    (heq : ({i, j} : Finset (Fin 4)) = {p, q}) : i ≠ j := by
  intro h; subst h
  have hcard := congrArg Finset.card heq; rw [Finset.card_pair hpq] at hcard; simp at hcard

private lemma dist_eq_of_pair_eq (T : Affine.Simplex ℝ Euc3 3) {i j p q : Fin 4}
    (hij : i ≠ j) (heq : ({i, j} : Finset (Fin 4)) = {p, q}) :
    dist (T.points i) (T.points j) = dist (T.points p) (T.points q) := by
  have hi_mem : i ∈ ({p, q} : Finset (Fin 4)) := by rw [← heq]; simp
  have hj_mem : j ∈ ({p, q} : Finset (Fin 4)) := by rw [← heq]; simp
  rcases Finset.mem_insert.mp hi_mem with rfl | hip <;>
    rcases Finset.mem_insert.mp hj_mem with rfl | hjq
  · exact (hij rfl).elim
  · rw [Finset.mem_singleton.mp hjq]
  · rw [Finset.mem_singleton.mp hip, dist_comm]
  · exact (hij (by rw [Finset.mem_singleton.mp hip, Finset.mem_singleton.mp hjq])).elim

/-- In `E(a)` (`a > 0`), edge `AD` (`{0, 3}`) is uniquely selected by the deterministic
opposite-edge rule. -/
theorem isSelectedByOppositeEdgeRule_familyE_iff {a : ℝ} (ha : 0 < a) (i j : Fin 4) :
    IsSelectedByOppositeEdgeRule (familyE ha) i j ↔ ({i, j} : Finset (Fin 4)) = {0, 3} := by
  have huniq := familyE_unique_longest_edge ha
  constructor
  · rintro ⟨hij, hlen, _⟩; by_contra hne; exact (huniq.2 i j hij hne).ne hlen
  · intro heq; have hij := ne_of_pair_eq_distinct (by decide) heq
    refine ⟨hij, (dist_eq_of_pair_eq (familyE ha) hij heq).trans huniq.1, fun i' j' hij' hlen' ↦ ?_⟩
    have hpair' : ({i', j'} : Finset (Fin 4)) = {0, 3} := by
      by_contra hne; exact (huniq.2 i' j' hij' hne).ne hlen'
    rw [oppositeEdgeLength_congr_pair (familyE ha) hij' hij (hpair'.trans heq.symm)]

/-- Edge `(0, 3)` (`AD`) is selected by the opposite-edge rule in `E(a)` for `a > 0`. -/
theorem isSelectedByOppositeEdgeRule_familyE {a : ℝ} (ha : 0 < a) :
    IsSelectedByOppositeEdgeRule (familyE ha) 0 3 :=
  (isSelectedByOppositeEdgeRule_familyE_iff ha 0 3).mpr rfl

/-- In `O(a)` (`0 < a ≤ 1`), the tied longest edge `BD` (`{1, 2}`) is uniquely selected over `DC`
(`{2, 3}`) by the deterministic opposite-edge rule because `|MC| > |MB|`. -/
theorem isSelectedByOppositeEdgeRule_familyO_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (i j : Fin 4) :
    IsSelectedByOppositeEdgeRule (familyO ha) i j ↔ ({i, j} : Finset (Fin 4)) = {1, 2} := by
  have htie := familyO_longest_edge_tie ha ha1
  have hlt := familyO_opposite_edge_dist_lt ha
  have hcases : ∀ a b : Fin 4, a ≠ b →
      dist ((familyO ha).points a) ((familyO ha).points b) = (familyO ha).maxEdgeLength →
      ({a, b} : Finset (Fin 4)) = {1, 2} ∨ ({a, b} : Finset (Fin 4)) = {2, 3} := fun a b hab h ↦ by
    by_contra hneither; push Not at hneither
    exact (htie.2.2 a b hab hneither.1 hneither.2).ne h
  have hopp12 : oppositeEdgeLength (familyO ha) 1 2 =
      dist ((familyO ha).points 0) ((familyO ha).points 3) :=
    oppositeEdgeLength_eq_dist (familyO ha) (by decide) (by decide) (by decide) (by decide)
  have hopp23 : oppositeEdgeLength (familyO ha) 2 3 =
      dist ((familyO ha).points 0) ((familyO ha).points 1) :=
    oppositeEdgeLength_eq_dist (familyO ha) (by decide) (by decide) (by decide) (by decide)
  constructor
  · rintro ⟨hij, hlen, hmax⟩
    rcases hcases i j hij hlen with h12 | h23
    · exact h12
    · exfalso; have hge := hmax 1 2 (by decide) htie.1
      rw [hopp12, oppositeEdgeLength_congr_pair (familyO ha) hij (by decide) h23, hopp23] at hge
      exact hlt.not_ge hge
  · intro h12; have hij := ne_of_pair_eq_distinct (by decide) h12
    have hopp_ij : oppositeEdgeLength (familyO ha) i j =
        dist ((familyO ha).points 0) ((familyO ha).points 3) := by
      rw [oppositeEdgeLength_congr_pair (familyO ha) hij (by decide) h12, hopp12]
    refine ⟨hij, (dist_eq_of_pair_eq (familyO ha) hij h12).trans htie.1, fun i' j' hij' hlen' ↦ ?_⟩
    rcases hcases i' j' hij' hlen' with h12' | h23'
    · rw [oppositeEdgeLength_congr_pair (familyO ha) hij' (by decide) h12', hopp12, hopp_ij]
    · rw [oppositeEdgeLength_congr_pair (familyO ha) hij' (by decide) h23', hopp23, hopp_ij]
      exact hlt.le

/-- Edge `(2, 1)` (`DB`) is selected by the opposite-edge rule in `O(a)` for `0 < a ≤ 1`. -/
theorem isSelectedByOppositeEdgeRule_familyO {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsSelectedByOppositeEdgeRule (familyO ha) 2 1 :=
  (isSelectedByOppositeEdgeRule_familyO_iff ha ha1 2 1).mpr (Finset.pair_comm 2 1)

/-- Every transition `bisectOrbit n ⟶ bisectOrbit (n + 1)` follows the deterministic
opposite-edge tie-breaking rule. -/
theorem bisectOrbit_follows_oppositeEdgeRule (n : ℕ) :
    ∃ (i j : Fin 4) (e : Fin 4 ≃ Fin 4),
      IsSelectedByOppositeEdgeRule (bisectOrbit n) i j ∧
        ∀ k : Fin 4,
          (bisectOrbit (n + 1)).points (e k) =
            if k = i then midpoint ℝ ((bisectOrbit n).points i) ((bisectOrbit n).points j)
            else (bisectOrbit n).points k := by
  have hmid : ∀ (k : ℕ) (x y : Euc3),
      (orbitIso k) (midpoint ℝ x y) = midpoint ℝ ((orbitIso k) x) ((orbitIso k) y) :=
    fun k x y ↦ (orbitIso k).toAffineEquiv.toAffineMap.map_midpoint x y
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [bisectOrbit_even, bisectOrbit_odd]
    refine ⟨0, 3, Equiv.swap (2 : Fin 4) 3,
      (isSelectedByOppositeEdgeRule_map_isometry_iff _ _ _ _).mpr
        (isSelectedByOppositeEdgeRule_familyE (aSeq_pos k)), fun m ↦ ?_⟩
    have hm : (familyO (aSeq_pos k)).points (Equiv.swap (2 : Fin 4) 3 m) =
        if m = 0 then midpoint ℝ ((familyE (aSeq_pos k)).points 0)
          ((familyE (aSeq_pos k)).points 3)
        else (familyE (aSeq_pos k)).points m := by fin_cases m <;> rfl
    change (orbitIso k) ((familyO (aSeq_pos k)).points (Equiv.swap (2 : Fin 4) 3 m)) = _
    rw [hm]; split_ifs; exacts [hmid k _ _, rfl]
  · rw [bisectOrbit_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, bisectOrbit_even,
      orbitIso_succ_map_familyE]
    refine ⟨2, 1, Equiv.swap (1 : Fin 4) 2,
      (isSelectedByOppositeEdgeRule_map_isometry_iff _ _ _ _).mpr
        (isSelectedByOppositeEdgeRule_familyO (aSeq_pos k) (aSeq_le_one k)), fun m ↦ ?_⟩
    have hm : (familyF (aSeq_pos k)).points (Equiv.swap (1 : Fin 4) 2 m) =
        if m = 2 then midpoint ℝ ((familyO (aSeq_pos k)).points 2)
          ((familyO (aSeq_pos k)).points 1)
        else (familyO (aSeq_pos k)).points m := by
      fin_cases m <;> first | rfl | simp [midpointN_def, midpoint_comm]
    change (orbitIso k) ((familyF (aSeq_pos k)).points (Equiv.swap (1 : Fin 4) 2 m)) = _
    rw [hm]; split_ifs; exacts [hmid k _ _, rfl]

/-- At every step `n`, the deterministic opposite-edge rule selects a unique unordered edge of
`bisectOrbit n`. -/
theorem bisectOrbit_oppositeEdgeRule_unique (n : ℕ) {i j i' j' : Fin 4}
    (h : IsSelectedByOppositeEdgeRule (bisectOrbit n) i j)
    (h' : IsSelectedByOppositeEdgeRule (bisectOrbit n) i' j') :
    ({i, j} : Finset (Fin 4)) = {i', j'} := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [bisectOrbit_even, isSelectedByOppositeEdgeRule_map_isometry_iff,
      isSelectedByOppositeEdgeRule_familyE_iff] at h h'; exact h.trans h'.symm
  · rw [bisectOrbit_odd, isSelectedByOppositeEdgeRule_map_isometry_iff,
      isSelectedByOppositeEdgeRule_familyO_iff _ (aSeq_le_one k)] at h h'; exact h.trans h'.symm

end OppositeEdgeTieBreaker

/-! ### 2. Apollonius Contraction Bound for New Bisection Edges -/

section ApolloniusBound

private lemma half_le_sqrt_three_div_two_mul {c : ℝ} (hc : 0 ≤ c) :
    c / 2 ≤ (Real.sqrt 3 / 2) * c := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num); nlinarith

/-- **Apollonius midpoint bound**: if edge `XY` has length `c ≥ 0` and the adjacent edges `ZX` and
`ZY` satisfy `dist Z X ≤ c` and `dist Z Y ≤ c`, then the midpoint-to-opposite-vertex edge `MZ`
satisfies `dist (midpoint ℝ X Y) Z ≤ (√3 / 2) * c`. -/
theorem dist_midpoint_le_sqrt_three_div_two_mul {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {X Y Z : P} {c : ℝ}
    (hc : 0 ≤ c) (hxy : dist X Y = c) (hzx : dist Z X ≤ c) (hzy : dist Z Y ≤ c) :
    dist (midpoint ℝ X Y) Z ≤ (Real.sqrt 3 / 2) * c := by
  rw [dist_comm]; refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
  have hap :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq Z X Y
  have hzx_sq : dist Z X ^ 2 ≤ c ^ 2 := (sq_le_sq₀ dist_nonneg hc).mpr hzx
  have hzy_sq : dist Z Y ^ 2 ≤ c ^ 2 := (sq_le_sq₀ dist_nonneg hc).mpr hzy
  have hrhs : ((Real.sqrt 3 / 2) * c) ^ 2 = (3 / 4 : ℝ) * c ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((Real.sqrt 3 / 2) * c) ^ 2 = (Real.sqrt 3 ^ 2 / 4) * c ^ 2 := by ring
      _ = (3 / 4 : ℝ) * c ^ 2 := by rw [h3]
  rw [hxy] at hap; rw [hrhs]; linarith

/-- Half-edge length bound at the left endpoint: `dist (midpoint ℝ X Y) X ≤ (√3 / 2) * c`
whenever `dist X Y = c ≥ 0`. -/
theorem dist_left_midpoint_le_sqrt_three_div_two_mul {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {X Y : P} {c : ℝ}
    (hc : 0 ≤ c) (hxy : dist X Y = c) :
    dist (midpoint ℝ X Y) X ≤ (Real.sqrt 3 / 2) * c := by
  rw [dist_eq_norm_vsub V, midpoint_vsub_left, invOf_eq_inv, norm_smul, norm_inv,
    Real.norm_ofNat, ← dist_eq_norm_vsub V, dist_comm, hxy, inv_mul_eq_div]
  exact half_le_sqrt_three_div_two_mul hc

/-- Half-edge length bound at the right endpoint: `dist (midpoint ℝ X Y) Y ≤ (√3 / 2) * c`
whenever `dist X Y = c ≥ 0`. -/
theorem dist_midpoint_right_le_sqrt_three_div_two_mul {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {X Y : P} {c : ℝ}
    (hc : 0 ≤ c) (hxy : dist X Y = c) :
    dist (midpoint ℝ X Y) Y ≤ (Real.sqrt 3 / 2) * c := by
  rw [midpoint_comm]; exact dist_left_midpoint_le_sqrt_three_div_two_mul hc (by rw [dist_comm, hxy])

end ApolloniusBound

end Papers.arxiv_2608_23139
