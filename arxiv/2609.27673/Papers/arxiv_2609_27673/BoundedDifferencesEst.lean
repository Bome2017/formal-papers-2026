module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang, Lilu Zhao, "A converse to
   the Erdős-Fuchs theorem", arXiv:2609.27673v1, https://arxiv.org/abs/2609.27673v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27673.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Differences Estimates for the Paired Square Count

This module formalizes Section 3 of Quan-Hui Yang and Lilu Zhao, *A converse to the Erdős-Fuchs
theorem* (`arXiv:2609.27673`), bounding the coordinate sensitivity of `S(N)` under single-coordinate
perturbations of the independent uniform sequence `(U_k)_{k ≥ 0}`:

1. **One-per-interval discrepancy (`exclPairCount`, `exclPairCount_sub_le`)**: the count `C_k(y)`
   of indices `j ∉ {2k, 2k+1}` with `x_j ≤ y` satisfies `|C_k(y) - y| ≤ 3` for all `y ≥ 0`.
2. **Coordinate perturbation bound (`circHeight`, `pairHeightSum`, `oscillationOnUnitOpen`,
   `pairSquareCount_sub_le_of_eq_ne`, `pairSquareCount_eq_of_eq_ne_of_le`)**: changing `U_k` while
   fixing `U_l` for `l ≠ k` changes `S(N)` by at most `28 + 2 * Δ_{G_{k,N}}`, and causes zero
   change whenever `2k ≥ √N`.
3. **Oscillation estimate (`oscillationOnUnitOpen_pairHeightSum_le_of_le`,
   `oscillationOnUnitOpen_pairHeightSum_le_of_mem`)**:
   `Δ_{G_{k,N}} ≤ N^{1/4} / δ_k^{3/2}` when `2k + 2 ≤ √N - 1`, and `Δ_{G_{k,N}} ≤ 6 N^{1/4}`
   when `√N - 3 < 2k < √N`.
4. **Sum-of-squares coordinate bound (`coordDiffBound`, `coordSumSqConst`,
   `pairSquareCount_sub_le_coordDiffBound`, `sum_coordDiffBound_sq_le`)**:
   `∑_{k < M} c_k(N)^2 ≤ 4000 √N` for every `N ≥ 1` and `M : ℕ`.

## Main declarations

- `Papers.«arxiv-2609.27673».exclPairCount`,
  `Papers.«arxiv-2609.27673».exclPairCount_sub_le`
- `Papers.«arxiv-2609.27673».circHeight`,
  `Papers.«arxiv-2609.27673».pairHeightSum`,
  `Papers.«arxiv-2609.27673».oscillationOnUnitOpen`
- `Papers.«arxiv-2609.27673».pairSquareCount_sub_le_of_eq_ne`,
  `Papers.«arxiv-2609.27673».pairSquareCount_eq_of_eq_ne_of_le`
- `Papers.«arxiv-2609.27673».oscillationOnUnitOpen_pairHeightSum_le_of_le`,
  `Papers.«arxiv-2609.27673».oscillationOnUnitOpen_pairHeightSum_le_of_mem`
- `Papers.«arxiv-2609.27673».coordDiffBound`,
  `Papers.«arxiv-2609.27673».coordSumSqConst`,
  `Papers.«arxiv-2609.27673».pairSquareCount_sub_le_coordDiffBound`,
  `Papers.«arxiv-2609.27673».sum_coordDiffBound_sq_le`,
  `Papers.«arxiv-2609.27673».tsum_coordDiffBound_sq_le`

## Source correspondence

- `\label{lem:one-per-interval}`: `exclPairCount`, `exclPairCount_sub_le`
- `\label{eq:Gk}`: `circHeight`, `pairHeightSum`, `oscillationOnUnitOpen`
- `\label{lem:coordinatechange}`: `pairSquareCount_sub_le_of_eq_ne`,
  `pairSquareCount_eq_of_eq_ne_of_le` (with typographical negation repaired)
- `\label{lem:oscillation}`: `oscillationOnUnitOpen_pairHeightSum_le_of_le`,
  `oscillationOnUnitOpen_pairHeightSum_le_of_mem`
- `\label{lem:square-sum}`: `coordDiffBound`, `coordSumSqConst`,
  `pairSquareCount_sub_le_coordDiffBound`, `sum_coordDiffBound_sq_le`,
  `tsum_coordDiffBound_sq_le`
-/

@[expose] public section

namespace Papers.arxiv_2609_27673

/-! ### 1. Discrepancy Outside a Pair (`exclPairCount`) -/

section OnePerInterval

/-- Count `C_k(y) = #{j ∉ {2k, 2k+1} : x_j ≤ y}`. -/
noncomputable def exclPairCount (x : ℕ → ℝ) (k : ℕ) (y : ℝ) : ℕ :=
  {j : ℕ | j ≠ 2 * k ∧ j ≠ 2 * k + 1 ∧ x j ≤ y}.ncard

/-- Definitional unfolding of `exclPairCount`. -/
theorem exclPairCount_def (x : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    exclPairCount x k y = {j : ℕ | j ≠ 2 * k ∧ j ≠ 2 * k + 1 ∧ x j ≤ y}.ncard := rfl

/-- Changing only indices `{2k, 2k+1}` does not change `exclPairCount x k y`. -/
theorem exclPairCount_eq_of_eq_ne {x x' : ℕ → ℝ} {k : ℕ}
    (h : ∀ j : ℕ, j ≠ 2 * k → j ≠ 2 * k + 1 → x j = x' j) (y : ℝ) :
    exclPairCount x k y = exclPairCount x' k y := by
  rw [exclPairCount_def, exclPairCount_def]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, hle⟩
    exact ⟨h1, h2, h j h1 h2 ▸ hle⟩
  · rintro ⟨h1, h2, hle⟩
    exact ⟨h1, h2, (h j h1 h2).symm ▸ hle⟩

/-- **One-per-interval discrepancy** (`\label{lem:one-per-interval}`): when `x j ∈ (j, j + 1)`
for every `j`, `|C_k(y) - y| ≤ 3` for all `y ≥ 0`. -/
theorem exclPairCount_sub_le {x : ℕ → ℝ} (hx : ∀ j : ℕ, x j ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1))
    (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |(exclPairCount x k y : ℝ) - y| ≤ 3 := by
  let m : ℕ := Nat.floor y
  let Y : Set ℕ := {j : ℕ | x j ≤ y}
  let D : Set ℕ := {j : ℕ | (j = 2 * k ∨ j = 2 * k + 1) ∧ x j ≤ y}
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hsub_lower : (Finset.range m : Set ℕ) ⊆ Y := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
    push_cast at hj1
    exact (hx j).2.le.trans (hj1.trans hm_le)
  have hsub_upper : Y ⊆ (Finset.range (m + 1) : Set ℕ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_range]
    have hj_lt : (j : ℝ) < (m : ℝ) + 1 := (hx j).1.trans (hj.trans_lt hy_lt)
    have hj_lt' : (j : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; exact hj_lt
    exact_mod_cast hj_lt'
  have hY_fin : Y.Finite := (Finset.finite_toSet (Finset.range (m + 1))).subset hsub_upper
  have hm_card : m ≤ Y.ncard := by
    have h := Set.ncard_le_ncard hsub_lower hY_fin
    rwa [Set.ncard_coe_finset, Finset.card_range] at h
  have hcard_le : Y.ncard ≤ m + 1 := by
    have h := Set.ncard_le_ncard hsub_upper (Finset.finite_toSet (Finset.range (m + 1)))
    rwa [Set.ncard_coe_finset, Finset.card_range] at h
  have hY_union : Y = {j : ℕ | j ≠ 2 * k ∧ j ≠ 2 * k + 1 ∧ x j ≤ y} ∪ D := by
    ext j
    simp only [Y, D, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hdisj : Disjoint {j : ℕ | j ≠ 2 * k ∧ j ≠ 2 * k + 1 ∧ x j ≤ y} D := by
    rw [Set.disjoint_left]
    intro j ⟨h1, h2, _⟩ ⟨h12, _⟩
    exact h12.elim h1 h2
  have hC_fin : {j : ℕ | j ≠ 2 * k ∧ j ≠ 2 * k + 1 ∧ x j ≤ y}.Finite :=
    hY_fin.subset fun _ ⟨_, _, hle⟩ ↦ hle
  have hD_fin : D.Finite := hY_fin.subset fun _ ⟨_, hle⟩ ↦ hle
  have hY_eq : Y.ncard = exclPairCount x k y + D.ncard := by
    rw [exclPairCount_def, hY_union, Set.ncard_union_eq hdisj hC_fin hD_fin]
  have hD_le : D.ncard ≤ 2 := by
    have hsubD : D ⊆ ({2 * k, 2 * k + 1} : Finset ℕ) := by
      intro j ⟨hj, _⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact hj
    have h := Set.ncard_le_ncard hsubD (Finset.finite_toSet {2 * k, 2 * k + 1})
    have hcard2 : ({2 * k, 2 * k + 1} : Finset ℕ).card ≤ 2 :=
      Finset.card_insert_le _ _ |>.trans (by simp)
    rw [Set.ncard_coe_finset] at h
    exact h.trans hcard2
  have hlower_real : (m : ℝ) ≤ (exclPairCount x k y : ℝ) + 2 := by
    exact_mod_cast hm_card.trans (by omega)
  have hupper_real : (exclPairCount x k y : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (by omega : exclPairCount x k y ≤ m + 1)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end OnePerInterval

/-! ### 2. Quarter-Circle Height, Pair Sum, and Coordinate Change Bound -/

section CoordinateChange

/-- Quarter-circle height `f_N(x) = √(max (N - x²) 0)`. -/
noncomputable def circHeight (N x : ℝ) : ℝ :=
  Real.sqrt (max (N - x ^ 2) 0)

/-- Definitional unfolding of `circHeight`. -/
theorem circHeight_def (N x : ℝ) :
    circHeight N x = Real.sqrt (max (N - x ^ 2) 0) := rfl

@[simp]
theorem circHeight_nonneg (N x : ℝ) : 0 ≤ circHeight N x :=
  Real.sqrt_nonneg _

/-- Global upper bound `circHeight N x ≤ √(max N 0)`. -/
theorem circHeight_le_sqrt (N x : ℝ) : circHeight N x ≤ Real.sqrt (max N 0) := by
  rw [circHeight_def]
  exact Real.sqrt_le_sqrt (max_le_max_right 0 (sub_le_self N (sq_nonneg x)))

/-- Exact threshold equivalence `x² + y² ≤ N ↔ y ≤ circHeight N x` for strictly positive `y`. -/
theorem sq_add_sq_le_iff_le_circHeight {N x y : ℝ} (hy : 0 < y) :
    x ^ 2 + y ^ 2 ≤ N ↔ y ≤ circHeight N x := by
  rw [circHeight_def]
  constructor
  · intro h
    exact Real.le_sqrt_of_sq_le (le_trans (by linarith) (le_max_left _ _))
  · intro h
    have hsq : y ^ 2 ≤ max (N - x ^ 2) 0 := by
      have h0 : 0 ≤ max (N - x ^ 2) 0 := le_max_right _ _
      have := mul_self_le_mul_self hy.le h
      rwa [← sq, Real.mul_self_sqrt h0] at this
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    rcases le_total (N - x ^ 2) 0 with hle | hge
    · rw [max_eq_right hle] at hsq
      linarith
    · rw [max_eq_left hge] at hsq
      linarith

/-- Pair height sum `G_{k,N}(u) = f_N(2k + u) + f_N(2k + 2 - u)`. -/
noncomputable def pairHeightSum (k : ℕ) (N u : ℝ) : ℝ :=
  circHeight N (2 * (k : ℝ) + u) + circHeight N (2 * (k : ℝ) + 2 - u)

/-- Definitional unfolding of `pairHeightSum`. -/
theorem pairHeightSum_def (k : ℕ) (N u : ℝ) :
    pairHeightSum k N u = circHeight N (2 * (k : ℝ) + u) + circHeight N (2 * (k : ℝ) + 2 - u) :=
  rfl

@[simp]
theorem pairHeightSum_nonneg (k : ℕ) (N u : ℝ) : 0 ≤ pairHeightSum k N u := by
  rw [pairHeightSum_def]
  exact add_nonneg (circHeight_nonneg _ _) (circHeight_nonneg _ _)

/-- Oscillation `Δ_G = sup_{u ∈ (0, 1)} G(u) - inf_{u ∈ (0, 1)} G(u)`. -/
noncomputable def oscillationOnUnitOpen (G : ℝ → ℝ) : ℝ :=
  sSup (G '' Set.Ioo (0 : ℝ) 1) - sInf (G '' Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `oscillationOnUnitOpen`. -/
theorem oscillationOnUnitOpen_def (G : ℝ → ℝ) :
    oscillationOnUnitOpen G = sSup (G '' Set.Ioo (0 : ℝ) 1) - sInf (G '' Set.Ioo (0 : ℝ) 1) :=
  rfl

/-- `pairHeightSum k N` is bounded below on `(0, 1)`. -/
theorem pairHeightSum_bddBelow (k : ℕ) (N : ℝ) :
    BddBelow (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact pairHeightSum_nonneg k N u⟩

/-- `pairHeightSum k N` is bounded above on `(0, 1)`. -/
theorem pairHeightSum_bddAbove (k : ℕ) (N : ℝ) :
    BddAbove (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) :=
  ⟨2 * Real.sqrt (max N 0), by
    rintro _ ⟨u, _, rfl⟩
    rw [pairHeightSum_def]
    linarith [circHeight_le_sqrt N (2 * (k : ℝ) + u),
      circHeight_le_sqrt N (2 * (k : ℝ) + 2 - u)]⟩

/-- Pairwise difference bound by `oscillationOnUnitOpen`. -/
theorem abs_sub_le_oscillationOnUnitOpen {G : ℝ → ℝ}
    (hba : BddAbove (G '' Set.Ioo (0 : ℝ) 1)) (hbb : BddBelow (G '' Set.Ioo (0 : ℝ) 1))
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    |G u - G v| ≤ oscillationOnUnitOpen G := by
  rw [oscillationOnUnitOpen_def]
  have h1 := le_csSup hba ⟨u, hu, rfl⟩
  have h2 := csInf_le hbb ⟨v, hv, rfl⟩
  have h3 := le_csSup hba ⟨v, hv, rfl⟩
  have h4 := csInf_le hbb ⟨u, hu, rfl⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Bounding `oscillationOnUnitOpen` from uniform `[a, b]` range bounds on `(0, 1)`. -/
theorem oscillationOnUnitOpen_le_of_mem_Icc {G : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, G u ∈ Set.Icc a b) :
    oscillationOnUnitOpen G ≤ b - a := by
  rw [oscillationOnUnitOpen_def]
  have hne : (G '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨G (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
  have hsup : sSup (G '' Set.Ioo (0 : ℝ) 1) ≤ b :=
    csSup_le hne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ (h u hu).2
  have hinf : a ≤ sInf (G '' Set.Ioo (0 : ℝ) 1) :=
    le_csInf hne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ (h u hu).1
  linarith

private lemma finite_pairSquareSet {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) < x j) (N : ℝ) :
    {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.Finite := by
  let B := Nat.floor (Real.sqrt (max N 0)) + 1
  refine ((Set.finite_Iio B).prod (Set.finite_Iio B)).subset ?_
  rintro ⟨i, j⟩ hij
  rw [Set.mem_ofPred_eq] at hij
  have hxi : (i : ℝ) < Real.sqrt (max N 0) :=
    lt_of_lt_of_le (hx i) (Real.le_sqrt_of_sq_le
      (le_trans (by linarith [sq_nonneg (x j)]) (le_max_left N 0)))
  have hxj : (j : ℝ) < Real.sqrt (max N 0) :=
    lt_of_lt_of_le (hx j) (Real.le_sqrt_of_sq_le
      (le_trans (by linarith [sq_nonneg (x i)]) (le_max_left N 0)))
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_floor hxi.le) (Nat.lt_succ_self _),
    Nat.lt_of_le_of_lt (Nat.le_floor hxj.le) (Nat.lt_succ_self _)⟩

private lemma ncard_pair_left_eq_exclPairCount {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) < x j)
    (k i : ℕ) (N : ℝ) :
    {p : ℕ × ℕ | p.1 = i ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧
      x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard = exclPairCount x k (circHeight N (x i)) := by
  rw [exclPairCount_def]
  refine Set.ncard_congr (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨rfl, hb1, hb2, hab⟩
    have hbpos : 0 < x b := (Nat.cast_nonneg b).trans_lt (hx b)
    exact ⟨hb1, hb2, (sq_add_sq_le_iff_le_circHeight hbpos).mp hab⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨rfl, _⟩ ⟨rfl, _⟩ h
    exact Prod.ext rfl h
  · intro b ⟨hb1, hb2, hb⟩
    have hbpos : 0 < x b := (Nat.cast_nonneg b).trans_lt (hx b)
    exact ⟨(i, b), ⟨rfl, hb1, hb2, (sq_add_sq_le_iff_le_circHeight hbpos).mpr hb⟩, rfl⟩

private lemma ncard_pair_right_eq_exclPairCount {x : ℕ → ℝ} (hx : ∀ j : ℕ, (j : ℝ) < x j)
    (k j : ℕ) (N : ℝ) :
    {p : ℕ × ℕ | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 = j ∧
      x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard = exclPairCount x k (circHeight N (x j)) := by
  rw [← ncard_pair_left_eq_exclPairCount hx k j N]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha1, ha2, rfl, hab⟩
    exact ⟨rfl, ha1, ha2, by linarith⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · rintro ⟨b, a⟩ ⟨rfl, ha1, ha2, hba⟩
    exact ⟨(a, b), ⟨ha1, ha2, rfl, by linarith⟩, rfl⟩

private lemma pairSquareCount_decomp {u : ℕ → ℝ} (hu : ∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1)
    (k : ℕ) (N : ℝ) :
    let x := pairedSeq u
    pairSquareCount x N =
      2 * exclPairCount x k (circHeight N (2 * (k : ℝ) + u k)) +
        2 * exclPairCount x k (circHeight N (2 * (k : ℝ) + 2 - u k)) +
        {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
          (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard +
        {p : ℕ × ℕ | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧
          x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.ncard := by
  intro x
  have hx : ∀ j : ℕ, (j : ℝ) < x j := fun j ↦ lt_pairedSeq (hu (j / 2))
  have hfin : {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N}.Finite := finite_pairSquareSet hx N
  let A₁ : Set (ℕ × ℕ) :=
    {p | p.1 = 2 * k ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  let A₂ : Set (ℕ × ℕ) :=
    {p | p.1 = 2 * k + 1 ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  let B₁ : Set (ℕ × ℕ) :=
    {p | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 = 2 * k ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  let B₂ : Set (ℕ × ℕ) :=
    {p | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 = 2 * k + 1 ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  let D : Set (ℕ × ℕ) :=
    {p | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  let OT : Set (ℕ × ℕ) :=
    {p | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧
      x p.1 ^ 2 + x p.2 ^ 2 ≤ N}
  have hunion : {p : ℕ × ℕ | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} = A₁ ∪ A₂ ∪ B₁ ∪ B₂ ∪ D ∪ OT := by
    ext ⟨i, j⟩
    simp only [A₁, A₂, B₁, B₂, D, OT, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hdisj_AB₁₂ : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    have := h1.1; have := h2.1; omega
  have hdisj_12B₁ : Disjoint (A₁ ∪ A₂) B₁ := Set.disjoint_left.mpr fun p h12 h3 ↦ by
    rcases h12 with h1 | h2 <;> [exact h3.1 h1.1; exact h3.2.1 h2.1]
  have hdisj_123B₂ : Disjoint (A₁ ∪ A₂ ∪ B₁) B₂ := Set.disjoint_left.mpr fun p h123 h4 ↦ by
    rcases h123 with (h1 | h2) | h3
    · exact h4.1 h1.1
    · exact h4.2.1 h2.1
    · have := h3.2.2.1; have := h4.2.2.1; omega
  have hsub1 : A₁ ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2.2
  have hsub2 : A₂ ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2.2
  have hsub3 : B₁ ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2.2
  have hsub4 : B₂ ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2.2
  have hsubD : D ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2
  have hsubOT : OT ⊆ {p | x p.1 ^ 2 + x p.2 ^ 2 ≤ N} := fun _ h ↦ h.2.2.2.2
  have hdisj_D : Disjoint (A₁ ∪ A₂ ∪ B₁ ∪ B₂) D := by
    rw [Set.disjoint_left]
    rintro ⟨i, j⟩ h ⟨hi, hj, _⟩
    rcases h with ((h1 | h2) | h3) | h4
    · exact hj.elim h1.2.1 h1.2.2.1
    · exact hj.elim h2.2.1 h2.2.2.1
    · exact hi.elim h3.1 h3.2.1
    · exact hi.elim h4.1 h4.2.1
  have hdisj_OT : Disjoint (A₁ ∪ A₂ ∪ B₁ ∪ B₂ ∪ D) OT := by
    rw [Set.disjoint_left]
    rintro ⟨i, j⟩ h ⟨hi1, hi2, hj1, hj2, _⟩
    rcases h with (((h1 | h2) | h3) | h4) | hd
    · exact h1.1 |> hi1.elim
    · exact h2.1 |> hi2.elim
    · exact h3.2.2.1 |> hj1.elim
    · exact h4.2.2.1 |> hj2.elim
    · exact hd.1.elim hi1 hi2
  rw [pairSquareCount_def, hunion,
    Set.ncard_union_eq hdisj_OT ((hfin.subset (Set.union_subset
      (Set.union_subset (Set.union_subset (Set.union_subset hsub1 hsub2) hsub3) hsub4) hsubD)))
      (hfin.subset hsubOT),
    Set.ncard_union_eq hdisj_D (hfin.subset (Set.union_subset
      (Set.union_subset (Set.union_subset hsub1 hsub2) hsub3) hsub4)) (hfin.subset hsubD),
    Set.ncard_union_eq hdisj_123B₂ (hfin.subset (Set.union_subset
      (Set.union_subset hsub1 hsub2) hsub3)) (hfin.subset hsub4),
    Set.ncard_union_eq hdisj_12B₁ (hfin.subset (Set.union_subset hsub1 hsub2))
      (hfin.subset hsub3),
    Set.ncard_union_eq hdisj_AB₁₂ (hfin.subset hsub1) (hfin.subset hsub2)]
  have hA₁ : A₁.ncard = exclPairCount x k (circHeight N (2 * (k : ℝ) + u k)) := by
    simpa [x, pairedSeq_two_mul] using ncard_pair_left_eq_exclPairCount hx k (2 * k) N
  have hA₂ : A₂.ncard = exclPairCount x k (circHeight N (2 * (k : ℝ) + 2 - u k)) := by
    simpa [x, pairedSeq_two_mul_add_one] using ncard_pair_left_eq_exclPairCount hx k (2 * k + 1) N
  have hB₁ : B₁.ncard = exclPairCount x k (circHeight N (2 * (k : ℝ) + u k)) := by
    simpa [x, pairedSeq_two_mul] using ncard_pair_right_eq_exclPairCount hx k (2 * k) N
  have hB₂ : B₂.ncard = exclPairCount x k (circHeight N (2 * (k : ℝ) + 2 - u k)) := by
    simpa [x, pairedSeq_two_mul_add_one] using
      ncard_pair_right_eq_exclPairCount hx k (2 * k + 1) N
  rw [hA₁, hA₂, hB₁, hB₂]
  ring

/-- **Coordinate change estimate** (`\label{lem:coordinatechange}`, first part): fixing `u l`
for all `l ≠ k`, changing `u k` in `(0, 1)` changes `S(N)` by at most `28 + 2 Δ_{G_{k,N}}`. -/
theorem pairSquareCount_sub_le_of_eq_ne {u u' : ℕ → ℝ}
    (hu : ∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1) (hu' : ∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (heq : ∀ l : ℕ, l ≠ k → u l = u' l) (N : ℝ) :
    |(pairSquareCount (pairedSeq u) N : ℝ) - (pairSquareCount (pairedSeq u') N : ℝ)| ≤
      28 + 2 * oscillationOnUnitOpen (pairHeightSum k N) := by
  have hx_mem : ∀ j : ℕ, pairedSeq u j ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1) :=
    fun j ↦ pairedSeq_mem_Ioo (hu (j / 2))
  have hx_eq : ∀ j : ℕ, j ≠ 2 * k → j ≠ 2 * k + 1 → pairedSeq u j = pairedSeq u' j := by
    intro j h1 h2
    have hdiv : j / 2 ≠ k := by omega
    rw [pairedSeq_def, pairedSeq_def, heq (j / 2) hdiv]
  have hOT_eq :
      {p : ℕ × ℕ | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧
        pairedSeq u p.1 ^ 2 + pairedSeq u p.2 ^ 2 ≤ N}.ncard =
      {p : ℕ × ℕ | p.1 ≠ 2 * k ∧ p.1 ≠ 2 * k + 1 ∧ p.2 ≠ 2 * k ∧ p.2 ≠ 2 * k + 1 ∧
        pairedSeq u' p.1 ^ 2 + pairedSeq u' p.2 ^ 2 ≤ N}.ncard := by
    congr 1
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4, hij⟩
    · exact ⟨h1, h2, h3, h4, by rwa [← hx_eq i h1 h2, ← hx_eq j h3 h4]⟩
    · exact ⟨h1, h2, h3, h4, by rwa [hx_eq i h1 h2, hx_eq j h3 h4]⟩
  have hD_le : ∀ v : ℕ → ℝ,
      {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
        pairedSeq v p.1 ^ 2 + pairedSeq v p.2 ^ 2 ≤ N}.ncard ≤ 4 := by
    intro v
    let S2 : Finset ℕ := {2 * k, 2 * k + 1}
    have hsub : {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
        pairedSeq v p.1 ^ 2 + pairedSeq v p.2 ^ 2 ≤ N} ⊆ ((S2 ×ˢ S2 : Finset (ℕ × ℕ)) : Set _) := by
      rintro ⟨i, j⟩ ⟨hi, hj, _⟩
      simp only [Finset.mem_coe, Finset.mem_product, S2, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hi, hj⟩
    have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet (S2 ×ˢ S2))
    rw [Set.ncard_coe_finset, Finset.card_product] at hcard
    have hS2 : S2.card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    exact hcard.trans (Nat.mul_le_mul hS2 hS2)
  have hdecomp := pairSquareCount_decomp hu k N
  have hdecomp' := pairSquareCount_decomp hu' k N
  have hC1 : |(exclPairCount (pairedSeq u) k (circHeight N (2 * (k : ℝ) + u k)) : ℝ) -
      circHeight N (2 * (k : ℝ) + u k)| ≤ 3 :=
    exclPairCount_sub_le hx_mem k (circHeight_nonneg _ _)
  have hC2 : |(exclPairCount (pairedSeq u) k (circHeight N (2 * (k : ℝ) + 2 - u k)) : ℝ) -
      circHeight N (2 * (k : ℝ) + 2 - u k)| ≤ 3 :=
    exclPairCount_sub_le hx_mem k (circHeight_nonneg _ _)
  have hC1' : |(exclPairCount (pairedSeq u') k (circHeight N (2 * (k : ℝ) + u' k)) : ℝ) -
      circHeight N (2 * (k : ℝ) + u' k)| ≤ 3 :=
    exclPairCount_sub_le (fun j ↦ pairedSeq_mem_Ioo (hu' (j / 2))) k (circHeight_nonneg _ _)
  have hC2' : |(exclPairCount (pairedSeq u') k (circHeight N (2 * (k : ℝ) + 2 - u' k)) : ℝ) -
      circHeight N (2 * (k : ℝ) + 2 - u' k)| ≤ 3 :=
    exclPairCount_sub_le (fun j ↦ pairedSeq_mem_Ioo (hu' (j / 2))) k (circHeight_nonneg _ _)
  have hG : |pairHeightSum k N (u k) - pairHeightSum k N (u' k)| ≤
      oscillationOnUnitOpen (pairHeightSum k N) :=
    abs_sub_le_oscillationOnUnitOpen (pairHeightSum_bddAbove k N) (pairHeightSum_bddBelow k N)
      (hu k) (hu' k)
  have hcast : (pairSquareCount (pairedSeq u) N : ℝ) - (pairSquareCount (pairedSeq u') N : ℝ) =
      2 * (pairHeightSum k N (u k) - pairHeightSum k N (u' k)) +
      2 * ((exclPairCount (pairedSeq u) k (circHeight N (2 * (k : ℝ) + u k)) : ℝ) -
        circHeight N (2 * (k : ℝ) + u k)) +
      2 * ((exclPairCount (pairedSeq u) k (circHeight N (2 * (k : ℝ) + 2 - u k)) : ℝ) -
        circHeight N (2 * (k : ℝ) + 2 - u k)) -
      2 * ((exclPairCount (pairedSeq u') k (circHeight N (2 * (k : ℝ) + u' k)) : ℝ) -
        circHeight N (2 * (k : ℝ) + u' k)) -
      2 * ((exclPairCount (pairedSeq u') k (circHeight N (2 * (k : ℝ) + 2 - u' k)) : ℝ) -
        circHeight N (2 * (k : ℝ) + 2 - u' k)) +
      (({p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
          pairedSeq u p.1 ^ 2 + pairedSeq u p.2 ^ 2 ≤ N}.ncard : ℝ) -
        ({p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
          pairedSeq u' p.1 ^ 2 + pairedSeq u' p.2 ^ 2 ≤ N}.ncard : ℝ)) := by
    rw [hdecomp, hdecomp', hOT_eq]
    push_cast
    rw [pairHeightSum_def, pairHeightSum_def]
    ring
  rw [hcast]
  have hDu : ({p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
      pairedSeq u p.1 ^ 2 + pairedSeq u p.2 ^ 2 ≤ N}.ncard : ℝ) ≤ 4 := by
    exact_mod_cast hD_le u
  have hDu' : ({p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧ (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧
      pairedSeq u' p.1 ^ 2 + pairedSeq u' p.2 ^ 2 ≤ N}.ncard : ℝ) ≤ 4 := by
    exact_mod_cast hD_le u'
  rw [abs_le] at hC1 hC2 hC1' hC2' hG ⊢
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ pairedSeq u p.1 ^ 2 + pairedSeq u p.2 ^ 2 ≤ N}.ncard,
      Nat.cast_nonneg (α := ℝ) {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ pairedSeq u' p.1 ^ 2 + pairedSeq u' p.2 ^ 2 ≤ N}.ncard],
    by linarith [Nat.cast_nonneg (α := ℝ) {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ pairedSeq u p.1 ^ 2 + pairedSeq u p.2 ^ 2 ≤ N}.ncard,
      Nat.cast_nonneg (α := ℝ) {p : ℕ × ℕ | (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      (p.2 = 2 * k ∨ p.2 = 2 * k + 1) ∧ pairedSeq u' p.1 ^ 2 + pairedSeq u' p.2 ^ 2 ≤ N}.ncard]⟩

/-- **Coordinate change invariance** (`\label{lem:coordinatechange}`, repaired second part):
if `2k ≥ √N`, then changing `u k` in `(0, 1)` does not change `S(N)`. -/
theorem pairSquareCount_eq_of_eq_ne_of_le {u u' : ℕ → ℝ}
    (hu : ∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1) (hu' : ∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (heq : ∀ l : ℕ, l ≠ k → u l = u' l) {N : ℝ} (hN : 0 ≤ N)
    (hk : Real.sqrt N ≤ 2 * (k : ℝ)) :
    pairSquareCount (pairedSeq u) N = pairSquareCount (pairedSeq u') N := by
  have hN_le : N ≤ (2 * (k : ℝ)) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg N]) hk
    rwa [Real.sq_sqrt hN] at hsq
  have hnot_mem : ∀ v : ℕ → ℝ, (∀ l : ℕ, v l ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ i j : ℕ, pairedSeq v i ^ 2 + pairedSeq v j ^ 2 ≤ N →
        i ≠ 2 * k ∧ i ≠ 2 * k + 1 ∧ j ≠ 2 * k ∧ j ≠ 2 * k + 1 := by
    intro v hv i j hij
    have hgt : ∀ {a : ℕ}, a = 2 * k ∨ a = 2 * k + 1 → 2 * (k : ℝ) < pairedSeq v a := by
      intro a ha
      have hmem := pairedSeq_mem_Ioo (hv (a / 2))
      rcases ha with rfl | rfl
      · exact lt_of_eq_of_lt (by push_cast; ring) hmem.1
      · exact lt_of_le_of_lt (by push_cast; linarith) hmem.1
    have hi_pos : 0 ≤ pairedSeq v i := (Nat.cast_nonneg i).trans (lt_pairedSeq (hv (i / 2))).le
    have hj_pos : 0 ≤ pairedSeq v j := (Nat.cast_nonneg j).trans (lt_pairedSeq (hv (j / 2))).le
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hi; have h1 := hgt (Or.inl hi)
      have hsq : N < pairedSeq v i ^ 2 :=
        lt_of_le_of_lt hN_le (sq_lt_sq' (by linarith) h1)
      nlinarith [sq_nonneg (pairedSeq v j)]
    · intro hi; have h1 := hgt (Or.inr hi)
      have hsq : N < pairedSeq v i ^ 2 :=
        lt_of_le_of_lt hN_le (sq_lt_sq' (by linarith) h1)
      nlinarith [sq_nonneg (pairedSeq v j)]
    · intro hj; have h1 := hgt (Or.inl hj)
      have hsq : N < pairedSeq v j ^ 2 :=
        lt_of_le_of_lt hN_le (sq_lt_sq' (by linarith) h1)
      nlinarith [sq_nonneg (pairedSeq v i)]
    · intro hj; have h1 := hgt (Or.inr hj)
      have hsq : N < pairedSeq v j ^ 2 :=
        lt_of_le_of_lt hN_le (sq_lt_sq' (by linarith) h1)
      nlinarith [sq_nonneg (pairedSeq v i)]
  rw [pairSquareCount_def, pairSquareCount_def]
  congr 1
  ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hij
    obtain ⟨hi1, hi2, hj1, hj2⟩ := hnot_mem u hu i j hij
    have hi_eq : pairedSeq u i = pairedSeq u' i := by
      rw [pairedSeq_def, pairedSeq_def, heq (i / 2) (by omega)]
    have hj_eq : pairedSeq u j = pairedSeq u' j := by
      rw [pairedSeq_def, pairedSeq_def, heq (j / 2) (by omega)]
    rwa [← hi_eq, ← hj_eq]
  · intro hij
    obtain ⟨hi1, hi2, hj1, hj2⟩ := hnot_mem u' hu' i j hij
    have hi_eq : pairedSeq u i = pairedSeq u' i := by
      rw [pairedSeq_def, pairedSeq_def, heq (i / 2) (by omega)]
    have hj_eq : pairedSeq u j = pairedSeq u' j := by
      rw [pairedSeq_def, pairedSeq_def, heq (j / 2) (by omega)]
    rwa [hi_eq, hj_eq]

end CoordinateChange

/-! ### 3. Oscillation Estimate for `G_{k,N}` -/

section OscillationEstimate

private lemma sq_sub_sqrt_pos_of_mem {k : ℕ} {N s : ℝ} (hN : 0 ≤ N)
    (hk : 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1) (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) :
    0 < N - (2 * (k : ℝ) + 1 - s) ^ 2 ∧ 0 < N - (2 * (k : ℝ) + 1 + s) ^ 2 := by
  have hR : 3 ≤ Real.sqrt N := by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hNsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN
  have h1 : |2 * (k : ℝ) + 1 - s| < Real.sqrt N := by
    rw [abs_lt]
    exact ⟨by linarith [hs.2, show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity], by linarith [hs.1]⟩
  have h2 : |2 * (k : ℝ) + 1 + s| < Real.sqrt N := by
    rw [abs_lt]
    exact ⟨by linarith [hs.1, show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity], by linarith [hs.2]⟩
  constructor
  · have hlt : (2 * (k : ℝ) + 1 - s) ^ 2 < Real.sqrt N ^ 2 := by
      rw [← sq_abs (2 * (k : ℝ) + 1 - s)]
      exact sq_lt_sq' (by linarith [abs_nonneg (2 * (k : ℝ) + 1 - s)]) h1
    linarith
  · have hlt : (2 * (k : ℝ) + 1 + s) ^ 2 < Real.sqrt N ^ 2 := by
      rw [← sq_abs (2 * (k : ℝ) + 1 + s)]
      exact sq_lt_sq' (by linarith [abs_nonneg (2 * (k : ℝ) + 1 + s)]) h2
    linarith

private lemma hasDerivAt_pairHeightSum_symm {k : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hk : 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ pairHeightSum k N (1 - s))
      ((2 * (k : ℝ) + 1 - t) / Real.sqrt (N - (2 * (k : ℝ) + 1 - t) ^ 2) -
        (2 * (k : ℝ) + 1 + t) / Real.sqrt (N - (2 * (k : ℝ) + 1 + t) ^ 2)) t := by
  have ht_Ioo : t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos := sq_sub_sqrt_pos_of_mem hN hk ht_Ioo
  have h1 : HasDerivAt (fun s : ℝ ↦ N - (2 * (k : ℝ) + 1 - s) ^ 2)
      (2 * (2 * (k : ℝ) + 1 - t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (k : ℝ) + 1 - s) (-1) t := by
      have hs := (hasDerivAt_const t (2 * (k : ℝ) + 1)).sub (hasDerivAt_id' t)
      convert hs.congr_deriv (by ring : (0 : ℝ) - 1 = -1) using 1
    have hsq := hlin.pow 2
    have hsub := (hasDerivAt_const t N).sub hsq
    convert hsub using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ N - (2 * (k : ℝ) + 1 + s) ^ 2)
      (-(2 * (2 * (k : ℝ) + 1 + t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (k : ℝ) + 1 + s) 1 t := by
      have ha := (hasDerivAt_const t (2 * (k : ℝ) + 1)).add (hasDerivAt_id' t)
      convert ha.congr_deriv (by ring : (0 : ℝ) + 1 = 1) using 1
    have hsq := hlin.pow 2
    have hsub := (hasDerivAt_const t N).sub hsq
    convert hsub using 1
    push_cast
    ring
  have hs1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (N - (2 * (k : ℝ) + 1 - s) ^ 2))
      ((2 * (k : ℝ) + 1 - t) / Real.sqrt (N - (2 * (k : ℝ) + 1 - t) ^ 2)) t := by
    convert h1.sqrt hpos.1.ne' using 1
    field_simp
  have hs2 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (N - (2 * (k : ℝ) + 1 + s) ^ 2))
      (-((2 * (k : ℝ) + 1 + t) / Real.sqrt (N - (2 * (k : ℝ) + 1 + t) ^ 2))) t := by
    convert h2.sqrt hpos.2.ne' using 1
    field_simp
  have hsum : HasDerivAt
      (fun s : ℝ ↦ Real.sqrt (N - (2 * (k : ℝ) + 1 - s) ^ 2) +
        Real.sqrt (N - (2 * (k : ℝ) + 1 + s) ^ 2))
      ((2 * (k : ℝ) + 1 - t) / Real.sqrt (N - (2 * (k : ℝ) + 1 - t) ^ 2) -
        (2 * (k : ℝ) + 1 + t) / Real.sqrt (N - (2 * (k : ℝ) + 1 + t) ^ 2)) t := by
    convert hs1.add hs2 using 1
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
  have hspos := sq_sub_sqrt_pos_of_mem hN hk hs
  rw [pairHeightSum_def, circHeight_def, circHeight_def]
  have he1 : 2 * (k : ℝ) + (1 - s) = 2 * (k : ℝ) + 1 - s := by ring
  have he2 : 2 * (k : ℝ) + 2 - (1 - s) = 2 * (k : ℝ) + 1 + s := by ring
  rw [he1, he2, max_eq_left hspos.1.le, max_eq_left hspos.2.le]

private lemma deriv_pairHeightSum_symm_bounds {k : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hk : 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let g' := (2 * (k : ℝ) + 1 - t) / Real.sqrt (N - (2 * (k : ℝ) + 1 - t) ^ 2) -
      (2 * (k : ℝ) + 1 + t) / Real.sqrt (N - (2 * (k : ℝ) + 1 + t) ^ 2)
    0 ≤ -g' ∧ -g' ≤ 2 * t *
      (N ^ ((1 : ℝ) / 4) / (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ ((3 : ℝ) / 2)) := by
  intro g'
  let a : ℝ := 2 * (k : ℝ) + 1 - t
  let b : ℝ := 2 * (k : ℝ) + 1 + t
  let A : ℝ := Real.sqrt (N - a ^ 2)
  let B : ℝ := Real.sqrt (N - b ^ 2)
  let R : ℝ := Real.sqrt N
  let δ : ℝ := R - (2 * (k : ℝ) + 2)
  have hR_ge : 3 ≤ R := by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hδ_ge : 1 ≤ δ := by linarith
  have hNpos : 0 < N := by nlinarith [hR_ge, Real.sq_sqrt hN]
  have ha0 : 0 ≤ a := by linarith [ht.2, show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hab : a ≤ b := by linarith [ht.1]
  have hb_le : b ≤ 2 * (k : ℝ) + 2 := by linarith [ht.2]
  have hpos := sq_sub_sqrt_pos_of_mem hN hk
    (show t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hApos : 0 < A := Real.sqrt_pos.mpr hpos.1
  have hBpos : 0 < B := Real.sqrt_pos.mpr hpos.2
  have hBA : B ≤ A := by
    refine Real.sqrt_le_sqrt ?_
    have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hab
    linarith
  have hsub_le : a / A ≤ b / B :=
    div_le_div₀ (ha0.trans hab) hab hBpos hBA
  have hneg_eq : -g' = b / B - a / A := by simp only [g', a, b, A, B]; ring
  refine ⟨by rw [hneg_eq]; linarith [hsub_le], ?_⟩
  have hba_pos : 0 < b + a := by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]
  have hsq_diff : (b * A) ^ 2 - (a * B) ^ 2 = 2 * t * N * (b + a) := by
    have hA2 : A ^ 2 = N - a ^ 2 := Real.sq_sqrt hpos.1.le
    have hB2 : B ^ 2 = N - b ^ 2 := Real.sq_sqrt hpos.2.le
    have hba2 : b - a = 2 * t := by simp only [a, b]; ring
    calc (b * A) ^ 2 - (a * B) ^ 2 = b ^ 2 * A ^ 2 - a ^ 2 * B ^ 2 := by ring
      _ = b ^ 2 * (N - a ^ 2) - a ^ 2 * (N - b ^ 2) := by rw [hA2, hB2]
      _ = N * (b - a) * (b + a) := by ring
      _ = 2 * t * N * (b + a) := by rw [hba2]; ring
  have hnum_le : b * A - a * B ≤ 2 * t * N / B := by
    have hmul_eq : (b * A - a * B) * (b * A + a * B) = 2 * t * N * (b + a) := by
      linarith [hsq_diff]
    have hden_ge : (b + a) * B ≤ b * A + a * B := by
      have : b * B ≤ b * A := mul_le_mul_of_nonneg_left hBA (ha0.trans hab)
      linarith
    have hnonneg : 0 ≤ b * A - a * B := by
      rw [← sub_nonneg]
      have : a * B ≤ b * A := mul_le_mul hab hBA hBpos.le (ha0.trans hab)
      linarith
    have h1 : (b * A - a * B) * ((b + a) * B) ≤ 2 * t * N * (b + a) := by
      calc (b * A - a * B) * ((b + a) * B)
          ≤ (b * A - a * B) * (b * A + a * B) := mul_le_mul_of_nonneg_left hden_ge hnonneg
        _ = 2 * t * N * (b + a) := hmul_eq
    have h2 : (b * A - a * B) * B ≤ 2 * t * N := by
      have h1' : ((b * A - a * B) * B) * (b + a) ≤ (2 * t * N) * (b + a) := by linarith
      exact le_of_mul_le_mul_right h1' hba_pos
    exact (le_div_iff₀ hBpos).mpr h2
  have hratio_le : b / B - a / A ≤ 2 * t * N / (A * B ^ 2) := by
    have hdiff_eq : b / B - a / A = (b * A - a * B) / (A * B) := by
      field_simp
    rw [hdiff_eq]
    calc (b * A - a * B) / (A * B) ≤ (2 * t * N / B) / (A * B) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 2 * t * N / (A * B ^ 2) := by field_simp
  have hB2_ge : δ * R ≤ B ^ 2 := by
    have hB2 : B ^ 2 = N - b ^ 2 := Real.sq_sqrt hpos.2.le
    have hN2 : N = R ^ 2 := (Real.sq_sqrt hN).symm
    have h1 : δ ≤ R - b := by simp only [δ]; linarith
    have h2 : R ≤ R + b := by linarith [ha0.trans hab]
    have hnonneg2 : 0 ≤ R := Real.sqrt_nonneg N
    calc δ * R ≤ (R - b) * (R + b) := mul_le_mul h1 h2 hnonneg2 (by linarith [hb_le])
      _ = R ^ 2 - b ^ 2 := by ring
      _ = B ^ 2 := by rw [← hN2, hB2]
  have hAB2_ge : δ ^ ((3 : ℝ) / 2) * N ^ ((3 : ℝ) / 4) ≤ A * B ^ 2 := by
    have hB3_le : B ^ 3 ≤ A * B ^ 2 := by nlinarith [sq_nonneg B]
    have hrpow_δ : δ ^ ((3 : ℝ) / 2) = δ * Real.sqrt δ := by
      have heq : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [heq, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
    have hrpow_N : N ^ ((3 : ℝ) / 4) = R * Real.sqrt R := by
      have hR_rpow : R = N ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow N
      have hsR_rpow : Real.sqrt R = N ^ (1 / (4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, hR_rpow, ← Real.rpow_mul hN]
        norm_num
      rw [hsR_rpow, hR_rpow, ← Real.rpow_add hNpos]
      norm_num
    have hB_ge : Real.sqrt (δ * R) ≤ B := by
      rw [← Real.sqrt_sq hBpos.le]
      exact Real.sqrt_le_sqrt hB2_ge
    calc δ ^ ((3 : ℝ) / 2) * N ^ ((3 : ℝ) / 4)
        = (δ * R) * Real.sqrt (δ * R) := by
          rw [hrpow_δ, hrpow_N, Real.sqrt_mul (by linarith)]
          ring
      _ ≤ B ^ 2 * B := mul_le_mul hB2_ge hB_ge (Real.sqrt_nonneg _) (by positivity)
      _ = B ^ 3 := by ring
      _ ≤ A * B ^ 2 := hB3_le
  have hN_rpow : N / N ^ ((3 : ℝ) / 4) = N ^ ((1 : ℝ) / 4) := by
    calc N / N ^ ((3 : ℝ) / 4) = N ^ (1 : ℝ) / N ^ ((3 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = N ^ ((1 : ℝ) - 3 / 4) := (Real.rpow_sub hNpos 1 (3 / 4)).symm
      _ = N ^ ((1 : ℝ) / 4) := by norm_num
  have hbound : 2 * t * N / (A * B ^ 2) ≤ 2 * t * (N ^ ((1 : ℝ) / 4) / δ ^ ((3 : ℝ) / 2)) := by
    have ht0 : 0 ≤ 2 * t * N := mul_nonneg (mul_nonneg zero_le_two ht.1) hN
    have hden_pos : 0 < δ ^ ((3 : ℝ) / 2) * N ^ ((3 : ℝ) / 4) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hNpos _)
    calc 2 * t * N / (A * B ^ 2) ≤ 2 * t * N / (δ ^ ((3 : ℝ) / 2) * N ^ ((3 : ℝ) / 4)) :=
          div_le_div_of_nonneg_left ht0 hden_pos hAB2_ge
      _ = 2 * t * ((N / N ^ ((3 : ℝ) / 4)) / δ ^ ((3 : ℝ) / 2)) := by ring
      _ = 2 * t * (N ^ ((1 : ℝ) / 4) / δ ^ ((3 : ℝ) / 2)) := by rw [hN_rpow]
  rw [hneg_eq]
  exact hratio_le.trans hbound

/-- **Oscillation estimate, interior range** (`\label{lem:oscillation}`, first part):
if `2k + 2 ≤ √N - 1`, then `Δ_{G_{k,N}} ≤ N^{1/4} / (√N - (2k + 2))^{3/2}`. -/
theorem oscillationOnUnitOpen_pairHeightSum_le_of_le {k : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hk : 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1) :
    oscillationOnUnitOpen (pairHeightSum k N) ≤
      N ^ ((1 : ℝ) / 4) / (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ ((3 : ℝ) / 2) := by
  let C : ℝ := N ^ ((1 : ℝ) / 4) / (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ ((3 : ℝ) / 2)
  let g : ℝ → ℝ := fun t ↦ pairHeightSum k N (1 - t)
  let g' : ℝ → ℝ := fun t ↦
    (2 * (k : ℝ) + 1 - t) / Real.sqrt (N - (2 * (k : ℝ) + 1 - t) ^ 2) -
      (2 * (k : ℝ) + 1 + t) / Real.sqrt (N - (2 * (k : ℝ) + 1 + t) ^ 2)
  have hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      have hpos := sq_sub_sqrt_pos_of_mem hN hk
        (show t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact (Real.sqrt_pos.mpr hpos.1).ne'
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      have hpos := sq_sub_sqrt_pos_of_mem hN hk
        (show t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact (Real.sqrt_pos.mpr hpos.2).ne'
  have hpair : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      |pairHeightSum k N u - pairHeightSum k N v| ≤ C := by
    intro u hu v hv
    let t₁ : ℝ := 1 - u
    let t₂ : ℝ := 1 - v
    have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hdiff_le : ∀ r s : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 → r ≤ s →
        |g r - g s| ≤ C := by
      intro r s hr hs hrs
      have hsubIcc : Set.uIcc r s ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hrs]
        exact Set.Icc_subset_Icc hr.1 hs.2
      have hderiv : ∀ t ∈ Set.uIcc r s, HasDerivAt g (g' t) t :=
        fun t ht ↦ hasDerivAt_pairHeightSum_symm hN hk (hsubIcc ht)
      have hint : IntervalIntegrable g' MeasureTheory.volume r s :=
        (hg'_cont.mono hsubIcc).intervalIntegrable
      have hftc : g s - g r = ∫ t in r..s, g' t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      have hgrs : g r - g s = ∫ t in r..s, (-g' t) := by
        rw [intervalIntegral.integral_neg, ← hftc]; ring
      have h0 : 0 ≤ g r - g s := by
        rw [hgrs]
        refine intervalIntegral.integral_nonneg hrs fun t ht ↦ ?_
        exact (deriv_pairHeightSum_symm_bounds hN hk (hsubIcc (Set.Icc_subset_uIcc ht))).1
      have hint_2t : IntervalIntegrable (fun t : ℝ ↦ 2 * t * C) MeasureTheory.volume r s :=
        Continuous.intervalIntegrable (by fun_prop) r s
      have hle_rs : ∫ t in r..s, (-g' t) ≤ ∫ t in r..s, 2 * t * C := by
        refine intervalIntegral.integral_mono_on hrs hint.neg hint_2t fun t ht ↦ ?_
        exact (deriv_pairHeightSum_symm_bounds hN hk (Set.Icc_subset_Icc hr.1 hs.2 ht)).2
      have hval_rs : ∫ t in r..s, 2 * t * C = (s ^ 2 - r ^ 2) * C := by
        have hd : ∀ t ∈ Set.uIcc r s, HasDerivAt (fun x : ℝ ↦ x ^ 2 * C) (2 * t * C) t := by
          intro t _
          convert (hasDerivAt_pow 2 t).mul_const C using 1
          push_cast
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_2t]
        ring
      have hC0 : 0 ≤ C := by
        have hδ0 : 0 < Real.sqrt N - (2 * (k : ℝ) + 2) := by linarith
        positivity
      have hsr_le : s ^ 2 - r ^ 2 ≤ 1 := by nlinarith [hr.1, hs.2]
      have hC_le : (s ^ 2 - r ^ 2) * C ≤ C := by nlinarith
      rw [abs_of_nonneg h0, hgrs]
      exact hle_rs.trans (hval_rs ▸ hC_le)
    have hgu : pairHeightSum k N u = g t₁ := by simp only [g, t₁, sub_sub_cancel]
    have hgv : pairHeightSum k N v = g t₂ := by simp only [g, t₂, sub_sub_cancel]
    rw [hgu, hgv]
    rcases le_total t₁ t₂ with h | h
    · exact hdiff_le t₁ t₂ ht₁ ht₂ h
    · rw [abs_sub_comm]
      exact hdiff_le t₂ t₁ ht₂ ht₁ h
  rw [oscillationOnUnitOpen_def]
  have hne : (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨pairHeightSum k N (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
  have hsup_le : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      sSup (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) - pairHeightSum k N v ≤ C := by
    intro v hv
    have hle : sSup (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) ≤ pairHeightSum k N v + C := by
      refine csSup_le hne ?_
      rintro _ ⟨u, hu, rfl⟩
      linarith [(abs_le.mp (hpair u hu v hv)).2]
    linarith
  have hle_inf : sSup (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) - C ≤
      sInf (pairHeightSum k N '' Set.Ioo (0 : ℝ) 1) := by
    refine le_csInf hne ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [hsup_le v hv]
  linarith

/-- **Oscillation estimate, boundary range** (`\label{lem:oscillation}`, second part):
if `√N - 3 < 2k < √N`, then `Δ_{G_{k,N}} ≤ 6 N^{1/4}`. -/
theorem oscillationOnUnitOpen_pairHeightSum_le_of_mem {k : ℕ} {N : ℝ} (hN : 0 ≤ N)
    (hk₁ : Real.sqrt N - 3 < 2 * (k : ℝ)) (_hk₂ : 2 * (k : ℝ) < Real.sqrt N) :
    oscillationOnUnitOpen (pairHeightSum k N) ≤ 6 * N ^ ((1 : ℝ) / 4) := by
  let R : ℝ := Real.sqrt N
  have hR4 : Real.sqrt R = N ^ ((1 : ℝ) / 4) := by
    change Real.sqrt (Real.sqrt N) = N ^ ((1 : ℝ) / 4)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN]
    norm_num
  rcases le_or_gt R 3 with hR3 | hR3
  · have hrange : ∀ u ∈ Set.Ioo (0 : ℝ) 1, pairHeightSum k N u ∈ Set.Icc (0 : ℝ) (2 * R) := by
      intro u _
      refine ⟨pairHeightSum_nonneg k N u, ?_⟩
      rw [pairHeightSum_def]
      have h1 := circHeight_le_sqrt N (2 * (k : ℝ) + u)
      have h2 := circHeight_le_sqrt N (2 * (k : ℝ) + 2 - u)
      rw [max_eq_left hN] at h1 h2
      linarith
    have hosc : oscillationOnUnitOpen (pairHeightSum k N) ≤ 2 * R := by
      simpa [sub_zero] using oscillationOnUnitOpen_le_of_mem_Icc hrange
    have hR0 : 0 ≤ R := Real.sqrt_nonneg N
    have h2R : 2 * R ≤ 6 * Real.sqrt R := by
      have hR_le : Real.sqrt R ≤ 3 := by
        calc Real.sqrt R ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hR3
          _ ≤ 3 := by
              rw [Real.sqrt_le_iff]
              exact ⟨by positivity, by norm_num⟩
      calc 2 * R = 2 * (Real.sqrt R * Real.sqrt R) := by rw [Real.mul_self_sqrt hR0]
        _ ≤ 2 * (3 * Real.sqrt R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hR_le (Real.sqrt_nonneg R)) zero_le_two
        _ = 6 * Real.sqrt R := by ring
    exact hosc.trans (h2R.trans_eq (by rw [hR4]))
  · have hbound : ∀ x : ℝ, R - 3 < x → circHeight N x ≤ 3 * Real.sqrt R := by
      intro x hx
      rw [circHeight_def]
      have hN_sq : N = R ^ 2 := (Real.sq_sqrt hN).symm
      have hx2 : (R - 3) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.le
      have hsub : N - x ^ 2 ≤ 6 * R := by nlinarith
      have hmax : max (N - x ^ 2) 0 ≤ 9 * R :=
        max_le (hsub.trans (by linarith [Real.sqrt_nonneg N])) (by positivity)
      calc Real.sqrt (max (N - x ^ 2) 0) ≤ Real.sqrt (9 * R) := Real.sqrt_le_sqrt hmax
        _ = Real.sqrt (3 ^ 2 * R) := by norm_num
        _ = 3 * Real.sqrt R := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hrange : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        pairHeightSum k N u ∈ Set.Icc (0 : ℝ) (6 * Real.sqrt R) := by
      intro u hu
      refine ⟨pairHeightSum_nonneg k N u, ?_⟩
      rw [pairHeightSum_def]
      have h1 := hbound (2 * (k : ℝ) + u) (by linarith [hu.1])
      have h2 := hbound (2 * (k : ℝ) + 2 - u) (by linarith [hu.2])
      linarith
    have hosc := oscillationOnUnitOpen_le_of_mem_Icc hrange
    rw [sub_zero, hR4] at hosc
    exact hosc

end OscillationEstimate

/-! ### 4. Coordinate Bounds `c_k(N)` and Sum-of-Squares Estimate -/

section SquareSum

/-- Coordinate difference bound `c_k(N)` defined piecewise before `\label{lem:square-sum}`. -/
noncomputable def coordDiffBound (N : ℝ) (k : ℕ) : ℝ :=
  if 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1 then
    28 + 2 * N ^ ((1 : ℝ) / 4) * (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ (-(3 : ℝ) / 2)
  else if 2 * (k : ℝ) < Real.sqrt N then
    28 + 12 * N ^ ((1 : ℝ) / 4)
  else 0

/-- Definitional unfolding of `coordDiffBound`. -/
theorem coordDiffBound_def (N : ℝ) (k : ℕ) :
    coordDiffBound N k =
      if 2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1 then
        28 + 2 * N ^ ((1 : ℝ) / 4) * (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ (-(3 : ℝ) / 2)
      else if 2 * (k : ℝ) < Real.sqrt N then
        28 + 12 * N ^ ((1 : ℝ) / 4)
      else 0 := rfl

/-- Nonnegativity of `coordDiffBound N k` for `N ≥ 0`. -/
theorem coordDiffBound_nonneg {N : ℝ} (hN : 0 ≤ N) (k : ℕ) : 0 ≤ coordDiffBound N k := by
  rw [coordDiffBound_def]
  have hN4 : 0 ≤ N ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hN _
  split_ifs with h1 _
  · have hδ : 0 ≤ Real.sqrt N - (2 * (k : ℝ) + 2) := by linarith
    have hδp : 0 ≤ (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_nonneg hδ _
    positivity
  · positivity
  · exact le_rfl

/-- Explicit absolute constant `C_0 = 4000` in `\label{lem:square-sum}`. -/
def coordSumSqConst : ℝ := 4000

/-- Definitional unfolding of `coordSumSqConst`. -/
theorem coordSumSqConst_def : coordSumSqConst = 4000 := rfl

/-- **Single-coordinate bounded-differences bound** (`\label{lem:square-sum}`, first claim):
fixing `u l` for `l ≠ k`, changing `u k` in `(0, 1)` changes `S(N)` by at most `c_k(N)`. -/
theorem pairSquareCount_sub_le_coordDiffBound {u u' : ℕ → ℝ}
    (hu : ∀ l : ℕ, u l ∈ Set.Ioo (0 : ℝ) 1) (hu' : ∀ l : ℕ, u' l ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (heq : ∀ l : ℕ, l ≠ k → u l = u' l) {N : ℝ} (hN : 0 ≤ N) :
    |(pairSquareCount (pairedSeq u) N : ℝ) - (pairSquareCount (pairedSeq u') N : ℝ)| ≤
      coordDiffBound N k := by
  rw [coordDiffBound_def]
  split_ifs with h1 h2
  · have hcc := pairSquareCount_sub_le_of_eq_ne hu hu' heq N
    have hosc := oscillationOnUnitOpen_pairHeightSum_le_of_le hN h1
    have hδ : 0 < Real.sqrt N - (2 * (k : ℝ) + 2) := by linarith
    have hrpow : (Real.sqrt N - (2 * (k : ℝ) + 2)) ^ (-(3 : ℝ) / 2) =
        ((Real.sqrt N - (2 * (k : ℝ) + 2)) ^ ((3 : ℝ) / 2))⁻¹ := by
      have he : -(3 : ℝ) / 2 = -((3 : ℝ) / 2) := by ring
      rw [he, Real.rpow_neg hδ.le]
    rw [hrpow, mul_assoc, ← div_eq_mul_inv]
    linarith
  · have hcc := pairSquareCount_sub_le_of_eq_ne hu hu' heq N
    have hk₁ : Real.sqrt N - 3 < 2 * (k : ℝ) := by linarith
    have hosc := oscillationOnUnitOpen_pairHeightSum_le_of_mem hN hk₁ h2
    linarith
  · have hk_ge : Real.sqrt N ≤ 2 * (k : ℝ) := le_of_not_gt h2
    rw [pairSquareCount_eq_of_eq_ne_of_le hu hu' heq hN hk_ge, sub_self, abs_zero]

private lemma sum_inv_odd_cube_le (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 ≤ 2 := by
  rw [Finset.sum_range_succ']
  have h0 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) ^ 3 = 1 := by norm_num
  rw [h0]
  have htail : ∑ j ∈ Finset.range m, (1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
      ∑ j ∈ Finset.range m,
        ((1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hden : 4 * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ (2 * ((j : ℝ) + 1) + 1) ^ 3 := by
      have hdiff : (2 * ((j : ℝ) + 1) + 1) ^ 3 - 4 * ((j : ℝ) + 1) * ((j : ℝ) + 2) =
          8 * ((j : ℝ) + 1) ^ 3 + 8 * ((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1) + 1 := by ring
      have h3 : 0 ≤ ((j : ℝ) + 1) ^ 3 := pow_nonneg (by positivity) 3
      linarith [h3, sq_nonneg ((j : ℝ) + 1)]
    have h1 : (1 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
        1 / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      push_cast
      exact one_div_le_one_div_of_le (by positivity) hden
    have h2 : (1 : ℝ) / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    linarith
  have htel : ∑ j ∈ Finset.range m,
      ((1 / 4 : ℝ) * (1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1))) =
      (1 / 4 : ℝ) * (1 - 1 / ((m : ℝ) + 1)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) m]
    simp
  have hpos : 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  linarith

/-- **Sum-of-squares coordinate bound** (`\label{lem:square-sum}`, second claim):
for every `N ≥ 1` and `M : ℕ`, `∑_{k < M} c_k(N)^2 ≤ 4000 √N`. -/
theorem sum_coordDiffBound_sq_le {N : ℝ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.range M, coordDiffBound N k ^ 2 ≤ coordSumSqConst * Real.sqrt N := by
  let R : ℝ := Real.sqrt N
  have hR_ge : 1 ≤ R := (Real.sqrt_one ▸ Real.sqrt_le_sqrt hN)
  have hN0 : 0 ≤ N := by linarith
  have hR4 : Real.sqrt R = N ^ ((1 : ℝ) / 4) := by
    change Real.sqrt (Real.sqrt N) = N ^ ((1 : ℝ) / 4)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0]
    norm_num
  let S₁ : Finset ℕ := (Finset.range M).filter fun k ↦ 2 * (k : ℝ) + 2 ≤ R - 1
  let S₂ : Finset ℕ := (Finset.range M).filter fun k ↦ ¬ (2 * (k : ℝ) + 2 ≤ R - 1) ∧
    2 * (k : ℝ) < R
  have hsplit : ∑ k ∈ Finset.range M, coordDiffBound N k ^ 2 =
      ∑ k ∈ S₁, coordDiffBound N k ^ 2 + ∑ k ∈ S₂, coordDiffBound N k ^ 2 := by
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S₁, S₂, Finset.mem_filter] at hk1 hk2
      exact hk2.2.1 hk1.2
    have hzero : ∀ k ∈ Finset.range M, k ∉ S₁ ∪ S₂ → coordDiffBound N k ^ 2 = 0 := by
      intro k hk hnot
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, hk, true_and, not_or, not_and,
        not_lt, R] at hnot
      have hlt : ¬ (2 * (k : ℝ) < Real.sqrt N) := not_lt.mpr (hnot.2 hnot.1)
      simp only [coordDiffBound_def, hnot.1, hlt, ↓reduceIte]
      norm_num
    rw [← Finset.sum_union hdisj]
    exact (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) hzero).symm
  have hS₁ : ∑ k ∈ S₁, coordDiffBound N k ^ 2 ≤ 800 * R := by
    by_cases hne : S₁.Nonempty
    · let k₀ : ℕ := S₁.max' hne
      have hk₀_mem : k₀ ∈ S₁ := S₁.max'_mem hne
      have hk₀_le : ∀ k ∈ S₁, k ≤ k₀ := fun k hk ↦ S₁.le_max' k hk
      have hk₀_cond : 2 * (k₀ : ℝ) + 2 ≤ R - 1 := (Finset.mem_filter.mp hk₀_mem).2
      have hcard_le : (S₁.card : ℝ) ≤ R / 2 := by
        have hsub : S₁ ⊆ Finset.range (k₀ + 1) := fun k hk ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hk₀_le k hk))
        have hc : S₁.card ≤ k₀ + 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hcR : (S₁.card : ℝ) ≤ (k₀ : ℝ) + 1 := by exact_mod_cast hc
        linarith
      have hterm : ∀ k ∈ S₁, coordDiffBound N k ^ 2 ≤
          1568 + 8 * R * (1 / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3) := by
        intro k hk
        have hkc : 2 * (k : ℝ) + 2 ≤ R - 1 := (Finset.mem_filter.mp hk).2
        have hkle : k ≤ k₀ := hk₀_le k hk
        let δ : ℝ := R - (2 * (k : ℝ) + 2)
        have hδ_ge : 1 + 2 * ((k₀ - k : ℕ) : ℝ) ≤ δ := by
          have hsub_cast : ((k₀ - k : ℕ) : ℝ) = (k₀ : ℝ) - (k : ℝ) := Nat.cast_sub hkle
          rw [hsub_cast]
          dsimp [δ]
          linarith
        have hδ_pos : 0 < δ := by
          linarith [Nat.cast_nonneg (α := ℝ) (k₀ - k)]
        have hc_eq : coordDiffBound N k = 28 + 2 * N ^ ((1 : ℝ) / 4) * δ ^ (-(3 : ℝ) / 2) := by
          simp only [coordDiffBound_def, R] at hkc ⊢
          simp only [hkc, ↓reduceIte, δ, R]
        have hsq_le : coordDiffBound N k ^ 2 ≤
            2 * (28 : ℝ) ^ 2 + 2 * (2 * N ^ ((1 : ℝ) / 4) * δ ^ (-(3 : ℝ) / 2)) ^ 2 := by
          rw [hc_eq]
          nlinarith [sq_nonneg (28 - 2 * N ^ ((1 : ℝ) / 4) * δ ^ (-(3 : ℝ) / 2))]
        have hN2 : (N ^ ((1 : ℝ) / 4)) ^ 2 = R := by
          rw [← hR4, Real.sq_sqrt (by linarith)]
        have hδ3 : (δ ^ (-(3 : ℝ) / 2)) ^ 2 = 1 / δ ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]
          have he : (-(3 : ℝ) / 2) * (2 : ℕ) = -(3 : ℝ) := by norm_num
          rw [he, Real.rpow_neg hδ_pos.le, ← one_div]
          norm_cast
        have hpow_le : 1 / δ ^ 3 ≤ 1 / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc coordDiffBound N k ^ 2
            ≤ 1568 + 8 * (N ^ ((1 : ℝ) / 4)) ^ 2 * (δ ^ (-(3 : ℝ) / 2)) ^ 2 := by linarith
          _ = 1568 + 8 * R * (1 / δ ^ 3) := by rw [hN2, hδ3]
          _ ≤ 1568 + 8 * R * (1 / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3) := by
              gcongr
      have hsum_inv : ∑ k ∈ S₁, (1 : ℝ) / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3 ≤ 2 := by
        have hinj : ∀ k₁ ∈ S₁, ∀ k₂ ∈ S₁, k₀ - k₁ = k₀ - k₂ → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ heq
          have h1 := hk₀_le k₁ hk₁
          have h2 := hk₀_le k₂ hk₂
          omega
        have hmap : ∀ k ∈ S₁, k₀ - k ∈ Finset.range (k₀ + 1) := fun k _ ↦
          Finset.mem_range.mpr (by omega)
        have himg : ∑ j ∈ S₁.image (k₀ - ·), (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 =
            ∑ k ∈ S₁, (1 : ℝ) / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3 :=
          Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hinj k₁ hk₁ k₂ hk₂ heq)
        have hle_range : ∑ j ∈ S₁.image (k₀ - ·), (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 ≤
            ∑ j ∈ Finset.range (k₀ + 1), (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ ↦ by positivity)
        exact himg.symm.trans_le (hle_range.trans (sum_inv_odd_cube_le k₀))
      calc ∑ k ∈ S₁, coordDiffBound N k ^ 2
          ≤ ∑ k ∈ S₁, (1568 + 8 * R * (1 / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3)) :=
            Finset.sum_le_sum hterm
        _ = 1568 * (S₁.card : ℝ) + 8 * R * ∑ k ∈ S₁, 1 / (2 * ((k₀ - k : ℕ) : ℝ) + 1) ^ 3 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            ring
        _ ≤ 1568 * (R / 2) + 8 * R * 2 := by
            gcongr
        _ = 800 * R := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  have hS₂ : ∑ k ∈ S₂, coordDiffBound N k ^ 2 ≤ 3200 * R := by
    by_cases hne : S₂.Nonempty
    · let k₀ : ℕ := S₂.min' hne
      have hk₀_mem : k₀ ∈ S₂ := S₂.min'_mem hne
      have hk₀_cond := (Finset.mem_filter.mp hk₀_mem).2
      have hcard_le : S₂.card ≤ 2 := by
        have hsub : S₂ ⊆ {k₀, k₀ + 1} := by
          intro k hk
          have hk_ge : k₀ ≤ k := S₂.min'_le k hk
          have hk_lt : 2 * (k : ℝ) < R := (Finset.mem_filter.mp hk).2.2
          have hk_gap : 2 * (k : ℝ) < 2 * (k₀ : ℝ) + 3 := by linarith [hk₀_cond.1]
          have hgap_nat : 2 * k < 2 * k₀ + 3 := by exact_mod_cast hk_gap
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
      have hterm : ∀ k ∈ S₂, coordDiffBound N k ^ 2 ≤ 1600 * R := by
        intro k hk
        have hcond := (Finset.mem_filter.mp hk).2
        have hc_eq : coordDiffBound N k = 28 + 12 * N ^ ((1 : ℝ) / 4) := by
          simp only [coordDiffBound_def, R] at hcond ⊢
          simp only [hcond.1, hcond.2, ↓reduceIte]
        have hR4_ge : 1 ≤ N ^ ((1 : ℝ) / 4) := by
          rw [← hR4]
          exact Real.sqrt_one ▸ Real.sqrt_le_sqrt hR_ge
        have hc_le : coordDiffBound N k ≤ 40 * N ^ ((1 : ℝ) / 4) := by
          rw [hc_eq]; linarith
        have hN2 : (N ^ ((1 : ℝ) / 4)) ^ 2 = R := by
          rw [← hR4, Real.sq_sqrt (by linarith)]
        calc coordDiffBound N k ^ 2 ≤ (40 * N ^ ((1 : ℝ) / 4)) ^ 2 :=
              sq_le_sq' (by linarith [coordDiffBound_nonneg hN0 k]) hc_le
          _ = 1600 * (N ^ ((1 : ℝ) / 4)) ^ 2 := by ring
          _ = 1600 * R := by rw [hN2]
      calc ∑ k ∈ S₂, coordDiffBound N k ^ 2 ≤ ∑ _ ∈ S₂, (1600 * R) := Finset.sum_le_sum hterm
        _ = (S₂.card : ℝ) * (1600 * R) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1600 * R) := by
            gcongr
            exact_mod_cast hcard_le
        _ = 3200 * R := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  rw [hsplit, coordSumSqConst_def]
  linarith

/-- **Infinite sum-of-squares coordinate bound** (`\label{lem:square-sum}`, second claim):
for every `N ≥ 1`, `k ↦ c_k(N)^2` is summable and `∑' k, c_k(N)^2 ≤ 4000 √N`. -/
theorem tsum_coordDiffBound_sq_le {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun k : ℕ ↦ coordDiffBound N k ^ 2) ∧
      ∑' k : ℕ, coordDiffBound N k ^ 2 ≤ coordSumSqConst * Real.sqrt N := by
  let M : ℕ := Nat.floor (Real.sqrt N / 2) + 1
  have hM : Real.sqrt N / 2 < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one _
  have hsupp : ∀ k : ℕ, k ∉ Finset.range M → coordDiffBound N k ^ 2 = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hk_ge : Real.sqrt N ≤ 2 * (k : ℝ) := by
      have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h1 : ¬ (2 * (k : ℝ) + 2 ≤ Real.sqrt N - 1) := by linarith
    have h2 : ¬ (2 * (k : ℝ) < Real.sqrt N) := not_lt.mpr hk_ge
    simp only [coordDiffBound_def, h1, h2, ↓reduceIte]
    norm_num
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  exact sum_coordDiffBound_sq_le hN M

end SquareSum

end Papers.arxiv_2609_27673
