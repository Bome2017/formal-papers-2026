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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarLowerBoundLemmas

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of Sparsity Analysis for Opposite-Sides Planar `(3 + ε)`-Spanners

Formalization of Section 3.2 (`ssec:tight`, Proposition `pro:tight`) of
"Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`):

* **Opposite-sides grid**: `tightCount`, `tightRed`, `tightBlue`, `tight_oppositeSides`,
  `card_tightRed`, `card_tightBlue`, `card_tight_union`, `tight_matching_y`,
  `tightRed_consecutive_spacing`, and `tightBlue_consecutive_spacing`.
* **Multi-scale rectangle spanner**: `tightRectHeight`, `tightStep`, `tightMaxLevel`,
  `tightMaxCol`, `tightStrip`, and `tightSpanner`.
* **Stretch and sparsity**: `tightSpanner_le`, `tightSpanner_isSpanner`,
  `card_tightSpanner_edges_le`, and `exists_planar_tight_opposite_sides_three_add_eps_spanner`.

## Main declarations

* `Papers.arxiv_2607_10062.tightCount`, `Papers.arxiv_2607_10062.tightRed`,
  `Papers.arxiv_2607_10062.tightBlue`
* `Papers.arxiv_2607_10062.tightRectHeight`, `Papers.arxiv_2607_10062.tightStep`,
  `Papers.arxiv_2607_10062.tightMaxLevel`, `Papers.arxiv_2607_10062.tightSpanner`
* `Papers.arxiv_2607_10062.tightSpanner_le`, `Papers.arxiv_2607_10062.tightSpanner_isSpanner`
* `Papers.arxiv_2607_10062.card_tightSpanner_edges_le`
* `Papers.arxiv_2607_10062.exists_planar_tight_opposite_sides_three_add_eps_spanner`
-/

public section

namespace Papers.arxiv_2607_10062

section Configuration

/-- Number of points per side `⌈√(1 / ε)⌉` in the tightness construction. -/
@[expose] noncomputable def tightCount (ε : ℝ) : ℕ := Nat.ceil (Real.sqrt (1 / ε))

/-- `tightCount ε` midpoint-spaced red points on `{0} × [0, 1]`. -/
@[expose] noncomputable def tightRed (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range (tightCount ε)).image fun p : ℕ => mkR2 0 (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ))

/-- `tightCount ε` midpoint-spaced blue points on `{1} × [0, 1]`. -/
@[expose] noncomputable def tightBlue (ε : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range (tightCount ε)).image fun p : ℕ => mkR2 1 (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ))

/-- Positivity of `tightCount ε` for `0 < ε`. -/
theorem tightCount_pos {ε : ℝ} (hε : 0 < ε) : 0 < tightCount ε :=
  Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (div_pos one_pos hε))

/-- Lower bound `√(1 / ε) ≤ tightCount ε`. -/
theorem sqrt_inv_le_tightCount (ε : ℝ) : Real.sqrt (1 / ε) ≤ (tightCount ε : ℝ) := Nat.le_ceil _

private noncomputable def tightSide (x : ℝ) (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image fun p : ℕ => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))

private theorem tightSide_coords {x : ℝ} {m : ℕ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ tightSide x m) : q 0 = x ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  rw [Finset.mem_range] at hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hp_le : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hp
  exact ⟨mkR2_apply_zero _ _, by rw [mkR2_apply_one]; positivity,
    by rw [mkR2_apply_one, div_le_one hm_pos]; linarith⟩

private theorem card_tightSide (x : ℝ) (m : ℕ) : (tightSide x m).card = m := by
  by_cases hm : m = 0
  · subst hm; simp [tightSide]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hinj : Function.Injective (fun p : ℕ => mkR2 x (((p : ℝ) + 1 / 2) / (m : ℝ))) :=
    fun p₁ p₂ h => Nat.cast_injective (R := ℝ) <| by
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
      simp only [mkR2_apply_one] at h1
      have h2 := (div_left_inj₀ hm_ne).mp h1
      linarith
  rw [tightSide, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- `tightRed ε` and `tightBlue ε` lie on opposite vertical sides of `[0, 1] ^ 2`. -/
theorem tight_oppositeSides (ε : ℝ) : IsUnitSquareOppositeSides (tightRed ε) (tightBlue ε) :=
  ⟨fun _ hr => tightSide_coords hr, fun _ hb => tightSide_coords hb⟩

/-- Exact cardinality of `tightRed ε`. -/
theorem card_tightRed (ε : ℝ) : (tightRed ε).card = tightCount ε :=
  card_tightSide 0 (tightCount ε)

/-- Exact cardinality of `tightBlue ε`. -/
theorem card_tightBlue (ε : ℝ) : (tightBlue ε).card = tightCount ε :=
  card_tightSide 1 (tightCount ε)

/-- Exact cardinality of `tightRed ε ∪ tightBlue ε`. -/
theorem card_tight_union (ε : ℝ) : (tightRed ε ∪ tightBlue ε).card = 2 * tightCount ε := by
  rw [Finset.card_union_of_disjoint
      (disjoint_of_isUnitSquareOppositeSides (tight_oppositeSides ε)),
    card_tightRed, card_tightBlue]; ring

/-- Horizontal matching correspondence between `tightRed ε` and `tightBlue ε`. -/
theorem tight_matching_y (ε : ℝ) :
    (∀ r ∈ tightRed ε, mkR2 1 (r 1) ∈ tightBlue ε) ∧
      (∀ b ∈ tightBlue ε, mkR2 0 (b 1) ∈ tightRed ε) :=
  ⟨fun _ hr => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_image.mpr ⟨p, hp, by simp⟩,
   fun _ hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb; exact Finset.mem_image.mpr ⟨p, hp, by simp⟩⟩

private theorem tightSide_consecutive_spacing (x : ℝ) {ε : ℝ} {p : ℕ} (hp : p + 1 < tightCount ε) :
    dist (mkR2 x ((((p + 1 : ℕ) : ℝ) + 1 / 2) / (tightCount ε : ℝ)))
      (mkR2 x (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ))) = 1 / (tightCount ε : ℝ) := by
  have hm : (0 : ℝ) < tightCount ε := Nat.cast_pos.mpr (by omega)
  have hdist : ∀ y₁ y₂ : ℝ, dist (mkR2 x y₁) (mkR2 x y₂) = |y₁ - y₂| := fun y₁ y₂ => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  rw [hdist, show ((((p + 1 : ℕ) : ℝ) + 1 / 2) / (tightCount ε : ℝ)) -
      (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ)) = 1 / (tightCount ε : ℝ) by push_cast; ring,
    abs_of_pos (div_pos one_pos hm)]

/-- Consecutive points in `tightRed ε` are separated by distance `1 / tightCount ε`. -/
theorem tightRed_consecutive_spacing {ε : ℝ} {p : ℕ} (hp : p + 1 < tightCount ε) :
    dist (mkR2 0 ((((p + 1 : ℕ) : ℝ) + 1 / 2) / (tightCount ε : ℝ)))
      (mkR2 0 (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ))) = 1 / (tightCount ε : ℝ) :=
  tightSide_consecutive_spacing 0 hp

/-- Consecutive points in `tightBlue ε` are separated by distance `1 / tightCount ε`. -/
theorem tightBlue_consecutive_spacing {ε : ℝ} {p : ℕ} (hp : p + 1 < tightCount ε) :
    dist (mkR2 1 ((((p + 1 : ℕ) : ℝ) + 1 / 2) / (tightCount ε : ℝ)))
      (mkR2 1 (((p : ℝ) + 1 / 2) / (tightCount ε : ℝ))) = 1 / (tightCount ε : ℝ) :=
  tightSide_consecutive_spacing 1 hp

end Configuration

section MultiScaleSpanner

/-- Height `2 ^ (2 ^ j) * √(ε / 24)` of level-`j` rectangles in the tightness spanner. -/
@[expose] noncomputable def tightRectHeight (ε : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 ^ j) * Real.sqrt (ε / 24)

/-- Vertical step `tightRectHeight ε j / 2` between consecutive level-`j` rectangles. -/
@[expose] noncomputable def tightStep (ε : ℝ) (j : ℕ) : ℝ := tightRectHeight ε j / 2

private theorem tightMaxLevel_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, 1 ≤ tightRectHeight ε (j + 1) := by
  have hs : 0 < Real.sqrt (ε / 24) := Real.sqrt_pos.mpr (by positivity)
  let j : ℕ := Nat.ceil (1 / Real.sqrt (ε / 24))
  refine ⟨j, ?_⟩
  have h1 : j ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ 2 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by norm_num)
    (le_trans h1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))
  have hle : 1 / Real.sqrt (ε / 24) ≤ (2 : ℝ) ^ (2 ^ (j + 1)) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans h1 h2)
  rw [tightRectHeight]
  have := mul_le_mul_of_nonneg_right hle hs.le
  rwa [one_div_mul_cancel hs.ne'] at this

/-- Least scale index `j` with `1 ≤ tightRectHeight ε (j + 1)` (or `0` if none exists). -/
noncomputable def tightMaxLevel (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, 1 ≤ tightRectHeight ε (j + 1) then Nat.find h else 0

/-- Maximum strip index `⌊1 / tightStep ε j⌋` at scale `j`. -/
noncomputable def tightMaxCol (ε : ℝ) (j : ℕ) : ℕ := Nat.floor (1 / tightStep ε j)

/-- Points of `S` in `[0, 1] × [i * tightStep ε j, (i + 2) * tightStep ε j]`. -/
noncomputable def tightStrip (ε : ℝ) (j i : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  S.filter fun q => (i : ℝ) * tightStep ε j ≤ q 1 ∧ q 1 ≤ ((i : ℝ) + 2) * tightStep ε j

private theorem tightRectHeight_zero (ε : ℝ) :
    tightRectHeight ε 0 = Real.sqrt (ε / 6) := by
  rw [tightRectHeight, show (2 : ℝ) ^ (2 ^ 0) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    ← Real.sqrt_mul (by norm_num)]; congr 1; ring

private theorem tightRectHeight_one (ε : ℝ) :
    tightRectHeight ε 1 = Real.sqrt (2 * ε / 3) := by
  rw [tightRectHeight, show (2 : ℝ) ^ (2 ^ 1) = Real.sqrt 16 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num,
    ← Real.sqrt_mul (by norm_num)]; congr 1; ring

private theorem tightStep_one (ε : ℝ) : tightStep ε 1 = Real.sqrt (ε / 6) := by
  rw [tightStep, ← tightRectHeight_zero ε, tightRectHeight, tightRectHeight]; ring

private theorem tightRectHeight_succ (ε : ℝ) (j : ℕ) :
    tightRectHeight ε (j + 1) = (2 : ℝ) ^ (2 ^ j) * tightRectHeight ε j := by
  rw [tightRectHeight, tightRectHeight, pow_succ, mul_two, pow_add, mul_assoc]

private theorem tightRectHeight_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < tightRectHeight ε j := by
  rw [tightRectHeight]; positivity

private theorem tightStep_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < tightStep ε j :=
  half_pos (tightRectHeight_pos hε j)

private theorem one_le_tightRectHeight_succ_maxLevel {ε : ℝ} (hε : 0 < ε) :
    1 ≤ tightRectHeight ε (tightMaxLevel ε + 1) := by
  classical
  have hex := tightMaxLevel_exists hε
  rw [tightMaxLevel, dite_eq_left hex]
  exact Nat.find_spec hex

private theorem one_le_tightMaxLevel {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    1 ≤ tightMaxLevel ε := by
  classical
  have hex := tightMaxLevel_exists hε0
  rw [tightMaxLevel, dite_eq_left hex]
  by_contra hlt
  have hspec : 1 ≤ tightRectHeight ε 1 := by
    simpa [show Nat.find hex = 0 by omega] using Nat.find_spec hex
  rw [tightRectHeight_one ε] at hspec
  linarith [(Real.sqrt_lt' one_pos).mpr (show 2 * ε / 3 < 1 ^ 2 by linarith)]

private theorem tightRectHeight_maxLevel_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    tightRectHeight ε (tightMaxLevel ε) < 1 := by
  classical
  have hex := tightMaxLevel_exists hε0; have h1 := one_le_tightMaxLevel hε0 hε1
  rw [tightMaxLevel, dite_eq_left hex] at h1 ⊢
  have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin; exact lt_of_not_ge hmin

private noncomputable def minYPoint {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    EuclideanSpace ℝ (Fin 2) := Classical.choose (S.exists_min_image (fun q => q 1) hS)

private noncomputable def maxYPoint {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    EuclideanSpace ℝ (Fin 2) := Classical.choose (S.exists_max_image (fun q => q 1) hS)

private theorem minYPoint_spec {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    minYPoint hS ∈ S ∧ ∀ q ∈ S, (minYPoint hS) 1 ≤ q 1 :=
  Classical.choose_spec (S.exists_min_image (fun q => q 1) hS)

private theorem maxYPoint_spec {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    maxYPoint hS ∈ S ∧ ∀ q ∈ S, q 1 ≤ (maxYPoint hS) 1 :=
  Classical.choose_spec (S.exists_max_image (fun q => q 1) hS)

private noncomputable def extremaFinset (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if hS : S.Nonempty then {minYPoint hS, maxYPoint hS} else ∅

private theorem extremaFinset_subset (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    extremaFinset S ⊆ S := by
  classical
  unfold extremaFinset; split_ifs with hS
  · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    exact hq.elim (fun h => h ▸ (minYPoint_spec hS).1) (fun h => h ▸ (maxYPoint_spec hS).1)
  · exact Finset.empty_subset S

private theorem card_extremaFinset_le (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (extremaFinset S).card ≤ 2 := by
  classical
  unfold extremaFinset; split_ifs with hS
  · exact le_trans (Finset.card_insert_le _ _) (by simp)
  · simp

private theorem minYPoint_mem_extremaFinset {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) : minYPoint hS ∈ extremaFinset S := by
  classical
  unfold extremaFinset; rw [dite_eq_left hS]; simp

private theorem maxYPoint_mem_extremaFinset {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) : maxYPoint hS ∈ extremaFinset S := by
  classical
  unfold extremaFinset; rw [dite_eq_left hS]; simp

private noncomputable def localEdgeFinset (ε : ℝ) (j i : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let R_ij := tightStrip ε j i (tightRed ε); let B_ij := tightStrip ε j i (tightBlue ε)
  exact ((extremaFinset R_ij ×ˢ B_ij) ∪ (R_ij ×ˢ extremaFinset B_ij)).image fun p => s(p.1, p.2)

private noncomputable def crossEdgeFinset (ε : ℝ) (j i i' : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (extremaFinset (tightStrip ε j i (tightRed ε)) ×ˢ
    extremaFinset (tightStrip ε j i' (tightBlue ε))).image fun p => s(p.1, p.2)

private noncomputable def localEdgesAtLevel (ε : ℝ) (j : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (Finset.range (tightMaxCol ε j + 1)).biUnion (localEdgeFinset ε j)

private noncomputable def crossEdgesAtLevel (ε : ℝ) (j : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let idx := Finset.range (tightMaxCol ε j + 1)
  exact ((idx ×ˢ idx).filter fun p : ℕ × ℕ =>
      Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 2 * 2 ^ (2 ^ j)).biUnion
    fun p => crossEdgeFinset ε j p.1 p.2

private noncomputable def tightEdgeFinset (ε : ℝ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (Finset.range (tightMaxLevel ε + 1)).biUnion fun j =>
    localEdgesAtLevel ε j ∪ crossEdgesAtLevel ε j

/-- Multi-scale axis-aligned rectangle spanner for `tightRed ε` and `tightBlue ε`. -/
noncomputable def tightSpanner (ε : ℝ) : SimpleGraph (EuclideanSpace ℝ (Fin 2)) :=
  SimpleGraph.fromEdgeSet (tightEdgeFinset ε : Set (Sym2 (EuclideanSpace ℝ (Fin 2))))

private theorem mem_bipartite_of_mem_tightEdgeFinset {ε : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2)} (he : s(u, v) ∈ tightEdgeFinset ε) :
    (u ∈ tightRed ε ∧ v ∈ tightBlue ε) ∨ (u ∈ tightBlue ε ∧ v ∈ tightRed ε) := by
  classical
  suffices ∃ a b, a ∈ tightRed ε ∧ b ∈ tightBlue ε ∧ s(a, b) = s(u, v) by
    obtain ⟨a, b, ha, hb, hsym⟩ := this
    exact (Sym2.eq_iff.mp hsym).elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1 ▸ ha, h2 ▸ hb⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨h2 ▸ hb, h1 ▸ ha⟩)
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
  rcases Finset.mem_union.mp hj with hloc | hcross
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hloc
    obtain ⟨⟨a, b⟩, hab, hsym⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp hab with h | h
    · exact ⟨a, b, (Finset.filter_subset _ _) (extremaFinset_subset _ (Finset.mem_product.mp h).1),
        (Finset.filter_subset _ _) (Finset.mem_product.mp h).2, hsym⟩
    · exact ⟨a, b, (Finset.filter_subset _ _) (Finset.mem_product.mp h).1,
        (Finset.filter_subset _ _) (extremaFinset_subset _ (Finset.mem_product.mp h).2), hsym⟩
  · obtain ⟨⟨i, i'⟩, _, hii'⟩ := Finset.mem_biUnion.mp hcross
    obtain ⟨⟨a, b⟩, hab, hsym⟩ := Finset.mem_image.mp hii'
    exact ⟨a, b, (Finset.filter_subset _ _) (extremaFinset_subset _ (Finset.mem_product.mp hab).1),
      (Finset.filter_subset _ _) (extremaFinset_subset _ (Finset.mem_product.mp hab).2), hsym⟩

/-- `tightSpanner ε` is a subgraph of `bipartitePointGraph (tightRed ε) (tightBlue ε)`. -/
theorem tightSpanner_le (ε : ℝ) :
    tightSpanner ε ≤ bipartitePointGraph (tightRed ε) (tightBlue ε) := by
  intro u v huv; rw [tightSpanner, SimpleGraph.fromEdgeSet_adj] at huv
  exact (bipartitePointGraph_adj _ _ _ _).mpr ⟨huv.2, mem_bipartite_of_mem_tightEdgeFinset huv.1⟩

/-- Finiteness of the edge set of `tightSpanner ε`. -/
noncomputable scoped instance fintypeEdgeSetTightSpanner (ε : ℝ) :
    Fintype (tightSpanner ε).edgeSet := by
  classical
  refine (((tightRed ε ×ˢ tightBlue ε).image fun p => s(p.1, p.2)).finite_toSet.subset
    ?_).fintype
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv := tightSpanner_le ε ((SimpleGraph.mem_edgeSet _).mp he)
    rcases ((bipartitePointGraph_adj _ _ _ _).mp huv).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩

private theorem tightSpanner_adj_of_mem {ε : ℝ} {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε) (he : s(r, b) ∈ tightEdgeFinset ε) :
    (tightSpanner ε).Adj r b := by
  rw [tightSpanner, SimpleGraph.fromEdgeSet_adj]
  exact ⟨he, fun h => Finset.disjoint_left.mp
    (disjoint_of_isUnitSquareOppositeSides (tight_oppositeSides ε)) hr (h ▸ hb)⟩

private theorem tightSpanner_adj_local_left {ε : ℝ} {j i : ℕ}
    (hj : j ≤ tightMaxLevel ε) (hi : i ≤ tightMaxCol ε j) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ extremaFinset (tightStrip ε j i (tightRed ε)))
    (hb : b ∈ tightStrip ε j i (tightBlue ε)) : (tightSpanner ε).Adj r b := by
  classical
  refine tightSpanner_adj_of_mem ((Finset.filter_subset _ _) (extremaFinset_subset _ hr))
    ((Finset.filter_subset _ _) hb) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr
      (Nat.lt_succ_of_le hj), Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_image.mpr ⟨(r, b),
          Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hr, hb⟩), rfl⟩⟩)⟩)

private theorem tightSpanner_adj_local_right {ε : ℝ} {j i : ℕ}
    (hj : j ≤ tightMaxLevel ε) (hi : i ≤ tightMaxCol ε j) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ tightStrip ε j i (tightRed ε))
    (hb : b ∈ extremaFinset (tightStrip ε j i (tightBlue ε))) : (tightSpanner ε).Adj r b := by
  classical
  refine tightSpanner_adj_of_mem ((Finset.filter_subset _ _) hr)
    ((Finset.filter_subset _ _) (extremaFinset_subset _ hb)) (Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_image.mpr ⟨(r, b),
          Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hr, hb⟩), rfl⟩⟩)⟩)

private theorem tightSpanner_adj_cross {ε : ℝ} {j i i' : ℕ}
    (hj : j ≤ tightMaxLevel ε) (hi : i ≤ tightMaxCol ε j) (hi' : i' ≤ tightMaxCol ε j)
    (hdiff : Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ 2 * 2 ^ (2 ^ j)) {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ extremaFinset (tightStrip ε j i (tightRed ε)))
    (hb : b ∈ extremaFinset (tightStrip ε j i' (tightBlue ε))) : (tightSpanner ε).Adj r b := by
  classical
  refine tightSpanner_adj_of_mem ((Finset.filter_subset _ _) (extremaFinset_subset _ hr))
    ((Finset.filter_subset _ _) (extremaFinset_subset _ hb)) (Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, i'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hi')⟩, hdiff⟩,
          Finset.mem_image.mpr ⟨(r, b), Finset.mem_product.mpr ⟨hr, hb⟩, rfl⟩⟩)⟩)

end MultiScaleSpanner

section StretchAnalysis

private theorem dist_le_sqrt_one_add_sq {ε : ℝ} {r b : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε) {y : ℝ} (hy : |r 1 - b 1| ≤ y) :
    dist r b ≤ Real.sqrt (1 + y ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_of_oppositeSides (tight_oppositeSides ε) hr hb]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (r 1 - b 1), abs_nonneg (r 1 - b 1)])

private theorem dist_le_of_abs_y_le {ε : ℝ} {r b r' b' : EuclideanSpace ℝ (Fin 2)}
    (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε)
    (hr' : r' ∈ tightRed ε) (hb' : b' ∈ tightBlue ε)
    (hy : |r' 1 - b' 1| ≤ |r 1 - b 1|) : dist r' b' ≤ dist r b := by
  have hle := dist_le_sqrt_one_add_sq hr' hb' hy; rw [sq_abs] at hle
  rwa [← dist_sq_of_oppositeSides (tight_oppositeSides ε) hr hb, Real.sqrt_sq dist_nonneg] at hle

private theorem abs_sub_le_of_mem_tightStrip {ε : ℝ} {j i : ℕ}
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ tightStrip ε j i S₁) (hq : q ∈ tightStrip ε j i S₂) :
    |p 1 - q 1| ≤ tightRectHeight ε j := by
  rw [tightStrip, Finset.mem_filter] at hp hq; rw [abs_le]
  have hs : 2 * tightStep ε j = tightRectHeight ε j := by rw [tightStep]; ring
  constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2, hs]

private theorem exists_scale_bracket {f : ℕ → ℝ} {N : ℕ} {x : ℝ}
    (h0 : f 0 < x) (hN : x ≤ f (N + 1)) : ∃ j ≤ N, f j < x ∧ x ≤ f (j + 1) := by
  induction N with
  | zero => exact ⟨0, le_rfl, h0, hN⟩
  | succ n ih =>
    rcases le_or_gt x (f (n + 1)) with hle | hlt
    · obtain ⟨j, hj, h1, h2⟩ := ih hle; exact ⟨j, Nat.le_succ_of_le hj, h1, h2⟩
    · exact ⟨n + 1, le_rfl, hlt, hN⟩

private theorem natAbs_floor_div_sub_le {a b s : ℝ} {D : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hdiff : |a - b| ≤ (D : ℝ) * s) :
    Int.natAbs ((Nat.floor (a / s) : ℤ) - (Nat.floor (b / s) : ℤ)) ≤ D := by
  have hab : |a - b| / s ≤ (D : ℝ) := (div_le_iff₀ hs).mpr hdiff
  have ha1 : (Nat.floor (a / s) : ℝ) ≤ a / s := Nat.floor_le (div_nonneg ha hs.le)
  have hb1 : (Nat.floor (b / s) : ℝ) ≤ b / s := Nat.floor_le (div_nonneg hb hs.le)
  have ha2 : a / s < (Nat.floor (a / s) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb2 : b / s < (Nat.floor (b / s) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle1 : (a - b) / s ≤ |a - b| / s := div_le_div_of_nonneg_right (le_abs_self _) hs.le
  have hle2 : (b - a) / s ≤ |a - b| / s := by
    rw [← abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) hs.le
  have h1Z : (Nat.floor (a / s) : ℤ) - (Nat.floor (b / s) : ℤ) < (D : ℤ) + 1 := by
    exact_mod_cast (show ((Nat.floor (a / s) : ℤ) - (Nat.floor (b / s) : ℤ) : ℝ) <
      ((D : ℤ) + 1 : ℝ) by push_cast; linarith [show a / s - b / s = (a - b) / s by ring])
  have h2Z : (Nat.floor (b / s) : ℤ) - (Nat.floor (a / s) : ℤ) < (D : ℤ) + 1 := by
    exact_mod_cast (show ((Nat.floor (b / s) : ℤ) - (Nat.floor (a / s) : ℤ) : ℝ) <
      ((D : ℤ) + 1 : ℝ) by push_cast; linarith [show b / s - a / s = (b - a) / s by ring])
  omega

private theorem mem_tightStrip_floor {ε : ℝ} (hε0 : 0 < ε) (j : ℕ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ S) (hq0 : 0 ≤ q 1) : q ∈ tightStrip ε j (Nat.floor (q 1 / tightStep ε j)) S := by
  have hs : 0 < tightStep ε j := tightStep_pos hε0 j
  rw [tightStrip, Finset.mem_filter]
  refine ⟨hq, (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hq0 hs.le)), ?_⟩
  linarith [(div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (q 1 / tightStep ε j))]

private theorem stretch_case_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε)
    (hsmall : |r 1 - b 1| ≤ Real.sqrt (ε / 6)) :
    ∃ p : (tightSpanner ε).Walk r b, walkWeight dist p ≤ (3 + ε) * dist r b := by
  have hs1 : 0 < tightStep ε 1 := tightStep_pos hε0 1
  have hr_y := (tight_oppositeSides ε).1 r hr
  have hb_y := (tight_oppositeSides ε).2 b hb
  let m : ℝ := min (r 1) (b 1)
  let i : ℕ := Nat.floor (m / tightStep ε 1)
  have hi_le : i ≤ tightMaxCol ε 1 :=
    Nat.floor_mono (div_le_div_of_nonneg_right (le_trans (min_le_left _ _) hr_y.2.2) hs1.le)
  have him_lo : (i : ℝ) * tightStep ε 1 ≤ m :=
    (le_div_iff₀ hs1).mp (Nat.floor_le (div_nonneg (le_min hr_y.2.1 hb_y.2.1) hs1.le))
  have him_hi : m < ((i : ℝ) + 1) * tightStep ε 1 :=
    (div_lt_iff₀ hs1).mp (Nat.lt_floor_add_one _)
  have hmax_le : max (r 1) (b 1) ≤ ((i : ℝ) + 2) * tightStep ε 1 := by
    have hdiff : max (r 1) (b 1) - m = |r 1 - b 1| := by
      dsimp only [m]
      rcases le_total (r 1) (b 1) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    linarith [tightStep_one ε]
  have hr_st : r ∈ tightStrip ε 1 i (tightRed ε) := by
    rw [tightStrip, Finset.mem_filter]
    exact ⟨hr, le_trans him_lo (min_le_left _ _), le_trans (le_max_left _ _) hmax_le⟩
  have hb_st : b ∈ tightStrip ε 1 i (tightBlue ε) := by
    rw [tightStrip, Finset.mem_filter]
    exact ⟨hb, le_trans him_lo (min_le_right _ _), le_trans (le_max_right _ _) hmax_le⟩
  have hRne : (tightStrip ε 1 i (tightRed ε)).Nonempty := ⟨r, hr_st⟩
  have hBne : (tightStrip ε 1 i (tightBlue ε)).Nonempty := ⟨b, hb_st⟩
  have hj1 : 1 ≤ tightMaxLevel ε := one_le_tightMaxLevel hε0 hε1
  refine ⟨.cons (tightSpanner_adj_local_right hj1 hi_le hr_st (maxYPoint_mem_extremaFinset hBne))
    (.cons (tightSpanner_adj_local_left hj1 hi_le
      (minYPoint_mem_extremaFinset hRne) (maxYPoint_spec hBne).1).symm
    (.cons (tightSpanner_adj_local_left hj1 hi_le (minYPoint_mem_extremaFinset hRne) hb_st)
      .nil)), ?_⟩
  have hdiam : ∀ {u v : EuclideanSpace ℝ (Fin 2)},
      u ∈ tightStrip ε 1 i (tightRed ε) → v ∈ tightStrip ε 1 i (tightBlue ε) →
      dist u v ≤ 1 + ε / 3 := fun hu hv => by
    have hHsq : tightRectHeight ε 1 ^ 2 = 2 * ε / 3 := by
      rw [tightRectHeight_one ε, Real.sq_sqrt (by positivity)]
    have h1 := dist_le_sqrt_one_add_sq ((Finset.filter_subset _ _) hu)
      ((Finset.filter_subset _ _) hv) (abs_sub_le_of_mem_tightStrip hu hv)
    have hsq := sqrt_add_sq_le (x := 1) (y := tightRectHeight ε 1) le_rfl
      (tightRectHeight_pos hε0 1).le
    rw [hHsq] at h1; rw [one_pow, hHsq] at hsq; linarith
  have hd1 := hdiam hr_st (maxYPoint_spec hBne).1
  have hd2 : dist (maxYPoint hBne) (minYPoint hRne) ≤ 1 + ε / 3 := by
    rw [dist_comm]; exact hdiam (minYPoint_spec hRne).1 (maxYPoint_spec hBne).1
  have hd3 := hdiam (minYPoint_spec hRne).1 hb_st
  have hrb : 1 ≤ dist r b := one_le_dist_of_oppositeSides (tight_oppositeSides ε) hr hb
  simp only [walkWeight_cons, walkWeight_nil, add_zero]; nlinarith

private theorem walk3_le_three_add_eps {ε : ℝ} (hε0 : 0 < ε)
    {r b b' r' : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε)
    (hr' : r' ∈ tightRed ε) (hb' : b' ∈ tightBlue ε)
    (h1 : (tightSpanner ε).Adj r b') (h2 : (tightSpanner ε).Adj b' r')
    (h3 : (tightSpanner ε).Adj r' b) (hy1 : |r 1 - b' 1| ≤ |r 1 - b 1|)
    (hy2 : |r' 1 - b' 1| ≤ |r 1 - b 1|) (hy3 : |r' 1 - b 1| ≤ |r 1 - b 1|) :
    ∃ p : (tightSpanner ε).Walk r b, walkWeight dist p ≤ (3 + ε) * dist r b := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 .nil)), ?_⟩
  have hd1 := dist_le_of_abs_y_le hr hb hr hb' hy1
  have hd2 : dist b' r' ≤ dist r b := by rw [dist_comm]; exact dist_le_of_abs_y_le hr hb hr' hb' hy2
  have hd3 := dist_le_of_abs_y_le hr hb hr' hb hy3
  simp only [walkWeight_cons, walkWeight_nil, add_zero]
  nlinarith [dist_nonneg (x := r) (y := b)]

private theorem stretch_case_large {ε : ℝ} (hε0 : 0 < ε)
    {r b : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ tightRed ε) (hb : b ∈ tightBlue ε)
    (hlarge : Real.sqrt (ε / 6) < |r 1 - b 1|) :
    ∃ p : (tightSpanner ε).Walk r b, walkWeight dist p ≤ (3 + ε) * dist r b := by
  have hr_y := (tight_oppositeSides ε).1 r hr; have hb_y := (tight_oppositeSides ε).2 b hb
  obtain ⟨j, hj_le, hhj_lt, hle_hsucc⟩ := exists_scale_bracket
    (by rwa [tightRectHeight_zero ε])
    (le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (one_le_tightRectHeight_succ_maxLevel hε0))
  have hs_pos : 0 < tightStep ε j := tightStep_pos hε0 j
  let i : ℕ := Nat.floor (r 1 / tightStep ε j); let i' : ℕ := Nat.floor (b 1 / tightStep ε j)
  have hi_le : i ≤ tightMaxCol ε j :=
    Nat.floor_mono (div_le_div_of_nonneg_right hr_y.2.2 hs_pos.le)
  have hi'_le : i' ≤ tightMaxCol ε j :=
    Nat.floor_mono (div_le_div_of_nonneg_right hb_y.2.2 hs_pos.le)
  have hcol_diff' : Int.natAbs ((i' : ℤ) - (i : ℤ)) ≤ 2 * 2 ^ (2 ^ j) := by
    refine natAbs_floor_div_sub_le hb_y.2.1 hr_y.2.1 hs_pos ?_
    rw [abs_sub_comm]
    rwa [show ((2 * 2 ^ (2 ^ j) : ℕ) : ℝ) * tightStep ε j = tightRectHeight ε (j + 1) by
      push_cast; rw [tightStep, tightRectHeight_succ]; ring]
  have hr_st := mem_tightStrip_floor hε0 j hr hr_y.2.1
  have hb_st := mem_tightStrip_floor hε0 j hb hb_y.2.1
  have hr_m : mkR2 1 (r 1) ∈ tightStrip ε j i (tightBlue ε) := by
    simpa [i] using mem_tightStrip_floor hε0 j ((tight_matching_y ε).1 r hr)
      (by simpa using hr_y.2.1)
  have hb_m : mkR2 0 (b 1) ∈ tightStrip ε j i' (tightRed ε) := by
    simpa [i'] using mem_tightStrip_floor hε0 j ((tight_matching_y ε).2 b hb)
      (by simpa using hb_y.2.1)
  have hBi : (tightStrip ε j i (tightBlue ε)).Nonempty := ⟨mkR2 1 (r 1), hr_m⟩
  have hRi' : (tightStrip ε j i' (tightRed ε)).Nonempty := ⟨mkR2 0 (b 1), hb_m⟩
  rcases le_total (r 1) (b 1) with hle | hle
  · have hbP := (maxYPoint_spec hBi).1; have hrM := (minYPoint_spec hRi').1
    have hy1 := abs_sub_le_of_mem_tightStrip hr_st hbP
    have hy3 := abs_sub_le_of_mem_tightStrip hrM hb_st
    refine walk3_le_three_add_eps hε0 hr hb ((Finset.filter_subset _ _) hrM)
      ((Finset.filter_subset _ _) hbP)
      (tightSpanner_adj_local_right hj_le hi_le hr_st (maxYPoint_mem_extremaFinset hBi))
      (tightSpanner_adj_cross hj_le hi'_le hi_le hcol_diff'
        (minYPoint_mem_extremaFinset hRi') (maxYPoint_mem_extremaFinset hBi)).symm
      (tightSpanner_adj_local_left hj_le hi'_le (minYPoint_mem_extremaFinset hRi') hb_st)
      (le_trans hy1 hhj_lt.le) ?_ (le_trans hy3 hhj_lt.le)
    have hge1 : r 1 ≤ (maxYPoint hBi) 1 := by simpa using (maxYPoint_spec hBi).2 _ hr_m
    have hle2 : (minYPoint hRi') 1 ≤ b 1 := by simpa using (minYPoint_spec hRi').2 _ hb_m
    have habs : |r 1 - b 1| = b 1 - r 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [abs_le] at hy1 hy3; rw [habs] at hhj_lt ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hbM := (minYPoint_spec hBi).1; have hrP := (maxYPoint_spec hRi').1
    have hy1 := abs_sub_le_of_mem_tightStrip hr_st hbM
    have hy3 := abs_sub_le_of_mem_tightStrip hrP hb_st
    refine walk3_le_three_add_eps hε0 hr hb ((Finset.filter_subset _ _) hrP)
      ((Finset.filter_subset _ _) hbM)
      (tightSpanner_adj_local_right hj_le hi_le hr_st (minYPoint_mem_extremaFinset hBi))
      (tightSpanner_adj_cross hj_le hi'_le hi_le hcol_diff'
        (maxYPoint_mem_extremaFinset hRi') (minYPoint_mem_extremaFinset hBi)).symm
      (tightSpanner_adj_local_left hj_le hi'_le (maxYPoint_mem_extremaFinset hRi') hb_st)
      (le_trans hy1 hhj_lt.le) ?_ (le_trans hy3 hhj_lt.le)
    have hle1 : (minYPoint hBi) 1 ≤ r 1 := by simpa using (minYPoint_spec hBi).2 _ hr_m
    have hge2 : b 1 ≤ (maxYPoint hRi') 1 := by simpa using (maxYPoint_spec hRi').2 _ hb_m
    have habs : |r 1 - b 1| = r 1 - b 1 := abs_of_nonneg (sub_nonneg.mpr hle)
    rw [abs_le] at hy1 hy3; rw [habs] at hhj_lt ⊢; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `0 < ε ≤ 1 / 3`, `tightSpanner ε` is a Euclidean `(3 + ε)`-spanner of the complete
bipartite graph on `(tightRed ε, tightBlue ε)`. -/
theorem tightSpanner_isSpanner {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    IsEuclideanSpanner (bipartitePointGraph (tightRed ε) (tightBlue ε))
      (tightSpanner ε) (3 + ε) := by
  refine ⟨tightSpanner_le ε, fun u v huv => ?_⟩
  have hrb : ∀ {r b : EuclideanSpace ℝ (Fin 2)}, r ∈ tightRed ε → b ∈ tightBlue ε →
      ∃ p : (tightSpanner ε).Walk r b, walkWeight dist p ≤ (3 + ε) * dist r b :=
    fun {r b} hr hb => (le_or_gt |r 1 - b 1| (Real.sqrt (ε / 6))).elim
      (stretch_case_small hε0 hε1 hr hb) (stretch_case_large hε0 hr hb)
  rcases ((bipartitePointGraph_adj _ _ _ _).mp huv).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hrb hu hv
  · obtain ⟨p, hp⟩ := hrb hv hu
    exact ⟨p.reverse, by rw [walkWeight_reverse _ dist_comm, dist_comm]; exact hp⟩

end StretchAnalysis

section SparsityAnalysis

private theorem sum_card_tightStrip_le {ε : ℝ} (hε0 : 0 < ε) (j : ℕ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : ∀ q ∈ S, 0 ≤ q 1) :
    ∑ i ∈ Finset.range (tightMaxCol ε j + 1), (tightStrip ε j i S).card ≤ 3 * S.card := by
  classical
  have hs : 0 < tightStep ε j := tightStep_pos hε0 j
  calc
    ∑ i ∈ Finset.range (tightMaxCol ε j + 1), (tightStrip ε j i S).card
      = ∑ q ∈ S, ((Finset.range (tightMaxCol ε j + 1)).filter fun i : ℕ =>
          (i : ℝ) * tightStep ε j ≤ q 1 ∧ q 1 ≤ ((i : ℝ) + 2) * tightStep ε j).card := by
        simp only [tightStrip, Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _q ∈ S, 3 := by
        refine Finset.sum_le_sum fun q hq => ?_
        let k : ℕ := Nat.floor (q 1 / tightStep ε j)
        have hsub : ((Finset.range (tightMaxCol ε j + 1)).filter fun i : ℕ =>
            (i : ℝ) * tightStep ε j ≤ q 1 ∧ q 1 ≤ ((i : ℝ) + 2) * tightStep ε j) ⊆
            Finset.Icc (k - 2) k := fun i hi => by
          rw [Finset.mem_filter] at hi
          have h1 : i < k + 1 := by
            exact_mod_cast lt_of_le_of_lt ((le_div_iff₀ hs).mpr hi.2.1) (Nat.lt_floor_add_one _)
          have h2 : k ≤ i + 2 := by
            exact_mod_cast le_trans (Nat.floor_le (div_nonneg (hS q hq) hs.le))
              ((div_le_iff₀ hs).mpr hi.2.2)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    _ = 3 * S.card := by simp [mul_comm]

private theorem card_localEdgesAtLevel_le {ε : ℝ} (hε0 : 0 < ε) (j : ℕ) :
    (localEdgesAtLevel ε j).card ≤ 6 * (tightRed ε ∪ tightBlue ε).card := by
  classical
  have hloc : ∀ i, (localEdgeFinset ε j i).card ≤
      2 * (tightStrip ε j i (tightRed ε)).card + 2 * (tightStrip ε j i (tightBlue ε)).card :=
    fun i => by
      let R_ij := tightStrip ε j i (tightRed ε); let B_ij := tightStrip ε j i (tightBlue ε)
      have h1 : (localEdgeFinset ε j i).card ≤
          ((extremaFinset R_ij ×ˢ B_ij) ∪ (R_ij ×ˢ extremaFinset B_ij)).card :=
        Finset.card_image_le
      have h1' := le_trans h1 (Finset.card_union_le
        (extremaFinset R_ij ×ˢ B_ij) (R_ij ×ˢ extremaFinset B_ij))
      rw [Finset.card_product, Finset.card_product] at h1'
      have h2 := Nat.add_le_add (Nat.mul_le_mul_right B_ij.card (card_extremaFinset_le R_ij))
        (Nat.mul_le_mul_left R_ij.card (card_extremaFinset_le B_ij))
      dsimp only [R_ij, B_ij] at h1' h2
      exact le_trans h1' (by omega)
  have hsumR := sum_card_tightStrip_le hε0 j (fun r hr => ((tight_oppositeSides ε).1 r hr).2.1)
  have hsumB := sum_card_tightStrip_le hε0 j (fun b hb => ((tight_oppositeSides ε).2 b hb).2.1)
  have hU : (tightRed ε).card + (tightBlue ε).card = (tightRed ε ∪ tightBlue ε).card :=
    (Finset.card_union_of_disjoint
      (disjoint_of_isUnitSquareOppositeSides (tight_oppositeSides ε))).symm
  calc
    (localEdgesAtLevel ε j).card
      ≤ ∑ i ∈ Finset.range (tightMaxCol ε j + 1),
          (2 * (tightStrip ε j i (tightRed ε)).card +
            2 * (tightStrip ε j i (tightBlue ε)).card) :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ => hloc i)
    _ = 2 * (∑ i ∈ Finset.range (tightMaxCol ε j + 1), (tightStrip ε j i (tightRed ε)).card) +
          2 * (∑ i ∈ Finset.range (tightMaxCol ε j + 1),
            (tightStrip ε j i (tightBlue ε)).card) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 6 * (tightRed ε ∪ tightBlue ε).card := by omega

private theorem card_crossEdgesAtLevel_le_nat (ε : ℝ) (j : ℕ) :
    (crossEdgesAtLevel ε j).card ≤ 4 * ((tightMaxCol ε j + 1) * (4 * 2 ^ (2 ^ j) + 1)) := by
  classical
  let M := tightMaxCol ε j + 1; let D := 2 * 2 ^ (2 ^ j)
  let P := (Finset.range M ×ˢ Finset.range M).filter fun p : ℕ × ℕ =>
    Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ D
  have hP : P.card ≤ M * (2 * D + 1) := by
    calc
      P.card = ∑ i ∈ Finset.range M,
          ((Finset.range M).filter fun i' : ℕ =>
            Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ D).card := by
        simp only [P, Finset.card_filter]; exact Finset.sum_product _ _ _
      _ ≤ ∑ _i ∈ Finset.range M, (2 * D + 1) := Finset.sum_le_sum fun i _ => by
          have hsub : ((Finset.range M).filter fun i' : ℕ =>
              Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ D) ⊆ Finset.Icc (i - D) (i + D) := fun i' hi' => by
            have hle := (Finset.mem_filter.mp hi').2
            exact Finset.mem_Icc.mpr (by omega)
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
      _ = M * (2 * D + 1) := by simp
  have h4 : ∀ p : ℕ × ℕ, (crossEdgeFinset ε j p.1 p.2).card ≤ 4 := fun p =>
    le_trans (by rw [← Finset.card_product]; exact Finset.card_image_le)
      (Nat.mul_le_mul (card_extremaFinset_le _) (card_extremaFinset_le _))
  calc
    (crossEdgesAtLevel ε j).card
      ≤ ∑ p ∈ P, (crossEdgeFinset ε j p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 4 := Finset.sum_le_sum fun p _ => h4 p
    _ = 4 * P.card := by simp [mul_comm]
    _ ≤ 4 * (M * (2 * D + 1)) := Nat.mul_le_mul_left 4 hP
    _ = 4 * ((tightMaxCol ε j + 1) * (4 * 2 ^ (2 ^ j) + 1)) := by dsimp [M, D]; ring

private theorem sqrt_mul_sqrt_inv_24 {ε : ℝ} (hε0 : 0 < ε) :
    Real.sqrt (ε / 24) * Real.sqrt (24 / ε) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show (ε / 24) * (24 / ε) = 1 by field_simp, Real.sqrt_one]

private theorem two_pow_two_pow_maxLevel_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (2 : ℝ) ^ (2 ^ tightMaxLevel ε) < Real.sqrt (24 / ε) := by
  have hlt := tightRectHeight_maxLevel_lt_one hε0 hε1; rw [tightRectHeight] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr (by positivity : 0 < 24 / ε))
  rwa [mul_assoc, sqrt_mul_sqrt_inv_24 hε0, mul_one, one_mul] at hmul

private theorem card_crossEdgesAtLevel_le_real {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    {j : ℕ} (hj : j ≤ tightMaxLevel ε) :
    ((crossEdgesAtLevel ε j).card : ℝ) ≤ 150 * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
  let a : ℝ := (2 : ℝ) ^ (2 ^ j)
  have ha_ge2 : (2 : ℝ) ≤ a := by
    simpa [a] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := j))
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < Real.sqrt (24 / ε) := lt_of_le_of_lt
    (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj))
    (two_pow_two_pow_maxLevel_lt hε0 hε1)
  have hs_pos : 0 < tightStep ε j := tightStep_pos hε0 j
  have hinv_step : 1 / tightStep ε j = 2 * Real.sqrt (24 / ε) / a := by
    refine (div_eq_iff hs_pos.ne').mpr (Eq.symm ?_)
    rw [tightStep, tightRectHeight]
    have hEq : (2 * Real.sqrt (24 / ε) / a) * (a * Real.sqrt (ε / 24) / 2) =
        (a / a) * (Real.sqrt (ε / 24) * Real.sqrt (24 / ε)) := by ring
    change (2 * Real.sqrt (24 / ε) / a) * (a * Real.sqrt (ε / 24) / 2) = 1
    rw [hEq, div_self ha_pos.ne', sqrt_mul_sqrt_inv_24 hε0, mul_one]
  have hcol_le : (tightMaxCol ε j : ℝ) + 1 ≤ 3 * Real.sqrt (24 / ε) / a := by
    have hfl : (tightMaxCol ε j : ℝ) ≤ 2 * Real.sqrt (24 / ε) / a := by
      rw [← hinv_step]; exact Nat.floor_le (div_nonneg zero_le_one hs_pos.le)
    have h1 := (one_lt_div ha_pos).mpr ha_lt
    linarith [show 3 * Real.sqrt (24 / ε) / a =
      2 * Real.sqrt (24 / ε) / a + Real.sqrt (24 / ε) / a by ring]
  have hsqrt24 : Real.sqrt (24 / ε) ≤ 5 * (tightCount ε : ℝ) := by
    rw [show Real.sqrt (24 / ε) = Real.sqrt 24 * Real.sqrt (1 / ε) by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring]
    exact le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num))
      (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left (sqrt_inv_le_tightCount ε) (by norm_num))
  have hnat : ((crossEdgesAtLevel ε j).card : ℝ) ≤
      4 * (((tightMaxCol ε j : ℝ) + 1) * (4 * a + 1)) := by
    dsimp only [a]; exact_mod_cast card_crossEdgesAtLevel_le_nat ε j
  have hprod := mul_le_mul hcol_le (show 4 * a + 1 ≤ 5 * a by linarith)
    (by positivity) (by positivity)
  have hcancel : (3 * Real.sqrt (24 / ε) / a) * (5 * a) = 15 * Real.sqrt (24 / ε) := by
    field_simp [ha_pos.ne']; ring
  have hU : ((tightRed ε ∪ tightBlue ε).card : ℝ) = 2 * (tightCount ε : ℝ) := by
    rw [card_tight_union]; push_cast; ring
  linarith

private theorem zero_lt_log_log_three : 0 < Real.log (Real.log 3) :=
  Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (lt_trans Real.exp_one_lt_d9 (by norm_num)))

private theorem tightMaxLevel_add_one_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (tightMaxLevel ε : ℝ) + 1 ≤
      ((2 * Real.log 4 + 1) / Real.log (Real.log 3) + 2) * Real.log (Real.log (1 / ε)) := by
  have h3 : (3 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hinv_pos : 0 < 1 / ε := by positivity
  have hlog3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hsqrt_le : Real.sqrt (24 / ε) ≤ (1 / ε) ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcube : (27 : ℝ) ≤ (1 / ε) ^ 3 := by
      have h27 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3 3
      rw [show (3 : ℝ) ^ 3 = 27 by norm_num] at h27; exact h27
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (24 : ℝ) ≤ (1 / ε) ^ 3) hinv_pos.le
    linarith [show 24 / ε = 24 * (1 / ε) by ring, show (1 / ε) ^ 3 * (1 / ε) = ((1 / ε) ^ 2) ^ 2 by
      ring]
  have hlog_pow1 := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ tightMaxLevel ε))
    (lt_of_lt_of_le (two_pow_two_pow_maxLevel_lt hε0 hε1) hsqrt_le)
  rw [Real.log_pow, Real.log_pow] at hlog_pow1; push_cast at hlog_pow1
  have hpow2 : (2 : ℝ) ^ tightMaxLevel ε < 4 * Real.log (1 / ε) := by
    linarith [mul_lt_mul_of_pos_left hlog2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ tightMaxLevel ε)]
  have hlog_pow2 := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ tightMaxLevel ε) hpow2
  rw [Real.log_pow, Real.log_mul (by norm_num) hlog_pos.ne'] at hlog_pow2
  have hlevel_lt : (tightMaxLevel ε : ℝ) < 2 * (Real.log 4 + Real.log (Real.log (1 / ε))) := by
    linarith [mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg (tightMaxLevel ε))]
  have hc0 : 0 < Real.log (Real.log 3) := zero_lt_log_log_three
  have hc_le : Real.log (Real.log 3) ≤ Real.log (Real.log (1 / ε)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) h3)
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hconst_le := mul_le_mul_of_nonneg_left ((one_le_div hc0).mpr hc_le)
    (by linarith : 0 ≤ 2 * Real.log 4 + 1)
  linarith [show (2 * Real.log 4 + 1) * (Real.log (Real.log (1 / ε)) / Real.log (Real.log 3)) =
    ((2 * Real.log 4 + 1) / Real.log (Real.log 3)) * Real.log (Real.log (1 / ε)) by ring]

/-- Explicit edge-count upper bound for `tightSpanner ε` for `0 < ε ≤ 1 / 3`. -/
theorem card_tightSpanner_edges_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    [Fintype (tightSpanner ε).edgeSet] :
    ((tightSpanner ε).edgeFinset.card : ℝ) ≤
      156 * ((2 * Real.log 4 + 1) / Real.log (Real.log 3) + 2) *
        Real.log (Real.log (1 / ε)) * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
  classical
  have hcard_le : (tightSpanner ε).edgeFinset.card ≤ (tightEdgeFinset ε).card :=
    Finset.card_le_card fun e he => by
      rw [SimpleGraph.mem_edgeFinset, tightSpanner, SimpleGraph.edgeSet_fromEdgeSet] at he
      exact he.1
  have hnat : (tightEdgeFinset ε).card ≤ ∑ j ∈ Finset.range (tightMaxLevel ε + 1),
      ((localEdgesAtLevel ε j).card + (crossEdgesAtLevel ε j).card) :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => Finset.card_union_le _ _)
  have hR : ((tightEdgeFinset ε).card : ℝ) ≤ ∑ j ∈ Finset.range (tightMaxLevel ε + 1),
      (((localEdgesAtLevel ε j).card : ℝ) + ((crossEdgesAtLevel ε j).card : ℝ)) := by
    exact_mod_cast hnat
  have htotal : ((tightEdgeFinset ε).card : ℝ) ≤
      156 * ((tightMaxLevel ε : ℝ) + 1) * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
    calc
      ((tightEdgeFinset ε).card : ℝ)
        ≤ ∑ _j ∈ Finset.range (tightMaxLevel ε + 1),
            (156 * ((tightRed ε ∪ tightBlue ε).card : ℝ)) := le_trans hR <|
          Finset.sum_le_sum fun j hj => by
            have hloc : ((localEdgesAtLevel ε j).card : ℝ) ≤
                6 * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
              exact_mod_cast card_localEdgesAtLevel_le hε0 j
            linarith [card_crossEdgesAtLevel_le_real hε0 hε1
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ = 156 * ((tightMaxLevel ε : ℝ) + 1) * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hcardR : ((tightSpanner ε).edgeFinset.card : ℝ) ≤ ((tightEdgeFinset ε).card : ℝ) := by
    exact_mod_cast hcard_le
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (tightMaxLevel_add_one_le hε0 hε1) (by norm_num : (0 : ℝ) ≤ 156))
    (Nat.cast_nonneg (tightRed ε ∪ tightBlue ε).card)
  linarith

/-- Proposition `pro:tight`: for every `ε ∈ (0, 1 / 3]`, the opposite-sides grid
`(tightRed ε, tightBlue ε)` of `2 ⌈√(1 / ε)⌉` points admits a bichromatic `(3 + ε)`-spanner with
`O(log (log (1 / ε)) * |R ∪ B|)` edges. -/
theorem exists_planar_tight_opposite_sides_three_add_eps_spanner :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 3 →
      ∃ H : SimpleGraph (EuclideanSpace ℝ (Fin 2)), ∃ _ : Fintype H.edgeSet,
        IsEuclideanSpanner (bipartitePointGraph (tightRed ε) (tightBlue ε)) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤
            C * Real.log (Real.log (1 / ε)) * ((tightRed ε ∪ tightBlue ε).card : ℝ) := by
  have hc0 : 0 < Real.log (Real.log 3) := zero_lt_log_log_three
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨156 * ((2 * Real.log 4 + 1) / Real.log (Real.log 3) + 2), by positivity, ?_⟩
  intro ε hε0 hε1
  exact ⟨tightSpanner ε, fintypeEdgeSetTightSpanner ε, tightSpanner_isSpanner hε0 hε1,
    card_tightSpanner_edges_le hε0 hε1⟩

end SparsityAnalysis

end Papers.arxiv_2607_10062

end
