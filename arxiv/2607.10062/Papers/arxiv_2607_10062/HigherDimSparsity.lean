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
public import Papers.arxiv_2607_10062.HigherDimTiles
public import Papers.arxiv_2607_10062.HigherDimSpanner

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Multichromatic `(3 + ε)`-Spanner Sparsity and Existence

This module establishes the $O_d(\varepsilon^{-(d-1)/2} n)$ edge bound and main existence
theorems for the higher-dimensional ($d \ge 2$) multichromatic and bichromatic `(3 + ε)`-spanners
from "Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.6):

* **Type 1 scale-gap charging**: `isType1PointScale`, `type1_scale_gap` (each point is Type-1
  charged in at most `124` consecutive scale exponents), and `sum_pairType1Edges_le`
  (`≤ 744 |U|`).
* **Type 2 compressed-$3^d$-tree charging**: `phaseScale`, `parentCoord`, `parentIdx`,
  `parentNode`, `ancIter`, `treeNodes`, `childrenOf`, `branching_card_le_leaves`,
  `unique_descendant_of_chain`, and `sum_pairType2Edges_le` (`≤ 2976 · 3^d |U|`).
* **Sparsity and existence**: `card_dSpaceSpanner_edges_le`,
  `exists_dspace_three_add_eps_spanner`, `exists_dspace_three_add_eps_spanner_all`,
  `exists_dspace_bichromatic_three_add_eps_spanner`, and
  `exists_dspace_bichromatic_three_add_eps_spanner_all`.

## Main declarations

* `Papers.arxiv_2607_10062.isType1PointScale`, `Papers.arxiv_2607_10062.phaseScale`,
  `Papers.arxiv_2607_10062.treeNodes`, `Papers.arxiv_2607_10062.childrenOf`
* `Papers.arxiv_2607_10062.card_dSpaceSpanner_edges_le`
* `Papers.arxiv_2607_10062.exists_dspace_three_add_eps_spanner`,
  `Papers.arxiv_2607_10062.exists_dspace_three_add_eps_spanner_all`
* `Papers.arxiv_2607_10062.exists_dspace_bichromatic_three_add_eps_spanner`,
  `Papers.arxiv_2607_10062.exists_dspace_bichromatic_three_add_eps_spanner_all`
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Function

/-! ### Type 1 scale-gap bound -/

/-- Predicate indicating that point `x` can be charged a Type 1 edge at scale `p`. -/
def isType1PointScale {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool)
    (x : EuclideanSpace ℝ (Fin d)) (p : ℤ) : Prop :=
  let U := pointUnion P
  let lam := scaleFactorD p
  let idx := dCanonIdx ε u shift lam x
  isMono P (neighborhoodPts U ε u shift lam idx) ∧
    ∃ s : ℕ, (s = 27 ∨ s = 28) ∧
      ((∃ y ∈ neighborhoodPts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))),
          colorOf P y ≠ colorOf P x) ∨
       (∃ y ∈ neighborhoodPts U ε u shift lam (Function.update idx 0 (idx 0 - (s : ℤ))),
          colorOf P y ≠ colorOf P x))

private theorem type1_scale_gap {d k : ℕ} [NeZero d] {ε : ℝ} (hε0 : 0 < ε)
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {shift : Fin d → Bool} (hshift0 : shift 0 = false)
    {x : EuclideanSpace ℝ (Fin d)} (hxU : x ∈ pointUnion P) {p p' : ℤ}
    (hp : isType1PointScale P ε u shift x p) (hp' : isType1PointScale P ε u shift x p') :
    p' < p + 124 := by
  by_contra hge
  push Not at hge
  set U := pointUnion P
  have hlam : 0 < scaleFactorD p := scaleFactorD_pos p
  have hlam' : 0 < scaleFactorD p' := scaleFactorD_pos p'
  have hratio : 81 * scaleFactorD p ≤ scaleFactorD p' := by
    have hpow : scaleFactorD 124 ≤ scaleFactorD (p' - p) := scaleFactorD_mono (by omega)
    have h81 : scaleFactorD 124 = 81 := by
      rw [show (124 : ℤ) = (31 : ℤ) * 4 by norm_num, scaleFactorD_mul, scaleFactorD_thirtyone]
      norm_num
    rw [h81, scaleFactorD_sub] at hpow
    exact (le_div_iff₀ hlam).mp hpow
  obtain ⟨_, s, hs, ⟨y, hyN, hycol⟩ | ⟨y, hyN, hycol⟩⟩ := hp
  all_goals
    obtain ⟨hyU, hyNeigh⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu hlam hyN
    have hxTile : x ∈ dTile d ε u shift (scaleFactorD p)
        (dCanonIdx ε u shift (scaleFactorD p) x) :=
      dCanonTile_subset_dTile hε0 hu shift hlam _ (mem_dCanonTile_self ε u shift _ x)
    rw [mem_dTile_iff hu shift hlam] at hxTile
    rw [mem_dTileNeighborhood_iff ε hu shift hlam] at hyNeigh
    have hs28 : (s : ℝ) ≤ 28 := by rcases hs with rfl | rfl <;> norm_num
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have hdiff : ∀ m : Fin d,
        |(alignFirstAxis u hu y) m - (alignFirstAxis u hu x) m| ≤
          coordWidth d ε m * scaleFactorD p' := by
      intro m
      by_cases hm : m = 0
      · subst hm
        have hx0 := hxTile 0; have hy0 := hyNeigh 0
        simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one,
          Function.update_self, Int.cast_add, Int.cast_sub, Int.cast_natCast] at hx0 hy0 ⊢
        have h30 : |(alignFirstAxis u hu y) 0 - (alignFirstAxis u hu x) 0| ≤
            30 * scaleFactorD p := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        linarith
      · have hxm := hxTile m; have hym := hyNeigh m
        rw [Function.update_of_ne hm] at hym; rw [coordWidth_of_ne ε hm] at hxm hym ⊢
        have h2 : |(alignFirstAxis u hu y) m - (alignFirstAxis u hu x) m| ≤
            2 * (deltaD d ε * scaleFactorD p) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmul : 2 * (deltaD d ε * scaleFactorD p) ≤ deltaD d ε * scaleFactorD p' := by
          have hδ := (deltaD_pos d hε0).le; nlinarith
        linarith
    have hymem : y ∈ neighborhoodPts U ε u shift (scaleFactorD p')
        (dCanonIdx ε u shift (scaleFactorD p') x) :=
      mem_neighborhoodPts_iff.mpr ⟨hyU, dCanonIdx_mem_neighborIndices hε0 hu shift hlam' hdiff⟩
    have hxmem : x ∈ neighborhoodPts U ε u shift (scaleFactorD p')
        (dCanonIdx ε u shift (scaleFactorD p') x) :=
      mem_neighborhoodPts_iff.mpr ⟨hxU, self_mem_neighborIndices _⟩
    exact hycol ((isMono_iff _ _).mp hp'.1 y hymem x hxmem)

private theorem sum_disjoint_tiles_le {d : ℕ} [NeZero d]
    (U : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ)
    (S : Finset (Fin d → ℤ)) (f : EuclideanSpace ℝ (Fin d) → ℕ) :
    (∑ idx ∈ S, ∑ x ∈ tilePts U ε u shift lam idx, f x) ≤ ∑ x ∈ U, f x := by
  classical
  rw [← Finset.sum_biUnion fun _ _ _ _ hne => disjoint_tilePts U ε u shift lam hne]
  exact Finset.sum_le_sum_of_subset
    (Finset.biUnion_subset.mpr fun _ _ => tilePts_subset_self U ε u shift lam _)

private theorem sum_pairType1Edges_le {d k : ℕ} [NeZero d]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (hε0 : 0 < ε) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {shift : Fin d → Bool} (hshift0 : shift 0 = false) :
    (∑ p ∈ scaleRange (pointUnion P),
      ∑ idx ∈ (pointUnion P).image (dCanonIdx ε u shift (scaleFactorD p)),
        ∑ s ∈ ({27, 28} : Finset ℕ), (pairType1Edges P ε u shift p idx s).card) ≤
      744 * (pointUnion P).card := by
  classical
  set U := pointUnion P
  have hper_scale : ∀ p ∈ scaleRange U,
      (∑ idx ∈ U.image (dCanonIdx ε u shift (scaleFactorD p)),
        ∑ s ∈ ({27, 28} : Finset ℕ), (pairType1Edges P ε u shift p idx s).card) ≤
      ∑ x ∈ U, if isType1PointScale P ε u shift x p then 6 else 0 := by
    intro p _; set lam := scaleFactorD p
    let w1 : EuclideanSpace ℝ (Fin d) → ℕ :=
      fun x => if isType1PointScale P ε u shift x p then 2 else 0
    let w2 : EuclideanSpace ℝ (Fin d) → ℕ :=
      fun y => if isType1PointScale P ε u shift y p then 1 else 0
    have hpair_le : ∀ idx : Fin d → ℤ, ∀ s ∈ ({27, 28} : Finset ℕ),
        (pairType1Edges P ε u shift p idx s).card ≤
          (∑ x ∈ tilePts U ε u shift lam idx, w1 x) +
          (∑ y ∈ tilePts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))), w2 y) := by
      intro idx s hs; have hs' : s = 27 ∨ s = 28 := by simpa using hs
      obtain ⟨a, b, hcard, ha, hb⟩ := card_pairType1Edges_le P ε u shift p idx s
      have h1 : a * (tilePts U ε u shift lam idx).card ≤
          ∑ x ∈ tilePts U ε u shift lam idx, w1 x := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · obtain ⟨ha2, hmono1, y, hyN, hycol⟩ := ha ha0
          have hw1 : ∀ x ∈ tilePts U ε u shift lam idx, w1 x = 2 := fun x hx => by
            have hidx_eq := (mem_tilePts_iff.mp hx).2
            exact ite_eq_left ⟨hidx_eq ▸ hmono1, s, hs', Or.inl
              ⟨y, hidx_eq ▸ hyN, hycol x (tilePts_subset_neighborhoodPts _ _ _ _ _ _ hx)⟩⟩
          rw [Finset.sum_congr rfl hw1, Finset.sum_const, smul_eq_mul, mul_comm _ 2]
          exact Nat.mul_le_mul_right _ ha2
      have h2 : b * (tilePts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ)))).card ≤
          ∑ y ∈ tilePts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))), w2 y := by
        by_cases hb0 : b = 0
        · simp [hb0]
        · obtain ⟨hb1, hmono2, x, hxN, hxcol⟩ := hb hb0
          have hw2 : ∀ y ∈ tilePts U ε u shift lam
              (Function.update idx 0 (idx 0 + (s : ℤ))), w2 y = 1 := fun y hy => by
            have hidx_eq := (mem_tilePts_iff.mp hy).2
            have hidx_back : Function.update (dCanonIdx ε u shift lam y) 0
                ((dCanonIdx ε u shift lam y) 0 - (s : ℤ)) = idx := by
              ext m; by_cases hm : m = 0 <;> simp [hidx_eq, hm]
            exact ite_eq_left ⟨hidx_eq ▸ hmono2, s, hs', Or.inr
              ⟨x, hidx_back ▸ hxN, hxcol y (tilePts_subset_neighborhoodPts _ _ _ _ _ _ hy)⟩⟩
          rw [Finset.sum_congr rfl hw2, Finset.sum_const, smul_eq_mul, mul_one]
          exact (Nat.mul_le_mul_right _ hb1).trans_eq (one_mul _)
      exact hcard.trans (add_le_add h1 h2)
    let I := U.image (dCanonIdx ε u shift lam)
    have hsum_s : ∀ s ∈ ({27, 28} : Finset ℕ),
        (∑ idx ∈ I, (pairType1Edges P ε u shift p idx s).card) ≤
          (∑ x ∈ U, w1 x) + (∑ y ∈ U, w2 y) := fun s hs => by
      calc ∑ idx ∈ I, (pairType1Edges P ε u shift p idx s).card
          ≤ ∑ idx ∈ I, ((∑ x ∈ tilePts U ε u shift lam idx, w1 x) +
              (∑ y ∈ tilePts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))), w2 y)) :=
            Finset.sum_le_sum fun idx _ => hpair_le idx s hs
        _ = (∑ idx ∈ I, ∑ x ∈ tilePts U ε u shift lam idx, w1 x) +
            (∑ idx ∈ I, ∑ y ∈ tilePts U ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))),
              w2 y) := Finset.sum_add_distrib
        _ ≤ (∑ x ∈ U, w1 x) + (∑ y ∈ U, w2 y) := by
            refine add_le_add (sum_disjoint_tiles_le U ε u shift lam I w1) ?_
            have hinj : Function.Injective (fun idx : Fin d → ℤ =>
                Function.update idx 0 (idx 0 + (s : ℤ))) := by
              intro i₁ i₂ h; ext m; by_cases hm : m = 0
              · subst hm; have h0 := congr_fun h 0
                simp only [Function.update_self] at h0; omega
              · simpa [Function.update_of_ne hm] using congr_fun h m
            have himg : ∑ idx ∈ I, ∑ y ∈ tilePts U ε u shift lam
                (Function.update idx 0 (idx 0 + (s : ℤ))), w2 y =
                ∑ idx ∈ I.image (fun idx : Fin d → ℤ =>
                  Function.update idx 0 (idx 0 + (s : ℤ))),
                  ∑ y ∈ tilePts U ε u shift lam idx, w2 y :=
              (Finset.sum_image (s := I)
                (g := fun idx : Fin d → ℤ => Function.update idx 0 (idx 0 + (s : ℤ)))
                (f := fun idx => ∑ y ∈ tilePts U ε u shift lam idx, w2 y)
                (fun _ _ _ _ h => hinj h)).symm
            rw [himg]; exact sum_disjoint_tiles_le U ε u shift lam _ w2
    calc ∑ idx ∈ I, ∑ s ∈ ({27, 28} : Finset ℕ), (pairType1Edges P ε u shift p idx s).card
        = ∑ s ∈ ({27, 28} : Finset ℕ), ∑ idx ∈ I, (pairType1Edges P ε u shift p idx s).card :=
          Finset.sum_comm
      _ ≤ ∑ _ ∈ ({27, 28} : Finset ℕ), ((∑ x ∈ U, w1 x) + (∑ y ∈ U, w2 y)) :=
          Finset.sum_le_sum hsum_s
      _ = ∑ x ∈ U, if isType1PointScale P ε u shift x p then 6 else 0 := by
          rw [Finset.sum_const, show ({27, 28} : Finset ℕ).card = 2 by decide, smul_eq_mul,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : isType1PointScale P ε u shift x p <;> simp [w1, w2, hx]
  calc (∑ p ∈ scaleRange U, ∑ idx ∈ U.image (dCanonIdx ε u shift (scaleFactorD p)),
          ∑ s ∈ ({27, 28} : Finset ℕ), (pairType1Edges P ε u shift p idx s).card)
      ≤ ∑ p ∈ scaleRange U, ∑ x ∈ U, if isType1PointScale P ε u shift x p then 6 else 0 :=
        Finset.sum_le_sum hper_scale
    _ = ∑ x ∈ U, ∑ p ∈ scaleRange U, if isType1PointScale P ε u shift x p then 6 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _ ∈ U, 744 := by
        refine Finset.sum_le_sum fun x hxU => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        set S := (scaleRange U).filter (fun p => isType1PointScale P ε u shift x p)
        have hScard : S.card ≤ 124 := by
          by_cases hS : S.Nonempty
          · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 124) := fun p hp => by
              rw [Finset.mem_Ico]; have hle : S.min' hS ≤ p := Finset.min'_le S p hp
              refine ⟨hle, ?_⟩
              rcases eq_or_lt_of_le hle with rfl | hlt
              · omega
              · exact type1_scale_gap hε0 hu hshift0 hxU
                  (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
                  (Finset.mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans_eq (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
        omega
    _ = 744 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Compressed `$3^d$`-tree hierarchy and Type 2 edge bound -/

/-- Scale factor `γ_d ^ (31 * q + σ)` in residue phase `σ : Fin 31` and level `q : ℤ`. -/
noncomputable def phaseScale (σ : Fin 31) (q : ℤ) : ℝ :=
  scaleFactorD (31 * q + (σ : ℤ))

/-- One-level parent grid coordinate (`(j + 1) / 3` when shifted, `(j - 1) / 3 + 1` else). -/
def parentCoord (b : Bool) (j : ℤ) : ℤ :=
  if b then (j + 1) / 3 else (j - 1) / 3 + 1

/-- Coordinatewise one-level parent tile index. -/
def parentIdx {d : ℕ} (shift : Fin d → Bool) (idx : Fin d → ℤ) : Fin d → ℤ :=
  fun m => parentCoord (shift m) (idx m)

private theorem floor_div_three (y : ℝ) : Int.floor y / (3 : ℤ) = Int.floor (y / 3) := by
  symm; rw [Int.floor_eq_iff]
  have hdiv : (3 : ℝ) * ((Int.floor y / 3 : ℤ) : ℝ) + ((Int.floor y % 3 : ℤ) : ℝ) =
      (Int.floor y : ℝ) := by exact_mod_cast Int.mul_ediv_add_emod (Int.floor y) 3
  have hr0 : (0 : ℝ) ≤ ((Int.floor y % 3 : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg (Int.floor y) (by norm_num : (3 : ℤ) ≠ 0)
  have hr2 : ((Int.floor y % 3 : ℤ) : ℝ) ≤ 2 := by
    have hlt := Int.emod_lt_of_pos (Int.floor y) (by norm_num : (0 : ℤ) < 3)
    exact_mod_cast (show Int.floor y % 3 ≤ 2 by omega)
  have hfl := Int.floor_le y
  have hlt := Int.lt_floor_add_one y
  constructor <;> linarith

private theorem dCanonIdx_phaseScale_succ {d : ℕ} [NeZero d] {ε : ℝ} (hε0 : 0 < ε)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (σ : Fin 31) (q : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    parentIdx shift (dCanonIdx ε u shift (phaseScale σ q) x) =
      dCanonIdx ε u shift (phaseScale σ (q + 1)) x := by
  ext m
  have hscale : phaseScale σ (q + 1) = 3 * phaseScale σ q := by
    dsimp [phaseScale]
    rw [show 31 * (q + 1) + (σ : ℤ) = (31 * q + (σ : ℤ)) + 31 by ring, scaleFactorD_add,
      scaleFactorD_thirtyone, mul_comm]
  have hcw : 0 < coordWidth d ε m * phaseScale σ q :=
    mul_pos (coordWidth_pos d hε0 m) (scaleFactorD_pos _)
  set y := (orientFrame u x) m / (coordWidth d ε m * phaseScale σ q)
  have hy3 : (orientFrame u x) m / (coordWidth d ε m * phaseScale σ (q + 1)) = y / 3 := by
    rw [hscale]; dsimp [y]; field_simp
  dsimp [parentIdx]; rw [dCanonIdx_apply, dCanonIdx_apply, hy3]
  cases hm : shift m
  · simp only [parentCoord, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right, floor_div_three]
    rfl
  · simp only [parentCoord, ↓reduceIte]
    rw [← Int.floor_add_one, floor_div_three]; congr 1; dsimp [y]; ring

private theorem iterate_parentCoord_false (t : ℕ) (j : ℤ) :
    (parentCoord false)^[t] j = (j - 1) / (3 : ℤ) ^ t + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp [parentCoord]
    rw [add_sub_cancel_right, Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

private theorem iterate_parentCoord_false_eq_iff (t : ℕ) (j k : ℤ) :
    (parentCoord false)^[t] j = k ↔
      (k - 1) * (3 : ℤ) ^ t + 1 ≤ j ∧ j ≤ k * (3 : ℤ) ^ t := by
  rw [iterate_parentCoord_false]
  have hpos : (0 : ℤ) < (3 : ℤ) ^ t := by positivity
  have hdiv := Int.mul_ediv_add_emod (j - 1) ((3 : ℤ) ^ t)
  have hr0 := Int.emod_nonneg (j - 1) hpos.ne'
  have hr1 := Int.emod_lt_of_pos (j - 1) hpos
  constructor
  · intro h; have hq : (j - 1) / (3 : ℤ) ^ t = k - 1 := by omega
    rw [hq, mul_comm] at hdiv; constructor <;> linarith
  · rintro ⟨h1, h2⟩; nlinarith

/-- One-level parent node `(q + 1, parentIdx shift idx)` in the phase tree. -/
def parentNode {d : ℕ} (shift : Fin d → Bool) (v : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) :=
  (v.1 + 1, parentIdx shift v.2)

/-- `t`-step ancestor node in the phase tree. -/
def ancIter {d : ℕ} (shift : Fin d → Bool) (t : ℕ) (v : ℤ × (Fin d → ℤ)) :
    ℤ × (Fin d → ℤ) :=
  (v.1 + (t : ℤ), (parentIdx shift)^[t] v.2)

private theorem ancIter_add {d : ℕ} (shift : Fin d → Bool) (t₁ t₂ : ℕ) (v : ℤ × (Fin d → ℤ)) :
    ancIter shift (t₁ + t₂) v = ancIter shift t₂ (ancIter shift t₁ v) := by
  ext
  · simp [ancIter, add_assoc]
  · simp only [ancIter]; rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]

private theorem ancIter_snd_zero {d : ℕ} [NeZero d] {shift : Fin d → Bool}
    (hshift0 : shift 0 = false) (t : ℕ) (v : ℤ × (Fin d → ℤ)) :
    (ancIter shift t v).2 0 = (parentCoord false)^[t] (v.2 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ancIter] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [parentIdx]; rw [ih, hshift0]

private theorem ancIter_snd_of_eq {d : ℕ} (shift : Fin d → Bool) (t : ℕ)
    {v₁ v₂ : ℤ × (Fin d → ℤ)} {m : Fin d} (hm : v₁.2 m = v₂.2 m) :
    (ancIter shift t v₁).2 m = (ancIter shift t v₂).2 m := by
  induction t with
  | zero => exact hm
  | succ t ih =>
    simp only [ancIter] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [parentIdx]; rw [ih]

/-- Active nodes `(q, idx)` across levels `qMin ≤ q ≤ qTop` in phase `σ : Fin 31`. -/
noncomputable def treeNodes {d : ℕ} [NeZero d]
    (U : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool)
    (qMin qTop : ℤ) (σ : Fin 31) : Finset (ℤ × (Fin d → ℤ)) :=
  (Finset.Icc qMin qTop).biUnion fun q =>
    (U.image (dCanonIdx ε u shift (phaseScale σ q))).image fun idx => (q, idx)

private theorem mem_treeNodes_iff {d : ℕ} [NeZero d]
    {U : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {shift : Fin d → Bool} {qMin qTop : ℤ} {σ : Fin 31} {v : ℤ × (Fin d → ℤ)} :
    v ∈ treeNodes U ε u shift qMin qTop σ ↔
      qMin ≤ v.1 ∧ v.1 ≤ qTop ∧ ∃ x ∈ U, dCanonIdx ε u shift (phaseScale σ v.1) x = v.2 := by
  simp only [treeNodes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, idx, ⟨x, hxU, hidx⟩, rfl⟩; exact ⟨hq.1, hq.2, x, hxU, hidx⟩
  · rintro ⟨hq1, hq2, x, hxU, hidx⟩; exact ⟨v.1, ⟨hq1, hq2⟩, v.2, ⟨x, hxU, hidx⟩, by ext <;> rfl⟩

/-- Children of `v` in `T` at levels strictly below `qTop`. -/
def childrenOf {d : ℕ} (T : Finset (ℤ × (Fin d → ℤ))) (shift : Fin d → Bool) (qTop : ℤ)
    (v : ℤ × (Fin d → ℤ)) : Finset (ℤ × (Fin d → ℤ)) :=
  T.filter fun w => w.1 < qTop ∧ parentNode shift w = v

private theorem card_childrenOf_le {d : ℕ}
    (T : Finset (ℤ × (Fin d → ℤ))) (shift : Fin d → Bool) (qTop : ℤ)
    (v : ℤ × (Fin d → ℤ)) : (childrenOf T shift qTop v).card ≤ 3 ^ d := by
  let box : Finset (Fin d → ℤ) :=
    (Finset.univ : Finset (Fin d → Fin 3)).image fun f m =>
      if shift m then 3 * v.2 m + (f m : ℤ) - 1 else 3 * v.2 m + (f m : ℤ) - 2
  have hsub : childrenOf T shift qTop v ⊆ box.image fun idx => (v.1 - 1, idx) := by
    intro w hw; rw [childrenOf, Finset.mem_filter] at hw
    have hp := hw.2.2
    have hq : w.1 = v.1 - 1 := by
      have := congrArg Prod.fst hp; dsimp [parentNode] at this; omega
    have hidx : ∀ m : Fin d, parentCoord (shift m) (w.2 m) = v.2 m :=
      congr_fun (congrArg Prod.snd hp)
    have hbds : ∀ m : Fin d, (if shift m then 3 * v.2 m - 1 else 3 * v.2 m - 2) ≤ w.2 m ∧
        w.2 m ≤ (if shift m then 3 * v.2 m + 1 else 3 * v.2 m) := by
      intro m; cases hm : shift m <;> have hpm := hidx m <;>
        simp only [parentCoord, hm, Bool.false_eq_true, ↓reduceIte] at hpm ⊢
      · have hd := Int.mul_ediv_add_emod (w.2 m - 1) 3
        have hr0 := Int.emod_nonneg (w.2 m - 1) (by norm_num : (3 : ℤ) ≠ 0)
        have hr1 := Int.emod_lt_of_pos (w.2 m - 1) (by norm_num : (0 : ℤ) < 3); omega
      · have hd := Int.mul_ediv_add_emod (w.2 m + 1) 3
        have hr0 := Int.emod_nonneg (w.2 m + 1) (by norm_num : (3 : ℤ) ≠ 0)
        have hr1 := Int.emod_lt_of_pos (w.2 m + 1) (by norm_num : (0 : ℤ) < 3); omega
    let dig : Fin d → Fin 3 := fun m =>
      if hm : shift m then
        ⟨(w.2 m - (3 * v.2 m - 1)).toNat, by
          have hbm := hbds m; simp only [hm, ↓reduceIte] at hbm; omega⟩
      else
        ⟨(w.2 m - (3 * v.2 m - 2)).toNat, by
          have hbm := hbds m
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at hbm; omega⟩
    refine Finset.mem_image.mpr ⟨w.2, Finset.mem_image.mpr ⟨dig, Finset.mem_univ _, ?_⟩,
      by ext <;> simp [hq]⟩
    ext m; have hbm := hbds m; dsimp [dig]
    by_cases hm : shift m <;>
      simp only [hm, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] at hbm ⊢ <;> omega
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (Finset.card_image_le.trans_eq (by simp)))

private theorem branching_card_le_leaves {d : ℕ}
    (T : Finset (ℤ × (Fin d → ℤ))) (shift : Fin d → Bool) (qTop : ℤ) :
    (T.filter fun v => 2 ≤ (childrenOf T shift qTop v).card).card ≤
      (T.filter fun v => (childrenOf T shift qTop v).card = 0).card := by
  have hdisj : Set.PairwiseDisjoint (T : Set (ℤ × (Fin d → ℤ))) (childrenOf T shift qTop) := by
    intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    dsimp [childrenOf] at hw₁ hw₂; rw [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  have hsum_le : ∑ v ∈ T, (childrenOf T shift qTop v).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ T)
  let L := T.filter fun v => (childrenOf T shift qTop v).card = 0
  let B := T.filter fun v => 2 ≤ (childrenOf T shift qTop v).card
  let M := T.filter fun v => (childrenOf T shift qTop v).card = 1
  have hT_split : T.card = L.card + M.card + B.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (fun v => (childrenOf T shift qTop v).card = 0) (s := T)
    have h2 := Finset.card_filter_add_card_filter_not
      (fun v => (childrenOf T shift qTop v).card = 1)
      (s := T.filter fun v => ¬ (childrenOf T shift qTop v).card = 0)
    have hm : ((T.filter fun v => ¬ (childrenOf T shift qTop v).card = 0).filter
        fun v => (childrenOf T shift qTop v).card = 1) = M := by
      ext v; dsimp only [M]; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hb : ((T.filter fun v => ¬ (childrenOf T shift qTop v).card = 0).filter
        fun v => ¬ (childrenOf T shift qTop v).card = 1) = B := by
      ext v; dsimp only [B]; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [← h2, hm, hb] at h1
    change L.card + (M.card + B.card) = T.card at h1
    omega
  have hsum_ge : M.card + 2 * B.card ≤ ∑ v ∈ T, (childrenOf T shift qTop v).card := by
    have hdisjMB : Disjoint M B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hM_le : M.card ≤ ∑ v ∈ M, (childrenOf T shift qTop v).card := by
      have h := Finset.sum_le_sum (s := M) fun v hv => (Finset.mem_filter.mp hv).2.symm.le
      simpa using h
    have hB_le : 2 * B.card ≤ ∑ v ∈ B, (childrenOf T shift qTop v).card := by
      have h := Finset.sum_le_sum (s := B) fun v hv => (Finset.mem_filter.mp hv).2
      simpa [mul_comm] using h
    calc M.card + 2 * B.card
        ≤ (∑ v ∈ M, (childrenOf T shift qTop v).card) +
          (∑ v ∈ B, (childrenOf T shift qTop v).card) := add_le_add hM_le hB_le
      _ = ∑ v ∈ M ∪ B, (childrenOf T shift qTop v).card := (Finset.sum_union hdisjMB).symm
      _ ≤ ∑ v ∈ T, (childrenOf T shift qTop v).card := Finset.sum_le_sum_of_subset
          (Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T))
  change B.card ≤ L.card; omega

private theorem ancIter_dCanonIdx {d : ℕ} [NeZero d] {ε : ℝ} (hε0 : 0 < ε)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (σ : Fin 31)
    (x : EuclideanSpace ℝ (Fin d)) (q : ℤ) (t : ℕ) :
    ancIter shift t (q, dCanonIdx ε u shift (phaseScale σ q) x) =
      (q + (t : ℤ), dCanonIdx ε u shift (phaseScale σ (q + (t : ℤ))) x) := by
  induction t with
  | zero => simp [ancIter]
  | succ t ih =>
    rw [ancIter_add, ih]
    ext
    · simp [ancIter]; ring
    · simp [ancIter, dCanonIdx_phaseScale_succ hε0, add_assoc]

private theorem ancIter_mem_of_mem_treeNodes {d : ℕ} [NeZero d] {ε : ℝ} (hε0 : 0 < ε)
    {U : Finset (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    {shift : Fin d → Bool} {qMin qTop : ℤ} {σ : Fin 31} {w : ℤ × (Fin d → ℤ)}
    (hw : w ∈ treeNodes U ε u shift qMin qTop σ) (m : ℕ) (hm : w.1 + (m : ℤ) ≤ qTop) :
    ancIter shift m w ∈ treeNodes U ε u shift qMin qTop σ := by
  obtain ⟨hqMin, _, x, hxU, hidx⟩ := (mem_treeNodes_iff).mp hw
  have hw_eq : w = (w.1, dCanonIdx ε u shift (phaseScale σ w.1) x) := by ext <;> simp [hidx]
  rw [hw_eq, ancIter_dCanonIdx hε0]
  exact mem_treeNodes_iff.mpr ⟨by omega, hm, x, hxU, rfl⟩

private theorem unique_descendant_of_chain {d : ℕ}
    (T : Finset (ℤ × (Fin d → ℤ))) (shift : Fin d → Bool) (qTop : ℤ)
    (t : ℕ) {w₁ w₂ : ℤ × (Fin d → ℤ)}
    (hup₁ : ∀ m ≤ t, ancIter shift m w₁ ∈ T) (hup₂ : ∀ m ≤ t, ancIter shift m w₂ ∈ T)
    (hfst : w₁.1 = w₂.1) (hanc : ancIter shift t w₁ = ancIter shift t w₂)
    (hchain : ∀ m : ℕ, 1 ≤ m → m ≤ t →
      (childrenOf T shift qTop (ancIter shift m w₂)).card ≤ 1)
    (htop : w₂.1 + (t : ℤ) ≤ qTop) : w₁ = w₂ := by
  induction t generalizing w₁ w₂ with
  | zero => simpa [ancIter] using hanc
  | succ t ih =>
    let p₁ := ancIter shift 1 w₁
    let p₂ := ancIter shift 1 w₂
    have hp_eq : p₁ = p₂ := by
      refine ih (fun m hm => ?_) (fun m hm => ?_) ?_ ?_ (fun m hm1 hm2 => ?_) ?_
      · rw [← ancIter_add]; exact hup₁ (1 + m) (by omega)
      · rw [← ancIter_add]; exact hup₂ (1 + m) (by omega)
      · dsimp [p₁, p₂, ancIter]; omega
      · dsimp [p₁, p₂]; rw [← ancIter_add, ← ancIter_add, add_comm 1 t]; exact hanc
      · dsimp [p₂]; rw [← ancIter_add]; exact hchain (1 + m) (by omega) (by omega)
      · dsimp [p₂, ancIter]; omega
    have hw1 : w₁ ∈ T := by simpa [ancIter] using hup₁ 0 (Nat.zero_le _)
    have hw2 : w₂ ∈ T := by simpa [ancIter] using hup₂ 0 (Nat.zero_le _)
    have hmem₁ : w₁ ∈ childrenOf T shift qTop p₂ := by
      dsimp [childrenOf]; rw [Finset.mem_filter]
      exact ⟨hw1, by omega, by rw [← hp_eq]; rfl⟩
    have hmem₂ : w₂ ∈ childrenOf T shift qTop p₂ := by
      dsimp [childrenOf]; rw [Finset.mem_filter]
      exact ⟨hw2, by omega, rfl⟩
    exact Finset.card_le_one.mp (hchain 1 le_rfl (by omega)) w₁ hmem₁ w₂ hmem₂

private theorem ancIter_partner_eq {d : ℕ} [NeZero d]
    (T : Finset (ℤ × (Fin d → ℤ))) (shift : Fin d → Bool) (hshift0 : shift 0 = false)
    (qTop : ℤ) (v c : ℤ × (Fin d → ℤ)) (side : Bool) (s : ℕ) (hs : s = 27 ∨ s = 28)
    (t0 : ℕ) (wc0 wo0 : ℤ × (Fin d → ℤ))
    (hup_wc : ∀ m ≤ t0 - 1, ancIter shift m wc0 ∈ T)
    (hup_wo : ∀ m ≤ t0 - 1, ancIter shift m wo0 ∈ T)
    (ht0 : 5 ≤ t0) (hfst0 : wc0.1 = wo0.1) (htop0 : wc0.1 + (t0 : ℤ) = v.1) (hv_top : v.1 ≤ qTop)
    (hm_eq : ∀ m : Fin d, m ≠ 0 → wo0.2 m = wc0.2 m)
    (h0_eq : wo0.2 0 = wc0.2 0 + (if side then -(s : ℤ) else (s : ℤ)))
    (hc0 : ancIter shift (t0 - 1) wc0 = c)
    (hch0 : ∀ m, 1 ≤ m → m < t0 → (childrenOf T shift qTop (ancIter shift m wc0)).card ≤ 1) :
    ancIter shift (t0 - 1) wo0 =
      (c.1, Function.update c.2 0 (if side then c.2 0 - 1 else c.2 0 + 1)) := by
  have hne_c : ancIter shift (t0 - 1) wo0 ≠ c := by
    intro heq_c
    have hne_w : wo0 ≠ wc0 := fun hww => by
      rw [hww] at h0_eq; rcases hs with rfl | rfl <;>
        cases hsd : side <;> simp [hsd] at h0_eq
    by_cases hall : ∀ m : ℕ, 1 ≤ m → m ≤ t0 - 1 →
        (childrenOf T shift qTop (ancIter shift m wc0)).card ≤ 1
    · exact hne_w (unique_descendant_of_chain T shift qTop (t0 - 1) hup_wo hup_wc
        hfst0.symm (heq_c.trans hc0.symm) hall (by omega))
    · push Not at hall; obtain ⟨m, hm1, hm2, hgt1⟩ := hall
      exact absurd hgt1 (Nat.not_lt.mpr (hch0 m hm1 (by omega)))
  have hc0_bds := (iterate_parentCoord_false_eq_iff (t0 - 1) (wc0.2 0) (c.2 0)).mp
    (by rw [← ancIter_snd_zero hshift0, hc0])
  have hpow81 : (81 : ℤ) ≤ (3 : ℤ) ^ (t0 - 1) :=
    (show (81 : ℤ) = (3 : ℤ) ^ 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hs_bds : (27 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 28 := by rcases hs with rfl | rfl <;> norm_num
  have h0_val : (ancIter shift (t0 - 1) wo0).2 0 =
      if side then c.2 0 - 1 else c.2 0 + 1 := by
    rw [ancIter_snd_zero hshift0]
    cases hsd : side <;> simp only [hsd, ↓reduceIte, Bool.false_eq_true] at h0_eq ⊢
    · by_cases hle0 : wo0.2 0 ≤ c.2 0 * (3 : ℤ) ^ (t0 - 1)
      · exfalso; apply hne_c; ext m
        · have := congrArg Prod.fst hc0; simp only [ancIter] at this ⊢; omega
        · by_cases hm0 : m = 0
          · subst hm0; rw [ancIter_snd_zero hshift0]
            exact (iterate_parentCoord_false_eq_iff _ _ _).mpr ⟨by linarith, hle0⟩
          · rw [← hc0]; exact ancIter_snd_of_eq shift (t0 - 1) (hm_eq m hm0)
      · push Not at hle0
        exact (iterate_parentCoord_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
    · by_cases hge0 : (c.2 0 - 1) * (3 : ℤ) ^ (t0 - 1) + 1 ≤ wo0.2 0
      · exfalso; apply hne_c; ext m
        · have := congrArg Prod.fst hc0; simp only [ancIter] at this ⊢; omega
        · by_cases hm0 : m = 0
          · subst hm0; rw [ancIter_snd_zero hshift0]
            exact (iterate_parentCoord_false_eq_iff _ _ _).mpr ⟨hge0, by linarith⟩
          · rw [← hc0]; exact ancIter_snd_of_eq shift (t0 - 1) (hm_eq m hm0)
      · push Not at hge0
        exact (iterate_parentCoord_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
  ext m
  · have := congrArg Prod.fst hc0; simp only [ancIter] at this ⊢; omega
  · by_cases hm0 : m = 0
    · subst hm0; simp [h0_val]
    · dsimp only; rw [Function.update_of_ne hm0, ← hc0]
      exact ancIter_snd_of_eq shift (t0 - 1) (hm_eq m hm0)

private theorem ancIter_partner_ne {d : ℕ} [NeZero d]
    (shift : Fin d → Bool) (hshift0 : shift 0 = false) (side : Bool)
    (s : ℕ) (hs : s = 27 ∨ s = 28) (k : ℕ) (hk1 : 1 ≤ k)
    (wca woa wcb wob : ℤ × (Fin d → ℤ))
    (hwca_k : ancIter shift k wca = wcb)
    (hoa0 : woa.2 0 = wca.2 0 + (if side then -(s : ℤ) else (s : ℤ)))
    (hob0 : wob.2 0 = wcb.2 0 + (if side then -(s : ℤ) else (s : ℤ))) :
    ancIter shift k woa ≠ wob := by
  intro hzw
  have hwc_bds := (iterate_parentCoord_false_eq_iff k (wca.2 0) (wcb.2 0)).mp
    (by rw [← ancIter_snd_zero hshift0, hwca_k])
  have hz_bds := (iterate_parentCoord_false_eq_iff k (woa.2 0) (wob.2 0)).mp
    (by rw [← ancIter_snd_zero hshift0]; exact congrArg (fun q => q.2 0) hzw)
  have h3k : (3 : ℤ) ≤ (3 : ℤ) ^ k :=
    (show (3 : ℤ) = (3 : ℤ) ^ 1 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hk1
  have hs_bds : (27 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 28 := by rcases hs with rfl | rfl <;> norm_num
  cases hsd : side <;>
    simp only [hsd, ↓reduceIte, Bool.false_eq_true] at hoa0 hob0 <;> nlinarith

/-! ### Phase tree charging and Type 2 edge bound -/

private theorem sum_pairType2Edges_phase_le {d k : ℕ} [NeZero d]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (hε0 : 0 < ε) {u : EuclideanSpace ℝ (Fin d)}
    {shift : Fin d → Bool} (hshift0 : shift 0 = false)
    {qMin qTop : ℤ} (σ : Fin 31) :
    (∑ q ∈ Finset.Icc qMin qTop,
      ∑ idx ∈ (pointUnion P).image (dCanonIdx ε u shift (phaseScale σ q)),
        ∑ s ∈ ({27, 28} : Finset ℕ),
          (pairType2Edges P ε u shift (31 * q + (σ : ℤ)) idx s).card) ≤
      96 * 3 ^ d * (pointUnion P).card := by
  classical
  set U := pointUnion P
  set T := treeNodes U ε u shift qMin qTop σ
  let partner (p : (ℤ × (Fin d → ℤ)) × ℕ) : ℤ × (Fin d → ℤ) :=
    (p.1.1, Function.update p.1.2 0 (p.1.2 0 + (p.2 : ℤ)))
  let activePairs : Finset ((ℤ × (Fin d → ℤ)) × ℕ) :=
    (T ×ˢ ({27, 28} : Finset ℕ)).filter fun p => partner p ∈ T
  have hsum_active :
      (∑ q ∈ Finset.Icc qMin qTop,
        ∑ idx ∈ U.image (dCanonIdx ε u shift (phaseScale σ q)),
          ∑ s ∈ ({27, 28} : Finset ℕ),
            (pairType2Edges P ε u shift (31 * q + (σ : ℤ)) idx s).card) ≤
      2 * activePairs.card := by
    have hT_sum : (∑ w ∈ T, ∑ s ∈ ({27, 28} : Finset ℕ),
          (pairType2Edges P ε u shift (31 * w.1 + (σ : ℤ)) w.2 s).card) =
        ∑ q ∈ Finset.Icc qMin qTop,
          ∑ idx ∈ U.image (dCanonIdx ε u shift (phaseScale σ q)),
            ∑ s ∈ ({27, 28} : Finset ℕ),
              (pairType2Edges P ε u shift (31 * q + (σ : ℤ)) idx s).card := by
      dsimp [T, treeNodes]; rw [Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun q _ =>
          Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)
      · intro q₁ _ q₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
        rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨_, _, h2⟩
        exact hne (congrArg Prod.fst h2).symm
    rw [← hT_sum, ← Finset.sum_product']
    calc ∑ p ∈ T ×ˢ ({27, 28} : Finset ℕ),
          (pairType2Edges P ε u shift (31 * p.1.1 + (σ : ℤ)) p.1.2 p.2).card
        ≤ ∑ p ∈ T ×ˢ ({27, 28} : Finset ℕ), if p ∈ activePairs then 2 else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          by_cases hact : p ∈ activePairs
          · rw [ite_eq_left hact]; exact card_pairType2Edges_le P ε u shift _ p.1.2 p.2
          · rw [ite_eq_right hact]
            have hemp : ¬ ((tilePts U ε u shift (scaleFactorD (31 * p.1.1 + (σ : ℤ)))
                p.1.2).Nonempty ∧
              (tilePts U ε u shift (scaleFactorD (31 * p.1.1 + (σ : ℤ)))
                (Function.update p.1.2 0 (p.1.2 0 + (p.2 : ℤ)))).Nonempty) := by
              rintro ⟨_, ⟨y, hy⟩⟩
              obtain ⟨hyU, hyidx⟩ := mem_tilePts_iff.mp hy
              obtain ⟨hq1, hq2, _⟩ := mem_treeNodes_iff.mp (Finset.mem_product.mp hp).1
              exact hact (Finset.mem_filter.mpr
                ⟨hp, mem_treeNodes_iff.mpr ⟨hq1, hq2, y, hyU, hyidx⟩⟩)
            rw [pairType2Edges_eq_empty_of_not_nonempty P ε u shift _ p.1.2 p.2 hemp]; simp
      _ = 2 * activePairs.card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
            smul_eq_mul, mul_comm]
  let anchors : Finset (ℤ × (Fin d → ℤ)) :=
    T.filter fun v => v.1 = qTop ∨ 2 ≤ (childrenOf T shift qTop v).card
  have hanchors_card : anchors.card ≤ 2 * U.card := by
    let Ttop := T.filter fun v => v.1 = qTop
    let B := T.filter fun v => 2 ≤ (childrenOf T shift qTop v).card
    let L := T.filter fun v => (childrenOf T shift qTop v).card = 0
    have hTtop : Ttop.card ≤ U.card := by
      have hsub : Ttop ⊆ (U.image (dCanonIdx ε u shift (phaseScale σ qTop))).image
          fun idx => (qTop, idx) := by
        intro v hv; obtain ⟨hvT, hqTop⟩ := Finset.mem_filter.mp hv
        obtain ⟨_, _, x, hxU, hidx⟩ := mem_treeNodes_iff.mp hvT
        exact Finset.mem_image.mpr ⟨v.2, Finset.mem_image.mpr ⟨x, hxU, hqTop ▸ hidx⟩,
          by ext <;> simp [hqTop]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_image_le)
    have hL : L.card ≤ U.card := by
      have hsub : L ⊆ (U.image (dCanonIdx ε u shift (phaseScale σ qMin))).image
          fun idx => (qMin, idx) := by
        intro v hv; obtain ⟨hvT, hleaf⟩ := Finset.mem_filter.mp hv
        obtain ⟨hqMin, hqTop', x, hxU, hidx⟩ := mem_treeNodes_iff.mp hvT
        have hv1 : v.1 = qMin := by
          by_contra hne
          let w := (v.1 - 1, dCanonIdx ε u shift (phaseScale σ (v.1 - 1)) x)
          have hw_child : w ∈ childrenOf T shift qTop v := by
            dsimp [childrenOf]; rw [Finset.mem_filter]; dsimp [w]
            refine ⟨mem_treeNodes_iff.mpr ⟨by omega, by omega, x, hxU, rfl⟩, by omega, ?_⟩
            dsimp [parentNode]
            rw [dCanonIdx_phaseScale_succ hε0, show v.1 - 1 + 1 = v.1 by omega, hidx]
          exact Finset.card_ne_zero_of_mem hw_child hleaf
        exact Finset.mem_image.mpr ⟨v.2, Finset.mem_image.mpr ⟨x, hxU, hv1 ▸ hidx⟩,
          by ext <;> simp [hv1]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_image_le)
    have hsubA : anchors ⊆ Ttop ∪ B := by
      intro v hv; obtain ⟨hvT, h1 | h2⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, h2⟩)
    calc anchors.card ≤ (Ttop ∪ B).card := Finset.card_le_card hsubA
      _ ≤ Ttop.card + B.card := Finset.card_union_le _ _
      _ ≤ U.card + L.card := add_le_add hTtop (branching_card_le_leaves T shift qTop)
      _ ≤ 2 * U.card := by omega
  have hAncEx : ∀ w ∈ T, ∃ m : ℕ, m ≤ (qTop - w.1).toNat ∧ ancIter shift m w ∈ anchors := by
    intro w hw; obtain ⟨_, hqTop', _⟩ := mem_treeNodes_iff.mp hw
    let kTop := (qTop - w.1).toNat
    refine ⟨kTop, le_rfl, Finset.mem_filter.mpr ⟨ancIter_mem_of_mem_treeNodes hε0 hw kTop
      (by omega), Or.inl (by simp only [ancIter]; omega)⟩⟩
  let anchorDepth (w : ℤ × (Fin d → ℤ)) : ℕ :=
    if h : ∃ m : ℕ, ancIter shift m w ∈ anchors then Nat.find h else 0
  let overlineP (w : ℤ × (Fin d → ℤ)) : ℤ × (Fin d → ℤ) :=
    ancIter shift (anchorDepth w) w
  have hoverlineP_mem : ∀ w ∈ T, overlineP w ∈ anchors := by
    intro w hw; obtain ⟨m, _, hm⟩ := hAncEx w hw
    simp only [overlineP, anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]
    exact Nat.find_spec (⟨m, hm⟩ : ∃ m, ancIter shift m w ∈ anchors)
  have hdepth_le : ∀ w ∈ T, anchorDepth w ≤ (qTop - w.1).toNat := by
    intro w hw; obtain ⟨m, hmle, hm⟩ := hAncEx w hw
    simp only [anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]; exact (Nat.find_min' _ hm).trans hmle
  have hnot_anc_lt : ∀ w ∈ T, ∀ m < anchorDepth w, ancIter shift m w ∉ anchors := by
    intro w hw m hm; obtain ⟨m₀, _, hm₀⟩ := hAncEx w hw
    simp only [anchorDepth] at hm; rw [dite_eq_left ⟨m₀, hm₀⟩] at hm; exact Nat.find_min _ hm
  have hchain_lt : ∀ w ∈ T, ∀ m, 1 ≤ m → m < anchorDepth w →
      (childrenOf T shift qTop (ancIter shift m w)).card ≤ 1 := by
    intro w hw m _ hm2; have hna := hnot_anc_lt w hw m hm2
    have hmT : ancIter shift m w ∈ T := ancIter_mem_of_mem_treeNodes hε0 hw m
      (by have := hdepth_le w hw; have := (mem_treeNodes_iff.mp hw).2.1; omega)
    have hnot2 : ¬ (2 ≤ (childrenOf T shift qTop (ancIter shift m w)).card) := fun h2 =>
      hna (Finset.mem_filter.mpr ⟨hmT, Or.inr h2⟩)
    omega
  have hchild_of_pos : ∀ w ∈ T, 1 ≤ anchorDepth w →
      ancIter shift (anchorDepth w - 1) w ∈ childrenOf T shift qTop (overlineP w) := by
    intro w hw hpos; have htle := hdepth_le w hw; have hqTop' := (mem_treeNodes_iff.mp hw).2.1
    dsimp [childrenOf]; rw [Finset.mem_filter]
    refine ⟨ancIter_mem_of_mem_treeNodes hε0 hw _ (by omega),
      by simp only [ancIter]; omega, ?_⟩
    change ancIter shift 1 (ancIter shift (anchorDepth w - 1) w) = overlineP w
    simp only [overlineP]; rw [← ancIter_add, show anchorDepth w - 1 + 1 = anchorDepth w by omega]
  let isRightCharged (p : (ℤ × (Fin d → ℤ)) × ℕ) : Bool :=
    decide ((overlineP (partner p)).1 < (overlineP p.1).1)
  let chargeAnchor (p : (ℤ × (Fin d → ℤ)) × ℕ) : ℤ × (Fin d → ℤ) :=
    if isRightCharged p then overlineP (partner p) else overlineP p.1
  have hactive_le : activePairs.card ≤ 48 * 3 ^ d * U.card := by
    have hpart : activePairs.card ≤
        ∑ v ∈ anchors, (activePairs.filter fun p => chargeAnchor p = v).card := by
      have hsub : activePairs ⊆ anchors.biUnion
          fun v => activePairs.filter fun p => chargeAnchor p = v := by
        intro p hp; obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_biUnion.mpr ⟨chargeAnchor p, ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        dsimp [chargeAnchor]; split_ifs
        · exact hoverlineP_mem _ hpartT
        · exact hoverlineP_mem _ (Finset.mem_product.mp hpprod).1
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfiber : ∀ v ∈ anchors,
        (activePairs.filter fun p => chargeAnchor p = v).card ≤ 24 * 3 ^ d := by
      intro v hvA
      set Fv := activePairs.filter fun p => chargeAnchor p = v
      have hprop : ∀ p ∈ Fv,
          let side := isRightCharged p
          let wc := if side then partner p else p.1
          let wo := if side then p.1 else partner p
          wc ∈ T ∧ wo ∈ T ∧ wc.1 = p.1.1 ∧ wo.1 = p.1.1 ∧
          (p.2 = 27 ∨ p.2 = 28) ∧
          overlineP wc = v ∧ v.1 ≤ (overlineP wo).1 ∧
          anchorDepth wc = (v.1 - p.1.1).toNat ∧
          (∀ m : Fin d, m ≠ 0 → wo.2 m = wc.2 m) ∧
          wo.2 0 = wc.2 0 + (if side then -(p.2 : ℤ) else (p.2 : ℤ)) ∧
          p = (if side then (wc.1, Function.update wc.2 0 (wc.2 0 - (p.2 : ℤ)))
            else wc, p.2) := by
        intro p hpFv
        obtain ⟨hpAct, hch⟩ := Finset.mem_filter.mp hpFv
        obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hpAct
        obtain ⟨hpT, hps⟩ := Finset.mem_product.mp hpprod
        have hs27 : p.2 = 27 ∨ p.2 = 28 := by simpa using hps
        by_cases hside : isRightCharged p = true
        · have hlt : (overlineP (partner p)).1 < (overlineP p.1).1 := of_decide_eq_true hside
          have hbar : overlineP (partner p) = v := by
            dsimp [chargeAnchor] at hch; rw [ite_eq_left hside] at hch; exact hch
          have hdepth : anchorDepth (partner p) = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth (partner p) : ℤ) = v.1 at h1; omega
          simp only [hside, ↓reduceIte]
          refine ⟨hpartT, hpT, rfl, trivial, hs27, hbar, by rw [← hbar]; exact hlt.le, hdepth,
            fun m hm => by simp only [partner]; rw [Function.update_of_ne hm],
            by simp only [partner, Function.update_self]; omega, ?_⟩
          simp only [partner]; ext <;> simp
        · push Not at hside; have hsideF := Bool.eq_false_iff.mpr hside
          have hge : (overlineP p.1).1 ≤ (overlineP (partner p)).1 := by
            have := of_decide_eq_false hsideF; omega
          have hbar : overlineP p.1 = v := by
            dsimp [chargeAnchor] at hch; rw [ite_eq_right hside] at hch; exact hch
          have hdepth : anchorDepth p.1 = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth p.1 : ℤ) = v.1 at h1; omega
          simp only [hsideF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpT, hpartT, trivial, rfl, hs27, hbar, by rw [← hbar]; exact hge, hdepth,
            fun m hm => by simp only [partner]; rw [Function.update_of_ne hm],
            by simp only [partner, Function.update_self], trivial⟩
      have hwc_of_ht : ∀ p₁ ∈ Fv, ∀ p₂ ∈ Fv,
          (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat →
          ancIter shift ((v.1 - p₁.1.1).toNat - 1)
            (if isRightCharged p₁ then partner p₁ else p₁.1) =
          ancIter shift ((v.1 - p₂.1.1).toNat - 1)
            (if isRightCharged p₂ then partner p₂ else p₂.1) →
          (if isRightCharged p₁ then partner p₁ else p₁.1) =
            (if isRightCharged p₂ then partner p₂ else p₂.1) := by
        intro p₁ hp₁ p₂ hp₂ ht_eq hc_eq
        have h1 := hprop p₁ hp₁; have h2 := hprop p₂ hp₂
        set t := (v.1 - p₂.1.1).toNat
        refine unique_descendant_of_chain T shift qTop (t - 1)
          (fun m hm => ancIter_mem_of_mem_treeNodes hε0 h1.1 m ?_)
          (fun m hm => ancIter_mem_of_mem_treeNodes hε0 h2.1 m ?_)
          ?_ (ht_eq ▸ hc_eq) (fun m hm1 hm2 => hchain_lt _ h2.1 m hm1 (by omega)) ?_
        · have := hdepth_le _ h1.1; have := (mem_treeNodes_iff.mp h1.1).2.1; omega
        · have := hdepth_le _ h2.1; have := (mem_treeNodes_iff.mp h2.1).2.1; omega
        · have hv1 := congrArg Prod.fst h1.2.2.2.2.2.1
          have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1
          simp only [overlineP, ancIter] at hv1 hv2; omega
        · have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1; simp only [overlineP, ancIter] at hv2
          have := (mem_treeNodes_iff.mp (Finset.mem_filter.mp hvA).1).2.1; omega
      let Fv0 := Fv.filter fun p => (v.1 - p.1.1).toNat = 0
      let FvS := Fv.filter fun p => 1 ≤ (v.1 - p.1.1).toNat ∧ (v.1 - p.1.1).toNat ≤ 4
      let FvL := Fv.filter fun p => 5 ≤ (v.1 - p.1.1).toNat
      have hFv0 : Fv0.card ≤ 4 := by
        let g : (ℤ × (Fin d → ℤ)) × ℕ → Bool × ℕ := fun p => (isRightCharged p, p.2)
        have hinj : Set.InjOn g Fv0 := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp₁F, ht₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, ht₂⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg Prod.fst heq
          have hs : p₁.2 = p₂.2 := by
            simpa [g] using congrArg Prod.snd heq
          have hwc₁ : (if isRightCharged p₁ then partner p₁ else p₁.1) = v := by
            have hbar := h1.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h1.2.2.2.2.2.2.2.1, ht₁] at hbar; simpa [ancIter] using hbar
          have hwc₂ : (if isRightCharged p₂ then partner p₂ else p₂.1) = v := by
            have hbar := h2.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h2.2.2.2.2.2.2.2.1, ht₂] at hbar; simpa [ancIter] using hbar
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc₁, hwc₂, hside, hs]
        have hsub : Fv0.image g ⊆ (Finset.univ : Finset Bool) ×ˢ ({27, 28} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hp0, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_product]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases (hprop p (Finset.mem_filter.mp hp0).1).2.2.2.2.1 with h | h <;> simp [g, h]
        calc Fv0.card = (Fv0.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((Finset.univ : Finset Bool) ×ˢ ({27, 28} : Finset ℕ)).card :=
              Finset.card_le_card hsub
          _ = 4 := by decide
      have hFvS : FvS.card ≤ 16 * 3 ^ d := by
        let g : (ℤ × (Fin d → ℤ)) × ℕ → (ℤ × (Fin d → ℤ)) × Bool × ℕ × ℕ := fun p =>
          (ancIter shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1),
            isRightCharged p, (v.1 - p.1.1).toNat, p.2)
        have hinj : Set.InjOn g FvS := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hp₁F := (Finset.mem_filter.mp hp₁).1; have hp₂F := (Finset.mem_filter.mp hp₂).1
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg (fun z => z.2.1) heq
          have hs : p₁.2 = p₂.2 := by
            simpa [g] using congrArg (fun z => z.2.2.2) heq
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F
            (congrArg (fun z => z.2.2.1) heq) (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc, hside, hs]
        have hsub : FvS.image g ⊆ (childrenOf T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 4 ×ˢ ({27, 28} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht1, ht4⟩ := Finset.mem_filter.mp hpS; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc, g]
          refine ⟨?_, ⟨ht1, ht4⟩, ?_⟩
          · have hch := hchild_of_pos _ h1.1 (by omega)
            rw [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch; exact hch
          · rcases h1.2.2.2.2.1 with h | h <;> simp [h]
        calc FvS.card = (FvS.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((childrenOf T shift qTop v) ×ˢ (Finset.univ : Finset Bool) ×ˢ
              Finset.Icc 1 4 ×ˢ ({27, 28} : Finset ℕ)).card := Finset.card_le_card hsub
          _ = (childrenOf T shift qTop v).card * (2 * (4 * 2)) := by simp [Finset.card_product]
          _ ≤ 3 ^ d * 16 := Nat.mul_le_mul_right 16 (card_childrenOf_le T shift qTop v)
          _ = 16 * 3 ^ d := mul_comm _ _
      have hFvL : FvL.card ≤ 4 * 3 ^ d := by
        let g : (ℤ × (Fin d → ℤ)) × ℕ → (ℤ × (Fin d → ℤ)) × Bool × ℕ := fun p =>
          (ancIter shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1), isRightCharged p, p.2)
        have hinj : Set.InjOn g FvL := by
          intro p₁ hp₁ p₂ hp₂ heq
          obtain ⟨hp₁F, _⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, _⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside_eq : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg (fun z => z.2.1) heq
          have hs_eq : p₁.2 = p₂.2 := by
            simpa [g] using congrArg (fun z => z.2.2) heq
          have ht_eq : (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat := by
            by_contra htne
            suffices haux : ∀ pa pb : (ℤ × (Fin d → ℤ)) × ℕ,
                pa ∈ FvL → pb ∈ FvL → isRightCharged pa = isRightCharged pb → pa.2 = pb.2 →
                (v.1 - pb.1.1).toNat < (v.1 - pa.1.1).toNat →
                ancIter shift ((v.1 - pa.1.1).toNat - 1)
                  (if isRightCharged pa then partner pa else pa.1) =
                ancIter shift ((v.1 - pb.1.1).toNat - 1)
                  (if isRightCharged pb then partner pb else pb.1) → False by
              rcases lt_or_gt_of_ne htne with hlt | hgt
              · exact haux p₂ p₁ hp₂ hp₁ hside_eq.symm hs_eq.symm hlt (congrArg Prod.fst heq).symm
              · exact haux p₁ p₂ hp₁ hp₂ hside_eq hs_eq hgt (congrArg Prod.fst heq)
            intro pa pb hpaL hpbL hsideab hsab hlt hc_ab
            obtain ⟨hpaF, hta5⟩ := Finset.mem_filter.mp hpaL
            obtain ⟨hpbF, htb5⟩ := Finset.mem_filter.mp hpbL
            obtain ⟨hwcaT, hwoaT, _, _, _, hwca_bar, _, hwca_dep, hwoa_m, hwoa_0, _⟩ :=
              hprop pa hpaF
            obtain ⟨hwcbT, hwobT, _, _, hsb27, hwcb_bar, _, hwcb_dep, hwob_m, hwob_0, _⟩ :=
              hprop pb hpbF
            set ta := (v.1 - pa.1.1).toNat; set tb := (v.1 - pb.1.1).toNat; set k := ta - tb
            have hk1 : 1 ≤ k := by omega
            set side := isRightCharged pb
            set wca := if isRightCharged pa then partner pa else pa.1
            set woa := if isRightCharged pa then pa.1 else partner pa
            set wcb := if side then partner pb else pb.1
            set wob := if side then pb.1 else partner pb
            have hv_top : v.1 ≤ qTop := (mem_treeNodes_iff.mp (Finset.mem_filter.mp hvA).1).2.1
            have hwca_fst : wca.1 + (ta : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwca_bar; simp only [overlineP, ancIter] at h; omega
            have hwcb_fst : wcb.1 + (tb : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwcb_bar; simp only [overlineP, ancIter] at h; omega
            have hwca_up : ∀ m ≤ ta, ancIter shift m wca ∈ T := fun m hm =>
              ancIter_mem_of_mem_treeNodes hε0 hwcaT m (by omega)
            have hwcb_up : ∀ m ≤ tb, ancIter shift m wcb ∈ T := fun m hm =>
              ancIter_mem_of_mem_treeNodes hε0 hwcbT m (by omega)
            have hwoa_up : ∀ m ≤ ta, ancIter shift m woa ∈ T := fun m hm =>
              ancIter_mem_of_mem_treeNodes hε0 hwoaT m (by omega)
            have hwob_up : ∀ m ≤ tb, ancIter shift m wob ∈ T := fun m hm =>
              ancIter_mem_of_mem_treeNodes hε0 hwobT m (by omega)
            have hwca_k : ancIter shift k wca = wcb := unique_descendant_of_chain T shift qTop
              (tb - 1) (fun m hm => by rw [← ancIter_add]; exact hwca_up (k + m) (by omega))
              (fun m hm => hwcb_up m (by omega)) (by simp only [ancIter]; omega)
              (by rw [← ancIter_add, show k + (tb - 1) = ta - 1 by omega]; exact hc_ab)
              (fun m hm1 hm2 => hchain_lt wcb hwcbT m hm1 (by omega)) (by omega)
            set c := ancIter shift (tb - 1) wcb
            have hwoa_0' : woa.2 0 = wca.2 0 + (if side then -(pb.2 : ℤ) else (pb.2 : ℤ)) := by
              simpa [side, hsideab, hsab] using hwoa_0
            have hwoa_top := ancIter_partner_eq T shift hshift0 qTop v c side pb.2 hsb27
              ta wca woa (fun m hm => hwca_up m (by omega)) (fun m hm => hwoa_up m (by omega))
              hta5 (by omega) hwca_fst hv_top hwoa_m hwoa_0' hc_ab
              (fun m hm1 hm2 => hchain_lt wca hwcaT m hm1 (by omega))
            have hwob_top := ancIter_partner_eq T shift hshift0 qTop v c side pb.2 hsb27
              tb wcb wob (fun m hm => hwcb_up m (by omega)) (fun m hm => hwob_up m (by omega))
              htb5 (by omega) hwcb_fst hv_top hwob_m hwob_0 rfl
              (fun m hm1 hm2 => hchain_lt wcb hwcbT m hm1 (by omega))
            set z := ancIter shift k woa
            have hz_ne_wob : z ≠ wob := ancIter_partner_ne shift hshift0 side pb.2 hsb27 k hk1
              wca woa wcb wob hwca_k hwoa_0' hwob_0
            have hz_anc : ancIter shift (tb - 1) z = ancIter shift (tb - 1) wob := by
              dsimp [z]; rw [← ancIter_add, show k + (tb - 1) = ta - 1 by omega]
              exact hwoa_top.trans hwob_top.symm
            by_cases hall : ∀ m : ℕ, 1 ≤ m → m ≤ tb - 1 →
                (childrenOf T shift qTop (ancIter shift m wob)).card ≤ 1
            · exact hz_ne_wob (unique_descendant_of_chain T shift qTop (tb - 1)
                (fun m hm => by dsimp [z]; rw [← ancIter_add]; exact hwoa_up (k + m) (by omega))
                (fun m hm => hwob_up m (by omega))
                (by dsimp [z]; simp only [ancIter]; omega) hz_anc hall (by omega))
            · push Not at hall; obtain ⟨m, hm1, hm2, hgt1⟩ := hall
              have hm_anc : ancIter shift m wob ∈ anchors :=
                Finset.mem_filter.mpr ⟨hwob_up m (by omega), Or.inr (by omega)⟩
              have hd_le : anchorDepth wob ≤ m := by
                obtain ⟨m₀, _, hm₀⟩ := hAncEx wob hwobT
                simp only [anchorDepth]; rw [dite_eq_left ⟨m₀, hm₀⟩]; exact Nat.find_min' _ hm_anc
              have hov_lt : (overlineP wob).1 < v.1 := by simp only [overlineP, ancIter]; omega
              omega
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F ht_eq (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc, hside_eq, hs_eq]
        have hsub : FvL.image g ⊆ (childrenOf T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ ({27, 28} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht5⟩ := Finset.mem_filter.mp hpL; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, g]
          refine ⟨?_, ?_⟩
          · have hch := hchild_of_pos _ h1.1 (by omega)
            rw [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch; exact hch
          · rcases h1.2.2.2.2.1 with h | h <;> simp [h]
        calc FvL.card = (FvL.image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((childrenOf T shift qTop v) ×ˢ (Finset.univ : Finset Bool) ×ˢ
              ({27, 28} : Finset ℕ)).card := Finset.card_le_card hsub
          _ = (childrenOf T shift qTop v).card * (2 * 2) := by simp [Finset.card_product]
          _ ≤ 3 ^ d * 4 := Nat.mul_le_mul_right 4 (card_childrenOf_le T shift qTop v)
          _ = 4 * 3 ^ d := mul_comm _ _
      have hFv_sub : Fv ⊆ Fv0 ∪ FvS ∪ FvL := by
        intro p hp; simp only [Fv0, FvS, FvL, Finset.mem_union, Finset.mem_filter]
        have htri : (v.1 - p.1.1).toNat = 0 ∨
            (1 ≤ (v.1 - p.1.1).toNat ∧ (v.1 - p.1.1).toNat ≤ 4) ∨
            5 ≤ (v.1 - p.1.1).toNat := by omega
        rcases htri with h0 | hs | hl
        · exact Or.inl (Or.inl ⟨hp, h0⟩)
        · exact Or.inl (Or.inr ⟨hp, hs⟩)
        · exact Or.inr ⟨hp, hl⟩
      linarith [Finset.card_le_card (s := Fv) (t := Fv0 ∪ FvS ∪ FvL) hFv_sub,
        Finset.card_union_le (Fv0 ∪ FvS) FvL, Finset.card_union_le Fv0 FvS,
        hFv0, hFvS, hFvL, Nat.one_le_pow d 3 (by decide)]
    calc activePairs.card
        ≤ ∑ v ∈ anchors, (activePairs.filter fun p => chargeAnchor p = v).card := hpart
      _ ≤ ∑ _ ∈ anchors, 24 * 3 ^ d := Finset.sum_le_sum hfiber
      _ = anchors.card * (24 * 3 ^ d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * U.card) * (24 * 3 ^ d) := Nat.mul_le_mul_right _ hanchors_card
      _ = 48 * 3 ^ d * U.card := by ring
  exact hsum_active.trans (by linarith)

private theorem sum_pairType2Edges_le {d k : ℕ} [NeZero d]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (hε0 : 0 < ε) {u : EuclideanSpace ℝ (Fin d)}
    {shift : Fin d → Bool} (hshift0 : shift 0 = false) :
    (∑ p ∈ scaleRange (pointUnion P),
      ∑ idx ∈ (pointUnion P).image (dCanonIdx ε u shift (scaleFactorD p)),
        ∑ s ∈ ({27, 28} : Finset ℕ), (pairType2Edges P ε u shift p idx s).card) ≤
      2976 * 3 ^ d * (pointUnion P).card := by
  classical
  set U := pointUnion P
  by_cases hSR : (scaleRange U).Nonempty
  · let qMin : ℤ := ((scaleRange U).min' hSR) / 31
    let qTop : ℤ := ((scaleRange U).max' hSR) / 31
    have hq : qMin ≤ qTop :=
      Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ (Finset.max'_mem _ hSR))
    let emb : ℤ → Fin 31 × ℤ := fun p =>
      (⟨(p % 31).toNat, by
        have := Int.emod_nonneg p (by norm_num : (31 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 31); omega⟩, p / 31)
    have hemb_val : ∀ p : ℤ, 31 * (emb p).2 + ((emb p).1 : ℤ) = p := by
      intro p; dsimp [emb]
      have := Int.emod_nonneg p (by norm_num : (31 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 31)
      have := Int.mul_ediv_add_emod p 31; simp; omega
    have hemb_mem : ∀ p ∈ scaleRange U,
        emb p ∈ (Finset.univ : Finset (Fin 31)) ×ˢ Finset.Icc qMin qTop := by
      intro p hp; rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ hp),
        Int.ediv_le_ediv (by norm_num) (Finset.le_max' _ _ hp)⟩
    let f : ℤ → ℕ := fun p =>
      ∑ idx ∈ U.image (dCanonIdx ε u shift (scaleFactorD p)),
        ∑ s ∈ ({27, 28} : Finset ℕ), (pairType2Edges P ε u shift p idx s).card
    calc (∑ p ∈ scaleRange U, f p)
        = ∑ z ∈ (scaleRange U).image emb, f (31 * z.2 + (z.1 : ℤ)) := by
          rw [Finset.sum_image fun p₁ _ p₂ _ h => by
            have h1 := congrArg (fun z : Fin 31 × ℤ => 31 * z.2 + (z.1 : ℤ)) h
            rwa [hemb_val p₁, hemb_val p₂] at h1]
          exact Finset.sum_congr rfl fun p _ => by rw [hemb_val p]
      _ ≤ ∑ z ∈ (Finset.univ : Finset (Fin 31)) ×ˢ Finset.Icc qMin qTop,
            f (31 * z.2 + (z.1 : ℤ)) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hemb_mem)
      _ = ∑ σ : Fin 31, ∑ q ∈ Finset.Icc qMin qTop,
            ∑ idx ∈ U.image (dCanonIdx ε u shift (phaseScale σ q)),
              ∑ s ∈ ({27, 28} : Finset ℕ),
                (pairType2Edges P ε u shift (31 * q + (σ : ℤ)) idx s).card := by
          rw [Finset.sum_product]; rfl
      _ ≤ ∑ _ : Fin 31, 96 * 3 ^ d * U.card :=
          Finset.sum_le_sum fun σ _ => sum_pairType2Edges_phase_le hε0 hshift0 σ
      _ = 2976 * 3 ^ d * U.card := by simp [Finset.sum_const]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSR]; simp

/-! ### Main sparsity and existence theorems -/

/-- Sparsity theorem: `dSpaceSpanner P ε` has at most `3720 * 6^d * |directionNet d ε| * |⋃ P|`
edges. -/
theorem card_dSpaceSpanner_edges_le {d k : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε)
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    [Fintype (dSpaceSpanner P ε).edgeSet] :
    (dSpaceSpanner P ε).edgeFinset.card ≤
      3720 * 6 ^ d * (directionNet d ε).card * (Finset.univ.biUnion P).card := by
  classical
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  set U := pointUnion P
  have hper : ∀ u ∈ directionNet d ε, ∀ shift ∈ validShifts d,
      (∑ p ∈ scaleRange U, ∑ idx ∈ U.image (dCanonIdx ε u shift (scaleFactorD p)),
        ∑ s ∈ ({27, 28} : Finset ℕ),
          ((pairType1Edges P ε u shift p idx s).card +
            (pairType2Edges P ε u shift p idx s).card)) ≤
      744 * U.card + 2976 * 3 ^ d * U.card := by
    intro u hu shift hshift
    have hu1 : ‖u‖ = 1 := directionNet_unit d ε hu
    have hsh0 : shift 0 = false := validShifts_zero_of_mem hd_pos hshift
    simp only [Finset.sum_add_distrib]
    exact add_le_add (sum_pairType1Edges_le hε0 hu1 hsh0) (sum_pairType2Edges_le hε0 hsh0)
  calc (dSpaceSpanner P ε).edgeFinset.card
      ≤ (spannerEdgeFinset P ε).card := card_dSpaceSpanner_edgeFinset_le P ε
    _ ≤ ∑ u ∈ directionNet d ε, ∑ shift ∈ validShifts d,
          ∑ p ∈ scaleRange U, ∑ idx ∈ U.image (dCanonIdx ε u shift (scaleFactorD p)),
            ∑ s ∈ ({27, 28} : Finset ℕ),
              ((pairType1Edges P ε u shift p idx s).card +
                (pairType2Edges P ε u shift p idx s).card) :=
        card_spannerEdgeFinset_le P ε
    _ ≤ ∑ _ ∈ directionNet d ε, ∑ _ ∈ validShifts d,
          (744 * U.card + 2976 * 3 ^ d * U.card) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun shift hshift => hper u hu shift hshift
    _ = (directionNet d ε).card *
          ((validShifts d).card * (744 * U.card + 2976 * 3 ^ d * U.card)) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ (directionNet d ε).card * (2 ^ d * (744 * 3 ^ d * U.card + 2976 * 3 ^ d * U.card)) := by
        gcongr
        · exact card_validShifts_le d
        · exact Nat.le_mul_of_pos_right 744 (by positivity)
    _ = 3720 * 6 ^ d * (directionNet d ε).card * (Finset.univ.biUnion P).card := by
        rw [card_pointUnion_eq P]
        have h6 : 2 ^ d * 3 ^ d = 6 ^ d := by rw [← mul_pow]; norm_num
        calc (directionNet d ε).card *
              (2 ^ d * (744 * 3 ^ d * (Finset.univ.biUnion P).card +
                2976 * 3 ^ d * (Finset.univ.biUnion P).card))
            = 3720 * (2 ^ d * 3 ^ d) * (directionNet d ε).card *
                (Finset.univ.biUnion P).card := by ring
          _ = 3720 * 6 ^ d * (directionNet d ε).card *
                (Finset.univ.biUnion P).card := by rw [h6]

/-- Existence of sparse multichromatic `(3 + ε)`-spanners in `ℝ^d` (`d ≥ 2`) with
`O_d(ε^{-(d-1)/2} n)` edges. -/
theorem exists_dspace_three_add_eps_spanner {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (k : ℕ), 2 ≤ k →
      ∀ (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))),
        Pairwise (Disjoint on P) →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin d))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (multipartitePointGraph P) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤
            C_d * (1 / ε) ^ (((d : ℝ) - 1) / 2) * ((Finset.univ.biUnion P).card : ℝ) := by
  obtain ⟨C_net, hC_net, hnet⟩ := card_directionNet_bound hd
  refine ⟨3720 * (6 : ℝ) ^ d * C_net, by positivity, fun k _ P hdisj {ε} hε0 hε1 => ?_⟩
  refine ⟨dSpaceSpanner P ε, fintypeEdgeSetDSpaceSpanner P ε,
    dSpaceSpanner_isSpanner hd hε0 hε1 P hdisj, ?_⟩
  have hcard : ((dSpaceSpanner P ε).edgeFinset.card : ℝ) ≤
      3720 * (6 : ℝ) ^ d * ((directionNet d ε).card : ℝ) *
        ((Finset.univ.biUnion P).card : ℝ) := by
    exact_mod_cast card_dSpaceSpanner_edges_le hd hε0 P
  have hnet' := hnet hε0 hε1
  calc ((dSpaceSpanner P ε).edgeFinset.card : ℝ)
      ≤ 3720 * (6 : ℝ) ^ d * ((directionNet d ε).card : ℝ) *
          ((Finset.univ.biUnion P).card : ℝ) := hcard
    _ ≤ 3720 * (6 : ℝ) ^ d * (C_net * (1 / ε) ^ (((d : ℝ) - 1) / 2)) *
          ((Finset.univ.biUnion P).card : ℝ) := by gcongr
    _ = (3720 * (6 : ℝ) ^ d * C_net) * (1 / ε) ^ (((d : ℝ) - 1) / 2) *
          ((Finset.univ.biUnion P).card : ℝ) := by ring

/-- Bichromatic specialization of `exists_dspace_three_add_eps_spanner` (`k = 2`). -/
theorem exists_dspace_bichromatic_three_add_eps_spanner {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin d))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin d))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤
            C_d * (1 / ε) ^ (((d : ℝ) - 1) / 2) * ((R ∪ B).card : ℝ) := by
  obtain ⟨C_d, hC_d, hmain⟩ := exists_dspace_three_add_eps_spanner hd
  refine ⟨C_d, hC_d, fun R B hRB {ε} hε0 hε1 => ?_⟩
  let P : Fin 2 → Finset (EuclideanSpace ℝ (Fin d)) := ![R, B]
  have hdisj : Pairwise (Disjoint on P) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (P 0) (P 1); simpa [P] using hRB
    · change Disjoint (P 1) (P 0); simpa [P] using hRB.symm
    · exact absurd rfl hij
  obtain ⟨H, instF, hspan, hcard⟩ := hmain 2 le_rfl P hdisj hε0 hε1
  have hunion : (Finset.univ.biUnion P).card = (R ∪ B).card := by
    congr 1; ext x; simp [P, Fin.exists_fin_two]
  rw [← bipartitePointGraph_eq_multipartitePointGraph R B] at hspan
  rw [hunion] at hcard
  exact ⟨H, instF, hspan, hcard⟩

/-- Unrestricted `ε > 0` higher-dimensional multichromatic `(3 + ε)`-spanner (`d ≥ 2`): reducing
`ε` via `min ε (1 / 2)` yields `O_d(max 1 (ε ^ (-(d - 1) / 2)) · n)` edges for every `ε > 0`. -/
theorem exists_dspace_three_add_eps_spanner_all {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (k : ℕ), 2 ≤ k →
      ∀ (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))),
        Pairwise (Disjoint on P) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin d))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (multipartitePointGraph P) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤
            C_d * max 1 ((1 / ε) ^ (((d : ℝ) - 1) / 2)) * ((Finset.univ.biUnion P).card : ℝ) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_dspace_three_add_eps_spanner hd
  let exp : ℝ := ((d : ℝ) - 1) / 2
  have hexp_nn : 0 ≤ exp := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [exp]; linarith
  refine ⟨C₀ * (2 : ℝ) ^ exp, by positivity, fun k hk P hdisj {ε} hε0 => ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨H, instF, hspan, hcard⟩ := hsmall k hk P hdisj hε'0 hε'1
  refine ⟨H, instF, hspan.mono_stretch (by linarith [min_le_left ε (1 / 2)]), ?_⟩
  have hrpow_le : (1 / ε') ^ exp ≤ (2 : ℝ) ^ exp * max 1 ((1 / ε) ^ exp) := by
    rcases le_total ε (1 / 2) with hle | hge
    · rw [show ε' = ε from min_eq_left hle]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ exp := Real.one_le_rpow (by norm_num) hexp_nn
      calc (1 / ε) ^ exp ≤ (2 : ℝ) ^ exp * (1 / ε) ^ exp := by
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / ε) exp]
        _ ≤ (2 : ℝ) ^ exp * max 1 ((1 / ε) ^ exp) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · rw [show ε' = 1 / 2 from min_eq_right hge, one_div_one_div]
      calc (2 : ℝ) ^ exp = (2 : ℝ) ^ exp * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ exp * max 1 ((1 / ε) ^ exp) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  calc (H.edgeFinset.card : ℝ)
      ≤ C₀ * (1 / ε') ^ exp * ((Finset.univ.biUnion P).card : ℝ) := hcard
    _ ≤ C₀ * ((2 : ℝ) ^ exp * max 1 ((1 / ε) ^ exp)) * ((Finset.univ.biUnion P).card : ℝ) := by
        gcongr
    _ = (C₀ * (2 : ℝ) ^ exp) * max 1 ((1 / ε) ^ exp) * ((Finset.univ.biUnion P).card : ℝ) := by
        ring

/-- Unrestricted `ε > 0` bichromatic specialization of `exists_dspace_three_add_eps_spanner_all`
(`k = 2`, `d ≥ 2`). -/
theorem exists_dspace_bichromatic_three_add_eps_spanner_all {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin d))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin d))) (_ : Fintype H.edgeSet),
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤
            C_d * max 1 ((1 / ε) ^ (((d : ℝ) - 1) / 2)) * ((R ∪ B).card : ℝ) := by
  obtain ⟨C_d, hC_d, hmain⟩ := exists_dspace_three_add_eps_spanner_all hd
  refine ⟨C_d, hC_d, fun R B hRB {ε} hε0 => ?_⟩
  let P : Fin 2 → Finset (EuclideanSpace ℝ (Fin d)) := ![R, B]
  have hdisj : Pairwise (Disjoint on P) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (P 0) (P 1); simpa [P] using hRB
    · change Disjoint (P 1) (P 0); simpa [P] using hRB.symm
    · exact absurd rfl hij
  obtain ⟨H, instF, hspan, hcard⟩ := hmain 2 le_rfl P hdisj hε0
  have hunion : (Finset.univ.biUnion P).card = (R ∪ B).card := by
    congr 1; ext x; simp [P, Fin.exists_fin_two]
  rw [← bipartitePointGraph_eq_multipartitePointGraph R B] at hspan
  rw [hunion] at hcard
  exact ⟨H, instF, hspan, hcard⟩

end Papers.arxiv_2607_10062

end
