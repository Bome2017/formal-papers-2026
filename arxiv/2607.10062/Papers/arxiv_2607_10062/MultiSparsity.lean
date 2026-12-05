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
public import Papers.arxiv_2607_10062.Multichromatic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity and Existence for Planar Multichromatic `(3 + ε)`-Spanners

Formalizes the angular bound, Type-1 and Type-2 sparsity analysis (`μ = 14`, `s ∈ {14, 15}`), main
existence theorem, and Case 3b separation and span erratum witness from "Bichromatic Geometric
Spanners" (`arXiv:2607.10062v2`, Section 2.6 / `ssec:multichromatic`):

* **Angle bound**: `card_multiAngleSet_le` (`≤ (64 π √7 + 1) √(1 / ε)`).
* **Type-1 sparsity**: `isType1PointScaleMulti`, `multi_type1_scale_gap` (`p' < p + 48`), and
  `multi_type1_edges_card_le` (`≤ 1536 * (multiPointUnion P).card`).
* **Type-2 16-phase nonatree**: `phaseScaleMulti`, `parentCoordMulti`, `parentIdxMulti`,
  `parentNodeMulti`, `ancIterMulti`, `tileNodesMulti`, `childrenOfMulti`, `anchorsMulti`,
  `unique_descendant_of_chainMulti`, `multi_type2_anchor_bound` (`≤ 296 * anchors.card`), and
  `multi_type2_edges_card_le` (`≤ 37888 * (multiPointUnion P).card`).
* **Main theorems & erratum**: `card_multiSpanner_edges_le`,
  `exists_planar_multichromatic_three_add_eps_spanner`,
  `exists_planar_multichromatic_three_add_eps_spanner_all`,
  `literal_multi_case3_diam_counterexample`.
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Function
open scoped Papers.arxiv_2607_10062

/-! ### Angle set bound for `μ = 14` -/

section MultiAngles

private theorem half_le_arctan_of_mem_Icc_multi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  have hx0 : 0 ≤ t / 2 := by linarith
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hcos : (1 : ℝ) / 2 ≤ Real.cos (t / 2) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith)
      (by linarith : t / 2 ≤ Real.pi / 4)
    rw [Real.cos_pi_div_four] at h1
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have htan : Real.tan (t / 2) ≤ t := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    nlinarith [Real.sin_le hx0]
  have hcomp := (Real.arctan_le_arctan_iff).mpr htan
  rwa [Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith : t / 2 < Real.pi / 2)] at hcomp

/-- Angle set upper bound (`|Φ| ≤ (64 π √7 + 1) √(1 / ε)`) for `μ = 14` and `0 < ε < 1`. -/
theorem card_multiAngleSet_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((angleSet ε 14).card : ℝ) ≤ (64 * Real.pi * Real.sqrt 7 + 1) * Real.sqrt (1 / ε) := by
  have hcard : ((angleSet ε 14).card : ℝ) ≤ (numAngles ε 14 : ℝ) := by
    exact_mod_cast (by rw [angleSet_def]; exact Finset.card_image_le.trans_eq (Finset.card_range _))
  have hδ_pos : 0 < delta ε := delta_pos hε0
  have hδ_lt : delta ε < 1 := delta_lt_one hε1
  let t : ℝ := delta ε / 32
  have hphi_lb : t / 2 ≤ phiStep ε 14 := by
    have h := half_le_arctan_of_mem_Icc_multi (t := delta ε / 32) (by positivity) (by linarith)
    have heq : (2 : ℝ) * (14 : ℕ) + 4 = 32 := by norm_num
    rwa [phiStep_def, heq]
  have hphi_pos : 0 < phiStep ε 14 := by dsimp [t] at hphi_lb; linarith
  have hceil : (numAngles ε 14 : ℝ) < Real.pi / phiStep ε 14 + 1 := by
    rw [numAngles_def]; exact Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le hphi_pos.le)
  have hdiv : Real.pi / phiStep ε 14 ≤ Real.pi / (delta ε / 64) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by dsimp [t] at hphi_lb; linarith)
  have hsqrt_eq : 1 / delta ε = Real.sqrt 7 * Real.sqrt (1 / ε) := by
    rw [delta_def, one_div, ← Real.sqrt_inv, inv_div,
      show 7 / ε = 7 * (1 / ε) by ring, Real.sqrt_mul (by norm_num)]
  have hpi_eq : Real.pi / (delta ε / 64) = 64 * Real.pi * Real.sqrt 7 * Real.sqrt (1 / ε) := by
    calc Real.pi / (delta ε / 64) = 64 * Real.pi * (1 / delta ε) := by ring
      _ = 64 * Real.pi * Real.sqrt 7 * Real.sqrt (1 / ε) := by rw [hsqrt_eq]; ring
  have h1_le : (1 : ℝ) ≤ Real.sqrt (1 / ε) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 / ε) := Real.sqrt_le_sqrt ((one_le_div hε0).mpr hε1.le)
  linarith

end MultiAngles

/-! ### Type-1 scale gap and sparsity (`μ = 14`, `s ∈ {14, 15}`) -/

section MultiType1Sparsity

/-- A point `x ∈ multiPointUnion P` has a Type-1 active scale `p` at `(shift, θ)` if `x` lies
in some tile `(i, j)` at scale `scaleFactor 14 p` whose `3 × 3` neighborhood is monochromatic on
`multiPointUnion P` while an `s`-horizontally offset neighborhood (`s ∈ {14, 15}`) contains a
point `y ∈ multiPointUnion P` of a different color. -/
def isType1PointScaleMulti {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) : Prop :=
  let U := multiPointUnion P
  let lam := scaleFactor 14 p
  x ∈ U ∧
    ∃ (i j : ℤ) (s : ℕ), s ∈ ({14, 15} : Finset ℕ) ∧
      x ∈ multiTile shift ε θ lam i j ∧
      multiIsMono P (multiNeighborhoodPts U ε shift θ lam i j) ∧
      ∃ y ∈ U,
        (y ∈ multiTileNeighborhood shift ε θ lam (i + s) j ∨
          y ∈ multiTileNeighborhood shift ε θ lam (i - s) j) ∧
        multiColorOf P x ≠ multiColorOf P y

/-- Definitional expansion of `isType1PointScaleMulti`. -/
theorem isType1PointScaleMulti_def {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) :
    isType1PointScaleMulti P ε shift θ x p =
      (let U := multiPointUnion P
      let lam := scaleFactor 14 p
      x ∈ U ∧
        ∃ (i j : ℤ) (s : ℕ), s ∈ ({14, 15} : Finset ℕ) ∧
          x ∈ multiTile shift ε θ lam i j ∧
          multiIsMono P (multiNeighborhoodPts U ε shift θ lam i j) ∧
          ∃ y ∈ U,
            (y ∈ multiTileNeighborhood shift ε θ lam (i + s) j ∨
              y ∈ multiTileNeighborhood shift ε θ lam (i - s) j) ∧
            multiColorOf P x ≠ multiColorOf P y) := by
  rfl

private theorem exists_tile_nbr_false {c : ℤ} {x y h : ℝ}
    (hx1 : (c - 1 : ℝ) * h ≤ x) (hx2 : x ≤ (c : ℝ) * h) (hxy : |y - x| ≤ h) :
    ∃ d ∈ ({-1, 0, 1} : Finset ℤ),
      ((c + d : ℤ) - 1 : ℝ) * h ≤ y ∧ y ≤ ((c + d : ℤ) : ℝ) * h := by
  have := abs_le.mp hxy
  by_cases h1 : y ≤ (c - 1 : ℝ) * h
  · exact ⟨-1, by simp, by push_cast; linarith, by push_cast; linarith⟩
  · by_cases h2 : y ≤ (c : ℝ) * h
    · exact ⟨0, by simp, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith⟩

private theorem mem_multiTileNeighborhood_of_diff_le {shift : Bool} {ε θ lam : ℝ}
    (hlam : 0 < lam) {i j : ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiTile shift ε θ lam i j)
    (hdx : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ lam)
    (hdy : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ delta ε * lam) :
    y ∈ multiTileNeighborhood shift ε θ lam i j := by
  rw [mem_multiTile_iff hlam] at hx
  obtain ⟨di, hdi_m, hdi_b⟩ := exists_tile_nbr_false hx.1 hx.2.1 hdx
  have hdy' := abs_le.mp hdy
  have hdj : ∃ dj ∈ ({-1, 0, 1} : Finset ℤ),
      (if shift then (((j + dj : ℤ) : ℝ) - 1 / 2) * delta ε * lam
        else ((j + dj : ℤ) - 1 : ℝ) * delta ε * lam) ≤ (rotCW θ y) 1 ∧
      (rotCW θ y) 1 ≤ (if shift then (((j + dj : ℤ) : ℝ) + 1 / 2) * delta ε * lam
        else ((j + dj : ℤ) : ℝ) * delta ε * lam) := by
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · obtain ⟨dj, hdj_m, hb1, hb2⟩ := exists_tile_nbr_false (c := j) (h := delta ε * lam)
        (by linarith [hx.2.2.1]) (by linarith [hx.2.2.2]) hdy
      exact ⟨dj, hdj_m, by linarith, by linarith⟩
    · by_cases h1 : (rotCW θ y) 1 ≤ ((j : ℝ) - 1 / 2) * delta ε * lam
      · exact ⟨-1, by simp, by push_cast; linarith [hx.2.2.1], by push_cast; linarith⟩
      · by_cases h2 : (rotCW θ y) 1 ≤ ((j : ℝ) + 1 / 2) * delta ε * lam
        · exact ⟨0, by simp, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨1, by simp, by push_cast; linarith, by push_cast; linarith [hx.2.2.2]⟩
  obtain ⟨dj, hdj_m, hdj_b⟩ := hdj
  exact mem_multiTileNeighborhood_iff.mpr
    ⟨di, hdi_m, dj, hdj_m, (mem_multiTile_iff hlam).mpr ⟨hdi_b.1, hdi_b.2, hdj_b⟩⟩

/-- Type-1 scale gap lemma for `μ = 14` (`γ = 3^{1/16}`): if `p` and `p'` are both Type-1 active
scales for `x` at `(shift, θ)`, then `p' < p + 48`. -/
theorem multi_type1_scale_gap {k : ℕ} {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {p p' : ℤ}
    (hp : isType1PointScaleMulti P ε shift θ x p)
    (hp' : isType1PointScaleMulti P ε shift θ x p') : p' < p + 48 := by
  by_contra hge; push Not at hge
  let lam := scaleFactor 14 p; let lam' := scaleFactor 14 p'
  have hlam : 0 < lam := scaleFactor_pos 14 p; have hlam' : 0 < lam' := scaleFactor_pos 14 p'
  have hratio : 17 * lam ≤ lam' := by
    have h17 : (17 : ℝ) ≤ scaleBase 14 ^ 48 := by
      calc (17 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ = (scaleBase 14 ^ 16) ^ 3 := by rw [scaleBase_pow_add_two 14]
        _ = scaleBase 14 ^ 48 := by ring
    have h48 : scaleFactor 14 48 ≤ scaleFactor 14 (p' - p) := scaleFactor_mono (by omega)
    rw [scaleFactor_zpow, show (48 : ℤ) = (48 : ℕ) by rfl, zpow_natCast, scaleFactor_sub] at h48
    exact (le_div_iff₀ hlam).mp (le_trans h17 h48)
  rw [isType1PointScaleMulti_def] at hp hp'
  obtain ⟨hxU, i, j, s, hs, hxT, _, y, hyU, hyN, hcol⟩ := hp
  obtain ⟨_, i', j', _, _, hxT', hmono', _, _, _, _⟩ := hp'
  have hs_le : (14 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 15 := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have hxc := (mem_multiTile_iff hlam).mp hxT
  have hdx : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ 17 * lam := by
    rcases hyN with hyN_pos | hyN_neg <;>
      · have hyc := mem_multiTileNeighborhood_coords hlam (by assumption)
        have hb1 := mul_le_mul_of_nonneg_right (by push_cast; linarith :
          (i + 12 : ℝ) ≤ ((i + (s : ℕ) : ℤ) - 2 : ℝ)) hlam.le
        have hb2 := mul_le_mul_of_nonneg_right (by push_cast; linarith :
          (((i + (s : ℕ) : ℤ) + 1 : ℝ)) ≤ i + 16) hlam.le
        have hb3 := mul_le_mul_of_nonneg_right (by push_cast; linarith :
          (i - 17 : ℝ) ≤ ((i - (s : ℕ) : ℤ) - 2 : ℝ)) hlam.le
        have hb4 := mul_le_mul_of_nonneg_right (by push_cast; linarith :
          (((i - (s : ℕ) : ℤ) + 1 : ℝ)) ≤ i - 13) hlam.le
        rw [abs_le]; constructor <;> linarith [hxc.1, hxc.2.1, hyc.1, hyc.2.1]
  have hdy : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ 2 * delta ε * lam := by
    rcases hyN with hyN_pos | hyN_neg <;>
      · have hyc := mem_multiTileNeighborhood_coords hlam (by assumption)
        cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxc hyc <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdx' : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ lam' := by linarith
  have hdy' : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ delta ε * lam' := by
    have hδ := (delta_pos hε0).le; nlinarith
  exact hcol (hmono' x (mem_multiNeighborhoodPts_iff.mpr ⟨hxU,
    subset_multiTileNeighborhood shift ε θ lam' i' j' hxT'⟩) y (mem_multiNeighborhoodPts_iff.mpr
      ⟨hyU, mem_multiTileNeighborhood_of_diff_le hlam' hxT' hdx' hdy'⟩))

private noncomputable def type1PtWeightMulti {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) : ℕ := by
  classical
  exact if isType1PointScaleMulti P ε shift θ x p then 2 else 0

private theorem type1PtWeightMulti_eq_two {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : isType1PointScaleMulti P ε shift θ x p) :
    type1PtWeightMulti P ε shift θ x p = 2 := by
  classical
  dsimp [type1PtWeightMulti]; exact ite_eq_left h

private theorem type1PtWeightMulti_eq_zero {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : ¬ isType1PointScaleMulti P ε shift θ x p) :
    type1PtWeightMulti P ε shift θ x p = 0 := by
  classical
  dsimp [type1PtWeightMulti]; exact ite_eq_right h

private theorem multiPairType1Edges_card_le {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) :
    (multiPairType1Edges P ε shift θ p i j s).card ≤
      (∑ x ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) i j,
        type1PtWeightMulti P ε shift θ x p) +
      (∑ y ∈ multiTilePts (multiPointUnion P) ε shift θ (scaleFactor 14 p) (i + s) j,
        type1PtWeightMulti P ε shift θ y p) := by
  classical
  let U := multiPointUnion P; let lam := scaleFactor 14 p
  let T₁ := multiTilePts U ε shift θ lam i j
  let T₂ := multiTilePts U ε shift θ lam (i + s) j
  let N₁ := multiNeighborhoodPts U ε shift θ lam i j
  let N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
  let fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (rotCW θ q) 0
  have hBack : ((i + (s : ℕ) : ℤ) - (s : ℕ) : ℤ) = i := by omega
  by_cases hAct : T₁.Nonempty ∧ T₂.Nonempty
  · by_cases h1 : multiIsMono P N₁ <;> by_cases h2 : multiIsMono P N₂
    · have hN1 : N₁.Nonempty := hAct.1.mono (multiTilePts_subset_nbrPts U ε shift θ lam i j)
      have hN2 : N₂.Nonempty :=
        hAct.2.mono (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j)
      let rStar := multiMaxBy N₁ fX hN1; let bStar := multiMinBy N₂ fX hN2
      by_cases hcol : multiColorOf P rStar = multiColorOf P bStar
      · rw [multiPairType1Edges_case1_eq_empty P ε shift θ p i j s hAct h1 h2 hcol]; simp
      · rw [multiPairType1Edges_case1_eq P ε shift θ p i j s hAct h1 h2 hcol]
        have hrStar_m := multiMaxBy_mem N₁ fX hN1
        have hbStar_m := multiMinBy_mem N₂ fX hN2
        obtain ⟨hbStar_U, hbStar_N⟩ := mem_multiNeighborhoodPts_iff.mp hbStar_m
        obtain ⟨hrStar_U, hrStar_N⟩ := mem_multiNeighborhoodPts_iff.mp hrStar_m
        have hT1 : ∀ x ∈ T₁, isType1PointScaleMulti P ε shift θ x p := fun x hx ↦ by
          obtain ⟨hxU, hxT⟩ := mem_multiTilePts_iff.mp hx
          refine (isType1PointScaleMulti_def P ε shift θ x p).mpr
            ⟨hxU, i, j, s, hs, hxT, h1, bStar, hbStar_U, Or.inl hbStar_N, ?_⟩
          rw [h1 x (multiTilePts_subset_nbrPts U ε shift θ lam i j hx) rStar hrStar_m]
          exact hcol
        have hT2 : ∀ y ∈ T₂, isType1PointScaleMulti P ε shift θ y p := fun y hy ↦ by
          obtain ⟨hyU, hyT⟩ := mem_multiTilePts_iff.mp hy
          refine (isType1PointScaleMulti_def P ε shift θ y p).mpr
            ⟨hyU, i + s, j, s, hs, hyT, h2, rStar, hrStar_U,
              Or.inr (hBack.symm ▸ hrStar_N), ?_⟩
          rw [h2 y (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j hy) bStar hbStar_m]
          exact Ne.symm hcol
        have hsum1 : (∑ x ∈ T₁, type1PtWeightMulti P ε shift θ x p) = 2 * T₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeightMulti_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum2 : (∑ y ∈ T₂, type1PtWeightMulti P ε shift θ y p) = 2 * T₂.card := by
          rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeightMulti_eq_two (hT2 y hy),
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hT1_pos : 1 ≤ T₁.card := Finset.Nonempty.card_pos hAct.1
        rw [hsum1, hsum2]
        refine (Finset.card_union_le _ _).trans
          ((add_le_add (Finset.card_union_le _ _)
            (Finset.card_singleton s(rStar, bStar)).le).trans ?_)
        refine (add_le_add (add_le_add Finset.card_image_le Finset.card_image_le) le_rfl).trans ?_
        dsimp only [T₁, T₂, U, lam] at hT1_pos ⊢; omega
    · rw [multiPairType1Edges_case2L_eq P ε shift θ p i j s hAct h1 h2]
      let r₀ := multiMaxBy T₁ fX hAct.1
      have hN2' := exists_ne_multiColor_of_not_isMono h2 (multiColorOf P r₀)
      let vStar := multiMinBy (N₂.filter fun y => multiColorOf P y ≠ multiColorOf P r₀) fX hN2'
      have hv_m := Finset.mem_filter.mp (multiMinBy_mem _ fX hN2')
      have hr₀_N := multiTilePts_subset_nbrPts U ε shift θ lam i j (multiMaxBy_mem T₁ fX hAct.1)
      have hT1 : ∀ x ∈ T₁, isType1PointScaleMulti P ε shift θ x p := fun x hx ↦ by
        obtain ⟨hxU, hxT⟩ := mem_multiTilePts_iff.mp hx
        refine (isType1PointScaleMulti_def P ε shift θ x p).mpr
          ⟨hxU, i, j, s, hs, hxT, h1, vStar, (mem_multiNeighborhoodPts_iff.mp hv_m.1).1,
            Or.inl (mem_multiNeighborhoodPts_iff.mp hv_m.1).2, ?_⟩
        rw [h1 x (multiTilePts_subset_nbrPts U ε shift θ lam i j hx) r₀ hr₀_N]
        exact hv_m.2.symm
      have hsum1 : (∑ x ∈ T₁, type1PtWeightMulti P ε shift θ x p) = 2 * T₁.card := by
        rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeightMulti_eq_two (hT1 x hx),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum1]; refine Finset.card_image_le.trans ?_
      dsimp only [T₁, U, lam]; omega
    · rw [multiPairType1Edges_case2R_eq P ε shift θ p i j s hAct h1 h2]
      let b₀ := multiMinBy T₂ fX hAct.2
      have hN1' := exists_ne_multiColor_of_not_isMono h1 (multiColorOf P b₀)
      let uStar := multiMaxBy (N₁.filter fun x => multiColorOf P x ≠ multiColorOf P b₀) fX hN1'
      have hu_m := Finset.mem_filter.mp (multiMaxBy_mem _ fX hN1')
      have hb₀_N :=
        multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j (multiMinBy_mem T₂ fX hAct.2)
      have hT2 : ∀ y ∈ T₂, isType1PointScaleMulti P ε shift θ y p := fun y hy ↦ by
        obtain ⟨hyU, hyT⟩ := mem_multiTilePts_iff.mp hy
        refine (isType1PointScaleMulti_def P ε shift θ y p).mpr
          ⟨hyU, i + s, j, s, hs, hyT, h2, uStar, (mem_multiNeighborhoodPts_iff.mp hu_m.1).1,
            Or.inr (hBack.symm ▸ (mem_multiNeighborhoodPts_iff.mp hu_m.1).2), ?_⟩
        rw [h2 y (multiTilePts_subset_nbrPts U ε shift θ lam (i + s) j hy) b₀ hb₀_N]
        exact hu_m.2.symm
      have hsum2 : (∑ y ∈ T₂, type1PtWeightMulti P ε shift θ y p) = 2 * T₂.card := by
        rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeightMulti_eq_two (hT2 y hy),
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum2]; refine Finset.card_image_le.trans ?_
      dsimp only [T₂, U, lam]; omega
    · rw [multiPairType1Edges_eq_empty_of_case3 P ε shift θ p i j s h1 h2]; simp
  · rw [multiPairType1Edges_eq_empty_of_inactive P ε shift θ p i j s hAct]; simp

private theorem sum_over_multiTiles_le_four (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (C : Finset (ℤ × ℤ)) (w : EuclideanSpace ℝ (Fin 2) → ℕ) :
    (∑ c ∈ C, ∑ x ∈ multiTilePts U ε shift θ lam c.1 c.2, w x) ≤
      ∑ x ∈ U, 4 * w x := by
  classical
  have hrew : (∑ c ∈ C, ∑ x ∈ multiTilePts U ε shift θ lam c.1 c.2, w x) =
      ∑ c ∈ C, ∑ x ∈ U, if x ∈ multiTile shift ε θ lam c.1 c.2 then w x else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [mem_multiTilePts_iff]) fun _ _ ↦ rfl
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hsub : C.filter (fun c : ℤ × ℤ ↦ x ∈ multiTile shift ε θ lam c.1 c.2) ⊆
      multiTileCodes ε θ lam shift x := fun c hc ↦
    mem_multiTileCodes_of_mem hε hlam (Finset.mem_filter.mp hc).2
  exact Nat.mul_le_mul_right (w x)
    ((Finset.card_le_card hsub).trans (card_multiTileCodes_le ε θ lam shift x))

/-- Type-1 sparsity lemma (`μ = 14`): for fixed `(shift, θ)`, the total number of Type-1 edges
across all scales and active tile pairs is at most `1536 * (multiPointUnion P).card`. -/
theorem multi_type1_edges_card_le {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ multiScaleRange (multiPointUnion P),
      ∑ idx ∈ multiActiveIdxs (multiPointUnion P) ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card) ≤
      1536 * (multiPointUnion P).card := by
  classical
  let U := multiPointUnion P
  have hper_scale : ∀ p ∈ multiScaleRange U,
      (∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card) ≤
      ∑ x ∈ U, if isType1PointScaleMulti P ε shift θ x p then 32 else 0 := by
    intro p _
    let lam := scaleFactor 14 p
    have hlam : 0 < lam := scaleFactor_pos 14 p
    let w : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ type1PtWeightMulti P ε shift θ x p
    have hsum_s : ∀ s ∈ ({14, 15} : Finset ℕ),
        (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
          (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card) ≤ ∑ x ∈ U, 8 * w x := by
      intro s hs
      have hinj : Function.Injective (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)) := by
        intro c₁ c₂ h; ext
        · have h1 := congrArg Prod.fst h; dsimp at h1; omega
        · have h2 := congrArg Prod.snd h; exact h2
      have himg : (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            ∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y) =
          ∑ d ∈ (multiActiveIdxs U ε shift θ lam).image (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)),
            ∑ y ∈ multiTilePts U ε shift θ lam d.1 d.2, w y := by
        rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hinj h)]
      calc ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card
          ≤ ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ((∑ x ∈ multiTilePts U ε shift θ lam idx.1 idx.2, w x) +
               (∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y)) :=
            Finset.sum_le_sum fun idx _ ↦ multiPairType1Edges_card_le P ε shift θ p idx.1 idx.2 hs
        _ = (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ∑ x ∈ multiTilePts U ε shift θ lam idx.1 idx.2, w x) +
            (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y) := Finset.sum_add_distrib
        _ ≤ (∑ x ∈ U, 4 * w x) + (∑ y ∈ U, 4 * w y) :=
            add_le_add (sum_over_multiTiles_le_four U shift hε0 θ hlam _ w)
              (himg ▸ sum_over_multiTiles_le_four U shift hε0 θ hlam _ w)
        _ = ∑ x ∈ U, 8 * w x := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by omega
    calc ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card
        = ∑ s ∈ ({14, 15} : Finset ℕ), ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card := Finset.sum_comm
      _ ≤ ∑ _ ∈ ({14, 15} : Finset ℕ), ∑ x ∈ U, 8 * w x := Finset.sum_le_sum hsum_s
      _ = ∑ x ∈ U, if isType1PointScaleMulti P ε shift θ x p then 32 else 0 := by
          have hc2 : ({14, 15} : Finset ℕ).card = 2 := by decide
          rw [Finset.sum_const, hc2, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : isType1PointScaleMulti P ε shift θ x p
          · dsimp [w]; rw [type1PtWeightMulti_eq_two hx, ite_eq_left hx]; norm_num
          · dsimp [w]; rw [type1PtWeightMulti_eq_zero hx, ite_eq_right hx]; norm_num
  calc (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card)
      ≤ ∑ p ∈ multiScaleRange U,
          ∑ x ∈ U, if isType1PointScaleMulti P ε shift θ x p then 32 else 0 :=
        Finset.sum_le_sum hper_scale
    _ = ∑ x ∈ U, ∑ p ∈ multiScaleRange U,
          if isType1PointScaleMulti P ε shift θ x p then 32 else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ U, 1536 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        set S := (multiScaleRange U).filter (fun p ↦ isType1PointScaleMulti P ε shift θ x p)
        have hScard : S.card ≤ 48 := by
          by_cases hS : S.Nonempty
          · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 48) := fun p hp ↦
              Finset.mem_Ico.mpr ⟨Finset.min'_le S p hp, multi_type1_scale_gap hε0
                (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
                (Finset.mem_filter.mp hp).2⟩
            exact (Finset.card_le_card hsub).trans_eq (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
        omega
    _ = 1536 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end MultiType1Sparsity

/-! ### Type-2 16-phase nonatree hierarchy and sparsity (`Fin 16`, `γ = 3^{1/16}`) -/

section MultiNonatree

/-- Scale factor `γ ^ (16 * q + σ)` in residue phase `σ : Fin 16` and level `q : ℤ`
(`γ = 3^{1/16}` for `μ = 14`). -/
noncomputable def phaseScaleMulti (σ : Fin 16) (q : ℤ) : ℝ :=
  scaleFactor 14 (16 * q + (σ : ℤ))

/-- Definitional expansion of `phaseScaleMulti`. -/
theorem phaseScaleMulti_def (σ : Fin 16) (q : ℤ) :
    phaseScaleMulti σ q = scaleFactor 14 (16 * q + (σ : ℤ)) := by rfl

/-- One-level parent grid coordinate (`(j + 1) / 3` when shifted, `(j - 1) / 3 + 1` else). -/
def parentCoordMulti (b : Bool) (j : ℤ) : ℤ :=
  if b then (j + 1) / 3 else (j - 1) / 3 + 1

/-- Definitional expansion of `parentCoordMulti`. -/
theorem parentCoordMulti_def (b : Bool) (j : ℤ) :
    parentCoordMulti b j = if b then (j + 1) / 3 else (j - 1) / 3 + 1 := by rfl

/-- Coordinatewise one-level parent tile index `(i, j)` in a multichromatic nonatree. -/
def parentIdxMulti (shift : Bool) (idx : ℤ × ℤ) : ℤ × ℤ :=
  (parentCoordMulti false idx.1, parentCoordMulti shift idx.2)

/-- Definitional expansion of `parentIdxMulti`. -/
theorem parentIdxMulti_def (shift : Bool) (idx : ℤ × ℤ) :
    parentIdxMulti shift idx = (parentCoordMulti false idx.1, parentCoordMulti shift idx.2) := by
  rfl

/-- One-level parent node `(q + 1, parentIdxMulti shift idx)` in the phase nonatree. -/
def parentNodeMulti (shift : Bool) (v : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) :=
  (v.1 + 1, parentIdxMulti shift v.2)

/-- Definitional expansion of `parentNodeMulti`. -/
theorem parentNodeMulti_def (shift : Bool) (v : ℤ × (ℤ × ℤ)) :
    parentNodeMulti shift v = (v.1 + 1, parentIdxMulti shift v.2) := by rfl

/-- `t`-step ancestor node in the multichromatic phase nonatree. -/
def ancIterMulti (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) :=
  (v.1 + (t : ℤ), (parentIdxMulti shift)^[t] v.2)

/-- Zero-step ancestor identity for `ancIterMulti`. -/
theorem ancIterMulti_zero (shift : Bool) (v : ℤ × (ℤ × ℤ)) :
    ancIterMulti shift 0 v = v := by simp [ancIterMulti]

/-- Inductive step for `ancIterMulti`. -/
theorem ancIterMulti_succ (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    ancIterMulti shift (t + 1) v = parentNodeMulti shift (ancIterMulti shift t v) := by
  ext <;> simp [ancIterMulti, parentNodeMulti, Function.iterate_succ_apply']
  omega

/-- Level coordinate of `ancIterMulti shift t v`. -/
theorem ancIterMulti_fst (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    (ancIterMulti shift t v).1 = v.1 + (t : ℤ) := by rfl

private theorem ancIterMulti_add (shift : Bool) (t₁ t₂ : ℕ) (v : ℤ × (ℤ × ℤ)) :
    ancIterMulti shift (t₁ + t₂) v = ancIterMulti shift t₂ (ancIterMulti shift t₁ v) := by
  ext <;> simp only [ancIterMulti]
  · rw [add_assoc]; rfl
  · rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]
  · rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply]

private theorem iterate_parentCoordMulti_false (t : ℕ) (j : ℤ) :
    (parentCoordMulti false)^[t] j = (j - 1) / (3 : ℤ) ^ t + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp [parentCoordMulti]
    rw [add_sub_cancel_right, Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

private theorem iterate_parentCoordMulti_false_eq_iff (t : ℕ) (j k : ℤ) :
    (parentCoordMulti false)^[t] j = k ↔
      (k - 1) * (3 : ℤ) ^ t + 1 ≤ j ∧ j ≤ k * (3 : ℤ) ^ t := by
  rw [iterate_parentCoordMulti_false]
  have hpos : (0 : ℤ) < (3 : ℤ) ^ t := by positivity
  have hdiv := Int.mul_ediv_add_emod (j - 1) ((3 : ℤ) ^ t)
  have hr0 := Int.emod_nonneg (j - 1) hpos.ne'
  have hr1 := Int.emod_lt_of_pos (j - 1) hpos
  constructor
  · intro h; have hq : (j - 1) / (3 : ℤ) ^ t = k - 1 := by omega
    rw [hq, mul_comm] at hdiv; constructor <;> linarith
  · rintro ⟨h1, h2⟩; nlinarith

private theorem ancIterMulti_snd_fst (shift : Bool) (t : ℕ) (v : ℤ × (ℤ × ℤ)) :
    (ancIterMulti shift t v).2.1 = (parentCoordMulti false)^[t] v.2.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ancIterMulti, Function.iterate_succ_apply'] at ih ⊢; dsimp [parentIdxMulti]; rw [ih]

private theorem ancIterMulti_snd_snd_of_eq (shift : Bool) (t : ℕ)
    {v₁ v₂ : ℤ × (ℤ × ℤ)} (hm : v₁.2.2 = v₂.2.2) :
    (ancIterMulti shift t v₁).2.2 = (ancIterMulti shift t v₂).2.2 := by
  induction t with
  | zero => exact hm
  | succ t ih =>
    simp only [ancIterMulti, Function.iterate_succ_apply'] at ih ⊢; dsimp [parentIdxMulti]; rw [ih]

private theorem phaseScaleMulti_succ (σ : Fin 16) (q : ℤ) :
    phaseScaleMulti σ (q + 1) = 3 * phaseScaleMulti σ q := by
  dsimp [phaseScaleMulti]
  have h16 : scaleFactor 14 16 = 3 := by
    rw [scaleFactor_zpow, show (16 : ℤ) = ((14 + 2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      scaleBase_pow_add_two 14]
  rw [show 16 * (q + 1) + (σ : ℤ) = (16 * q + (σ : ℤ)) + 16 by ring, scaleFactor_add,
    h16, mul_comm]

private theorem parentCoordMulti_false_mul_bds (c : ℤ) {x h : ℝ} (hh : 0 ≤ h)
    (h1 : (c - 1 : ℝ) * h ≤ x) (h2 : x ≤ (c : ℝ) * h) :
    ((parentCoordMulti false c : ℝ) - 1) * (3 * h) ≤ x ∧
      x ≤ (parentCoordMulti false c : ℝ) * (3 * h) := by
  have hb := (iterate_parentCoordMulti_false_eq_iff 1 c (parentCoordMulti false c)).mp rfl
  simp only [pow_one] at hb
  have hz1 : (((parentCoordMulti false c - 1) * 3 : ℤ) : ℝ) ≤ ((c - 1 : ℤ) : ℝ) := by
    exact_mod_cast (show (parentCoordMulti false c - 1) * 3 ≤ c - 1 by omega)
  have hz2 : (c : ℝ) ≤ (parentCoordMulti false c : ℝ) * 3 := by
    exact_mod_cast (show c ≤ parentCoordMulti false c * 3 by omega)
  push_cast at hz1; constructor <;> nlinarith

private theorem mem_multiTile_parentIdxMulti {shift : Bool} {ε θ : ℝ} (hε : 0 < ε)
    {σ : Fin 16} {q : ℤ} {c : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiTile shift ε θ (phaseScaleMulti σ q) c.1 c.2) :
    x ∈ multiTile shift ε θ (phaseScaleMulti σ (q + 1))
      (parentIdxMulti shift c).1 (parentIdxMulti shift c).2 := by
  have hlam : 0 < phaseScaleMulti σ q := scaleFactor_pos 14 _
  have hlam' : 0 < phaseScaleMulti σ (q + 1) := scaleFactor_pos 14 _
  rw [mem_multiTile_iff hlam] at hx
  rw [mem_multiTile_iff hlam', phaseScaleMulti_succ σ q]
  dsimp [parentIdxMulti]
  have h0 := parentCoordMulti_false_mul_bds c.1 hlam.le hx.1 hx.2.1
  refine ⟨h0.1, h0.2, ?_⟩
  have hδlam : 0 < delta ε * phaseScaleMulti σ q := mul_pos (delta_pos hε) hlam
  cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
  · have h1 := parentCoordMulti_false_mul_bds c.2 hδlam.le
      (by linarith [hx.2.2.1]) (by linarith [hx.2.2.2])
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · dsimp [parentCoordMulti]
    have hd := Int.mul_ediv_add_emod (c.2 + 1) 3
    have hr0 := Int.emod_nonneg (c.2 + 1) (by norm_num : (3 : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (c.2 + 1) (by norm_num : (0 : ℤ) < 3)
    have hm1 : ((((c.2 + 1) / 3 : ℤ) : ℝ) - 1 / 2) * 3 ≤ (c.2 : ℝ) - 1 / 2 := by
      have : (3 * (((c.2 + 1) / 3 : ℤ) : ℝ) - 1) ≤ (c.2 : ℝ) := by exact_mod_cast (by omega : _)
      linarith
    have hm2 : (c.2 : ℝ) + 1 / 2 ≤ ((((c.2 + 1) / 3 : ℤ) : ℝ) + 1 / 2) * 3 := by
      have : (c.2 : ℝ) ≤ (3 * (((c.2 + 1) / 3 : ℤ) : ℝ) + 1) := by exact_mod_cast (by omega : _)
      linarith
    constructor <;> nlinarith [hx.2.2.1, hx.2.2.2]

/-- Active nonatree nodes `(q, (i, j))` across levels `qMin ≤ q ≤ qTop` in phase `σ : Fin 16`. -/
noncomputable def tileNodesMulti (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 16) : Finset (ℤ × (ℤ × ℤ)) :=
  (Finset.Icc qMin qTop).biUnion fun q =>
    (multiActiveIdxs U ε shift θ (phaseScaleMulti σ q)).image fun idx => (q, idx)

/-- Definitional expansion of `tileNodesMulti`. -/
theorem tileNodesMulti_def (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (shift : Bool) (θ : ℝ) (qMin qTop : ℤ) (σ : Fin 16) :
    tileNodesMulti U ε shift θ qMin qTop σ =
      (Finset.Icc qMin qTop).biUnion fun q =>
        (multiActiveIdxs U ε shift θ (phaseScaleMulti σ q)).image fun idx => (q, idx) := by
  rfl

/-- Membership characterization for `tileNodesMulti` when `0 < ε`. -/
theorem mem_tileNodesMulti_iff {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε : 0 < ε) {shift : Bool} {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 16}
    {v : ℤ × (ℤ × ℤ)} :
    v ∈ tileNodesMulti U ε shift θ qMin qTop σ ↔
      qMin ≤ v.1 ∧ v.1 ≤ qTop ∧
        ∃ x ∈ U, x ∈ multiTile shift ε θ (phaseScaleMulti σ v.1) v.2.1 v.2.2 := by
  simp only [tileNodesMulti_def, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, idx, hidx, rfl⟩
    rw [phaseScaleMulti_def] at hidx
    obtain ⟨x, hx⟩ :=
      (mem_multiActiveIdxs_iff hε (scaleFactor_pos 14 _)).mp (by simpa using hidx)
    refine ⟨hq.1, hq.2, x, (mem_multiTilePts_iff.mp hx).1, ?_⟩
    rw [phaseScaleMulti_def]; exact (mem_multiTilePts_iff.mp hx).2
  · rintro ⟨hq1, hq2, x, hxU, hxT⟩
    refine ⟨v.1, ⟨hq1, hq2⟩, v.2, ?_, by ext <;> rfl⟩
    rw [phaseScaleMulti_def, ← Prod.eta v.2, mem_multiActiveIdxs_iff hε (scaleFactor_pos 14 _)]
    rw [phaseScaleMulti_def] at hxT
    exact ⟨x, mem_multiTilePts_iff.mpr ⟨hxU, hxT⟩⟩

private theorem ancIterMulti_mem_of_mem_tileNodesMulti {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε : 0 < ε) {shift : Bool} {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 16}
    {w : ℤ × (ℤ × ℤ)} (hw : w ∈ tileNodesMulti U ε shift θ qMin qTop σ)
    (m : ℕ) (hm : w.1 + (m : ℤ) ≤ qTop) :
    ancIterMulti shift m w ∈ tileNodesMulti U ε shift θ qMin qTop σ := by
  induction m with
  | zero => simpa [ancIterMulti] using hw
  | succ m ih =>
    obtain ⟨hq1, _, x, hxU, hxT⟩ := (mem_tileNodesMulti_iff hε).mp (ih (by omega))
    have hstep : ancIterMulti shift (m + 1) w = parentNodeMulti shift (ancIterMulti shift m w) := by
      rw [ancIterMulti_add]; rfl
    rw [hstep]
    refine (mem_tileNodesMulti_iff hε).mpr ⟨by dsimp [parentNodeMulti]; omega,
      by dsimp [parentNodeMulti, ancIterMulti] at hm ⊢; omega, x, hxU,
      mem_multiTile_parentIdxMulti hε hxT⟩

/-- Children of `v` in `T` at levels strictly below `qTop`. -/
def childrenOfMulti (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) : Finset (ℤ × (ℤ × ℤ)) :=
  T.filter fun w ↦ w.1 < qTop ∧ parentNodeMulti shift w = v

/-- Membership characterization for `childrenOfMulti`. -/
theorem mem_childrenOfMulti_iff {T : Finset (ℤ × (ℤ × ℤ))} {shift : Bool} {qTop : ℤ}
    {v w : ℤ × (ℤ × ℤ)} :
    w ∈ childrenOfMulti T shift qTop v ↔
      w ∈ T ∧ w.1 < qTop ∧ parentNodeMulti shift w = v := by
  simp [childrenOfMulti]

/-- Every nonatree node has at most `9` active children. -/
theorem card_childrenOfMulti_le (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (v : ℤ × (ℤ × ℤ)) : (childrenOfMulti T shift qTop v).card ≤ 9 := by
  let colBox : Finset ℤ := Finset.Icc (3 * v.2.1 - 2) (3 * v.2.1)
  let rowBox : Finset ℤ :=
    if shift then Finset.Icc (3 * v.2.2 - 1) (3 * v.2.2 + 1)
    else Finset.Icc (3 * v.2.2 - 2) (3 * v.2.2)
  have hsub : childrenOfMulti T shift qTop v ⊆
      (colBox ×ˢ rowBox).image fun idx ↦ (v.1 - 1, idx) := by
    intro w hw
    obtain ⟨_, _, hp⟩ := mem_childrenOfMulti_iff.mp hw
    have hq : w.1 = v.1 - 1 := by
      have := congrArg Prod.fst hp; dsimp [parentNodeMulti] at this; omega
    have h1 : parentCoordMulti false w.2.1 = v.2.1 := congrArg (fun z ↦ z.2.1) hp
    have h2 : parentCoordMulti shift w.2.2 = v.2.2 := congrArg (fun z ↦ z.2.2) hp
    have h1_bds := (iterate_parentCoordMulti_false_eq_iff 1 w.2.1 v.2.1).mp h1
    simp only [pow_one] at h1_bds
    refine Finset.mem_image.mpr ⟨w.2, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by ext <;> simp [hq]⟩
    cases hsh : shift <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte, rowBox, Finset.mem_Icc]
    · have h2_bds := (iterate_parentCoordMulti_false_eq_iff 1 w.2.2 v.2.2).mp (hsh ▸ h2)
      simp only [pow_one] at h2_bds; omega
    · rw [hsh, parentCoordMulti_def, ite_eq_left rfl] at h2
      have := Int.mul_ediv_add_emod (w.2.2 + 1) 3
      have := Int.emod_nonneg (w.2.2 + 1) (by norm_num : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (w.2.2 + 1) (by norm_num : (0 : ℤ) < 3)
      omega
  have hcol_card : colBox.card ≤ 3 := by dsimp [colBox]; rw [Int.card_Icc]; omega
  have hrow_card : rowBox.card ≤ 3 := by dsimp [rowBox]; split_ifs <;> rw [Int.card_Icc] <;> omega
  calc (childrenOfMulti T shift qTop v).card
      ≤ ((colBox ×ˢ rowBox).image fun idx ↦ (v.1 - 1, idx)).card := Finset.card_le_card hsub
    _ ≤ colBox.card * rowBox.card := Finset.card_image_le.trans_eq (Finset.card_product _ _)
    _ ≤ 9 := by nlinarith

private theorem branching_card_le_leavesMulti (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool)
    (qTop : ℤ) :
    (T.filter fun v ↦ 2 ≤ (childrenOfMulti T shift qTop v).card).card ≤
      (T.filter fun v ↦ (childrenOfMulti T shift qTop v).card = 0).card := by
  have hdisj : Set.PairwiseDisjoint (T : Set (ℤ × (ℤ × ℤ))) (childrenOfMulti T shift qTop) := by
    intro v₁ _ v₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rw [mem_childrenOfMulti_iff] at hw₁ hw₂; exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  have hsum_le : ∑ v ∈ T, (childrenOfMulti T shift qTop v).card ≤ T.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ T)
  let L := T.filter fun v ↦ (childrenOfMulti T shift qTop v).card = 0
  let B := T.filter fun v ↦ 2 ≤ (childrenOfMulti T shift qTop v).card
  let M := T.filter fun v ↦ (childrenOfMulti T shift qTop v).card = 1
  have hT_split : T.card = L.card + M.card + B.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (fun v ↦ (childrenOfMulti T shift qTop v).card = 0) (s := T)
    have h2 := Finset.card_filter_add_card_filter_not
      (fun v ↦ (childrenOfMulti T shift qTop v).card = 1)
      (s := T.filter fun v ↦ ¬ (childrenOfMulti T shift qTop v).card = 0)
    have hm : ((T.filter fun v ↦ ¬ (childrenOfMulti T shift qTop v).card = 0).filter
        fun v ↦ (childrenOfMulti T shift qTop v).card = 1) = M := by
      ext v; simp only [M, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hb : ((T.filter fun v ↦ ¬ (childrenOfMulti T shift qTop v).card = 0).filter
        fun v ↦ ¬ (childrenOfMulti T shift qTop v).card = 1) = B := by
      ext v; simp only [B, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [← h2, hm, hb] at h1; change L.card + (M.card + B.card) = T.card at h1; omega
  have hsum_ge : M.card + 2 * B.card ≤ ∑ v ∈ T, (childrenOfMulti T shift qTop v).card := by
    have hdisjMB : Disjoint M B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hM_le : M.card ≤ ∑ v ∈ M, (childrenOfMulti T shift qTop v).card := by
      simpa using Finset.sum_le_sum (s := M) fun v hv ↦ (Finset.mem_filter.mp hv).2.symm.le
    have hB_le : 2 * B.card ≤ ∑ v ∈ B, (childrenOfMulti T shift qTop v).card := by
      simpa [mul_comm] using Finset.sum_le_sum (s := B) fun v hv ↦ (Finset.mem_filter.mp hv).2
    calc M.card + 2 * B.card
        ≤ (∑ v ∈ M, (childrenOfMulti T shift qTop v).card) +
          (∑ v ∈ B, (childrenOfMulti T shift qTop v).card) := add_le_add hM_le hB_le
      _ = ∑ v ∈ M ∪ B, (childrenOfMulti T shift qTop v).card := (Finset.sum_union hdisjMB).symm
      _ ≤ ∑ v ∈ T, (childrenOfMulti T shift qTop v).card := Finset.sum_le_sum_of_subset
          (Finset.union_subset (Finset.filter_subset _ T) (Finset.filter_subset _ T))
  change B.card ≤ L.card; omega

/-- Compressed-nonatree anchor nodes in `T` (root level `qTop` or `≥ 2` active children). -/
def anchorsMulti (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ) :
    Finset (ℤ × (ℤ × ℤ)) :=
  T.filter fun v ↦ v.1 = qTop ∨ 2 ≤ (childrenOfMulti T shift qTop v).card

/-- Membership characterization for `anchorsMulti`. -/
theorem mem_anchorsMulti_iff {T : Finset (ℤ × (ℤ × ℤ))} {shift : Bool} {qTop : ℤ}
    {v : ℤ × (ℤ × ℤ)} :
    v ∈ anchorsMulti T shift qTop ↔
      v ∈ T ∧ (v.1 = qTop ∨ 2 ≤ (childrenOfMulti T shift qTop v).card) := by
  simp [anchorsMulti]

private theorem exists_child_coord_false {c : ℤ} {x h : ℝ}
    (h1 : (c - 1 : ℝ) * (3 * h) ≤ x) (h2 : x ≤ (c : ℝ) * (3 * h)) :
    ∃ c' : ℤ, parentCoordMulti false c' = c ∧ (c' - 1 : ℝ) * h ≤ x ∧ x ≤ (c' : ℝ) * h := by
  by_cases ha : x ≤ ((3 * c - 2 : ℤ) : ℝ) * h
  · exact ⟨3 * c - 2, by dsimp [parentCoordMulti]; omega, by push_cast; linarith, ha⟩
  · by_cases hb : x ≤ ((3 * c - 1 : ℤ) : ℝ) * h
    · exact ⟨3 * c - 1, by dsimp [parentCoordMulti]; omega, by push_cast at ha ⊢; linarith, hb⟩
    · exact ⟨3 * c, by dsimp [parentCoordMulti]; omega,
        by push_cast at hb ⊢; linarith, by push_cast; linarith⟩

private theorem exists_child_coord_true {c : ℤ} {x h : ℝ}
    (h1 : ((c : ℝ) - 1 / 2) * (3 * h) ≤ x) (h2 : x ≤ ((c : ℝ) + 1 / 2) * (3 * h)) :
    ∃ c' : ℤ, parentCoordMulti true c' = c ∧
      ((c' : ℝ) - 1 / 2) * h ≤ x ∧ x ≤ ((c' : ℝ) + 1 / 2) * h := by
  by_cases ha : x ≤ (((3 * c - 1 : ℤ) : ℝ) + 1 / 2) * h
  · exact ⟨3 * c - 1, by dsimp [parentCoordMulti]; omega, by push_cast; linarith, ha⟩
  · by_cases hb : x ≤ (((3 * c : ℤ) : ℝ) + 1 / 2) * h
    · exact ⟨3 * c, by dsimp [parentCoordMulti]; omega, by push_cast at ha ⊢; linarith, hb⟩
    · exact ⟨3 * c + 1, by dsimp [parentCoordMulti]; omega,
        by push_cast at hb ⊢; linarith, by push_cast; linarith⟩

private theorem exists_child_of_mem_multiTile {shift : Bool} {ε θ : ℝ}
    {σ : Fin 16} {q : ℤ} {c : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multiTile shift ε θ (phaseScaleMulti σ q) c.1 c.2) :
    ∃ c' : ℤ × ℤ, parentIdxMulti shift c' = c ∧
      x ∈ multiTile shift ε θ (phaseScaleMulti σ (q - 1)) c'.1 c'.2 := by
  have hlam : 0 < phaseScaleMulti σ (q - 1) := scaleFactor_pos 14 _
  have hlam' : 0 < phaseScaleMulti σ q := scaleFactor_pos 14 _
  have hscale : phaseScaleMulti σ q = 3 * phaseScaleMulti σ (q - 1) := by
    simpa using phaseScaleMulti_succ σ (q - 1)
  rw [mem_multiTile_iff hlam', hscale] at hx
  obtain ⟨i', hi'_par, hi'_bds⟩ := exists_child_coord_false hx.1 hx.2.1
  have hmul : ∀ a : ℝ, a * (3 * (delta ε * phaseScaleMulti σ (q - 1))) =
      a * delta ε * (3 * phaseScaleMulti σ (q - 1)) := fun a ↦ by ring
  cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
  · obtain ⟨j', hj'_par, hj'_bds⟩ := exists_child_coord_false (x := (rotCW θ x) 1)
      (h := delta ε * phaseScaleMulti σ (q - 1)) (hmul _ ▸ hx.2.2.1) (hmul _ ▸ hx.2.2.2)
    refine ⟨(i', j'), Prod.ext hi'_par hj'_par, (mem_multiTile_iff hlam).mpr ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [← mul_assoc] at hj'_bds; exact ⟨hi'_bds.1, hi'_bds.2, hj'_bds⟩
  · obtain ⟨j', hj'_par, hj'_bds⟩ := exists_child_coord_true (x := (rotCW θ x) 1)
      (h := delta ε * phaseScaleMulti σ (q - 1)) (hmul _ ▸ hx.2.2.1) (hmul _ ▸ hx.2.2.2)
    refine ⟨(i', j'), Prod.ext hi'_par hj'_par, (mem_multiTile_iff hlam).mpr ?_⟩
    simp only [↓reduceIte]
    simp only [← mul_assoc] at hj'_bds; exact ⟨hi'_bds.1, hi'_bds.2, hj'_bds⟩

private theorem card_anchorsMulti_le {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε : ℝ} (hε : 0 < ε) {θ : ℝ} {qMin qTop : ℤ} {σ : Fin 16} :
    (anchorsMulti (tileNodesMulti U ε shift θ qMin qTop σ) shift qTop).card ≤ 8 * U.card := by
  set T := tileNodesMulti U ε shift θ qMin qTop σ
  let Ttop := T.filter fun v ↦ v.1 = qTop
  let B := T.filter fun v ↦ 2 ≤ (childrenOfMulti T shift qTop v).card
  let L := T.filter fun v ↦ (childrenOfMulti T shift qTop v).card = 0
  have hTtop : Ttop.card ≤ 4 * U.card := by
    have hsub : Ttop ⊆ (multiActiveIdxs U ε shift θ (phaseScaleMulti σ qTop)).image
        fun c ↦ (qTop, c) := by
      intro v hv
      obtain ⟨hvT, hqTop⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, _, x, hxU, hxT⟩ := (mem_tileNodesMulti_iff hε).mp hvT
      refine Finset.mem_image.mpr ⟨v.2, ?_, by ext <;> simp [hqTop]⟩
      rw [phaseScaleMulti_def, ← Prod.eta v.2, mem_multiActiveIdxs_iff hε (scaleFactor_pos 14 _)]
      rw [hqTop, phaseScaleMulti_def] at hxT
      exact ⟨x, mem_multiTilePts_iff.mpr ⟨hxU, hxT⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_multiActiveIdxs_le U ε shift θ _))
  have hL : L.card ≤ 4 * U.card := by
    have hsub : L ⊆ (multiActiveIdxs U ε shift θ (phaseScaleMulti σ qMin)).image
        fun c ↦ (qMin, c) := by
      intro v hv
      obtain ⟨hvT, hleaf⟩ := Finset.mem_filter.mp hv
      obtain ⟨hqMin, hqTop', x, hxU, hxT⟩ := (mem_tileNodesMulti_iff hε).mp hvT
      have hv1 : v.1 = qMin := by
        by_contra hne
        obtain ⟨c', hc'_par, hxT'⟩ := exists_child_of_mem_multiTile hxT
        have hw_mem : (v.1 - 1, c') ∈ T :=
          (mem_tileNodesMulti_iff hε).mpr ⟨by omega, by omega, x, hxU, hxT'⟩
        have hw_child : (v.1 - 1, c') ∈ childrenOfMulti T shift qTop v :=
          mem_childrenOfMulti_iff.mpr ⟨hw_mem, by omega,
            by rw [parentNodeMulti_def]; ext <;> simp [hc'_par]⟩
        exact Finset.card_ne_zero_of_mem hw_child hleaf
      refine Finset.mem_image.mpr ⟨v.2, ?_, by ext <;> simp [hv1]⟩
      rw [phaseScaleMulti_def, ← Prod.eta v.2, mem_multiActiveIdxs_iff hε (scaleFactor_pos 14 _)]
      rw [hv1, phaseScaleMulti_def] at hxT
      exact ⟨x, mem_multiTilePts_iff.mpr ⟨hxU, hxT⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (card_multiActiveIdxs_le U ε shift θ _))
  have hsubA : anchorsMulti T shift qTop ⊆ Ttop ∪ B := fun v hv ↦ by
    obtain ⟨hvT, h1 | h2⟩ := mem_anchorsMulti_iff.mp hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, h2⟩)
  calc (anchorsMulti T shift qTop).card
      ≤ (Ttop ∪ B).card := Finset.card_le_card hsubA
    _ ≤ Ttop.card + B.card := Finset.card_union_le _ _
    _ ≤ 4 * U.card + L.card := add_le_add hTtop (branching_card_le_leavesMulti T shift qTop)
    _ ≤ 8 * U.card := by omega

/-- Unique descendant along a single-child ascending chain in a multichromatic nonatree. -/
theorem unique_descendant_of_chainMulti
    (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool) (qTop : ℤ)
    (t : ℕ) {w₁ w₂ : ℤ × (ℤ × ℤ)}
    (hup₁ : ∀ m ≤ t, ancIterMulti shift m w₁ ∈ T)
    (hup₂ : ∀ m ≤ t, ancIterMulti shift m w₂ ∈ T)
    (hfst : w₁.1 = w₂.1) (hanc : ancIterMulti shift t w₁ = ancIterMulti shift t w₂)
    (hchain : ∀ m : ℕ, 1 ≤ m → m ≤ t →
      (childrenOfMulti T shift qTop (ancIterMulti shift m w₂)).card ≤ 1)
    (htop : w₂.1 + (t : ℤ) ≤ qTop) : w₁ = w₂ := by
  induction t generalizing w₁ w₂ with
  | zero => simpa [ancIterMulti] using hanc
  | succ t ih =>
    let p₁ := ancIterMulti shift 1 w₁; let p₂ := ancIterMulti shift 1 w₂
    have hp_eq : p₁ = p₂ := ih
      (fun m hm ↦ by rw [← ancIterMulti_add]; exact hup₁ (1 + m) (by omega))
      (fun m hm ↦ by rw [← ancIterMulti_add]; exact hup₂ (1 + m) (by omega))
      (by dsimp [p₁, p₂, ancIterMulti]; omega)
      (by dsimp [p₁, p₂]; rw [← ancIterMulti_add, ← ancIterMulti_add, add_comm 1 t]; exact hanc)
      (fun m hm1 hm2 ↦ by
        dsimp [p₂]; rw [← ancIterMulti_add]; exact hchain (1 + m) (by omega) (by omega))
      (by dsimp [p₂, ancIterMulti]; omega)
    have hmem₁ : w₁ ∈ childrenOfMulti T shift qTop p₂ := mem_childrenOfMulti_iff.mpr
      ⟨by simpa [ancIterMulti] using hup₁ 0 (Nat.zero_le _), by omega, by rw [← hp_eq]; rfl⟩
    have hmem₂ : w₂ ∈ childrenOfMulti T shift qTop p₂ := mem_childrenOfMulti_iff.mpr
      ⟨by simpa [ancIterMulti] using hup₂ 0 (Nat.zero_le _), by omega, rfl⟩
    exact Finset.card_le_one.mp (hchain 1 le_rfl (by omega)) w₁ hmem₁ w₂ hmem₂

private theorem ancIterMulti_partner_eq
    (T : Finset (ℤ × (ℤ × ℤ))) (shift : Bool)
    (qTop : ℤ) (v c : ℤ × (ℤ × ℤ)) (side : Bool) (s : ℕ) (hs : s = 14 ∨ s = 15)
    (t0 : ℕ) (wc0 wo0 : ℤ × (ℤ × ℤ))
    (hup_wc : ∀ m ≤ t0 - 1, ancIterMulti shift m wc0 ∈ T)
    (hup_wo : ∀ m ≤ t0 - 1, ancIterMulti shift m wo0 ∈ T)
    (ht0 : 4 ≤ t0) (hfst0 : wc0.1 = wo0.1) (htop0 : wc0.1 + (t0 : ℤ) = v.1) (hv_top : v.1 ≤ qTop)
    (h2_eq : wo0.2.2 = wc0.2.2)
    (h1_eq : wo0.2.1 = wc0.2.1 + (if side then -(s : ℤ) else (s : ℤ)))
    (hc0 : ancIterMulti shift (t0 - 1) wc0 = c)
    (hch0 : ∀ m, 1 ≤ m → m < t0 →
      (childrenOfMulti T shift qTop (ancIterMulti shift m wc0)).card ≤ 1) :
    ancIterMulti shift (t0 - 1) wo0 =
      (c.1, (if side then c.2.1 - 1 else c.2.1 + 1, c.2.2)) := by
  have hne_c : ancIterMulti shift (t0 - 1) wo0 ≠ c := by
    intro heq_c
    have hne_w : wo0 ≠ wc0 := fun hww ↦ by
      rw [hww] at h1_eq; rcases hs with rfl | rfl <;> cases hsd : side <;> simp [hsd] at h1_eq
    exact hne_w (unique_descendant_of_chainMulti T shift qTop (t0 - 1) hup_wo hup_wc
      hfst0.symm (heq_c.trans hc0.symm) (fun m hm1 hm2 ↦ hch0 m hm1 (by omega)) (by omega))
  have hc0_bds := (iterate_parentCoordMulti_false_eq_iff (t0 - 1) wc0.2.1 c.2.1).mp
    (by rw [← ancIterMulti_snd_fst shift, hc0])
  have hpow27 : (27 : ℤ) ≤ (3 : ℤ) ^ (t0 - 1) :=
    (show (27 : ℤ) = (3 : ℤ) ^ 3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
  have hs_bds : (14 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 15 := by rcases hs with rfl | rfl <;> norm_num
  have hfst_c : (ancIterMulti shift (t0 - 1) wo0).1 = c.1 := by
    have := congrArg Prod.fst hc0; simp only [ancIterMulti] at this ⊢; omega
  have hsnd_c : (ancIterMulti shift (t0 - 1) wo0).2.2 = c.2.2 := by
    have := congrArg (fun q ↦ q.2.2) hc0
    rw [ancIterMulti_snd_snd_of_eq shift (t0 - 1) h2_eq, this]
  have h1_val : (ancIterMulti shift (t0 - 1) wo0).2.1 =
      if side then c.2.1 - 1 else c.2.1 + 1 := by
    rw [ancIterMulti_snd_fst]
    cases hsd : side <;> simp only [hsd, ↓reduceIte, Bool.false_eq_true] at h1_eq ⊢
    · by_cases hle0 : wo0.2.1 ≤ c.2.1 * (3 : ℤ) ^ (t0 - 1)
      · exact absurd (Prod.ext hfst_c (Prod.ext (by
          rw [ancIterMulti_snd_fst]
          exact (iterate_parentCoordMulti_false_eq_iff _ _ _).mpr ⟨by linarith, hle0⟩) hsnd_c))
          hne_c
      · push Not at hle0
        exact (iterate_parentCoordMulti_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
    · by_cases hge0 : (c.2.1 - 1) * (3 : ℤ) ^ (t0 - 1) + 1 ≤ wo0.2.1
      · exact absurd (Prod.ext hfst_c (Prod.ext (by
          rw [ancIterMulti_snd_fst]
          exact (iterate_parentCoordMulti_false_eq_iff _ _ _).mpr ⟨hge0, by linarith⟩) hsnd_c))
          hne_c
      · push Not at hge0
        exact (iterate_parentCoordMulti_false_eq_iff _ _ _).mpr ⟨by nlinarith, by nlinarith⟩
  exact Prod.ext hfst_c (Prod.ext h1_val hsnd_c)

private theorem ancIterMulti_partner_ne
    (shift : Bool) (side : Bool)
    (s : ℕ) (hs : s = 14 ∨ s = 15) (k : ℕ) (hk1 : 1 ≤ k)
    (wca woa wcb wob : ℤ × (ℤ × ℤ))
    (hwca_k : ancIterMulti shift k wca = wcb)
    (hoa1 : woa.2.1 = wca.2.1 + (if side then -(s : ℤ) else (s : ℤ)))
    (hob1 : wob.2.1 = wcb.2.1 + (if side then -(s : ℤ) else (s : ℤ))) :
    ancIterMulti shift k woa ≠ wob := by
  intro hzw
  have hwc_bds := (iterate_parentCoordMulti_false_eq_iff k wca.2.1 wcb.2.1).mp
    (by rw [← ancIterMulti_snd_fst shift, hwca_k])
  have hz_bds := (iterate_parentCoordMulti_false_eq_iff k woa.2.1 wob.2.1).mp
    (by rw [← ancIterMulti_snd_fst shift]; exact congrArg (fun q ↦ q.2.1) hzw)
  have h3k : (3 : ℤ) ≤ (3 : ℤ) ^ k :=
    (show (3 : ℤ) = (3 : ℤ) ^ 1 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hk1
  have hs_bds : (14 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) ≤ 15 := by rcases hs with rfl | rfl <;> norm_num
  cases hsd : side <;>
    simp only [hsd, ↓reduceIte, Bool.false_eq_true] at hoa1 hob1 <;> nlinarith

/-- Type-2 anchor charging lemma (`μ = 14`): in each phase `σ : Fin 16`, every anchor
`v ∈ anchorsMulti T shift qTop` receives charges from at most `148` active Type-2 tile pairs (`296`
Type-2 edges). -/
theorem multi_type2_anchor_bound {k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ)
    {qMin qTop : ℤ} (σ : Fin 16) :
    let U := multiPointUnion P
    let T := tileNodesMulti U ε shift θ qMin qTop σ
    (∑ q ∈ Finset.Icc qMin qTop,
      ∑ idx ∈ multiActiveIdxs U ε shift θ (phaseScaleMulti σ q),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (multiPairType2Edges P ε shift θ (16 * q + (σ : ℤ)) idx.1 idx.2 s).card) ≤
      296 * (anchorsMulti T shift qTop).card := by
  classical
  intro U T
  let partner (p : (ℤ × (ℤ × ℤ)) × ℕ) : ℤ × (ℤ × ℤ) :=
    (p.1.1, (p.1.2.1 + (p.2 : ℤ), p.1.2.2))
  let activePairs : Finset ((ℤ × (ℤ × ℤ)) × ℕ) :=
    (T ×ˢ ({14, 15} : Finset ℕ)).filter fun p ↦ partner p ∈ T
  have hsum_active :
      (∑ q ∈ Finset.Icc qMin qTop,
        ∑ idx ∈ multiActiveIdxs U ε shift θ (phaseScaleMulti σ q),
          ∑ s ∈ ({14, 15} : Finset ℕ),
            (multiPairType2Edges P ε shift θ (16 * q + (σ : ℤ)) idx.1 idx.2 s).card) ≤
      2 * activePairs.card := by
    have hT_sum : (∑ w ∈ T, ∑ s ∈ ({14, 15} : Finset ℕ),
          (multiPairType2Edges P ε shift θ (16 * w.1 + (σ : ℤ)) w.2.1 w.2.2 s).card) =
        ∑ q ∈ Finset.Icc qMin qTop,
          ∑ idx ∈ multiActiveIdxs U ε shift θ (phaseScaleMulti σ q),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (multiPairType2Edges P ε shift θ (16 * q + (σ : ℤ)) idx.1 idx.2 s).card := by
      rw [show T = tileNodesMulti U ε shift θ qMin qTop σ by rfl, tileNodesMulti_def,
        Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)
      · intro q₁ _ q₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨_, _, h2⟩
        exact hne (congrArg Prod.fst h2).symm
    rw [← hT_sum, ← Finset.sum_product']
    calc ∑ p ∈ T ×ˢ ({14, 15} : Finset ℕ),
          (multiPairType2Edges P ε shift θ (16 * p.1.1 + (σ : ℤ)) p.1.2.1 p.1.2.2 p.2).card
        ≤ ∑ p ∈ T ×ˢ ({14, 15} : Finset ℕ), if p ∈ activePairs then 2 else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          by_cases hact : p ∈ activePairs
          · rw [ite_eq_left hact]; exact card_multiPairType2Edges_le P ε shift θ _ _ _ _
          · rw [ite_eq_right hact]
            have hemp : ¬ ((multiTilePts U ε shift θ
                (scaleFactor 14 (16 * p.1.1 + (σ : ℤ))) p.1.2.1 p.1.2.2).Nonempty ∧
              (multiTilePts U ε shift θ
                (scaleFactor 14 (16 * p.1.1 + (σ : ℤ)))
                (p.1.2.1 + p.2) p.1.2.2).Nonempty) := by
              rintro ⟨_, ⟨y, hy⟩⟩
              obtain ⟨hyU, hyT⟩ := mem_multiTilePts_iff.mp hy
              obtain ⟨hq1, hq2, _⟩ := (mem_tileNodesMulti_iff hε0).mp (Finset.mem_product.mp hp).1
              rw [← phaseScaleMulti_def] at hyT
              exact hact (Finset.mem_filter.mpr
                ⟨hp, (mem_tileNodesMulti_iff hε0).mpr ⟨hq1, hq2, y, hyU, hyT⟩⟩)
            rw [multiPairType2Edges_eq_empty_of_inactive P ε shift θ _ _ _ _ hemp]; simp
      _ = 2 * activePairs.card := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const,
            smul_eq_mul, mul_comm]
  let anchors := anchorsMulti T shift qTop
  have hAncEx : ∀ w ∈ T, ∃ m : ℕ, m ≤ (qTop - w.1).toNat ∧ ancIterMulti shift m w ∈ anchors := by
    intro w hw; obtain ⟨_, hqTop', _⟩ := (mem_tileNodesMulti_iff hε0).mp hw
    refine ⟨(qTop - w.1).toNat, le_rfl, mem_anchorsMulti_iff.mpr
      ⟨ancIterMulti_mem_of_mem_tileNodesMulti hε0 hw _ (by omega),
        Or.inl (by simp only [ancIterMulti]; omega)⟩⟩
  let anchorDepth (w : ℤ × (ℤ × ℤ)) : ℕ :=
    if h : ∃ m : ℕ, ancIterMulti shift m w ∈ anchors then Nat.find h else 0
  let overlineP (w : ℤ × (ℤ × ℤ)) : ℤ × (ℤ × ℤ) := ancIterMulti shift (anchorDepth w) w
  have hoverlineP_mem : ∀ w ∈ T, overlineP w ∈ anchors := fun w hw ↦ by
    obtain ⟨m, _, hm⟩ := hAncEx w hw
    simp only [overlineP, anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]
    exact Nat.find_spec (⟨m, hm⟩ : ∃ m, ancIterMulti shift m w ∈ anchors)
  have hdepth_le : ∀ w ∈ T, anchorDepth w ≤ (qTop - w.1).toNat := fun w hw ↦ by
    obtain ⟨m, hmle, hm⟩ := hAncEx w hw
    simp only [anchorDepth]; rw [dite_eq_left ⟨m, hm⟩]; exact (Nat.find_min' _ hm).trans hmle
  have hchain_lt : ∀ w ∈ T, ∀ m, 1 ≤ m → m < anchorDepth w →
      (childrenOfMulti T shift qTop (ancIterMulti shift m w)).card ≤ 1 := by
    intro w hw m _ hm2
    obtain ⟨m₀, _, hm₀⟩ := hAncEx w hw
    have hna : ancIterMulti shift m w ∉ anchors := by
      simp only [anchorDepth] at hm2; rw [dite_eq_left ⟨m₀, hm₀⟩] at hm2; exact Nat.find_min _ hm2
    have hmT : ancIterMulti shift m w ∈ T := ancIterMulti_mem_of_mem_tileNodesMulti hε0 hw m
      (by have := hdepth_le w hw; have := ((mem_tileNodesMulti_iff hε0).mp hw).2.1; omega)
    have hnot2 : ¬ (2 ≤ (childrenOfMulti T shift qTop (ancIterMulti shift m w)).card) := fun h2 ↦
      hna (mem_anchorsMulti_iff.mpr ⟨hmT, Or.inr h2⟩)
    omega
  have hchild_of_pos : ∀ w ∈ T, 1 ≤ anchorDepth w →
      ancIterMulti shift (anchorDepth w - 1) w ∈ childrenOfMulti T shift qTop (overlineP w) := by
    intro w hw hpos
    have := hdepth_le w hw; have := ((mem_tileNodesMulti_iff hε0).mp hw).2.1
    refine mem_childrenOfMulti_iff.mpr ⟨ancIterMulti_mem_of_mem_tileNodesMulti hε0 hw _ (by omega),
      by simp only [ancIterMulti]; omega, ?_⟩
    change ancIterMulti shift 1 (ancIterMulti shift (anchorDepth w - 1) w) = overlineP w
    simp only [overlineP]
    rw [← ancIterMulti_add, show anchorDepth w - 1 + 1 = anchorDepth w by omega]
  let isRightCharged (p : (ℤ × (ℤ × ℤ)) × ℕ) : Bool :=
    decide ((overlineP (partner p)).1 < (overlineP p.1).1)
  let chargeAnchor (p : (ℤ × (ℤ × ℤ)) × ℕ) : ℤ × (ℤ × ℤ) :=
    if isRightCharged p then overlineP (partner p) else overlineP p.1
  have hactive_le : activePairs.card ≤ 148 * anchors.card := by
    have hpart : activePairs.card ≤
        ∑ v ∈ anchors, (activePairs.filter fun p ↦ chargeAnchor p = v).card := by
      have hsub : activePairs ⊆ anchors.biUnion
          fun v ↦ activePairs.filter fun p ↦ chargeAnchor p = v := fun p hp ↦ by
        obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_biUnion.mpr ⟨chargeAnchor p, ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        dsimp [chargeAnchor]; split_ifs
        · exact hoverlineP_mem _ hpartT
        · exact hoverlineP_mem _ (Finset.mem_product.mp hpprod).1
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfiber : ∀ v ∈ anchors,
        (activePairs.filter fun p ↦ chargeAnchor p = v).card ≤ 148 := by
      intro v hvA
      set Fv := activePairs.filter fun p ↦ chargeAnchor p = v
      have hprop : ∀ p ∈ Fv,
          let side := isRightCharged p
          let wc := if side then partner p else p.1
          let wo := if side then p.1 else partner p
          wc ∈ T ∧ wo ∈ T ∧ wc.1 = p.1.1 ∧ wo.1 = p.1.1 ∧ (p.2 = 14 ∨ p.2 = 15) ∧
          overlineP wc = v ∧ v.1 ≤ (overlineP wo).1 ∧ anchorDepth wc = (v.1 - p.1.1).toNat ∧
          wo.2.2 = wc.2.2 ∧ wo.2.1 = wc.2.1 + (if side then -(p.2 : ℤ) else (p.2 : ℤ)) ∧
          p = (if side then (wc.1, (wc.2.1 - (p.2 : ℤ), wc.2.2)) else wc, p.2) := by
        intro p hpFv
        obtain ⟨hpAct, hch⟩ := Finset.mem_filter.mp hpFv
        obtain ⟨hpprod, hpartT⟩ := Finset.mem_filter.mp hpAct
        obtain ⟨hpT, hps⟩ := Finset.mem_product.mp hpprod
        have hs14 : p.2 = 14 ∨ p.2 = 15 := by simpa using hps
        by_cases hside : isRightCharged p = true
        · have hlt := of_decide_eq_true hside
          have hbar : overlineP (partner p) = v := by
            dsimp [chargeAnchor] at hch; rwa [ite_eq_left hside] at hch
          have hdepth : anchorDepth (partner p) = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth (partner p) : ℤ) = v.1 at h1; omega
          simp only [hside, ↓reduceIte]
          refine ⟨hpartT, hpT, rfl, trivial, hs14, hbar, by rw [← hbar]; exact hlt.le, hdepth,
            rfl, by simp only [partner]; omega, ?_⟩
          simp only [partner]; ext <;> simp
        · push Not at hside; have hsideF := Bool.eq_false_iff.mpr hside
          have hge : (overlineP p.1).1 ≤ (overlineP (partner p)).1 := by
            have := of_decide_eq_false hsideF; omega
          have hbar : overlineP p.1 = v := by
            dsimp [chargeAnchor] at hch; rwa [ite_eq_right hside] at hch
          have hdepth : anchorDepth p.1 = (v.1 - p.1.1).toNat := by
            have h1 := congrArg Prod.fst hbar
            change p.1.1 + (anchorDepth p.1 : ℤ) = v.1 at h1; omega
          simp only [hsideF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpT, hpartT, trivial, rfl, hs14, hbar, by rw [← hbar]; exact hge, hdepth,
            rfl, by simp only [partner], trivial⟩
      have hwc_of_ht : ∀ p₁ ∈ Fv, ∀ p₂ ∈ Fv,
          (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat →
          ancIterMulti shift ((v.1 - p₁.1.1).toNat - 1)
            (if isRightCharged p₁ then partner p₁ else p₁.1) =
          ancIterMulti shift ((v.1 - p₂.1.1).toNat - 1)
            (if isRightCharged p₂ then partner p₂ else p₂.1) →
          (if isRightCharged p₁ then partner p₁ else p₁.1) =
            (if isRightCharged p₂ then partner p₂ else p₂.1) := by
        intro p₁ hp₁ p₂ hp₂ ht_eq hc_eq
        have h1 := hprop p₁ hp₁; have h2 := hprop p₂ hp₂
        set t := (v.1 - p₂.1.1).toNat
        refine unique_descendant_of_chainMulti T shift qTop (t - 1)
          (fun m hm ↦ ancIterMulti_mem_of_mem_tileNodesMulti hε0 h1.1 m ?_)
          (fun m hm ↦ ancIterMulti_mem_of_mem_tileNodesMulti hε0 h2.1 m ?_)
          ?_ (ht_eq ▸ hc_eq) (fun m hm1 hm2 ↦ hchain_lt _ h2.1 m hm1 (by omega)) ?_
        · have := hdepth_le _ h1.1; have := ((mem_tileNodesMulti_iff hε0).mp h1.1).2.1; omega
        · have := hdepth_le _ h2.1; have := ((mem_tileNodesMulti_iff hε0).mp h2.1).2.1; omega
        · have hv1 := congrArg Prod.fst h1.2.2.2.2.2.1
          have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1
          simp only [overlineP, ancIterMulti] at hv1 hv2; omega
        · have hv2 := congrArg Prod.fst h2.2.2.2.2.2.1; simp only [overlineP, ancIterMulti] at hv2
          have := ((mem_tileNodesMulti_iff hε0).mp (mem_anchorsMulti_iff.mp hvA).1).2.1; omega
      let Fv0 := Fv.filter fun p ↦ (v.1 - p.1.1).toNat = 0
      let FvS := Fv.filter fun p ↦ 1 ≤ (v.1 - p.1.1).toNat ∧ (v.1 - p.1.1).toNat ≤ 3
      let FvL := Fv.filter fun p ↦ 4 ≤ (v.1 - p.1.1).toNat
      have hFv0 : Fv0.card ≤ 4 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → Bool × ℕ := fun p ↦ (isRightCharged p, p.2)
        have hinj : Set.InjOn g Fv0 := fun p₁ hp₁ p₂ hp₂ heq ↦ by
          obtain ⟨hp₁F, ht₁⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, ht₂⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hwc₁ : (if isRightCharged p₁ then partner p₁ else p₁.1) = v := by
            have hbar := h1.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h1.2.2.2.2.2.2.2.1, ht₁] at hbar; simpa [ancIterMulti] using hbar
          have hwc₂ : (if isRightCharged p₂ then partner p₂ else p₂.1) = v := by
            have hbar := h2.2.2.2.2.2.1; simp only [overlineP] at hbar
            rw [h2.2.2.2.2.2.2.2.1, ht₂] at hbar; simpa [ancIterMulti] using hbar
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc₁, hwc₂,
            (by simpa [g] using congrArg Prod.fst heq : isRightCharged p₁ = isRightCharged p₂),
            (by simpa [g] using congrArg Prod.snd heq : p₁.2 = p₂.2)]
        have hsub : Fv0.image g ⊆ (Finset.univ : Finset Bool) ×ˢ ({14, 15} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hp0, rfl⟩ := Finset.mem_image.mp hp
          rw [Finset.mem_product]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases (hprop p (Finset.mem_filter.mp hp0).1).2.2.2.2.1 with h | h <;> simp [g, h]
        exact (Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (by decide))
      have hFvS : FvS.card ≤ 108 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → (ℤ × (ℤ × ℤ)) × Bool × ℕ × ℕ := fun p ↦
          (ancIterMulti shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1),
            isRightCharged p, (v.1 - p.1.1).toNat, p.2)
        have hinj : Set.InjOn g FvS := fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have hp₁F := (Finset.mem_filter.mp hp₁).1; have hp₂F := (Finset.mem_filter.mp hp₂).1
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F
            (congrArg (fun z ↦ z.2.2.1) heq) (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc,
            (by simpa [g] using congrArg (fun z ↦ z.2.1) heq :
              isRightCharged p₁ = isRightCharged p₂),
            (by simpa [g] using congrArg (fun z ↦ z.2.2.2) heq : p₁.2 = p₂.2)]
        have hsub : FvS.image g ⊆ (childrenOfMulti T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 3 ×ˢ ({14, 15} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht1, ht3⟩ := Finset.mem_filter.mp hpS; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc, g]
          refine ⟨?_, ⟨ht1, ht3⟩, by rcases h1.2.2.2.2.1 with h | h <;> simp [h]⟩
          have hch := hchild_of_pos _ h1.1 (by omega)
          rwa [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch
        refine (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans ?_)
        simp [Finset.card_product]
        have := card_childrenOfMulti_le T shift qTop v; omega
      have hFvL : FvL.card ≤ 36 := by
        let g : (ℤ × (ℤ × ℤ)) × ℕ → (ℤ × (ℤ × ℤ)) × Bool × ℕ := fun p ↦
          (ancIterMulti shift ((v.1 - p.1.1).toNat - 1)
            (if isRightCharged p then partner p else p.1), isRightCharged p, p.2)
        have hinj : Set.InjOn g FvL := fun p₁ hp₁ p₂ hp₂ heq ↦ by
          obtain ⟨hp₁F, _⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂F, _⟩ := Finset.mem_filter.mp hp₂
          have h1 := hprop p₁ hp₁F; have h2 := hprop p₂ hp₂F
          have hside_eq : isRightCharged p₁ = isRightCharged p₂ := by
            simpa [g] using congrArg (fun z ↦ z.2.1) heq
          have hs_eq : p₁.2 = p₂.2 := by simpa [g] using congrArg (fun z ↦ z.2.2) heq
          have ht_eq : (v.1 - p₁.1.1).toNat = (v.1 - p₂.1.1).toNat := by
            by_contra htne
            suffices haux : ∀ pa pb : (ℤ × (ℤ × ℤ)) × ℕ,
                pa ∈ FvL → pb ∈ FvL → isRightCharged pa = isRightCharged pb → pa.2 = pb.2 →
                (v.1 - pb.1.1).toNat < (v.1 - pa.1.1).toNat →
                ancIterMulti shift ((v.1 - pa.1.1).toNat - 1)
                  (if isRightCharged pa then partner pa else pa.1) =
                ancIterMulti shift ((v.1 - pb.1.1).toNat - 1)
                  (if isRightCharged pb then partner pb else pb.1) → False by
              rcases lt_or_gt_of_ne htne with hlt | hgt
              · exact haux p₂ p₁ hp₂ hp₁ hside_eq.symm hs_eq.symm hlt (congrArg Prod.fst heq).symm
              · exact haux p₁ p₂ hp₁ hp₂ hside_eq hs_eq hgt (congrArg Prod.fst heq)
            intro pa pb hpaL hpbL hsideab hsab hlt hc_ab
            obtain ⟨hpaF, hta4⟩ := Finset.mem_filter.mp hpaL
            obtain ⟨hpbF, htb4⟩ := Finset.mem_filter.mp hpbL
            obtain ⟨hwcaT, hwoaT, hwca1, hwoa1, _, hwca_bar, _, _, hwoa_2, hwoa_1, _⟩ :=
              hprop pa hpaF
            obtain ⟨hwcbT, hwobT, hwcb1, hwob1, hsb14, hwcb_bar, hwob_ge, _, hwob_2,
              hwob_1, _⟩ := hprop pb hpbF
            set ta := (v.1 - pa.1.1).toNat; set tb := (v.1 - pb.1.1).toNat; set k := ta - tb
            set side := isRightCharged pb
            set wca := if isRightCharged pa then partner pa else pa.1
            set woa := if isRightCharged pa then pa.1 else partner pa
            set wcb := if side then partner pb else pb.1
            set wob := if side then pb.1 else partner pb
            have hv_top := ((mem_tileNodesMulti_iff hε0).mp (mem_anchorsMulti_iff.mp hvA).1).2.1
            have hwca_fst : wca.1 + (ta : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwca_bar; simp only [overlineP, ancIterMulti] at h; omega
            have hwcb_fst : wcb.1 + (tb : ℤ) = v.1 := by
              have h := congrArg Prod.fst hwcb_bar; simp only [overlineP, ancIterMulti] at h; omega
            have hwoa_fst : woa.1 = wca.1 := hwoa1.trans hwca1.symm
            have hwob_fst : wob.1 = wcb.1 := hwob1.trans hwcb1.symm
            have hup : ∀ w ∈ T, ∀ t : ℕ, w.1 + (t : ℤ) ≤ qTop →
                ∀ m ≤ t, ancIterMulti shift m w ∈ T := fun w hw _ hle m hm ↦
              ancIterMulti_mem_of_mem_tileNodesMulti hε0 hw m (by omega)
            have hwca_k : ancIterMulti shift k wca = wcb := unique_descendant_of_chainMulti T shift
              qTop (tb - 1)
              (fun m hm ↦ by
                rw [← ancIterMulti_add]; exact hup wca hwcaT ta (by omega) (k + m) (by omega))
              (fun m hm ↦ hup wcb hwcbT tb (by omega) m (by omega))
              (by simp only [ancIterMulti]; omega)
              (by rw [← ancIterMulti_add, show k + (tb - 1) = ta - 1 by omega]; exact hc_ab)
              (fun m hm1 hm2 ↦ hchain_lt wcb hwcbT m hm1 (by omega)) (by omega)
            set c := ancIterMulti shift (tb - 1) wcb
            have hwoa_1' : woa.2.1 = wca.2.1 + (if side then -(pb.2 : ℤ) else (pb.2 : ℤ)) := by
              simpa [side, hsideab, hsab] using hwoa_1
            have hwoa_top := ancIterMulti_partner_eq T shift qTop v c side pb.2 hsb14
              ta wca woa (fun m hm ↦ hup wca hwcaT ta (by omega) m (by omega))
              (fun m hm ↦ hup woa hwoaT ta (by omega) m (by omega)) hta4 hwoa_fst.symm
              hwca_fst hv_top hwoa_2 hwoa_1' hc_ab
              (fun m hm1 hm2 ↦ hchain_lt wca hwcaT m hm1 (by omega))
            have hwob_top := ancIterMulti_partner_eq T shift qTop v c side pb.2 hsb14
              tb wcb wob (fun m hm ↦ hup wcb hwcbT tb (by omega) m (by omega))
              (fun m hm ↦ hup wob hwobT tb (by omega) m (by omega)) htb4 hwob_fst.symm
              hwcb_fst hv_top hwob_2 hwob_1 rfl
              (fun m hm1 hm2 ↦ hchain_lt wcb hwcbT m hm1 (by omega))
            set z := ancIterMulti shift k woa
            have hz_ne_wob := ancIterMulti_partner_ne shift side pb.2 hsb14 k (by omega)
              wca woa wcb wob hwca_k hwoa_1' hwob_1
            have hz_anc : ancIterMulti shift (tb - 1) z = ancIterMulti shift (tb - 1) wob := by
              dsimp [z]; rw [← ancIterMulti_add, show k + (tb - 1) = ta - 1 by omega]
              exact hwoa_top.trans hwob_top.symm
            by_cases hall : ∀ m : ℕ, 1 ≤ m → m ≤ tb - 1 →
                (childrenOfMulti T shift qTop (ancIterMulti shift m wob)).card ≤ 1
            · exact hz_ne_wob (unique_descendant_of_chainMulti T shift qTop (tb - 1) (w₁ := z)
                (fun m hm ↦ by
                  change ancIterMulti shift m (ancIterMulti shift k woa) ∈ T
                  rw [← ancIterMulti_add]; exact hup woa hwoaT ta (by omega) (k + m) (by omega))
                (fun m hm ↦ hup wob hwobT tb (by omega) m (by omega))
                (by change (ancIterMulti shift k woa).1 = wob.1; simp only [ancIterMulti]; omega)
                hz_anc hall (by omega))
            · push Not at hall; obtain ⟨m, hm1, hm2, hgt1⟩ := hall
              have hm_anc : ancIterMulti shift m wob ∈ anchors := mem_anchorsMulti_iff.mpr
                ⟨hup wob hwobT tb (by omega) m (by omega), Or.inr (by omega)⟩
              have hd_le : anchorDepth wob ≤ m := by
                obtain ⟨m₀, _, hm₀⟩ := hAncEx wob hwobT
                simp only [anchorDepth]; rw [dite_eq_left ⟨m₀, hm₀⟩]; exact Nat.find_min' _ hm_anc
              have hov_lt : (overlineP wob).1 < v.1 := by simp only [overlineP, ancIterMulti]; omega
              omega
          have hwc := hwc_of_ht p₁ hp₁F p₂ hp₂F ht_eq (congrArg Prod.fst heq)
          rw [h1.2.2.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2.2.2, hwc, hside_eq, hs_eq]
        have hsub : FvL.image g ⊆ (childrenOfMulti T shift qTop v) ×ˢ
            (Finset.univ : Finset Bool) ×ˢ ({14, 15} : Finset ℕ) := by
          rintro _ hp; obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hpF, ht4⟩ := Finset.mem_filter.mp hpL; have h1 := hprop p hpF
          simp only [Finset.mem_product, Finset.mem_univ, true_and, g]
          refine ⟨?_, by rcases h1.2.2.2.2.1 with h | h <;> simp [h]⟩
          have hch := hchild_of_pos _ h1.1 (by omega)
          rwa [h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.1] at hch
        refine (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans ?_)
        simp [Finset.card_product]
        have := card_childrenOfMulti_le T shift qTop v; omega
      have hFv_sub : Fv ⊆ Fv0 ∪ FvS ∪ FvL := fun p hp ↦ by
        simp only [Fv0, FvS, FvL, Finset.mem_union, Finset.mem_filter, hp, true_and]; omega
      have hsum3 : (Fv0 ∪ FvS ∪ FvL).card ≤ Fv0.card + FvS.card + FvL.card :=
        (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)
      exact (Finset.card_le_card hFv_sub).trans (hsum3.trans (by omega))
    calc activePairs.card
        ≤ ∑ v ∈ anchors, (activePairs.filter fun p ↦ chargeAnchor p = v).card := hpart
      _ ≤ ∑ _ ∈ anchors, 148 := Finset.sum_le_sum hfiber
      _ = 148 * anchors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [anchors] at hactive_le; exact hsum_active.trans (by omega)

/-- Type-2 sparsity lemma (`μ = 14`): for fixed `(shift, θ)`, the total number of Type-2 edges
across all `16` nonatrees is at most `37888 * (multiPointUnion P).card`. -/
theorem multi_type2_edges_card_le {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ multiScaleRange (multiPointUnion P),
      ∑ idx ∈ multiActiveIdxs (multiPointUnion P) ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (multiPairType2Edges P ε shift θ p idx.1 idx.2 s).card) ≤
      37888 * (multiPointUnion P).card := by
  classical
  set U := multiPointUnion P
  by_cases hSR : (multiScaleRange U).Nonempty
  · let qMin : ℤ := ((multiScaleRange U).min' hSR) / 16
    let qTop : ℤ := ((multiScaleRange U).max' hSR) / 16
    let emb : ℤ → Fin 16 × ℤ := fun p ↦
      (⟨(p % 16).toNat, by
        have := Int.emod_nonneg p (by norm_num : (16 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 16); omega⟩, p / 16)
    have hemb_val : ∀ p : ℤ, 16 * (emb p).2 + ((emb p).1 : ℤ) = p := fun p ↦ by
      have := Int.emod_nonneg p (by norm_num : (16 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos p (by norm_num : (0 : ℤ) < 16)
      have := Int.mul_ediv_add_emod p 16; dsimp [emb]; simp; omega
    have hemb_mem : ∀ p ∈ multiScaleRange U,
        emb p ∈ (Finset.univ : Finset (Fin 16)) ×ˢ Finset.Icc qMin qTop := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr
        ⟨Int.ediv_le_ediv (by norm_num) (Finset.min'_le _ _ hp),
         Int.ediv_le_ediv (by norm_num) (Finset.le_max' _ _ hp)⟩⟩
    let f : ℤ → ℕ := fun p ↦
      ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairType2Edges P ε shift θ p idx.1 idx.2 s).card
    have hphase : ∀ σ : Fin 16,
        (∑ q ∈ Finset.Icc qMin qTop, f (16 * q + (σ : ℤ))) ≤ 2368 * U.card := fun σ ↦ by
      have h1 := multi_type2_anchor_bound (P := P) hε0 shift θ (qMin := qMin) (qTop := qTop) σ
      have h2 := card_anchorsMulti_le (U := U) (shift := shift) hε0 (θ := θ) (qMin := qMin)
        (qTop := qTop) (σ := σ)
      dsimp only [U] at h2; have hmul := h1.trans (Nat.mul_le_mul_left 296 h2)
      simp only [phaseScaleMulti_def] at hmul
      change (∑ q ∈ Finset.Icc qMin qTop, f (16 * q + (σ : ℤ))) ≤ 2368 * U.card
      dsimp only [f, U]; omega
    calc (∑ p ∈ multiScaleRange U, f p)
        = ∑ z ∈ (multiScaleRange U).image emb, f (16 * z.2 + (z.1 : ℤ)) := by
          rw [Finset.sum_image fun p₁ _ p₂ _ h ↦ by
            have h1 := congrArg (fun z : Fin 16 × ℤ ↦ 16 * z.2 + (z.1 : ℤ)) h
            rwa [hemb_val p₁, hemb_val p₂] at h1]
          exact Finset.sum_congr rfl fun p _ ↦ by rw [hemb_val p]
      _ ≤ ∑ z ∈ (Finset.univ : Finset (Fin 16)) ×ˢ Finset.Icc qMin qTop,
            f (16 * z.2 + (z.1 : ℤ)) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hemb_mem)
      _ = ∑ σ : Fin 16, ∑ q ∈ Finset.Icc qMin qTop, f (16 * q + (σ : ℤ)) := by
          rw [Finset.sum_product]
      _ ≤ ∑ _ : Fin 16, 2368 * U.card := Finset.sum_le_sum fun σ _ ↦ hphase σ
      _ = 37888 * U.card := by simp [Finset.sum_const]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSR]; simp

end MultiNonatree

/-! ### Main multichromatic sparsity and existence theorems -/

section MultiMainTheorem

/-- Total edge bound for `multiSpanner P ε` for every `0 < ε`. -/
theorem card_multiSpanner_edges_le {k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) [Fintype (multiSpanner P ε).edgeSet] :
    (multiSpanner P ε).edgeFinset.card ≤
      78848 * (angleSet ε 14).card * (Finset.univ.biUnion P).card := by
  classical
  set U := multiPointUnion P
  have hper : ∀ θ ∈ angleSet ε 14, ∀ shift ∈ (Finset.univ : Finset Bool),
      (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairEdges P ε shift θ p idx.1 idx.2 s).card) ≤
      39424 * U.card := fun θ _ shift _ ↦ by
    have hsplit : (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairEdges P ε shift θ p idx.1 idx.2 s).card) ≤
        (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairType1Edges P ε shift θ p idx.1 idx.2 s).card) +
        (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairType2Edges P ε shift θ p idx.1 idx.2 s).card) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun idx _ ↦
        Finset.sum_le_sum fun s _ ↦ ?_
      rw [multiPairEdges_def]; exact Finset.card_union_le _ _
    have h1 := multi_type1_edges_card_le P hε0 shift θ
    have h2 := multi_type2_edges_card_le P hε0 shift θ
    dsimp only [U] at hsplit ⊢; omega
  calc (multiSpanner P ε).edgeFinset.card
      ≤ (multiSpannerEdgeFinset P ε).card := card_multiSpanner_edgeFinset_le_finset P ε
    _ ≤ ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
          ∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ), (multiPairEdges P ε shift θ p idx.1 idx.2 s).card :=
        card_multiSpannerEdgeFinset_le_sum P ε
    _ ≤ ∑ _ ∈ angleSet ε 14, ∑ _ ∈ (Finset.univ : Finset Bool), 39424 * U.card :=
        Finset.sum_le_sum fun θ hθ ↦ Finset.sum_le_sum fun shift hsh ↦ hper θ hθ shift hsh
    _ = 78848 * (angleSet ε 14).card * (Finset.univ.biUnion P).card := by
        have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
        have hU : U = Finset.univ.biUnion P := rfl
        simp only [Finset.sum_const, smul_eq_mul, h2, hU]; ring

/-- Existence of planar multichromatic `(3 + ε)`-spanners with `O(√(1 / ε) · n)` edges for
`k ≥ 2` pairwise disjoint point sets and `0 < ε < 1`. -/
theorem exists_planar_multichromatic_three_add_eps_spanner :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))),
        Pairwise (Disjoint on P) → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
          ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) (_ : Fintype H.edgeSet),
            IsEuclideanSpanner (multipartitePointGraph P) H (3 + ε) ∧
            (H.edgeFinset.card : ℝ) ≤
              C * Real.sqrt (1 / ε) * ((Finset.univ.biUnion P).card : ℝ) := by
  refine ⟨78848 * (64 * Real.pi * Real.sqrt 7 + 1), by positivity,
    fun k _ P hdisj {ε} hε0 hε1 ↦ ?_⟩
  let instF : Fintype (multiSpanner P ε).edgeSet := fintypeEdgeSetMultiSpanner P ε
  refine ⟨multiSpanner P ε, instF, multiSpanner_isSpanner hε0 hε1 P hdisj, ?_⟩
  have hcard : ((@SimpleGraph.edgeFinset _ (multiSpanner P ε) instF).card : ℝ) ≤
      78848 * ((angleSet ε 14).card : ℝ) * ((Finset.univ.biUnion P).card : ℝ) := by
    exact_mod_cast @card_multiSpanner_edges_le k P ε hε0 instF
  have hang := card_multiAngleSet_le hε0 hε1
  exact hcard.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hang (by norm_num)) (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Unrestricted `ε > 0` planar multichromatic `(3 + ε)`-spanner: reducing `ε` via `min ε (1 / 2)`
yields `O(max 1 (√(1 / ε)) · n)` edges for every `ε > 0`. -/
theorem exists_planar_multichromatic_three_add_eps_spanner_all :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ), 2 ≤ k → ∀ (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))),
        Pairwise (Disjoint on P) → ∀ {ε : ℝ}, 0 < ε →
          ∃ (H : SimpleGraph (EuclideanSpace ℝ (Fin 2))) (_ : Fintype H.edgeSet),
            IsEuclideanSpanner (multipartitePointGraph P) H (3 + ε) ∧
            (H.edgeFinset.card : ℝ) ≤
              C * max 1 (Real.sqrt (1 / ε)) * ((Finset.univ.biUnion P).card : ℝ) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_planar_multichromatic_three_add_eps_spanner
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun k hk P hdisj {ε} hε0 ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨H, instF, hspan, hcard⟩ := hsmall k hk P hdisj hε'0 hε'1
  refine ⟨H, instF, hspan.mono_stretch (by linarith [min_le_left ε (1 / 2)]), ?_⟩
  have hsqrt_le : Real.sqrt (1 / ε') ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) := by
    rcases le_total ε (1 / 2) with hle | hge
    · rw [show ε' = ε from min_eq_left hle]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      calc Real.sqrt (1 / ε) ≤ Real.sqrt 2 * Real.sqrt (1 / ε) := by
            nlinarith [Real.sqrt_nonneg (1 / ε)]
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2)
    · rw [show ε' = 1 / 2 from min_eq_right hge, one_div_one_div]
      calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)
  calc (H.edgeFinset.card : ℝ)
      ≤ C₀ * Real.sqrt (1 / ε') * ((Finset.univ.biUnion P).card : ℝ) := hcard
    _ ≤ C₀ * (Real.sqrt 2 * max 1 (Real.sqrt (1 / ε))) *
          ((Finset.univ.biUnion P).card : ℝ) := by gcongr
    _ = (C₀ * Real.sqrt 2) * max 1 (Real.sqrt (1 / ε)) *
          ((Finset.univ.biUnion P).card : ℝ) := by ring

end MultiMainTheorem

/-! ### Case 3b separation and neighborhood-span erratum witness -/

section MultiErratum

/-- Erratum witness for Section 2.6 (`ssec:multichromatic`, Case 3b in `v2`):
1. The `3 × 3` neighborhoods `multiTileNeighborhood false ε 0 1 0 0` (`N(i, j)`) and
   `multiTileNeighborhood false ε 0 1 13 0` (`N(i + 13, j)`) span horizontal width
   `(i + 14) - (i - 2) = 16` (rather than `15`), witnessed by `mkR2 (-2) 0` and `mkR2 14 0` at
   distance `16` for `0 < ε < 1`.
2. At `ε = 1 / 10`, the `7 (3 + ε) (1 + ε / 14)` detour terms make Case 3b exceed:
   (a) `11 (3 + ε)` at `s = 12` (separation `11 λ`, `|x(b**) - x(v**)| ≤ 15`);
   (b) `12 (3 + ε)` at `s = 13` (separation `12 λ`, `3 × 3` neighborhood span `16`);
   (c) `12 (3 + ε)` even for `μ = 13` (`s = 13` span `16`, `s = 14` span `17`),
   explaining why the construction uses `μ = 14` (`s ∈ {14, 15}`). -/
theorem literal_multi_case3_diam_counterexample :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ p₁ ∈ multiTileNeighborhood false ε 0 1 0 0,
      ∃ p₂ ∈ multiTileNeighborhood false ε 0 1 13 0,
        (16 : ℝ) ≤ dist p₁ p₂) ∧
    (let ε : ℝ := 1 / 10
     11 * (3 + ε) < (15 + 9 * ε / 14) + 7 * (3 + ε) * (1 + ε / 14) ∧
     12 * (3 + ε) < (16 + 9 * ε / 14) + 7 * (3 + ε) * (1 + ε / 14) ∧
     12 * (3 + ε) < (17 + 9 * ε / 14) + 7 * (3 + ε) * (1 + ε / 14)) := by
  refine ⟨fun {ε} hε0 _ ↦ ?_, by norm_num⟩
  have hδ : 0 < delta ε := delta_pos hε0
  let p₁ : EuclideanSpace ℝ (Fin 2) := mkR2 (-2) 0
  let p₂ : EuclideanSpace ℝ (Fin 2) := mkR2 14 0
  have hp₁ : p₁ ∈ multiTileNeighborhood false ε 0 1 0 0 := by
    refine mem_multiTileNeighborhood_iff.mpr
      ⟨-1, by simp, 0, by simp, (mem_multiTile_iff one_pos).mpr ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, p₁, mkR2_apply_zero, mkR2_apply_one]
    push_cast; exact ⟨by norm_num, by norm_num, by linarith, by norm_num⟩
  have hp₂ : p₂ ∈ multiTileNeighborhood false ε 0 1 13 0 := by
    refine mem_multiTileNeighborhood_iff.mpr
      ⟨1, by simp, 0, by simp, (mem_multiTile_iff one_pos).mpr ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, rotCW_zero, p₂, mkR2_apply_zero, mkR2_apply_one]
    push_cast; exact ⟨by norm_num, by norm_num, by linarith, by norm_num⟩
  refine ⟨p₁, hp₁, p₂, hp₂, ?_⟩
  have hdist : dist p₁ p₂ = 16 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, p₁, p₂, mkR2_apply_zero, mkR2_apply_one]
    rw [show (-2 - 14 : ℝ) ^ 2 + (0 - 0) ^ 2 = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hdist]

end MultiErratum

end Papers.arxiv_2607_10062

end
