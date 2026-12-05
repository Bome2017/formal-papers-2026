module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.GeneralSklar
public import PaperLib.Probability.Copula.MarkovProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ordinal Sums of Copulas and Compatibility with $\Psi$

This module formalizes general (finite or countably infinite) ordinal sums of bivariate copulas
`\eqref{eq:ordinal}` and proves Proposition `\ref{prop:ordinal}` from `arXiv:2610.13846` (*On
diagonal sections of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and
Nik Stopar): the transformation `Ψ(C) = C^⊤ * C` commutes with taking ordinal sums.

## Main declarations

* `Papers.arxiv_2610_13846.countable_of_pairwise_disjoint_Ioo`: any family of pairwise disjoint
  nonempty open real intervals has a countable index type.
* `Papers.arxiv_2610_13846.ordinalSumFun`, `Papers.arxiv_2610_13846.isCopula_ordinalSumFun`,
  `Papers.arxiv_2610_13846.ordinalSum`: general ordinal sum `\eqref{eq:ordinal}` of copulas
  over pairwise disjoint nonempty open intervals `(a i, b i) ⊆ [0, 1]`.
* `Papers.arxiv_2610_13846.ordinalSum_apply_mem`,
  `Papers.arxiv_2610_13846.ordinalSum_apply_mem_Icc`,
  `Papers.arxiv_2610_13846.ordinalSum_apply_of_not_exists`,
  `Papers.arxiv_2610_13846.ordinalSum_apply_of_le_of_ge`,
  `Papers.arxiv_2610_13846.ordinalSum_apply_of_ge_of_le`,
  `Papers.arxiv_2610_13846.ordinalSum_diag_left_endpoint`,
  `Papers.arxiv_2610_13846.ordinalSum_diag_right_endpoint`,
  `Papers.arxiv_2610_13846.swap_ordinalSum`,
  `Papers.arxiv_2610_13846.IsSymmetric.ordinalSum`: evaluation, endpoint, transpose, and
  symmetry API for `ordinalSum`.
* `Papers.arxiv_2610_13846.ordinalSum_bool_eq_ordinalSumTwo`,
  `Papers.arxiv_2610_13846.ordinalSumTwo_of_left_id`,
  `Papers.arxiv_2610_13846.ordinalSumTwo_of_right_id`: bridge to
  `ProbabilityTheory.Copula.ordinalSumTwo` and Fréchet-upper block replacement identities.
* `Papers.arxiv_2610_13846.psi_ordinalSum`,
  `Papers.arxiv_2610_13846.psi_ordinalSumTwo`: Proposition `\ref{prop:ordinal}` showing
  `Ψ` commutes with general and binary ordinal sums.

## Source correspondence

* Section 2 ordinal sums (`\eqref{eq:ordinal}`, `Diagonal_sections_of_Markov_products.tex:156-164`):
  `countable_of_pairwise_disjoint_Ioo`, `ordinalSumFun`, `isCopula_ordinalSumFun`, `ordinalSum`,
  `ordinalSum_apply_mem`, `ordinalSum_apply_mem_Icc`, `ordinalSum_apply_of_not_exists`,
  `ordinalSum_bool_eq_ordinalSumTwo`.
* Proposition `\ref{prop:ordinal}` (`Diagonal_sections_of_Markov_products.tex:340-380`):
  `psi_ordinalSum`, `psi_ordinalSumTwo`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2610_13846

/-! ### 1. Disjoint Open Interval Geometry and Countability -/

section DisjointIntervals

/-- Any family of pairwise disjoint nonempty open real intervals `(a i, b i)` has a countable
index type. -/
theorem countable_of_pairwise_disjoint_Ioo {I : Type*} {a b : I → ℝ} (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    Countable I := by
  let q : I → ℚ := fun i ↦ Classical.choose (exists_rat_btwn (hlt i))
  have hq : Function.Injective q := by
    intro i j hij
    by_contra hne
    have hqi : (q i : ℝ) ∈ Set.Ioo (a i) (b i) := Classical.choose_spec (exists_rat_btwn (hlt i))
    have hqj : (q j : ℝ) ∈ Set.Ioo (a j) (b j) := Classical.choose_spec (exists_rat_btwn (hlt j))
    rw [hij] at hqi
    exact Set.disjoint_left.mp (hdisj hne) hqi hqj
  exact hq.countable

/-- Any family of pairwise disjoint nonempty open subintervals `(a i, b i)` of `unitInterval` has
a countable index type. -/
theorem countable_of_pairwise_disjoint_Ioo_unitInterval {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j))) :
    Countable I :=
  countable_of_pairwise_disjoint_Ioo (fun i ↦ Subtype.coe_lt_coe.mpr (hlt i)) hdisj

private lemma disjoint_Ioo_le_or_le {I : Type*} {a b : I → unitInterval} (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    {i j : I} (hne : i ≠ j) : (b i : ℝ) ≤ a j ∨ (b j : ℝ) ≤ a i := by
  by_contra hnot
  push Not at hnot
  have hi : (a i : ℝ) < b i := hlt i
  have hj : (a j : ℝ) < b j := hlt j
  let x : ℝ := (max (a i : ℝ) (a j) + min (b i : ℝ) (b j)) / 2
  have hmax : max (a i : ℝ) (a j) < min (b i : ℝ) (b j) :=
    max_lt (lt_min hi hnot.2) (lt_min hnot.1 hj)
  have hx_gt : max (a i : ℝ) (a j) < x := by dsimp only [x]; linarith
  have hx_lt : x < min (b i : ℝ) (b j) := by dsimp only [x]; linarith
  have hxi : x ∈ Set.Ioo (a i : ℝ) (b i) :=
    ⟨(le_max_left _ _).trans_lt hx_gt, hx_lt.trans_le (min_le_left _ _)⟩
  have hxj : x ∈ Set.Ioo (a j : ℝ) (b j) :=
    ⟨(le_max_right _ _).trans_lt hx_gt, hx_lt.trans_le (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (hdisj hne) hxi hxj

private lemma eq_of_mem_Ioo_of_mem_Ioo {I : Type*} {a b : I → unitInterval}
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    {x : ℝ} {i j : I} (hi : x ∈ Set.Ioo (a i : ℝ) (b i)) (hj : x ∈ Set.Ioo (a j : ℝ) (b j)) :
    i = j := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) hi hj

private lemma not_mem_Ioo_left_endpoint {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (i j : I) : (a i : ℝ) ∉ Set.Ioo (a j : ℝ) (b j) := by
  intro hmem
  rcases eq_or_ne i j with rfl | hne
  · exact hmem.1.false
  · have hi : (a i : ℝ) < b i := hlt i
    rcases disjoint_Ioo_le_or_le hlt hdisj hne with hle | hle <;> linarith [hmem.1, hmem.2]

private lemma not_mem_Ioo_right_endpoint {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (i j : I) : (b i : ℝ) ∉ Set.Ioo (a j : ℝ) (b j) := by
  intro hmem
  rcases eq_or_ne i j with rfl | hne
  · exact hmem.2.false
  · have hi : (a i : ℝ) < b i := hlt i
    rcases disjoint_Ioo_le_or_le hlt hdisj hne with hle | hle <;> linarith [hmem.1, hmem.2]

private lemma not_exists_mem_Ioo_of_sep {I : Type*} {a b : I → unitInterval} {x : ℝ}
    (hx : ∀ j, x ∉ Set.Ioo (a j : ℝ) (b j)) {u v : unitInterval} (hu : (u : ℝ) ≤ x)
    (hv : x ≤ v) :
    ¬ ∃ j : I, (u : ℝ) ∈ Set.Ioo (a j : ℝ) (b j) ∧ (v : ℝ) ∈ Set.Ioo (a j : ℝ) (b j) := by
  rintro ⟨j, huj, hvj⟩
  exact hx j ⟨huj.1.trans_le hu, hv.trans_lt hvj.2⟩

end DisjointIntervals

/-! ### 2. General Ordinal Sum of Copulas (`\eqref{eq:ordinal}`) -/

section OrdinalSumDef

private lemma monotone_blockProj (a b : unitInterval) (hab : a < b) :
    Monotone (fun u : unitInterval ↦ Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / ((b : ℝ) - a))) :=
  fun _ _ huv ↦ Set.monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr huv) _)
      (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)).le)

private lemma blockProj_of_le {a b u : unitInterval} (hab : a < b) (hu : u ≤ a) :
    Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / ((b : ℝ) - a)) = 0 :=
  Set.projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Subtype.coe_le_coe.mpr hu))
      (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)).le)

private lemma blockProj_of_ge {a b u : unitInterval} (hab : a < b) (hu : b ≤ u) :
    Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / ((b : ℝ) - a)) = 1 :=
  Set.projIcc_of_right_le zero_le_one
    ((one_le_div (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab))).mpr
      (sub_le_sub_right (Subtype.coe_le_coe.mpr hu) _))

private lemma blockProj_of_mem_Icc {a b u : unitInterval} (hab : a < b) (hu1 : a ≤ u)
    (hu2 : u ≤ b) :
    Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / ((b : ℝ) - a)) =
      ⟨((u : ℝ) - a) / ((b : ℝ) - a),
        div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu1))
          (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)).le,
        (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab))).mpr
          (sub_le_sub_right (Subtype.coe_le_coe.mpr hu2) _)⟩ := by
  have hpos : 0 < (b : ℝ) - a := sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)
  exact Set.projIcc_of_mem zero_le_one
    ⟨div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu1)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hu2) _)⟩

private lemma block_eq_min_of_boundary {a b : unitInterval} (hab : a < b) (C : Copula)
    {u v : unitInterval} (hu1 : a ≤ u) (hu2 : u ≤ b) (hv1 : a ≤ v) (hv2 : v ≤ b)
    (hbdy : ¬ ((u : ℝ) ∈ Set.Ioo (a : ℝ) b ∧ (v : ℝ) ∈ Set.Ioo (a : ℝ) b)) :
    (a : ℝ) + ((b : ℝ) - a) *
        C (Set.projIcc 0 1 zero_le_one (((u : ℝ) - a) / ((b : ℝ) - a)))
          (Set.projIcc 0 1 zero_le_one (((v : ℝ) - a) / ((b : ℝ) - a))) =
      min (u : ℝ) v := by
  have hne : (b : ℝ) - a ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab)).ne'
  rcases eq_or_lt_of_le hu1 with rfl | hua
  · rw [blockProj_of_le hab le_rfl, C.zero_left, mul_zero, add_zero,
      min_eq_left (Subtype.coe_le_coe.mpr hv1)]
  rcases eq_or_lt_of_le hu2 with rfl | hub
  · rw [blockProj_of_ge hab le_rfl, C.one_left, blockProj_of_mem_Icc hab hv1 hv2]
    dsimp only; rw [mul_div_cancel₀ _ hne, min_eq_right (Subtype.coe_le_coe.mpr hv2)]; ring
  rcases eq_or_lt_of_le hv1 with rfl | hva
  · rw [blockProj_of_le hab le_rfl, C.zero_right, mul_zero, add_zero,
      min_eq_right (Subtype.coe_le_coe.mpr hu1)]
  rcases eq_or_lt_of_le hv2 with rfl | hvb
  · rw [blockProj_of_ge hab le_rfl, C.one_right, blockProj_of_mem_Icc hab hu1 hu2]
    dsimp only; rw [mul_div_cancel₀ _ hne, min_eq_left (Subtype.coe_le_coe.mpr hu2)]; ring
  exact False.elim (hbdy ⟨⟨hua, hub⟩, ⟨hva, hvb⟩⟩)

/-- Underlying real-valued function of the **ordinal sum** `\eqref{eq:ordinal}` of a family of
bivariate copulas `C` with respect to intervals `(a i, b i)`. -/
def ordinalSumFun {I : Type*} (a b : I → unitInterval) (C : I → Copula)
    (u v : unitInterval) : ℝ :=
  @dite _ (∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    (Classical.propDecidable _)
    (fun h ↦
      let i := Classical.choose h
      (a i : ℝ) + ((b i : ℝ) - a i) *
        (C i)
          (Set.projIcc 0 1 zero_le_one (((u : ℝ) - a i) / ((b i : ℝ) - a i)))
          (Set.projIcc 0 1 zero_le_one (((v : ℝ) - a i) / ((b i : ℝ) - a i))))
    (fun _ ↦ min (u : ℝ) v)

/-- Definitional unfolding of `ordinalSumFun`. -/
theorem ordinalSumFun_def {I : Type*} (a b : I → unitInterval) (C : I → Copula)
    (u v : unitInterval) :
    ordinalSumFun a b C u v =
      @dite _ (∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
        (Classical.propDecidable _)
        (fun h ↦
          let i := Classical.choose h
          (a i : ℝ) + ((b i : ℝ) - a i) *
            (C i)
              (Set.projIcc 0 1 zero_le_one (((u : ℝ) - a i) / ((b i : ℝ) - a i)))
              (Set.projIcc 0 1 zero_le_one (((v : ℝ) - a i) / ((b i : ℝ) - a i))))
        (fun _ ↦ min (u : ℝ) v) := (rfl)

private lemma ordinalSumFun_eq_of_mem_Icc {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u v : unitInterval} (hu1 : a i ≤ u) (hu2 : u ≤ b i)
    (hv1 : a i ≤ v) (hv2 : v ≤ b i) :
    ordinalSumFun a b C u v =
      (a i : ℝ) + ((b i : ℝ) - a i) *
        (C i)
          (Set.projIcc 0 1 zero_le_one (((u : ℝ) - a i) / ((b i : ℝ) - a i)))
          (Set.projIcc 0 1 zero_le_one (((v : ℝ) - a i) / ((b i : ℝ) - a i))) := by
  by_cases h : ∃ j : I, (u : ℝ) ∈ Set.Ioo (a j : ℝ) (b j) ∧ (v : ℝ) ∈ Set.Ioo (a j : ℝ) (b j)
  · rw [ordinalSumFun_def, dite_eq_left h]
    rcases eq_or_lt_of_le hu1 with rfl | hua
    · exact False.elim (not_mem_Ioo_left_endpoint hlt hdisj i _ (Classical.choose_spec h).1)
    rcases eq_or_lt_of_le hu2 with rfl | hub
    · exact False.elim (not_mem_Ioo_right_endpoint hlt hdisj i _ (Classical.choose_spec h).1)
    have hji : Classical.choose h = i :=
      eq_of_mem_Ioo_of_mem_Ioo hdisj (Classical.choose_spec h).1 ⟨hua, hub⟩
    rw [hji]
  · rw [ordinalSumFun_def, dite_eq_right h]
    exact (block_eq_min_of_boundary (hlt i) (C i) hu1 hu2 hv1 hv2
      (fun hi ↦ h ⟨i, hi⟩)).symm

private def rectVolFun (f : unitInterval → unitInterval → ℝ) (u₁ u₂ v₁ v₂ : unitInterval) : ℝ :=
  f u₂ v₂ - f u₂ v₁ - f u₁ v₂ + f u₁ v₁

private lemma rectVolFun_split_grid (f : unitInterval → unitInterval → ℝ)
    (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : unitInterval) :
    rectVolFun f x₀ x₃ y₀ y₃ =
      (rectVolFun f x₀ x₁ y₀ y₁ + rectVolFun f x₀ x₁ y₁ y₂ + rectVolFun f x₀ x₁ y₂ y₃) +
      (rectVolFun f x₁ x₂ y₀ y₁ + rectVolFun f x₁ x₂ y₁ y₂ + rectVolFun f x₁ x₂ y₂ y₃) +
      (rectVolFun f x₂ x₃ y₀ y₁ + rectVolFun f x₂ x₃ y₁ y₂ + rectVolFun f x₂ x₃ y₂ y₃) := by
  dsimp only [rectVolFun]; ring

private def activeCorners {I : Type*} (a b : I → unitInterval)
    (u₁ u₂ v₁ v₂ : unitInterval) : Finset (unitInterval × unitInterval) := by
  classical
  exact (({u₁, u₂} : Finset unitInterval) ×ˢ ({v₁, v₂} : Finset unitInterval)).filter
    fun p : unitInterval × unitInterval ↦
      ∃ i : I, (p.1 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (p.2 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)

private lemma mem_activeCorners {I : Type*} {a b : I → unitInterval}
    {u₁ u₂ v₁ v₂ : unitInterval} {p : unitInterval × unitInterval} :
    p ∈ activeCorners a b u₁ u₂ v₁ v₂ ↔
      (p.1 = u₁ ∨ p.1 = u₂) ∧ (p.2 = v₁ ∨ p.2 = v₂) ∧
        ∃ i : I, (p.1 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (p.2 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := by
  classical
  simp [activeCorners, and_assoc]

private lemma activeCorners_card_le {I : Type*} (a b : I → unitInterval)
    (u₁ u₂ v₁ v₂ : unitInterval) : (activeCorners a b u₁ u₂ v₁ v₂).card ≤ 4 := by
  classical
  calc
    (activeCorners a b u₁ u₂ v₁ v₂).card
      ≤ (({u₁, u₂} : Finset unitInterval) ×ˢ ({v₁, v₂} : Finset unitInterval)).card :=
        Finset.card_filter_le _ _
    _ = ({u₁, u₂} : Finset unitInterval).card * ({v₁, v₂} : Finset unitInterval).card :=
        Finset.card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul Finset.card_le_two Finset.card_le_two

private lemma activeCorners_card_lt_of_subcell {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    {u₁ u₂ v₁ v₂ x' x'' y' y'' : unitInterval} (hx : x' ≤ x'') (hy : y' ≤ y'') {i : I}
    (hx_mem : x' ∈ ({u₁, u₂, a i, b i} : Set unitInterval) ∧
      x'' ∈ ({u₁, u₂, a i, b i} : Set unitInterval))
    (hy_mem : y' ∈ ({v₁, v₂, a i, b i} : Set unitInterval) ∧
      y'' ∈ ({v₁, v₂, a i, b i} : Set unitInterval))
    (hout : x'' ≤ a i ∨ b i ≤ x' ∨ y'' ≤ a i ∨ b i ≤ y')
    {c₀ : unitInterval × unitInterval} (hc₀_mem : c₀ ∈ activeCorners a b u₁ u₂ v₁ v₂)
    (hc₀_in : (c₀.1 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (c₀.2 : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)) :
    (activeCorners a b x' x'' y' y'').card < (activeCorners a b u₁ u₂ v₁ v₂).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · rw [mem_activeCorners] at hp ⊢
    rcases hp with ⟨hpx, hpy, k, hpk1, hpk2⟩
    have hpx' : p.1 = u₁ ∨ p.1 = u₂ := by
      rcases hpx with rfl | rfl
      · rcases hx_mem.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (not_mem_Ioo_left_endpoint hlt hdisj i k (h ▸ hpk1))
        · exact False.elim (not_mem_Ioo_right_endpoint hlt hdisj i k (h ▸ hpk1))
      · rcases hx_mem.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (not_mem_Ioo_left_endpoint hlt hdisj i k (h ▸ hpk1))
        · exact False.elim (not_mem_Ioo_right_endpoint hlt hdisj i k (h ▸ hpk1))
    have hpy' : p.2 = v₁ ∨ p.2 = v₂ := by
      rcases hpy with rfl | rfl
      · rcases hy_mem.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (not_mem_Ioo_left_endpoint hlt hdisj i k (h ▸ hpk2))
        · exact False.elim (not_mem_Ioo_right_endpoint hlt hdisj i k (h ▸ hpk2))
      · rcases hy_mem.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (not_mem_Ioo_left_endpoint hlt hdisj i k (h ▸ hpk2))
        · exact False.elim (not_mem_Ioo_right_endpoint hlt hdisj i k (h ▸ hpk2))
    exact ⟨hpx', hpy', k, hpk1, hpk2⟩
  · have hc₀' : c₀ ∈ activeCorners a b x' x'' y' y'' := heq.symm ▸ hc₀_mem
    rw [mem_activeCorners] at hc₀'
    have hxr : (x' : ℝ) ≤ x'' := hx
    have hyr : (y' : ℝ) ≤ y'' := hy
    rcases hc₀'.1 with hcx | hcx <;> rcases hc₀'.2.1 with hcy | hcy <;>
      rcases hout with h1 | h1 | h1 | h1 <;>
      · have hcxr := congrArg (Subtype.val : unitInterval → ℝ) hcx
        have hcyr := congrArg (Subtype.val : unitInterval → ℝ) hcy
        have h1r := Subtype.coe_le_coe.mpr h1
        linarith [hc₀_in.1.1, hc₀_in.1.2, hc₀_in.2.1, hc₀_in.2.2]

private lemma interval_split_three {u₁ u₂ a b : unitInterval} (hu : u₁ ≤ u₂) (hab : a ≤ b) :
    let x₁ := max u₁ (min u₂ a)
    let x₂ := max u₁ (min u₂ b)
    u₁ ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ u₂ ∧
      (u₁ = x₁ ∨ x₁ ≤ a) ∧ (x₂ = u₂ ∨ b ≤ x₂) ∧ (x₁ = x₂ ∨ (a ≤ x₁ ∧ x₂ ≤ b)) ∧
      x₁ ∈ ({u₁, u₂, a, b} : Set unitInterval) ∧ x₂ ∈ ({u₁, u₂, a, b} : Set unitInterval) := by
  intro x₁ x₂
  refine ⟨le_max_left _ _, max_le_max_left _ (min_le_min_left _ hab),
    max_le hu (min_le_left _ _), ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt (min u₂ a) u₁ with h | h
    · exact Or.inl (max_eq_left h).symm
    · exact Or.inr (max_le (h.le.trans (min_le_right _ _)) (min_le_right _ _))
  · rcases le_or_gt u₂ b with h | h
    · exact Or.inl (by simp [x₂, min_eq_left h, max_eq_right hu])
    · exact Or.inr ((le_min h.le le_rfl).trans (le_max_right _ _))
  · rcases le_or_gt b u₁ with h | h
    · exact Or.inl (by simp [x₁, x₂, max_eq_left ((min_le_right _ _).trans (hab.trans h)),
        max_eq_left ((min_le_right _ _).trans h)])
    · rcases le_or_gt u₂ a with h2 | h2
      · exact Or.inl (by simp [x₁, x₂, min_eq_left h2, min_eq_left (h2.trans hab)])
      · exact Or.inr ⟨(le_min h2.le le_rfl).trans (le_max_right _ _),
          max_le h.le (min_le_right _ _)⟩
  · dsimp only [x₁]
    rcases le_total u₂ a with h | h
    · rw [min_eq_left h, max_eq_right hu]; simp
    · rw [min_eq_right h]
      rcases le_total u₁ a with h' | h'
      · rw [max_eq_right h']; simp
      · rw [max_eq_left h']; simp
  · dsimp only [x₂]
    rcases le_total u₂ b with h | h
    · rw [min_eq_left h, max_eq_right hu]; simp
    · rw [min_eq_right h]
      rcases le_total u₁ b with h' | h'
      · rw [max_eq_right h']; simp
      · rw [max_eq_left h']; simp

private lemma rectVolFun_ordinalSumFun_nonneg {I : Type*} {a b : I → unitInterval}
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) :
    ∀ (n : ℕ) (u₁ u₂ v₁ v₂ : unitInterval), (activeCorners a b u₁ u₂ v₁ v₂).card ≤ n →
      u₁ ≤ u₂ → v₁ ≤ v₂ → 0 ≤ rectVolFun (ordinalSumFun a b C) u₁ u₂ v₁ v₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u₁ u₂ v₁ v₂ hcnt hu hv
    by_cases hemp : activeCorners a b u₁ u₂ v₁ v₂ = ∅
    · have hb (u v : unitInterval) (hu' : u = u₁ ∨ u = u₂) (hv' : v = v₁ ∨ v = v₂) :
          ordinalSumFun a b C u v = Copula.frechetUpper u v := by
        have hnot : (u, v) ∉ activeCorners a b u₁ u₂ v₁ v₂ := by rw [hemp]; simp
        rw [mem_activeCorners] at hnot
        have hno : ¬ ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
            (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := fun h ↦ hnot ⟨hu', hv', h⟩
        rw [ordinalSumFun_def, dite_eq_right hno, Copula.frechetUpper_apply]
      dsimp only [rectVolFun]
      rw [hb u₂ v₂ (Or.inr rfl) (Or.inr rfl), hb u₂ v₁ (Or.inr rfl) (Or.inl rfl),
        hb u₁ v₂ (Or.inl rfl) (Or.inr rfl), hb u₁ v₁ (Or.inl rfl) (Or.inl rfl)]
      simpa only [Copula.rectVol_def] using Copula.frechetUpper.rectVol_nonneg hu hv
    · obtain ⟨c₀, hc₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨i, hc₀_in⟩ := (mem_activeCorners.mp hc₀_mem).2.2
      obtain ⟨hx01, hx12, hx23, hx01_o, hx23_o, hx12_i, hx1_m, hx2_m⟩ :=
        interval_split_three hu (hlt i).le
      obtain ⟨hy01, hy12, hy23, hy01_o, hy23_o, hy12_i, hy1_m, hy2_m⟩ :=
        interval_split_three hv (hlt i).le
      let x₁ := max u₁ (min u₂ (a i))
      let x₂ := max u₁ (min u₂ (b i))
      let y₁ := max v₁ (min v₂ (a i))
      let y₂ := max v₁ (min v₂ (b i))
      have h_sub (x' x'' y' y'' : unitInterval) (hx' : x' ≤ x'') (hy' : y' ≤ y'')
          (hx_m : x' ∈ ({u₁, u₂, a i, b i} : Set unitInterval) ∧
            x'' ∈ ({u₁, u₂, a i, b i} : Set unitInterval))
          (hy_m : y' ∈ ({v₁, v₂, a i, b i} : Set unitInterval) ∧
            y'' ∈ ({v₁, v₂, a i, b i} : Set unitInterval))
          (hout : x'' ≤ a i ∨ b i ≤ x' ∨ y'' ≤ a i ∨ b i ≤ y') :
          0 ≤ rectVolFun (ordinalSumFun a b C) x' x'' y' y'' := by
        have hlt_c := activeCorners_card_lt_of_subcell hlt hdisj hx' hy' hx_m hy_m hout
          hc₀_mem hc₀_in
        exact ih _ (lt_of_lt_of_le hlt_c hcnt) x' x'' y' y'' le_rfl hx' hy'
      have h0_l (y' y'' : unitInterval) (hy' : y' ≤ y'')
          (hy_m : y' ∈ ({v₁, v₂, a i, b i} : Set unitInterval) ∧
            y'' ∈ ({v₁, v₂, a i, b i} : Set unitInterval)) :
          0 ≤ rectVolFun (ordinalSumFun a b C) u₁ x₁ y' y'' := by
        rcases hx01_o with h | h
        · dsimp only [rectVolFun]; rw [show x₁ = u₁ from h.symm]; linarith
        · exact h_sub u₁ x₁ y' y'' hx01 hy' ⟨by simp, hx1_m⟩ hy_m (Or.inl h)
      have h2_r (y' y'' : unitInterval) (hy' : y' ≤ y'')
          (hy_m : y' ∈ ({v₁, v₂, a i, b i} : Set unitInterval) ∧
            y'' ∈ ({v₁, v₂, a i, b i} : Set unitInterval)) :
          0 ≤ rectVolFun (ordinalSumFun a b C) x₂ u₂ y' y'' := by
        rcases hx23_o with h | h
        · dsimp only [rectVolFun]; rw [show x₂ = u₂ from h]; linarith
        · exact h_sub x₂ u₂ y' y'' hx23 hy' ⟨hx2_m, by simp⟩ hy_m (Or.inr (Or.inl h))
      have h10 : 0 ≤ rectVolFun (ordinalSumFun a b C) x₁ x₂ v₁ y₁ := by
        rcases hy01_o with h | h
        · dsimp only [rectVolFun]; rw [show y₁ = v₁ from h.symm]; linarith
        · exact h_sub x₁ x₂ v₁ y₁ hx12 hy01 ⟨hx1_m, hx2_m⟩ ⟨by simp, hy1_m⟩
            (Or.inr (Or.inr (Or.inl h)))
      have h12 : 0 ≤ rectVolFun (ordinalSumFun a b C) x₁ x₂ y₂ v₂ := by
        rcases hy23_o with h | h
        · dsimp only [rectVolFun]; rw [show y₂ = v₂ from h]; linarith
        · exact h_sub x₁ x₂ y₂ v₂ hx12 hy23 ⟨hx1_m, hx2_m⟩ ⟨hy2_m, by simp⟩
            (Or.inr (Or.inr (Or.inr h)))
      have h11 : 0 ≤ rectVolFun (ordinalSumFun a b C) x₁ x₂ y₁ y₂ := by
        rcases hx12_i with h | ⟨hx1_a, hx2_b⟩
        · dsimp only [rectVolFun]; rw [show x₁ = x₂ from h]; linarith
        rcases hy12_i with h | ⟨hy1_a, hy2_b⟩
        · dsimp only [rectVolFun]; rw [show y₁ = y₂ from h]; linarith
        dsimp only [rectVolFun]
        rw [ordinalSumFun_eq_of_mem_Icc hlt hdisj C (hx1_a.trans hx12) hx2_b
            (hy1_a.trans hy12) hy2_b,
          ordinalSumFun_eq_of_mem_Icc hlt hdisj C (hx1_a.trans hx12) hx2_b
            hy1_a (hy12.trans hy2_b),
          ordinalSumFun_eq_of_mem_Icc hlt hdisj C hx1_a (hx12.trans hx2_b)
            (hy1_a.trans hy12) hy2_b,
          ordinalSumFun_eq_of_mem_Icc hlt hdisj C hx1_a (hx12.trans hx2_b)
            hy1_a (hy12.trans hy2_b)]
        have hfac :
            ((a i : ℝ) + ((b i : ℝ) - a i) *
                (C i)
                  (Set.projIcc 0 1 zero_le_one (((x₂ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₂ : ℝ) - a i) / ((b i : ℝ) - a i)))) -
              ((a i : ℝ) + ((b i : ℝ) - a i) *
                (C i)
                  (Set.projIcc 0 1 zero_le_one (((x₂ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₁ : ℝ) - a i) / ((b i : ℝ) - a i)))) -
              ((a i : ℝ) + ((b i : ℝ) - a i) *
                (C i)
                  (Set.projIcc 0 1 zero_le_one (((x₁ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₂ : ℝ) - a i) / ((b i : ℝ) - a i)))) +
              ((a i : ℝ) + ((b i : ℝ) - a i) *
                (C i)
                  (Set.projIcc 0 1 zero_le_one (((x₁ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₁ : ℝ) - a i) / ((b i : ℝ) - a i)))) =
              ((b i : ℝ) - a i) *
                (C i).rectVol
                  (Set.projIcc 0 1 zero_le_one (((x₁ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((x₂ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₁ : ℝ) - a i) / ((b i : ℝ) - a i)))
                  (Set.projIcc 0 1 zero_le_one (((y₂ : ℝ) - a i) / ((b i : ℝ) - a i))) := by
          rw [Copula.rectVol_def]; ring
        rw [hfac]
        exact mul_nonneg (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le
          ((C i).rectVol_nonneg (monotone_blockProj (a i) (b i) (hlt i) hx12)
            (monotone_blockProj (a i) (b i) (hlt i) hy12))
      rw [rectVolFun_split_grid _ u₁ x₁ x₂ u₂ v₁ y₁ y₂ v₂]
      refine add_nonneg (add_nonneg ?_ (add_nonneg (add_nonneg h10 h11) h12)) ?_
      · exact add_nonneg (add_nonneg (h0_l v₁ y₁ hy01 ⟨by simp, hy1_m⟩)
          (h0_l y₁ y₂ hy12 ⟨hy1_m, hy2_m⟩)) (h0_l y₂ v₂ hy23 ⟨hy2_m, by simp⟩)
      · exact add_nonneg (add_nonneg (h2_r v₁ y₁ hy01 ⟨by simp, hy1_m⟩)
          (h2_r y₁ y₂ hy12 ⟨hy1_m, hy2_m⟩)) (h2_r y₂ v₂ hy23 ⟨hy2_m, by simp⟩)

/-- Every `ordinalSumFun` constructed from pairwise disjoint nonempty open subintervals `(a i, b i)`
of `unitInterval` and copulas `C i` satisfies `IsCopula`. -/
theorem isCopula_ordinalSumFun {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) : IsCopula (ordinalSumFun a b C) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · have hno : ¬ ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
        ((0 : unitInterval) : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := by
      rintro ⟨i, _, h0⟩
      rw [Icc.coe_zero] at h0; linarith [h0.1, unitInterval.nonneg (a i)]
    rw [ordinalSumFun_def, dite_eq_right hno]; simp [unitInterval.nonneg u]
  · have hno : ¬ ∃ i : I, ((0 : unitInterval) : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
        (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := by
      rintro ⟨i, h0, _⟩
      rw [Icc.coe_zero] at h0; linarith [h0.1, unitInterval.nonneg (a i)]
    rw [ordinalSumFun_def, dite_eq_right hno]; simp [unitInterval.nonneg v]
  · have hno : ¬ ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
        ((1 : unitInterval) : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := by
      rintro ⟨i, _, h1⟩
      rw [Icc.coe_one] at h1; linarith [h1.2, unitInterval.le_one (b i)]
    rw [ordinalSumFun_def, dite_eq_right hno]; simp [unitInterval.le_one u]
  · have hno : ¬ ∃ i : I, ((1 : unitInterval) : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
        (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := by
      rintro ⟨i, h1, _⟩
      rw [Icc.coe_one] at h1; linarith [h1.2, unitInterval.le_one (b i)]
    rw [ordinalSumFun_def, dite_eq_right hno]; simp [unitInterval.le_one v]
  · exact rectVolFun_ordinalSumFun_nonneg hlt hdisj C 4 u₁ u₂ v₁ v₂
      (activeCorners_card_le a b u₁ u₂ v₁ v₂) hu hv

/-- The **ordinal sum** `\eqref{eq:ordinal}` of a family of bivariate copulas `C` with respect to
pairwise disjoint nonempty open intervals `(a i, b i) ⊆ [0, 1]`. -/
def ordinalSum {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) : Copula :=
  Copula.ofIsCopula (ordinalSumFun a b C) (isCopula_ordinalSumFun a b hlt hdisj C)

/-- Definitional unfolding of `ordinalSum`. -/
theorem ordinalSum_def {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) :
    ordinalSum a b hlt hdisj C =
      Copula.ofIsCopula (ordinalSumFun a b C) (isCopula_ordinalSumFun a b hlt hdisj C) := (rfl)

/-- Pointwise evaluation of `ordinalSum`. -/
@[grind =] theorem ordinalSum_apply {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (u v : unitInterval) :
    ordinalSum a b hlt hdisj C u v = ordinalSumFun a b C u v := by
  rw [ordinalSum_def, Copula.ofIsCopula_apply]

/-- Evaluation of `ordinalSum` on an open diagonal square `(a i, b i) × (a i, b i)`. -/
theorem ordinalSum_apply_mem {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u v : unitInterval}
    (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)) (hv : (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)) :
    ordinalSum a b hlt hdisj C u v =
      (a i : ℝ) + ((b i : ℝ) - a i) *
        (C i)
          ⟨((u : ℝ) - a i) / ((b i : ℝ) - a i),
            div_nonneg (sub_nonneg.mpr hu.1.le)
              (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
            (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
              (sub_le_sub_right hu.2.le _)⟩
          ⟨((v : ℝ) - a i) / ((b i : ℝ) - a i),
            div_nonneg (sub_nonneg.mpr hv.1.le)
              (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
            (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
              (sub_le_sub_right hv.2.le _)⟩ := by
  rw [ordinalSum_apply, ordinalSumFun_eq_of_mem_Icc hlt hdisj C hu.1.le hu.2.le hv.1.le hv.2.le,
    blockProj_of_mem_Icc (hlt i) hu.1.le hu.2.le, blockProj_of_mem_Icc (hlt i) hv.1.le hv.2.le]

/-- Evaluation of `ordinalSum` on a closed diagonal square `[a i, b i] × [a i, b i]`. -/
theorem ordinalSum_apply_mem_Icc {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u v : unitInterval}
    (hu1 : a i ≤ u) (hu2 : u ≤ b i) (hv1 : a i ≤ v) (hv2 : v ≤ b i) :
    ordinalSum a b hlt hdisj C u v =
      (a i : ℝ) + ((b i : ℝ) - a i) *
        (C i)
          ⟨((u : ℝ) - a i) / ((b i : ℝ) - a i),
            div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu1))
              (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
            (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
              (sub_le_sub_right (Subtype.coe_le_coe.mpr hu2) _)⟩
          ⟨((v : ℝ) - a i) / ((b i : ℝ) - a i),
            div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv1))
              (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
            (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
              (sub_le_sub_right (Subtype.coe_le_coe.mpr hv2) _)⟩ := by
  rw [ordinalSum_apply, ordinalSumFun_eq_of_mem_Icc hlt hdisj C hu1 hu2 hv1 hv2,
    blockProj_of_mem_Icc (hlt i) hu1 hu2, blockProj_of_mem_Icc (hlt i) hv1 hv2]

/-- Off-block evaluation of `ordinalSum` when `(u, v)` belongs to no open block `(a i, b i)²`. -/
theorem ordinalSum_apply_of_not_exists {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {u v : unitInterval}
    (hno : ¬ ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)) :
    ordinalSum a b hlt hdisj C u v = min (u : ℝ) v := by
  rw [ordinalSum_apply, ordinalSumFun_def, dite_eq_right hno]

/-- Off-block evaluation of `ordinalSum` when `u ≤ a i` and `a i ≤ v`. -/
theorem ordinalSum_apply_of_le_of_ge {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {u v : unitInterval} (hu : u ≤ a i) (hv : a i ≤ v) :
    ordinalSum a b hlt hdisj C u v = min (u : ℝ) v :=
  ordinalSum_apply_of_not_exists a b hlt hdisj C
    (not_exists_mem_Ioo_of_sep (not_mem_Ioo_left_endpoint hlt hdisj i) hu hv)

/-- Off-block evaluation of `ordinalSum` when `a i ≤ u` and `v ≤ a i`. -/
theorem ordinalSum_apply_of_ge_of_le {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {u v : unitInterval} (hu : a i ≤ u) (hv : v ≤ a i) :
    ordinalSum a b hlt hdisj C u v = min (u : ℝ) v :=
  ordinalSum_apply_of_not_exists a b hlt hdisj C fun ⟨j, huj, hvj⟩ ↦
    not_exists_mem_Ioo_of_sep (not_mem_Ioo_left_endpoint hlt hdisj i) hv hu ⟨j, hvj, huj⟩

/-- Off-block evaluation of `ordinalSum` when `u ≤ b i` and `b i ≤ v`. -/
theorem ordinalSum_apply_of_le_right_of_ge_right {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {u v : unitInterval} (hu : u ≤ b i) (hv : b i ≤ v) :
    ordinalSum a b hlt hdisj C u v = min (u : ℝ) v :=
  ordinalSum_apply_of_not_exists a b hlt hdisj C
    (not_exists_mem_Ioo_of_sep (not_mem_Ioo_right_endpoint hlt hdisj i) hu hv)

/-- Off-block evaluation of `ordinalSum` when `b i ≤ u` and `v ≤ b i`. -/
theorem ordinalSum_apply_of_ge_right_of_le_right {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {u v : unitInterval} (hu : b i ≤ u) (hv : v ≤ b i) :
    ordinalSum a b hlt hdisj C u v = min (u : ℝ) v :=
  ordinalSum_apply_of_not_exists a b hlt hdisj C fun ⟨j, huj, hvj⟩ ↦
    not_exists_mem_Ioo_of_sep (not_mem_Ioo_right_endpoint hlt hdisj i) hv hu ⟨j, hvj, huj⟩

/-- Every ordinal sum fixes the diagonal left endpoint `(a i, a i)`. -/
@[simp] theorem ordinalSum_diag_left_endpoint {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) :
    ordinalSum a b hlt hdisj C (a i) (a i) = a i := by
  rw [ordinalSum_apply_of_le_of_ge a b hlt hdisj C i le_rfl le_rfl, min_self]

/-- Every ordinal sum fixes the diagonal right endpoint `(b i, b i)`. -/
@[simp] theorem ordinalSum_diag_right_endpoint {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) :
    ordinalSum a b hlt hdisj C (b i) (b i) = b i := by
  rw [ordinalSum_apply_of_le_right_of_ge_right a b hlt hdisj C i le_rfl le_rfl, min_self]

/-- Coordinate transposition distributes over `ordinalSum`. -/
@[simp] theorem swap_ordinalSum {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) :
    (ordinalSum a b hlt hdisj C).swap = ordinalSum a b hlt hdisj (fun i ↦ (C i).swap) := by
  ext u v
  rw [Copula.swap_apply]
  by_cases h : ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧ (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)
  · obtain ⟨i, hu, hv⟩ := h
    rw [ordinalSum_apply_mem a b hlt hdisj C hv hu,
      ordinalSum_apply_mem a b hlt hdisj (fun i ↦ (C i).swap) hu hv, Copula.swap_apply]
  · have h' : ¬ ∃ i : I, (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
        (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := fun ⟨i, hv, hu⟩ ↦ h ⟨i, hu, hv⟩
    rw [ordinalSum_apply_of_not_exists a b hlt hdisj C h',
      ordinalSum_apply_of_not_exists a b hlt hdisj (fun i ↦ (C i).swap) h, min_comm]

/-- Ordinal sums of symmetric copulas are symmetric. -/
theorem IsSymmetric.ordinalSum {I : Type*} {a b : I → unitInterval} {hlt : ∀ i, a i < b i}
    {hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j))}
    {C : I → Copula} (hC : ∀ i, (C i).IsSymmetric) :
    (ordinalSum a b hlt hdisj C).IsSymmetric := by
  rw [Copula.isSymmetric_iff_swap_eq, swap_ordinalSum]
  have hswap : (fun i ↦ (C i).swap) = C := funext fun i ↦ (hC i).swap_eq
  rw [hswap]

end OrdinalSumDef

/-! ### 3. Bridge to `ProbabilityTheory.Copula.ordinalSumTwo` -/

section OrdinalSumTwoBridge

/-- When `0 < (a : ℝ) < 1`, the binary ordinal sum `Copula.ordinalSumTwo a C₁ C₂` agrees with
`ordinalSum` on `Bool` indexing `{(0, a), (a, 1)}`. -/
theorem ordinalSum_bool_eq_ordinalSumTwo {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) (C₁ C₂ : Copula)
    (hlt : ∀ b : Bool, (bif b then a else 0) < (bif b then 1 else a))
    (hdisj : Pairwise fun i j : Bool ↦
      Disjoint
        (Set.Ioo ((bif i then a else 0 : unitInterval) : ℝ)
          ((bif i then 1 else a : unitInterval) : ℝ))
        (Set.Ioo ((bif j then a else 0 : unitInterval) : ℝ)
          ((bif j then 1 else a : unitInterval) : ℝ))) :
    ordinalSum (fun b : Bool ↦ bif b then a else 0) (fun b : Bool ↦ bif b then 1 else a)
      hlt hdisj (fun b : Bool ↦ bif b then C₂ else C₁) = Copula.ordinalSumTwo a C₁ C₂ := by
  ext u v
  rcases le_total u a with hua | hau <;> rcases le_total v a with hva | hav
  · rw [ordinalSum_apply_mem_Icc _ _ hlt hdisj _ (i := false)
        (unitInterval.nonneg' (t := u)) hua (unitInterval.nonneg' (t := v)) hva,
      Copula.ordinalSumTwo_apply_of_le a C₁ C₂ hua hva ha0]
    simp
  · rw [ordinalSum_apply_of_le_of_ge _ _ hlt hdisj _ true hua hav,
      Copula.ordinalSumTwo_apply_of_le_of_ge a C₁ C₂ hua hav]
  · rw [ordinalSum_apply_of_ge_of_le _ _ hlt hdisj _ true hau hva,
      Copula.ordinalSumTwo_apply_of_ge_of_le a C₁ C₂ hau hva]
  · rw [ordinalSum_apply_mem_Icc _ _ hlt hdisj _ (i := true)
        hau (unitInterval.le_one' (t := u)) hav (unitInterval.le_one' (t := v)),
      Copula.ordinalSumTwo_apply_of_ge a C₁ C₂ hau hav ha1]
    simp

/-- Replacing the lower block of `Copula.ordinalSumTwo` by `Copula.frechetUpper` yields `min u v`
on `[0, a]²`. -/
theorem ordinalSumTwo_frechetUpper_left_of_le (a : unitInterval) (C₂ : Copula) {u v : unitInterval}
    (hu : u ≤ a) (hv : v ≤ a) :
    Copula.ordinalSumTwo a Copula.frechetUpper C₂ u v = min (u : ℝ) v := by
  rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha0
  · have ha : a = 0 := Subtype.ext ha0.symm; subst ha
    have hu0 : u = 0 := le_antisymm hu (unitInterval.nonneg' (t := u))
    have hv0 : v = 0 := le_antisymm hv (unitInterval.nonneg' (t := v))
    subst hu0; subst hv0; simp
  · rw [Copula.ordinalSumTwo_apply_of_le a Copula.frechetUpper C₂ hu hv ha0,
      Copula.frechetUpper_apply]
    dsimp only
    rw [mul_min_of_nonneg _ _ ha0.le, mul_div_cancel₀ _ ha0.ne', mul_div_cancel₀ _ ha0.ne']

/-- Replacing the upper block of `Copula.ordinalSumTwo` by `Copula.frechetUpper` yields `min u v`
on `[b, 1]²`. -/
theorem ordinalSumTwo_frechetUpper_right_of_ge (b : unitInterval) (C₁ : Copula) {u v : unitInterval}
    (hu : b ≤ u) (hv : b ≤ v) :
    Copula.ordinalSumTwo b C₁ Copula.frechetUpper u v = min (u : ℝ) v := by
  rcases eq_or_lt_of_le (unitInterval.le_one b) with hb1 | hb1
  · have hb : b = 1 := Subtype.ext hb1; subst hb
    have hu1 : u = 1 := le_antisymm (unitInterval.le_one' (t := u)) hu
    have hv1 : v = 1 := le_antisymm (unitInterval.le_one' (t := v)) hv
    subst hu1; subst hv1; simp
  · have hpos : 0 < 1 - (b : ℝ) := sub_pos.mpr hb1
    rw [Copula.ordinalSumTwo_apply_of_ge b C₁ Copula.frechetUpper hu hv hb1,
      Copula.frechetUpper_apply]
    dsimp only
    rw [mul_min_of_nonneg _ _ hpos.le, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne',
      add_min, add_sub_cancel, add_sub_cancel]

/-- Replacing the lower block of `Copula.ordinalSumTwo a C₁ C₂` by `Copula.frechetUpper` gives
`min u v` on `[0, a]²` and agrees with `Copula.ordinalSumTwo a C₁ C₂` elsewhere. -/
theorem ordinalSumTwo_of_left_id (a : unitInterval) (C₁ C₂ : Copula) (u v : unitInterval) :
    Copula.ordinalSumTwo a Copula.frechetUpper C₂ u v =
      if u ≤ a ∧ v ≤ a then min (u : ℝ) v else Copula.ordinalSumTwo a C₁ C₂ u v := by
  split_ifs with h
  · exact ordinalSumTwo_frechetUpper_left_of_le a C₂ h.1 h.2
  · rcases le_total u a with hua | hau <;> rcases le_total v a with hva | hav
    · exact False.elim (h ⟨hua, hva⟩)
    · rw [Copula.ordinalSumTwo_apply_of_le_of_ge, Copula.ordinalSumTwo_apply_of_le_of_ge] <;>
        assumption
    · rw [Copula.ordinalSumTwo_apply_of_ge_of_le, Copula.ordinalSumTwo_apply_of_ge_of_le] <;>
        assumption
    · rcases eq_or_lt_of_le (unitInterval.le_one a) with ha1 | ha1
      · have ha : a = 1 := Subtype.ext ha1; subst ha
        have hu1 : u = 1 := le_antisymm (unitInterval.le_one' (t := u)) hau
        have hv1 : v = 1 := le_antisymm (unitInterval.le_one' (t := v)) hav
        subst hu1; subst hv1; simp
      · rw [Copula.ordinalSumTwo_apply_of_ge a Copula.frechetUpper C₂ hau hav ha1,
          Copula.ordinalSumTwo_apply_of_ge a C₁ C₂ hau hav ha1]

/-- Replacing the upper block of `Copula.ordinalSumTwo b C₁ C₂` by `Copula.frechetUpper` gives
`min u v` on `[b, 1]²` and agrees with `Copula.ordinalSumTwo b C₁ C₂` elsewhere. -/
theorem ordinalSumTwo_of_right_id (b : unitInterval) (C₁ C₂ : Copula) (u v : unitInterval) :
    Copula.ordinalSumTwo b C₁ Copula.frechetUpper u v =
      if b ≤ u ∧ b ≤ v then min (u : ℝ) v else Copula.ordinalSumTwo b C₁ C₂ u v := by
  split_ifs with h
  · exact ordinalSumTwo_frechetUpper_right_of_ge b C₁ h.1 h.2
  · rcases le_total b u with hbu | hub <;> rcases le_total b v with hbv | hvb
    · exact False.elim (h ⟨hbu, hbv⟩)
    · rw [Copula.ordinalSumTwo_apply_of_ge_of_le, Copula.ordinalSumTwo_apply_of_ge_of_le] <;>
        assumption
    · rw [Copula.ordinalSumTwo_apply_of_le_of_ge, Copula.ordinalSumTwo_apply_of_le_of_ge] <;>
        assumption
    · rcases eq_or_lt_of_le (unitInterval.nonneg b) with hb0 | hb0
      · have hb : b = 0 := Subtype.ext hb0.symm; subst hb
        have hu0 : u = 0 := le_antisymm hub (unitInterval.nonneg' (t := u))
        have hv0 : v = 0 := le_antisymm hvb (unitInterval.nonneg' (t := v))
        subst hu0; subst hv0; simp
      · rw [Copula.ordinalSumTwo_apply_of_le b C₁ Copula.frechetUpper hub hvb hb0,
          Copula.ordinalSumTwo_apply_of_le b C₁ C₂ hub hvb hb0]

end OrdinalSumTwoBridge

/-! ### 4. Proposition `\ref{prop:ordinal}`: Compatibility of `Ψ` with Ordinal Sums -/

section PsiOrdinalSum

private lemma firstPartial_ordinalSum_of_not_mem_Ioo {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {u : unitInterval} (hu : ∀ i : I, (u : ℝ) ∉ Set.Ioo (a i : ℝ) (b i))
    (t : ℝ) :
    (ordinalSum a b hlt hdisj C).firstPartial t (u : ℝ) =
      Copula.frechetUpper.firstPartial t (u : ℝ) := by
  have hcdf : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (u : ℝ)) =
      fun s : ℝ ↦ Copula.frechetUpper.cdf s (u : ℝ) := by
    ext s
    rw [Copula.cdf_def, Copula.cdf_def, Set.projIcc_val,
      ordinalSum_apply_of_not_exists a b hlt hdisj C (fun ⟨i, _, hui⟩ ↦ hu i hui),
      Copula.frechetUpper_apply]
  rw [Copula.firstPartial_apply, Copula.firstPartial_apply, hcdf]

private lemma firstPartial_ordinalSum_of_lt {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (a i : ℝ)) :
    (ordinalSum a b hlt hdisj C).firstPartial t (u : ℝ) = 1 := by
  have hev : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (u : ℝ)) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (unitInterval.le_one (a i))⟩
    rw [Copula.cdf_of_mem_Icc _ hs01 u.2]
    have hno : ¬ ∃ j : I, (⟨s, hs01⟩ : unitInterval).1 ∈ Set.Ioo (a j : ℝ) (b j) ∧
        (u : ℝ) ∈ Set.Ioo (a j : ℝ) (b j) := by
      rintro ⟨j, hsj, huj⟩
      have hji : j = i := eq_of_mem_Ioo_of_mem_Ioo hdisj huj hu
      subst hji; exact (hs.2.trans hsj.1).false
    rw [ordinalSum_apply_of_not_exists a b hlt hdisj C hno]
    exact min_eq_left (hs.2.trans hu.1).le
  rw [Copula.firstPartial_apply]
  exact ((hasDerivAt_id t).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_ordinalSum_of_gt {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    {t : ℝ} (ht : t ∈ Set.Ioo (b i : ℝ) 1) :
    (ordinalSum a b hlt hdisj C).firstPartial t (u : ℝ) = 0 := by
  have hev : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (u : ℝ)) =ᶠ[𝓝 t]
      fun _ ↦ (u : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(unitInterval.nonneg (b i)).trans hs.1.le, hs.2.le⟩
    rw [Copula.cdf_of_mem_Icc _ hs01 u.2]
    have hno : ¬ ∃ j : I, (⟨s, hs01⟩ : unitInterval).1 ∈ Set.Ioo (a j : ℝ) (b j) ∧
        (u : ℝ) ∈ Set.Ioo (a j : ℝ) (b j) := by
      rintro ⟨j, hsj, huj⟩
      have hji : j = i := eq_of_mem_Ioo_of_mem_Ioo hdisj huj hu
      subst hji; exact (hs.1.trans hsj.2).false
    rw [ordinalSum_apply_of_not_exists a b hlt hdisj C hno]
    exact min_eq_right (hu.2.trans hs.1).le
  rw [Copula.firstPartial_apply]
  exact ((hasDerivAt_const t (u : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_ordinalSum_of_le_of_gt {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {v : unitInterval} (hv : v ≤ a i) {t : ℝ}
    (ht : t ∈ Set.Ioo (a i : ℝ) 1) :
    (ordinalSum a b hlt hdisj C).firstPartial t (v : ℝ) = 0 := by
  have hev : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (v : ℝ)) =ᶠ[𝓝 t]
      fun _ ↦ (v : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(unitInterval.nonneg (a i)).trans hs.1.le, hs.2.le⟩
    rw [Copula.cdf_of_mem_Icc _ hs01 v.2,
      ordinalSum_apply_of_ge_of_le a b hlt hdisj C i (Subtype.coe_le_coe.mp hs.1.le) hv]
    exact min_eq_right ((Subtype.coe_le_coe.mpr hv).trans hs.1.le)
  rw [Copula.firstPartial_apply]
  exact ((hasDerivAt_const t (v : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_ordinalSum_of_ge_of_lt {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) (i : I) {v : unitInterval} (hv : b i ≤ v) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (b i : ℝ)) :
    (ordinalSum a b hlt hdisj C).firstPartial t (v : ℝ) = 1 := by
  have hev : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (v : ℝ)) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (unitInterval.le_one (b i))⟩
    rw [Copula.cdf_of_mem_Icc _ hs01 v.2,
      ordinalSum_apply_of_le_right_of_ge_right a b hlt hdisj C i (Subtype.coe_le_coe.mp hs.2.le) hv]
    exact min_eq_left (hs.2.le.trans (Subtype.coe_le_coe.mpr hv))
  rw [Copula.firstPartial_apply]
  exact ((hasDerivAt_id t).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_ordinalSum_mem_Ioo {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    {t : ℝ} (ht : t ∈ Set.Ioo (a i : ℝ) (b i)) :
    (ordinalSum a b hlt hdisj C).firstPartial t (u : ℝ) =
      (C i).firstPartial ((t - a i) / ((b i : ℝ) - a i))
        (((u : ℝ) - a i) / ((b i : ℝ) - a i)) := by
  let d : ℝ := (b i : ℝ) - a i
  have hd : 0 < d := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))
  let u' : ℝ := ((u : ℝ) - a i) / d
  have hu' : u' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.1.le) hd.le, (div_le_one hd).mpr (sub_le_sub_right hu.2.le _)⟩
  let g : ℝ → ℝ := fun x ↦ (C i).cdf x u'
  have hev : (fun s : ℝ ↦ (ordinalSum a b hlt hdisj C).cdf s (u : ℝ)) =ᶠ[𝓝 t]
      fun s ↦ (a i : ℝ) + d * g (d⁻¹ * s + -(a i : ℝ) / d) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(unitInterval.nonneg (a i)).trans hs.1.le, hs.2.le.trans (unitInterval.le_one (b i))⟩
    have hs' : (s - a i) / d ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs.1.le) hd.le, (div_le_one hd).mpr (sub_le_sub_right hs.2.le _)⟩
    rw [Copula.cdf_of_mem_Icc _ hs01 u.2,
      ordinalSum_apply_mem a b hlt hdisj C
        (⟨hs.1, hs.2⟩ : ((⟨s, hs01⟩ : unitInterval) : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)) hu]
    dsimp only [g]
    have hcdf_eq : (C i)
        ⟨(s - (a i : ℝ)) / ((b i : ℝ) - a i),
          div_nonneg (sub_nonneg.mpr hs.1.le) (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
          (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
            (sub_le_sub_right hs.2.le _)⟩
        ⟨((u : ℝ) - a i) / ((b i : ℝ) - a i),
          div_nonneg (sub_nonneg.mpr hu.1.le) (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))).le,
          (div_le_one (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i)))).mpr
            (sub_le_sub_right hu.2.le _)⟩ = (C i).cdf (d⁻¹ * s + -(a i : ℝ) / d) u' := by
      have harg : d⁻¹ * s + -(a i : ℝ) / d = (s - a i) / d := by ring
      rw [harg, Copula.cdf_of_mem_Icc (C i) hs' hu']
    rw [hcdf_eq]
  rw [Copula.firstPartial_apply, Copula.firstPartial_apply, hev.deriv_eq]
  change deriv (fun s : ℝ ↦ (a i : ℝ) + d * g (d⁻¹ * s + -(a i : ℝ) / d)) t =
    deriv g ((t - a i) / d)
  rw [deriv_const_add, deriv_const_mul_field]
  let h : ℝ → ℝ := fun x ↦ g (x + -(a i : ℝ) / d)
  have hmul : deriv (fun s : ℝ ↦ g (d⁻¹ * s + -(a i : ℝ) / d)) t = d⁻¹ * deriv h (d⁻¹ * t) := by
    simpa [h, smul_eq_mul] using deriv_comp_mul_left d⁻¹ h t
  rw [hmul, show deriv h (d⁻¹ * t) = deriv g (d⁻¹ * t + -(a i : ℝ) / d) from
    deriv_comp_add_const g (-(a i : ℝ) / d) (d⁻¹ * t)]
  have harg : d⁻¹ * t + -(a i : ℝ) / d = (t - a i) / d := by ring
  rw [harg, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

private lemma psi_ordinalSum_of_mem_of_le {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u v : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    (hv : v ≤ a i) :
    (ordinalSum a b hlt hdisj C).psi u v = min (u : ℝ) v := by
  let O := ordinalSum a b hlt hdisj C
  rw [Copula.psi_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (O.intervalIntegrable_firstPartial_mul O 0 (a i : ℝ) u v)
    (O.intervalIntegrable_firstPartial_mul O (a i : ℝ) 1 u v)]
  have h1 : (∫ t in (0 : ℝ)..(a i : ℝ), O.firstPartial t u * O.firstPartial t v) =
      ∫ t in (0 : ℝ)..(a i : ℝ), O.firstPartial t v := by
    rw [intervalIntegral.integral_of_le (unitInterval.nonneg (a i)),
      intervalIntegral.integral_of_le (unitInterval.nonneg (a i))]
    refine integral_congr_ae ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
    dsimp only; rw [firstPartial_ordinalSum_of_lt a b hlt hdisj C hu ht, one_mul]
  have h2 : (∫ t in (a i : ℝ)..1, O.firstPartial t u * O.firstPartial t v) = 0 := by
    rw [intervalIntegral.integral_of_le (unitInterval.le_one (a i))]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (a i : ℝ) 1),
        O.firstPartial t u * O.firstPartial t v = 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
      rw [firstPartial_ordinalSum_of_le_of_gt a b hlt hdisj C i hv ht, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [h1, h2, add_zero, O.intervalIntegral_firstPartial_eq_sub 0 (a i : ℝ) v,
    O.cdf_of_nonpos_left le_rfl v, sub_zero, O.cdf_coe,
    ordinalSum_apply_of_ge_of_le a b hlt hdisj C i le_rfl hv,
    min_eq_right (Subtype.coe_le_coe.mpr hv),
    min_eq_right ((Subtype.coe_le_coe.mpr hv).trans hu.1.le)]

private lemma psi_ordinalSum_of_mem_of_ge {I : Type*} (a b : I → unitInterval)
    (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) {i : I} {u v : unitInterval} (hu : (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i))
    (hv : b i ≤ v) :
    (ordinalSum a b hlt hdisj C).psi u v = min (u : ℝ) v := by
  let O := ordinalSum a b hlt hdisj C
  rw [Copula.psi_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (O.intervalIntegrable_firstPartial_mul O 0 (b i : ℝ) u v)
    (O.intervalIntegrable_firstPartial_mul O (b i : ℝ) 1 u v)]
  have h1 : (∫ t in (0 : ℝ)..(b i : ℝ), O.firstPartial t u * O.firstPartial t v) =
      ∫ t in (0 : ℝ)..(b i : ℝ), O.firstPartial t u := by
    rw [intervalIntegral.integral_of_le (unitInterval.nonneg (b i)),
      intervalIntegral.integral_of_le (unitInterval.nonneg (b i))]
    refine integral_congr_ae ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
    dsimp only; rw [firstPartial_ordinalSum_of_ge_of_lt a b hlt hdisj C i hv ht, mul_one]
  have h2 : (∫ t in (b i : ℝ)..1, O.firstPartial t u * O.firstPartial t v) = 0 := by
    rw [intervalIntegral.integral_of_le (unitInterval.le_one (b i))]
    have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (b i : ℝ) 1),
        O.firstPartial t u * O.firstPartial t v = 0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
      rw [firstPartial_ordinalSum_of_gt a b hlt hdisj C hu ht, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [h1, h2, add_zero, O.intervalIntegral_firstPartial_eq_sub 0 (b i : ℝ) u,
    O.cdf_of_nonpos_left le_rfl u, sub_zero, O.cdf_coe,
    ordinalSum_apply_of_ge_right_of_le_right a b hlt hdisj C i le_rfl hu.2.le,
    min_eq_right hu.2.le, min_eq_left (hu.2.le.trans (Subtype.coe_le_coe.mpr hv))]

/-- **Proposition `\ref{prop:ordinal}`**: the transformation `Ψ(C) = C^⊤ * C` commutes with
general ordinal sums: `Ψ(ordinalSum a b C) = ordinalSum a b (fun i ↦ Ψ(C i))`. -/
theorem psi_ordinalSum {I : Type*} (a b : I → unitInterval) (hlt : ∀ i, a i < b i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i : ℝ) (b i)) (Set.Ioo (a j : ℝ) (b j)))
    (C : I → Copula) :
    (ordinalSum a b hlt hdisj C).psi = ordinalSum a b hlt hdisj (fun i ↦ (C i).psi) := by
  let O := ordinalSum a b hlt hdisj C
  ext u v
  by_cases hu : ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)
  · obtain ⟨i, hui⟩ := hu
    rcases le_or_gt v (a i) with hva | hva
    · rw [psi_ordinalSum_of_mem_of_le a b hlt hdisj C hui hva,
        ordinalSum_apply_of_ge_of_le a b hlt hdisj (fun j ↦ (C j).psi) i hui.1.le hva]
    · rcases le_or_gt (b i) v with hvb | hvb
      · rw [psi_ordinalSum_of_mem_of_ge a b hlt hdisj C hui hvb,
          ordinalSum_apply_of_le_right_of_ge_right a b hlt hdisj (fun j ↦ (C j).psi) i
            hui.2.le hvb]
      · have hvi : (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := ⟨hva, hvb⟩
        rw [ordinalSum_apply_mem a b hlt hdisj (fun j ↦ (C j).psi) hui hvi]
        change O.psi u v = _
        rw [Copula.psi_apply, ← intervalIntegral.integral_add_adjacent_intervals
            (O.intervalIntegrable_firstPartial_mul O 0 (a i : ℝ) u v)
            (O.intervalIntegrable_firstPartial_mul O (a i : ℝ) 1 u v),
          ← intervalIntegral.integral_add_adjacent_intervals
            (O.intervalIntegrable_firstPartial_mul O (a i : ℝ) (b i : ℝ) u v)
            (O.intervalIntegrable_firstPartial_mul O (b i : ℝ) 1 u v)]
        have hI1 : (∫ t in (0 : ℝ)..(a i : ℝ), O.firstPartial t u * O.firstPartial t v) =
            (a i : ℝ) := by
          rw [intervalIntegral.integral_of_le (unitInterval.nonneg (a i))]
          have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (a i : ℝ)),
              O.firstPartial t u * O.firstPartial t v = 1 := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
            rw [firstPartial_ordinalSum_of_lt a b hlt hdisj C hui ht,
              firstPartial_ordinalSum_of_lt a b hlt hdisj C hvi ht, mul_one]
          rw [integral_congr_ae hae, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (unitInterval.nonneg (a i)), smul_eq_mul, mul_one]
        have hI3 : (∫ t in (b i : ℝ)..1, O.firstPartial t u * O.firstPartial t v) = 0 := by
          rw [intervalIntegral.integral_of_le (unitInterval.le_one (b i))]
          have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (b i : ℝ) 1),
              O.firstPartial t u * O.firstPartial t v = 0 := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
            rw [firstPartial_ordinalSum_of_gt a b hlt hdisj C hui ht, zero_mul]
          rw [integral_congr_ae hae, integral_zero]
        let d : ℝ := (b i : ℝ) - a i
        have hd : 0 < d := sub_pos.mpr (Subtype.coe_lt_coe.mpr (hlt i))
        let u' : unitInterval :=
          ⟨((u : ℝ) - a i) / d, div_nonneg (sub_nonneg.mpr hui.1.le) hd.le,
            (div_le_one hd).mpr (sub_le_sub_right hui.2.le _)⟩
        let v' : unitInterval :=
          ⟨((v : ℝ) - a i) / d, div_nonneg (sub_nonneg.mpr hvi.1.le) hd.le,
            (div_le_one hd).mpr (sub_le_sub_right hvi.2.le _)⟩
        have hI2 : (∫ t in (a i : ℝ)..(b i : ℝ), O.firstPartial t u * O.firstPartial t v) =
            d * (C i).psi u' v' := by
          have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (a i : ℝ) (b i : ℝ)),
              O.firstPartial t u * O.firstPartial t v =
                (C i).firstPartial ((t - a i) / d) (u' : ℝ) *
                  (C i).firstPartial ((t - a i) / d) (v' : ℝ) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ ?_)
            rw [firstPartial_ordinalSum_mem_Ioo a b hlt hdisj C hui ht,
              firstPartial_ordinalSum_mem_Ioo a b hlt hdisj C hvi ht]
          rw [intervalIntegral.integral_of_le (hlt i).le, integral_congr_ae hae,
            ← intervalIntegral.integral_of_le (hlt i).le]
          let f : ℝ → ℝ := fun s ↦ (C i).firstPartial s (u' : ℝ) * (C i).firstPartial s (v' : ℝ)
          change (∫ t in (a i : ℝ)..(b i : ℝ), f ((t - a i) / d)) = d * (C i).psi u' v'
          rw [intervalIntegral.integral_comp_sub_right (fun x ↦ f (x / d)) (a i : ℝ),
            sub_self, intervalIntegral.integral_comp_div f hd.ne', zero_div,
            div_self hd.ne', smul_eq_mul, (C i).psi_apply u' v']
        rw [hI1, hI2, hI3, add_zero]
  · push Not at hu
    by_cases hv : ∃ i : I, (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i)
    · obtain ⟨i, hvi⟩ := hv
      rw [Copula.isSymmetric_iff.mp (Copula.isSymmetric_psi O) u v]
      rcases le_or_gt u (a i) with hua | hua
      · rw [psi_ordinalSum_of_mem_of_le a b hlt hdisj C hvi hua,
          ordinalSum_apply_of_le_of_ge a b hlt hdisj (fun j ↦ (C j).psi) i hua hvi.1.le,
          min_comm]
      · have hbu : b i ≤ u := by
          by_contra hnot; push Not at hnot; exact hu i ⟨hua, hnot⟩
        rw [psi_ordinalSum_of_mem_of_ge a b hlt hdisj C hvi hbu,
          ordinalSum_apply_of_ge_right_of_le_right a b hlt hdisj (fun j ↦ (C j).psi) i
            hbu (Subtype.coe_le_coe.mp hvi.2.le), min_comm]
    · push Not at hv
      have hno : ¬ ∃ i : I, (u : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) ∧
          (v : ℝ) ∈ Set.Ioo (a i : ℝ) (b i) := fun ⟨i, hui, _⟩ ↦ hu i hui
      rw [ordinalSum_apply_of_not_exists a b hlt hdisj (fun j ↦ (C j).psi) hno]
      change O.psi u v = _
      rw [Copula.psi_apply]
      have heq : (fun t : ℝ ↦ O.firstPartial t u * O.firstPartial t v) =
          fun t : ℝ ↦ Copula.frechetUpper.firstPartial t u *
            Copula.frechetUpper.firstPartial t v := by
        ext t
        rw [firstPartial_ordinalSum_of_not_mem_Ioo a b hlt hdisj C hu t,
          firstPartial_ordinalSum_of_not_mem_Ioo a b hlt hdisj C hv t]
      rw [heq, ← Copula.psi_apply, Copula.psi_frechetUpper, Copula.frechetUpper_apply]

/-- Compatibility of `Ψ` with binary ordinal sums (`Copula.ordinalSumTwo`). -/
@[simp] theorem psi_ordinalSumTwo (a : unitInterval) (C₁ C₂ : Copula) :
    (Copula.ordinalSumTwo a C₁ C₂).psi = Copula.ordinalSumTwo a C₁.psi C₂.psi := by
  rcases eq_or_lt_of_le (unitInterval.nonneg a) with ha0 | ha0
  · have ha : a = 0 := Subtype.ext ha0.symm; subst ha; simp
  rcases eq_or_lt_of_le (unitInterval.le_one a) with ha1 | ha1
  · have ha : a = 1 := Subtype.ext ha1; subst ha; simp
  have hlt : ∀ b : Bool, (bif b then a else 0) < (bif b then 1 else a) := by
    intro b; cases b
    · exact Subtype.coe_lt_coe.mp ha0
    · exact Subtype.coe_lt_coe.mp ha1
  have hdisj : Pairwise fun i j : Bool ↦
      Disjoint
        (Set.Ioo ((bif i then a else 0 : unitInterval) : ℝ)
          ((bif i then 1 else a : unitInterval) : ℝ))
        (Set.Ioo ((bif j then a else 0 : unitInterval) : ℝ)
          ((bif j then 1 else a : unitInterval) : ℝ)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx hy ↦ (hx.2.trans hy.1).false
    · exact Set.disjoint_left.mpr fun _ hx hy ↦ (hy.2.trans hx.1).false
    · exact (hij rfl).elim
  have hfun : (fun b : Bool ↦ (bif b then C₂ else C₁).psi) =
      fun b : Bool ↦ bif b then C₂.psi else C₁.psi := by ext b; cases b <;> rfl
  rw [← ordinalSum_bool_eq_ordinalSumTwo ha0 ha1 C₁ C₂ hlt hdisj,
    psi_ordinalSum _ _ hlt hdisj (fun b : Bool ↦ bif b then C₂ else C₁), hfun,
    ordinalSum_bool_eq_ordinalSumTwo ha0 ha1 C₁.psi C₂.psi hlt hdisj]

end PsiOrdinalSum

end Papers.arxiv_2610_13846
