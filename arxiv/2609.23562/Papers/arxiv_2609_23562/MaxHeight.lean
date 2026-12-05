module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenlu Wang, "Refined sum formulas for
   finite multiple zeta values of level two", arXiv:2609.23562,
   https://arxiv.org/abs/2609.23562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23562.Defs
public import PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo
public import PaperLib.RingTheory.MvPowerSeries.ExpLog

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_23562.OhnoZagier
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Maximal-Height Generating Series and Two-Block Insertion Formulas

This module proves the maximal-height generating series formula, its explicit bivariate formal
logarithm expansion, the minimal-excess maximal-height evaluations $M(2r + 1, r)$ and
$M(2r + 2, r)$, the two-block $\{2\}$-insertion identity, the single-$1$ insertion sum, and the
vanishing of pure repeated-$2$ level-two finite multiple zeta values from Zhenlu Wang's
*"Refined sum formulas for finite multiple zeta values of level two"* (`arXiv:2609.23562`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `maxHeightSeriesPrime`, `maxHeightSeriesPrime_eq_prod`,
  `maxHeightSeriesPrime_mul_prod_eq_gamma_delta`, `maxHeightSeriesPrime_eq_prod_gamma_delta`,
  `maxHeightSeries_eq_formalExp`, `formalLog_maxHeightSeries`,
  `map_maxHeightPolyTerm_eq_sub_pow_sub_pow`: primewise product factorization and exponential
  generating series formula for maximal-height sums $M(k, r)$.
- `coeff_formalLog_maxHeightSeries`: explicit binomial-coefficient expansion of $\log G(x, y)$.
- `maxHeightSum_two_mul_add_one_eq_sum`, `maxHeightSum_two_mul_add_one`,
  `maxHeightSum_two_mul_add_two`: minimal-excess maximal-height formulas.
- `blockSquareProdPrime`, `blockSquareProdSeries`, `blockSquareProdSeries_eq_one`,
  `blockInsertionSeriesPrime`, `blockInsertionSeriesPrime_eq_sum_prod_erase`,
  `blockInsertionSeriesPrime_eq_blockSquareProdPrime_mul`,
  `sum_antidiagonal_replicate_two_insert`, `sum_range_replicate_two_insert`: generating-series
  identities and two-block $\{2\}$-insertion formula.
- `sum_replicate_two_one_replicate_two`, `mul_finiteMultipleZetaLevelTwo_replicate_two`,
  `finiteMultipleZetaLevelTwoList_replicate_two`, `finiteMultipleZetaLevelTwo_const_two`:
  single-$1$ insertion sum, Newton recurrence, and vanishing of
  $\zeta_{\mathcal{A}}^{(2)}(\{2\}^q)$.

## Source correspondence

Corresponds to `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`),
Subsection 3.4: Corollary 3.5, formal logarithm, minimal-excess sums
(`\label{eq:Mminimal1}` and $M(2r + 2, r)$), Proposition 3.6, single-$1$ sum, and Remark 3.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23562

open MultipleZeta MvPowerSeries

/-! ### 1. Maximal-Height Primewise Product and Exponential Generating Series -/

section MaxHeightSeries

noncomputable section

private def pIntegralSubring (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb hd := (hp.out.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by simpa using hp.out.not_dvd_one
  add_mem' {a b} ha hb hd := (hp.out.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by simpa using hp.out.not_dvd_one
  neg_mem' {a} ha := by simpa using ha

private lemma den_cast_zmod_ne_zero {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : (q.den : ZMod p) ≠ 0 :=
  fun h ↦ hq ((ZMod.natCast_eq_zero_iff q.den p).mp h)

private def pIntegralToZModHom (p : ℕ) [Fact p.Prime] : pIntegralSubring p →+* ZMod p where
  toFun x := (x.1 : ZMod p)
  map_one' := by simp
  map_mul' x y := Rat.cast_mul_of_ne_zero (den_cast_zmod_ne_zero x.2) (den_cast_zmod_ne_zero y.2)
  map_zero' := by simp
  map_add' x y := Rat.cast_add_of_ne_zero (den_cast_zmod_ne_zero x.2) (den_cast_zmod_ne_zero y.2)

private lemma not_dvd_of_pos_of_lt {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) : ¬ p ∣ m :=
  fun h ↦ absurd (Nat.le_of_dvd hm0 h) (not_le_of_gt hmp)

private lemma inv_natCast_mem_pIntegral {p m : ℕ} [hp : Fact p.Prime] (hm : ¬ p ∣ m) :
    (m : ℚ)⁻¹ ∈ pIntegralSubring p := by
  rcases eq_or_ne m 0 with rfl | hm0
  · change ¬ p ∣ ((0 : ℚ)⁻¹).den; simpa using hp.out.not_dvd_one
  · change ¬ p ∣ ((m : ℚ)⁻¹).den; simpa [hm0] using hm

private lemma ratCast_inv_natCast_zmod {p m : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) :
    (((m : ℚ)⁻¹ : ℚ) : ZMod p) = (m : ZMod p)⁻¹ := by
  have hmP : (((m : ℚ).num : ℤ) : ZMod p) ≠ 0 := by
    simpa using fun h : (m : ZMod p) = 0 ↦ hm ((ZMod.natCast_eq_zero_iff m p).mp h)
  exact (Rat.cast_inv_of_ne_zero hmP).trans (congrArg Inv.inv (Rat.cast_natCast m))

private lemma intCast_mem_pIntegral {p : ℕ} [hp : Fact p.Prime] (z : ℤ) :
    (z : ℚ) ∈ pIntegralSubring p := by
  change ¬ p ∣ (z : ℚ).den; simpa using hp.out.not_dvd_one

/-- Primewise maximal-height series $G_p(x, y) \in (\mathbb{Z}/p\mathbb{Z})[[x, y]]$. -/
def maxHeightSeriesPrime (p : ℕ) [Fact p.Prime] : MvPowerSeries (Fin 2) (ZMod p) :=
  fun d ↦ heightSumPrime p (d 0 + 2 * d 1) (d 1) (d 1)

@[simp] theorem coeff_maxHeightSeriesPrime (p : ℕ) [Fact p.Prime] (d : Fin 2 →₀ ℕ) :
    coeff d (maxHeightSeriesPrime p) = heightSumPrime p (d 0 + 2 * d 1) (d 1) (d 1) := (rfl)

@[simp] theorem constantCoeff_maxHeightSeriesPrime (p : ℕ) [Fact p.Prime] :
    constantCoeff (maxHeightSeriesPrime p) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maxHeightSeriesPrime]
  simp [heightSumPrime_def, heightIndexSet_zero_eq_singleton]

/-- Each coefficient of `maxHeightSeries` is represented primewise by `maxHeightSeriesPrime`. -/
theorem coeff_maxHeightSeries_eq_mkKanekoZagier (d : Fin 2 →₀ ℕ) :
    coeff d maxHeightSeries =
      mkKanekoZagier
        (fun p ↦ let : Fact p.1.Prime := ⟨p.2⟩; coeff d (maxHeightSeriesPrime p.1)) := by
  rw [coeff_maxHeightSeries, maxHeightSum_def, ← mkKanekoZagier_heightSumPrime]; rfl

private def maxHeightSeriesField (K : Type*) [Field K] (N : ℕ) : MvPowerSeries (Fin 2) K :=
  fun d ↦ ∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1), truncatedMultipleHarmonicSum K N v

private def mhGeom (K : Type*) [Field K] (m : ℕ) : MvPowerSeries (Fin 2) K :=
  fun d ↦ if d 1 = 0 then ((m : K) ^ d 0)⁻¹ else 0

private def mhFactor (K : Type*) [Field K] (m : ℕ) : MvPowerSeries (Fin 2) K :=
  1 + C ((m : K) ^ 2)⁻¹ * X 1 * mhGeom K m

private lemma mhGeom_mul_one_sub (K : Type*) [Field K] (m : ℕ) :
    mhGeom K m * (1 - C (m : K)⁻¹ * X 0) = 1 := by
  ext d
  have hX0 : (X 0 : MvPowerSeries (Fin 2) K) = monomial (Finsupp.single 0 1) 1 := rfl
  have hmul : mhGeom K m * (1 - C (m : K)⁻¹ * X 0) =
      mhGeom K m - C (m : K)⁻¹ * (monomial (Finsupp.single 0 1) 1 * mhGeom K m) := by
    rw [← hX0]; ring
  rw [hmul, map_sub, coeff_C_mul, coeff_monomial_mul, one_mul, coeff_one]
  set d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
  change (if d 1 = 0 then ((m : K) ^ d 0)⁻¹ else 0) -
      (m : K)⁻¹ * (if Finsupp.single (0 : Fin 2) 1 ≤ d then
        if d' 1 = 0 then ((m : K) ^ d' 0)⁻¹ else 0 else 0) = if d = 0 then 1 else 0
  have hd' : d' 1 = d 1 ∧ d' 0 = d 0 - 1 := ⟨by simp [d'], by simp [d']⟩
  simp only [hd'.1, hd'.2, Finsupp.single_le_iff]
  by_cases h1 : d 1 = 0
  · by_cases h0 : d 0 = 0
    · simp [show d = 0 by ext i; fin_cases i <;> simp [h0, h1]]
    · have hge1 : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
      simp only [h1, ↓reduceIte, hge1, ite_eq_right (show d ≠ 0 from fun h ↦ h0 (by simp [h]))]
      rw [show (m : K) ^ d 0 = (m : K) ^ (d 0 - 1) * (m : K) by
        rw [← pow_succ, Nat.sub_add_cancel hge1], mul_inv, mul_comm, sub_self]
  · simp [h1, show d ≠ 0 from fun h ↦ h1 (by simp [h])]

private lemma mhFactor_mul_one_sub (K : Type*) [Field K] (m : ℕ) :
    mhFactor K m * (1 - C (m : K)⁻¹ * X 0) =
      1 - C (m : K)⁻¹ * X 0 + C ((m : K) ^ 2)⁻¹ * X 1 := by
  calc mhFactor K m * (1 - C (m : K)⁻¹ * X 0)
      = (1 - C (m : K)⁻¹ * X 0) +
          C ((m : K) ^ 2)⁻¹ * X 1 * (mhGeom K m * (1 - C (m : K)⁻¹ * X 0)) := by
        dsimp [mhFactor]; ring
    _ = _ := by rw [mhGeom_mul_one_sub, mul_one]

private lemma coeff_mul_mhGeom {K : Type*} [Field K] (g : MvPowerSeries (Fin 2) K) (m : ℕ)
    (d : Fin 2 →₀ ℕ) :
    coeff d (g * mhGeom K m) =
      ∑ a ∈ Finset.range (d 0 + 1), coeff (d - Finsupp.single 0 a) g * ((m : K) ^ a)⁻¹ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  change (∑ p ∈ Finset.antidiagonal d,
      coeff p.1 g * (if p.2 1 = 0 then ((m : K) ^ p.2 0)⁻¹ else 0)) = _
  rw [← Finset.sum_filter_of_ne (p := fun x ↦ x.2 1 = 0)
    (fun x _ h0 ↦ by by_contra h1; exact h0 (by simp [h1]))]
  symm
  refine Finset.sum_bij (fun a _ ↦ (d - Finsupp.single 0 a, Finsupp.single 0 a)) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : a ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, by simp⟩
    ext i; (fin_cases i <;> simp); omega
  · intro a₁ _ a₂ _ h; simpa using DFunLike.congr_fun (congrArg Prod.snd h) 0
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hanti, hp2_1⟩
    rw [Finset.mem_antidiagonal] at hanti
    have hle : p.2 0 ≤ d 0 := by
      have := DFunLike.congr_fun hanti 0; simp only [Finsupp.add_apply] at this; omega
    refine ⟨p.2 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Prod.ext ?_ ?_⟩
    · ext i; have hi := DFunLike.congr_fun hanti i; rw [Finsupp.add_apply] at hi
      fin_cases i <;> simp at hi ⊢ <;> omega
    · ext i; fin_cases i <;> simp [hp2_1]
  · intro a _
    change _ = coeff (d - Finsupp.single 0 a) g *
      (if (Finsupp.single (0 : Fin 2) a) 1 = 0 then
        ((m : K) ^ (Finsupp.single (0 : Fin 2) a) 0)⁻¹ else 0); simp

private lemma sum_maxHeight_filter_last {K : Type*} [Field K] {N r k j : ℕ}
    (hj : 2 ≤ j) (hjk : j ≤ k) :
    (∑ v ∈ (heightIndexSet k (r + 1) (r + 1)).filter (fun v ↦ v (Fin.last r) = j),
        truncatedMultipleHarmonicSum K N (Fin.init v) * (((N + 1 : K) ^ v (Fin.last r))⁻¹)) =
      (∑ w ∈ heightIndexSet (k - j) r r, truncatedMultipleHarmonicSum K N w) *
        (((N + 1 : K) ^ j)⁻¹) := by
  have hsnoc : ∀ {v : Fin (r + 1) → ℕ}, v (Fin.last r) = j → Fin.snoc (Fin.init v) j = v :=
    fun hlast ↦ by ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.init, hlast]
  rw [Finset.sum_mul]; symm
  refine Finset.sum_bij (fun w _ ↦ Fin.snoc w j) ?_ ?_ ?_ (fun _ _ ↦ by simp)
  · intro w hw
    rcases mem_heightIndexSet_iff.mp hw with ⟨hge, hsum, hht⟩
    rw [indexHeight_eq_depth_iff] at hht
    rw [Finset.mem_filter, mem_heightIndexSet_iff, indexHeight_eq_depth_iff]
    refine ⟨⟨fun i ↦ Fin.lastCases (by simpa using le_trans (by decide : 1 ≤ 2) hj)
        (fun i₀ ↦ by simpa using hge i₀) i, ?_,
      fun i ↦ Fin.lastCases (by simpa using hj) (fun i₀ ↦ by simpa using hht i₀) i⟩, by simp⟩
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; omega
  · intro w₁ _ w₂ _ heq; ext i; simpa using congrFun heq i.castSucc
  · intro v hv
    rw [Finset.mem_filter, mem_heightIndexSet_iff, indexHeight_eq_depth_iff] at hv
    rcases hv with ⟨⟨hge, hsum, hht⟩, hlast⟩
    refine ⟨Fin.init v, (mem_heightIndexSet_iff.trans (and_congr_right fun _ ↦
      and_congr_right fun _ ↦ indexHeight_eq_depth_iff)).mpr
      ⟨fun i ↦ hge i.castSucc, ?_, fun i ↦ hht i.castSucc⟩, hsnoc hlast⟩
    rw [Fin.sum_univ_castSucc, hlast] at hsum; simp only [Fin.init]; omega

private lemma maxHeightSeriesField_zero (K : Type*) [Field K] : maxHeightSeriesField K 0 = 1 := by
  ext d
  change (∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
      truncatedMultipleHarmonicSum K 0 v) = coeff d 1
  rw [MvPowerSeries.coeff_one]
  by_cases hd1 : d 1 = 0
  · by_cases hd0 : d 0 = 0
    · rw [ite_eq_left (by ext i; fin_cases i <;> simp [hd0, hd1]), hd0, hd1]
      simp [heightIndexSet_zero_eq_singleton]
    · rw [ite_eq_right (fun h ↦ hd0 (by simp [h])), hd1, mul_zero, add_zero,
        heightIndexSet_zero_eq_empty_of_ne hd0, Finset.sum_empty]
  · rw [ite_eq_right (fun h ↦ hd1 (by simp [h]))]
    exact Finset.sum_eq_zero fun v _ ↦ truncatedMultipleHarmonicSum_zero_of_pos K (by omega) v

private lemma maxHeightSeriesField_succ (K : Type*) [Field K] (N : ℕ) :
    maxHeightSeriesField K (N + 1) = maxHeightSeriesField K N * mhFactor K (N + 1) := by
  ext d
  have hmul : maxHeightSeriesField K N * mhFactor K (N + 1) =
      maxHeightSeriesField K N + C (((N + 1 : ℕ) : K) ^ 2)⁻¹ *
        ((monomial (Finsupp.single 1 1) 1 * maxHeightSeriesField K N) * mhGeom K (N + 1)) := by
    have hX1 : (X 1 : MvPowerSeries (Fin 2) K) = monomial (Finsupp.single 1 1) 1 := rfl
    dsimp only [mhFactor]; rw [hX1]; ring
  rw [hmul, map_add, coeff_C_mul, coeff_mul_mhGeom]
  have hmon : ∀ a : ℕ, coeff (d - Finsupp.single 0 a)
      (monomial (Finsupp.single 1 1) 1 * maxHeightSeriesField K N) =
      if 1 ≤ d 1 then coeff (d - Finsupp.single 0 a - Finsupp.single 1 1)
        (maxHeightSeriesField K N) else 0 := fun a ↦ by
    rw [coeff_monomial_mul, one_mul]
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ d - Finsupp.single 0 a ↔ 1 ≤ d 1 := by
      simp [Finsupp.single_le_iff]
    by_cases h1 : 1 ≤ d 1 <;> simp [hle, h1]
  simp_rw [hmon]
  change (∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
      truncatedMultipleHarmonicSum K (N + 1) v) = _
  rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1_pos
  · simp only [show ¬ 1 ≤ d 1 by omega, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero,
      add_zero]
    change _ = ∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
      truncatedMultipleHarmonicSum K N v
    generalize d 1 = r at hd1 ⊢; subst hd1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · obtain ⟨r, hr⟩ : ∃ r, d 1 = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hLHS : (∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
          truncatedMultipleHarmonicSum K (N + 1) v) =
        coeff d (maxHeightSeriesField K N) + ∑ v ∈ heightIndexSet (d 0 + 2 * (r + 1)) (r + 1)
          (r + 1), truncatedMultipleHarmonicSum K N (Fin.init v) *
            (((N + 1 : K) ^ v (Fin.last r))⁻¹) := by
      change _ = (∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
        truncatedMultipleHarmonicSum K N v) + _
      rw [hr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [truncatedMultipleHarmonicSum_succ_depth_succ, div_eq_mul_inv]
    rw [hLHS, add_right_inj]
    have hmaps : ∀ v ∈ heightIndexSet (d 0 + 2 * (r + 1)) (r + 1) (r + 1),
        v (Fin.last r) ∈ Finset.Icc 2 (d 0 + 2) := fun v hv ↦ by
      rw [mem_heightIndexSet_iff, indexHeight_eq_depth_iff] at hv
      rcases hv with ⟨_, hsum, hht⟩
      rw [Fin.sum_univ_castSucc] at hsum
      have hinit : 2 * r ≤ ∑ i : Fin r, v i.castSucc := by
        simpa [mul_comm] using
          Finset.sum_le_sum (s := Finset.univ) fun (i : Fin r) _ ↦ hht i.castSucc
      exact Finset.mem_Icc.mpr ⟨hht (Fin.last r), by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun a _ ↦ a + 2)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨j - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩) (fun a ha ↦ ?_)
    have ha_le : a ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [ite_eq_left (by omega : 1 ≤ d 1), sum_maxHeight_filter_last (by omega) (by omega)]
    have hcoeffA :
        coeff (d - Finsupp.single 0 a - Finsupp.single 1 1) (maxHeightSeriesField K N) =
          ∑ w ∈ heightIndexSet (d 0 + 2 * (r + 1) - (a + 2)) r r,
            truncatedMultipleHarmonicSum K N w := by
      set e : Fin 2 →₀ ℕ := d - Finsupp.single 0 a - Finsupp.single 1 1
      change (∑ w ∈ heightIndexSet (e 0 + 2 * e 1) (e 1) (e 1), _) = _
      rw [show e 0 = d 0 - a by simp [e], show e 1 = r by simp [e, hr],
        show d 0 + 2 * (r + 1) - (a + 2) = d 0 - a + 2 * r by omega]
    rw [hcoeffA, Nat.cast_add, Nat.cast_one, add_comm a 2, pow_add, mul_inv]; ring

private lemma maxHeightSeriesField_mul_prod_one_sub (K : Type*) [Field K] (N : ℕ) :
    maxHeightSeriesField K N * ∏ m ∈ Finset.Icc 1 N, (1 - C (m : K)⁻¹ * X 0) =
      ∏ m ∈ Finset.Icc 1 N, (1 - C (m : K)⁻¹ * X 0 + C ((m : K) ^ 2)⁻¹ * X 1) := by
  have hprod : maxHeightSeriesField K N = ∏ m ∈ Finset.Icc 1 N, mhFactor K m := by
    induction N with
    | zero => simp [maxHeightSeriesField_zero]
    | succ N ih => rw [maxHeightSeriesField_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos N)]
  rw [hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ ↦ mhFactor_mul_one_sub K m

private lemma maxHeightSeriesField_mul_prod_poly (K : Type*) [Field K] (N : ℕ)
    (hN : ∀ m ∈ Finset.Icc 1 N, (m : K) ≠ 0) :
    maxHeightSeriesField K N * ∏ m ∈ Finset.Icc 1 N, (C (m : K) * (C (m : K) - X 0)) =
      ∏ m ∈ Finset.Icc 1 N, (C (m : K) ^ 2 - X 0 * C (m : K) + X 1) := by
  have h1 := congrArg (· * ∏ m ∈ Finset.Icc 1 N, C ((m : K) ^ 2))
    (maxHeightSeriesField_mul_prod_one_sub K N)
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at h1
  have hinv : ∀ m ∈ Finset.Icc 1 N,
      (C (m : K)⁻¹ * C ((m : K) ^ 2) : MvPowerSeries (Fin 2) K) = C (m : K) := fun m hm ↦ by
    rw [← map_mul, sq, inv_mul_cancel_left₀ (hN m hm)]
  refine (congrArg (maxHeightSeriesField K N * ·)
    (Finset.prod_congr rfl fun m hm ↦ ?_)).symm.trans
    (h1.trans (Finset.prod_congr rfl fun m hm ↦ ?_))
  · calc ((1 : MvPowerSeries (Fin 2) K) - C (m : K)⁻¹ * X 0) * C ((m : K) ^ 2)
        = C ((m : K) ^ 2) - (C (m : K)⁻¹ * C ((m : K) ^ 2)) * X 0 := by ring
      _ = C (m : K) * (C (m : K) - X 0) := by rw [hinv m hm, map_pow]; ring
  · have hinv2 : (C ((m : K) ^ 2)⁻¹ * C ((m : K) ^ 2) : MvPowerSeries (Fin 2) K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 (hN m hm)), map_one]
    calc ((1 : MvPowerSeries (Fin 2) K) - C (m : K)⁻¹ * X 0 + C ((m : K) ^ 2)⁻¹ * X 1) *
          C ((m : K) ^ 2)
        = C ((m : K) ^ 2) - X 0 * (C (m : K)⁻¹ * C ((m : K) ^ 2)) +
            X 1 * (C ((m : K) ^ 2)⁻¹ * C ((m : K) ^ 2)) := by ring
      _ = C (m : K) ^ 2 - X 0 * C (m : K) + X 1 := by rw [hinv m hm, hinv2, map_pow, mul_one]

private lemma isUnit_C_mul_C_sub_X0 {K : Type*} [Field K] {m : ℕ} (hm : (m : K) ≠ 0) :
    IsUnit (C (m : K) * (C (m : K) - X 0) : MvPowerSeries (Fin 2) K) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [mul_ne_zero hm hm]

private lemma natCast_zmod_ne_zero_of_mem_half {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : m ∈ Finset.Icc 1 ((p - 1) / 2)) : (m : ZMod p) ≠ 0 := fun h0 ↦ by
  rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
  exact not_dvd_of_pos_of_lt (by omega) (by have := hp.out.two_le; omega)
    ((ZMod.natCast_eq_zero_iff m p).mp h0)

private lemma maxHeightSeriesPrime_eq_field (p : ℕ) [Fact p.Prime] :
    maxHeightSeriesPrime p = maxHeightSeriesField (ZMod p) ((p - 1) / 2) := by
  ext d; rw [coeff_maxHeightSeriesPrime, heightSumPrime_def]; rfl

/-- **Primewise product formula for the maximal-height generating series**: for every prime $p$,
$G_p(x, y) = \prod_{m=1}^{(p-1)/2} \frac{m^2 - x m + y}{m(m - x)}$ in
$(\mathbb{Z}/p\mathbb{Z})[[x, y]]$. -/
theorem maxHeightSeriesPrime_eq_prod (p : ℕ) [Fact p.Prime] :
    maxHeightSeriesPrime p =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (C (m : ZMod p) ^ 2 - X 0 * C (m : ZMod p) + X 1) *
          Ring.inverse (C (m : ZMod p) * (C (m : ZMod p) - X 0)) := by
  apply (IsUnit.prod_iff.mpr fun m (hm : m ∈ Finset.Icc 1 ((p - 1) / 2)) ↦
    isUnit_C_mul_C_sub_X0 (natCast_zmod_ne_zero_of_mem_half hm)).mul_right_cancel
  rw [maxHeightSeriesPrime_eq_field, maxHeightSeriesField_mul_prod_poly (ZMod p) ((p - 1) / 2)
    (fun _ hm ↦ natCast_zmod_ne_zero_of_mem_half hm), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  symm; rw [mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_C_mul_C_sub_X0 (natCast_zmod_ne_zero_of_mem_half hm)),
    mul_one]

/-- **Factored $(\gamma, \delta)$ cleared-denominator product formula for $G_p(x, y)$**:
for $\varphi : (\mathbb{Z}/p\mathbb{Z})[[x, y]] \to S$ with $\gamma + \delta = \varphi(x)$ and
$\gamma\delta = \varphi(y)$, $\varphi(G_p(x, y)) \prod_{m=1}^{(p-1)/2} m(m - \varphi(x))
= \prod_{m=1}^{(p-1)/2} (m - \gamma)(m - \delta)$. -/
theorem maxHeightSeriesPrime_mul_prod_eq_gamma_delta (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] (φ : MvPowerSeries (Fin 2) (ZMod p) →+* S) {γ δ : S}
    (hsum : γ + δ = φ (X 0)) (hprod : γ * δ = φ (X 1)) :
    φ (maxHeightSeriesPrime p) *
        ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), φ (C (m : ZMod p) * (C (m : ZMod p) - X 0)) =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : S) - γ) * ((m : S) - δ) := by
  rw [← map_prod, ← map_mul, maxHeightSeriesPrime_eq_field,
    maxHeightSeriesField_mul_prod_poly (ZMod p) ((p - 1) / 2)
      (fun _ hm ↦ natCast_zmod_ne_zero_of_mem_half hm), map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [map_add, map_sub, map_pow, map_mul, show φ (C (m : ZMod p)) = (m : S) by simp,
    ← hsum, ← hprod]; ring

/-- **Factored $(\gamma, \delta)$ inverse-product formula for $G_p(x, y)$**:
for $\varphi : (\mathbb{Z}/p\mathbb{Z})[[x, y]] \to S$ with $\gamma + \delta = \varphi(x)$ and
$\gamma\delta = \varphi(y)$, $\varphi(G_p(x, y)) =
  \prod_{m=1}^{(p-1)/2} \frac{(m - \gamma)(m - \delta)}{m(m - \varphi(x))}$. -/
theorem maxHeightSeriesPrime_eq_prod_gamma_delta (p : ℕ) [Fact p.Prime]
    {S : Type*} [CommRing S] (φ : MvPowerSeries (Fin 2) (ZMod p) →+* S) {γ δ : S}
    (hsum : γ + δ = φ (X 0)) (hprod : γ * δ = φ (X 1)) :
    φ (maxHeightSeriesPrime p) =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (((m : S) - γ) * ((m : S) - δ)) * Ring.inverse ((m : S) * ((m : S) - φ (X 0))) := by
  have hCm : ∀ m : ℕ, φ (C (m : ZMod p) * (C (m : ZMod p) - X 0)) =
      (m : S) * ((m : S) - φ (X 0)) := fun m ↦ by simp
  have hunitS : ∀ m ∈ Finset.Icc 1 ((p - 1) / 2),
      IsUnit ((m : S) * ((m : S) - φ (X 0))) := fun m hm ↦ by
    rw [← hCm m]; exact (isUnit_C_mul_C_sub_X0 (natCast_zmod_ne_zero_of_mem_half hm)).map φ
  apply (IsUnit.prod_iff.mpr hunitS).mul_right_cancel
  rw [← Finset.prod_mul_distrib,
    show φ (maxHeightSeriesPrime p) * ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        ((m : S) * ((m : S) - φ (X 0))) =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : S) - γ) * ((m : S) - δ) by
      simpa only [hCm] using maxHeightSeriesPrime_mul_prod_eq_gamma_delta p φ hsum hprod]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  symm; rw [mul_assoc, Ring.inverse_mul_cancel _ (hunitS m hm), mul_one]

private def maxHeightLogExponentRat (N : ℕ) : MvPowerSeries (Fin 2) ℚ := fun d ↦
  if d 0 + 2 * d 1 = 0 then 0
  else ((d 0 + 2 * d 1 : ℕ) : ℚ)⁻¹ * truncatedMultipleHarmonicSum ℚ N ![d 0 + 2 * d 1] *
    coeff d (maxHeightPolyTerm (R := ℚ) (d 0 + 2 * d 1))

private lemma formalLog_prod {σ A ι : Type*} [CommRing A] [Algebra ℚ A] (s : Finset ι)
    (f : ι → MvPowerSeries σ A) (hf : ∀ i ∈ s, constantCoeff (f i) = 1) :
    formalLog (∏ i ∈ s, f i) = ∑ i ∈ s, formalLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      formalLog_mul (hf a (Finset.mem_insert_self a s)) (by
        rw [map_prod]; exact Finset.prod_eq_one fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma maxHeightSeriesField_rat_eq_formalExp (N : ℕ) :
    maxHeightSeriesField ℚ N = formalExp (maxHeightLogExponentRat N) := by
  have hc0 : constantCoeff (maxHeightSeriesField ℚ N) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change (∑ v ∈ heightIndexSet 0 0 0, truncatedMultipleHarmonicSum ℚ N v) = 1
    simp [heightIndexSet_zero_eq_singleton]
  suffices hlog : formalLog (maxHeightSeriesField ℚ N) = maxHeightLogExponentRat N by
    rw [← hlog, formalExp_formalLog hc0]
  have hc1 : ∀ m ∈ Finset.Icc 1 N,
      constantCoeff (1 - C (m : ℚ)⁻¹ * X 0 : MvPowerSeries (Fin 2) ℚ) = 1 := fun _ _ ↦ by simp
  have hc2 : ∀ m ∈ Finset.Icc 1 N,
      constantCoeff (1 - C (m : ℚ)⁻¹ * X 0 + C ((m : ℚ) ^ 2)⁻¹ * X 1 :
        MvPowerSeries (Fin 2) ℚ) = 1 := fun _ _ ↦ by simp
  have hprod := congrArg formalLog (maxHeightSeriesField_mul_prod_one_sub ℚ N)
  rw [formalLog_mul hc0 (by rw [map_prod]; exact Finset.prod_eq_one hc1),
    formalLog_prod _ _ hc1, formalLog_prod _ _ hc2] at hprod
  have hlog_eq : formalLog (maxHeightSeriesField ℚ N) =
      ∑ m ∈ Finset.Icc 1 N, (formalLog (1 - C (m : ℚ)⁻¹ * X 0 + C ((m : ℚ) ^ 2)⁻¹ * X 1) -
        formalLog (1 - C (m : ℚ)⁻¹ * X 0 + 0)) := by
    rw [Finset.sum_sub_distrib, eq_sub_iff_add_eq]; simpa only [add_zero] using hprod
  ext d; rw [hlog_eq, map_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      coeff d (formalLog (1 - C (m : ℚ)⁻¹ * X 0 + C ((m : ℚ) ^ 2)⁻¹ * X 1) -
        formalLog (1 - C (m : ℚ)⁻¹ * X 0 + 0)) =
      ∑ n ∈ Finset.Icc 1 (2 * d.degree),
        (n : ℚ)⁻¹ * ((m : ℚ) ^ n)⁻¹ * coeff d (maxHeightPolyTerm (R := ℚ) n) := fun m _ ↦ by
    rw [map_sub, coeff_formalLog_one_sub_add (by simp) (by simp),
      coeff_formalLog_one_sub_add (by simp) (by simp), sub_neg_eq_add, neg_add_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply,
      twoVarPowerSum_zero_right _ (Finset.mem_Icc.mp hn).1, mul_pow,
      show C ((m : ℚ) ^ 2)⁻¹ = (C (m : ℚ)⁻¹ : MvPowerSeries (Fin 2) ℚ) ^ 2 by
        rw [← map_pow, inv_pow],
      twoVarPowerSum_mul_pow,
      show (C (m : ℚ)⁻¹ : MvPowerSeries (Fin 2) ℚ) ^ n = C (((m : ℚ) ^ n)⁻¹) by
        rw [← map_pow, inv_pow],
      coeff_C_mul, coeff_C_mul, maxHeightPolyTerm_def, map_sub]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsum_m : ∀ n ∈ Finset.Icc 1 (2 * d.degree),
      (∑ m ∈ Finset.Icc 1 N,
        (n : ℚ)⁻¹ * ((m : ℚ) ^ n)⁻¹ * coeff d (maxHeightPolyTerm (R := ℚ) n)) =
      (n : ℚ)⁻¹ * truncatedMultipleHarmonicSum ℚ N ![n] *
        coeff d (maxHeightPolyTerm (R := ℚ) n) := fun n _ ↦ by
    rw [truncatedMultipleHarmonicSum_depth_one]
    simp only [Matrix.cons_val_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hsum_m]
  change _ = if d 0 + 2 * d 1 = 0 then 0 else _
  have hdeg_le : d 0 + 2 * d 1 ≤ 2 * d.degree := by
    have : d.degree = d 0 + d 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega
  split_ifs with h0
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have := (Finset.mem_Icc.mp hn).1
    rw [coeff_maxHeightPolyTerm_eq_zero_of_ne (by omega), mul_zero]
  · rw [Finset.sum_eq_single (d 0 + 2 * d 1)]
    · intro n _ hne; rw [coeff_maxHeightPolyTerm_eq_zero_of_ne hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hdeg_le⟩) hnot

private lemma maxHeightLogExponentRat_mem_and_cast {d : Fin 2 →₀ ℕ} {p : ℕ} [hp : Fact p.Prime]
    (h0 : d 0 + 2 * d 1 ≠ 0) (hltp : d 0 + 2 * d 1 < p) :
    coeff d (maxHeightLogExponentRat ((p - 1) / 2)) ∈ pIntegralSubring p ∧
      ((coeff d (maxHeightLogExponentRat ((p - 1) / 2)) : ℚ) : ZMod p) =
        ((d 0 + 2 * d 1 : ℕ) : ZMod p)⁻¹ *
          truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![d 0 + 2 * d 1] *
          ((coeff d (maxHeightPolyTerm (R := ℤ) (d 0 + 2 * d 1)) : ℤ) : ZMod p) := by
  set n : ℕ := d 0 + 2 * d 1
  have hlt : (p - 1) / 2 < p := by have := hp.out.two_le; omega
  have hpolyQ : coeff d (maxHeightPolyTerm (R := ℚ) n) =
      ((coeff d (maxHeightPolyTerm (R := ℤ) n) : ℤ) : ℚ) := by
    rw [← map_maxHeightPolyTerm (Int.castRingHom ℚ), coeff_map]; rfl
  let f1 : pIntegralSubring p :=
    ⟨(n : ℚ)⁻¹, inv_natCast_mem_pIntegral (not_dvd_of_pos_of_lt (by omega) hltp)⟩
  let f2 : pIntegralSubring p :=
    ⟨truncatedMultipleHarmonicSum ℚ ((p - 1) / 2) ![n],
      not_dvd_den_truncatedMultipleHarmonicSum_rat hlt ![n]⟩
  let f3 : pIntegralSubring p :=
    ⟨coeff d (maxHeightPolyTerm (R := ℚ) n), by rw [hpolyQ]; exact intCast_mem_pIntegral _⟩
  have hval : coeff d (maxHeightLogExponentRat ((p - 1) / 2)) =
      ((f1 * f2 * f3 : pIntegralSubring p) : ℚ) := by
    change (if d 0 + 2 * d 1 = 0 then (0 : ℚ) else _) = _; rw [ite_eq_right h0]; rfl
  refine ⟨by rw [hval]; exact (f1 * f2 * f3).2, ?_⟩
  rw [hval]
  change pIntegralToZModHom p (f1 * f2 * f3) = _
  rw [map_mul, map_mul,
    show pIntegralToZModHom p f1 = (n : ZMod p)⁻¹ from
      ratCast_inv_natCast_zmod (not_dvd_of_pos_of_lt (by omega) hltp),
    show pIntegralToZModHom p f2 = _ from ratCast_truncatedMultipleHarmonicSum_zmod hlt ![n],
    show pIntegralToZModHom p f3 = _ by
      change ((coeff d (maxHeightPolyTerm (R := ℚ) n) : ℚ) : ZMod p) = _
      rw [hpolyQ, Rat.cast_intCast]]

/-- **Maximal-height generating series formula for level-two finite multiple zeta values**:
$$1 + \sum_{r \ge 1} \sum_{k \ge 2r} M(k, r)\, x^{k-2r} y^r =
  \exp\!\left(\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
    (x^n - \gamma^n - \delta^n)\right)$$
in $\mathcal{A}[[x, y]]$, where $\gamma + \delta = x$ and $\gamma\delta = y$. -/
theorem maxHeightSeries_eq_formalExp : maxHeightSeries = formalExp maxHeightLogExponent := by
  refine mvPowerSeries_formalExp_transfer_kanekoZagier
    (maxHeightSeriesField ℚ) maxHeightLogExponentRat maxHeightSeries maxHeightLogExponent
    (fun _ ↦ by rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; rfl)
    constantCoeff_maxHeightLogExponent maxHeightSeriesField_rat_eq_formalExp ?_ ?_ ?_
  · intro d
    rw [coeff_maxHeightSeries_eq_mkKanekoZagier]
    refine congrArg mkKanekoZagier (funext fun p ↦ ?_)
    let : Fact p.1.Prime := ⟨p.2⟩
    rw [coeff_maxHeightSeriesPrime, heightSumPrime_def]
    have hlt : (p.1 - 1) / 2 < p.1 := by have := p.2.two_le; omega
    let sumSub : pIntegralSubring p.1 := ∑ v ∈ heightIndexSet (d 0 + 2 * d 1) (d 1) (d 1),
      ⟨truncatedMultipleHarmonicSum ℚ ((p.1 - 1) / 2) v,
        not_dvd_den_truncatedMultipleHarmonicSum_rat hlt v⟩
    rw [show coeff d (maxHeightSeriesField ℚ ((p.1 - 1) / 2)) = (sumSub : ℚ) by
      simp [sumSub, maxHeightSeriesField, MvPowerSeries.coeff_apply]]
    change _ = pIntegralToZModHom p.1 sumSub
    simp only [sumSub, map_sum]
    exact (Finset.sum_congr rfl fun v _ ↦ ratCast_truncatedMultipleHarmonicSum_zmod hlt v).symm
  · intro d
    refine ⟨d 0 + 2 * d 1, fun p _ hp ↦ ?_⟩
    by_cases h0 : d 0 + 2 * d 1 = 0
    · change ¬ p ∣ (if d 0 + 2 * d 1 = 0 then (0 : ℚ) else _).den
      rw [ite_eq_left h0]; simpa using (Fact.out : p.Prime).not_dvd_one
    · exact (maxHeightLogExponentRat_mem_and_cast h0 hp).1
  · intro d
    rw [coeff_maxHeightLogExponent]
    split_ifs with h0
    · rw [← map_zero mkKanekoZagier]
      exact congrArg mkKanekoZagier (funext fun p ↦ by
        let : Fact p.1.Prime := ⟨p.2⟩
        simp [maxHeightLogExponentRat, MvPowerSeries.coeff_apply, h0])
    · set n : ℕ := d 0 + 2 * d 1
      have hpolyA : coeff d (maxHeightPolyTerm (R := KanekoZagierRing) n) =
          mkKanekoZagier fun p ↦ ((coeff d (maxHeightPolyTerm (R := ℤ) n) : ℤ) : ZMod p.1) := by
        rw [← map_maxHeightPolyTerm (Int.castRingHom KanekoZagierRing), coeff_map,
          eq_intCast, intCast_kanekoZagierRing]
      rw [algebraMap_rat_inv_natCast_kanekoZagierRing h0, finiteMultipleZetaLevelTwo_def,
        hpolyA, ← map_mul, ← map_mul]
      refine mkKanekoZagier_eq_of_forall_gt n fun p hp ↦ ?_
      let : Fact p.1.Prime := ⟨p.2⟩
      exact (maxHeightLogExponentRat_mem_and_cast h0 hp).2.symm

/-- Logarithmic form of the maximal-height generating series relation:
$\log G(x, y) = \sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
  (x^n - \gamma^n - \delta^n)$ in $\mathcal{A}[[x, y]]$. -/
theorem formalLog_maxHeightSeries : formalLog maxHeightSeries = maxHeightLogExponent := by
  rw [maxHeightSeries_eq_formalExp, formalLog_formalExp constantCoeff_maxHeightLogExponent]

/-- Symmetric-function evaluation of `maxHeightPolyTerm n`: for $\varphi : R[[x, y]] \to S$ with
$\gamma + \delta = \varphi(x)$ and $\gamma\delta = \varphi(y)$,
$\varphi(\mathrm{maxHeightPolyTerm}(n)) = \varphi(x)^n - \gamma^n - \delta^n$. -/
theorem map_maxHeightPolyTerm_eq_sub_pow_sub_pow {R S : Type*} [CommRing R] [CommRing S]
    (φ : MvPowerSeries (Fin 2) R →+* S) {γ δ : S}
    (hsum : γ + δ = φ (X 0)) (hprod : γ * δ = φ (X 1)) (n : ℕ) :
    φ (maxHeightPolyTerm (R := R) n) = (φ (X 0)) ^ n - γ ^ n - δ ^ n := by
  rw [maxHeightPolyTerm_def, map_sub, map_pow, map_twoVarPowerSum, ← hsum, ← hprod,
    twoVarPowerSum_eq_pow_add_pow, sub_add_eq_sub_sub]

end

end MaxHeightSeries

/-! ### 2. Explicit Formal Logarithm Expansion -/

section ExplicitLogExpansion

noncomputable section

private abbrev mhDegPair (a q : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, q]

private lemma mhDegPair_zero (a q : ℕ) : mhDegPair a q 0 = a := by simp [mhDegPair]
private lemma mhDegPair_one (a q : ℕ) : mhDegPair a q 1 = q := by simp [mhDegPair]

private lemma coeff_X0_mul_mhDegPair {R : Type*} [CommRing R] (a q : ℕ)
    (f : MvPowerSeries (Fin 2) R) :
    coeff (mhDegPair a q) (X 0 * f) = if a = 0 then 0 else coeff (mhDegPair (a - 1) q) f := by
  rw [show (X 0 : MvPowerSeries (Fin 2) R) = monomial (Finsupp.single 0 1) 1 from rfl,
    coeff_monomial_mul, one_mul]
  rcases a with _ | a
  · simp only [↓reduceIte, ite_eq_right_iff]; intro hle; have := hle 0; simp at this
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ite_eq_left (Finsupp.le_def.mpr fun i ↦ by fin_cases i <;> simp)]
    exact congrArg (coeff · f) (by ext i; fin_cases i <;> simp)

private lemma coeff_X1_mul_mhDegPair {R : Type*} [CommRing R] (a q : ℕ)
    (f : MvPowerSeries (Fin 2) R) :
    coeff (mhDegPair a q) (X 1 * f) = if q = 0 then 0 else coeff (mhDegPair a (q - 1)) f := by
  rw [show (X 1 : MvPowerSeries (Fin 2) R) = monomial (Finsupp.single 1 1) 1 from rfl,
    coeff_monomial_mul, one_mul]
  rcases q with _ | q
  · simp only [↓reduceIte, ite_eq_right_iff]; intro hle; have := hle 1; simp at this
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [ite_eq_left (Finsupp.le_def.mpr fun i ↦ by fin_cases i <;> simp)]
    exact congrArg (coeff · f) (by ext i; fin_cases i <;> simp)

private lemma coeff_twoVarPowerSum_mhDegPair_zero_right (a : ℕ) :
    coeff (mhDegPair (a + 1) 0)
      (twoVarPowerSum (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1) (a + 1)) = 1 := by
  induction a with
  | zero =>
    rw [twoVarPowerSum_one, MvPowerSeries.coeff_X,
      ite_eq_left (by ext i; fin_cases i <;> simp)]
  | succ a ih =>
    rw [twoVarPowerSum_add_two, map_sub, coeff_X0_mul_mhDegPair, coeff_X1_mul_mhDegPair]
    simp [ih]

private lemma coeff_twoVarPowerSum_mhDegPair_pos :
    ∀ s a k : ℕ, k + a = s →
      coeff (mhDegPair a (k + 1))
        (twoVarPowerSum (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1) (2 * (k + 1) + a)) =
      (-1 : ℚ) ^ (k + 1) * (((2 * (k + 1) + a : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) *
        ((k + a).choose a : ℚ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a k hka
    rcases a with _ | a
    · rcases k with _ | j
      · change coeff (mhDegPair 0 1)
          (twoVarPowerSum (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1) 2) = _
        rw [twoVarPowerSum_add_two, twoVarPowerSum_one, twoVarPowerSum_zero, map_sub,
          coeff_X0_mul_mhDegPair, coeff_X1_mul_mhDegPair]
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.sub_self, zero_sub,
          show mhDegPair 0 0 = 0 by ext i; fin_cases i <;> simp, ← map_ofNat C 2,
          MvPowerSeries.coeff_zero_C]
        norm_num
      · rw [show 2 * (j + 1 + 1) + 0 = (2 * (j + 1) + 0) + 2 by omega, twoVarPowerSum_add_two,
          map_sub, coeff_X0_mul_mhDegPair, coeff_X1_mul_mhDegPair]
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_sub]
        have ih0 := ih j (by omega) 0 j (by omega)
        simp only [add_zero] at ih0 ⊢
        rw [ih0, pow_succ (-1 : ℚ) (j + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hj2 : ((j + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hj1, hj2]
    · rcases k with _ | j
      · rw [show 2 * 1 + (a + 1) = (a + 1) + 2 by omega, twoVarPowerSum_add_two,
          show (a + 1) + 1 = 2 * 1 + a by omega, map_sub, coeff_X0_mul_mhDegPair,
          coeff_X1_mul_mhDegPair]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self]
        rw [ih a (by omega) a 0 (by omega), coeff_twoVarPowerSum_mhDegPair_zero_right a]
        simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_one]; push_cast; ring
      · set m : ℕ := j + 1
        have hm0 : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show 2 * (m + 1) + (a + 1) = (2 * m + (a + 1)) + 2 by omega, twoVarPowerSum_add_two,
          show (2 * m + (a + 1)) + 1 = 2 * (m + 1) + a by omega, map_sub, coeff_X0_mul_mhDegPair,
          coeff_X1_mul_mhDegPair]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih (m + a) (by omega) a m rfl, ih (j + (a + 1)) (by omega) (a + 1) j rfl,
          show j + 1 = m from rfl, show j + (a + 1) = m + a by omega,
          show ((m + (a + 1)).choose (a + 1) : ℚ) =
            ((m + a).choose a : ℚ) + ((m + a).choose (a + 1) : ℚ) by
            rw [show m + (a + 1) = (m + a) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]]
        have habs : ((m + a).choose (a + 1) : ℚ) * ((a : ℚ) + 1) =
            ((m + a).choose a : ℚ) * (m : ℚ) := by
          have h := Nat.choose_succ_right_eq (m + a) a
          rw [Nat.add_sub_cancel_right] at h; exact_mod_cast h
        field_simp [hm0, hm1]; push_cast
        calc _ = ((-1 : ℚ) ^ m * -1) * (m : ℚ) * (2 * (m : ℚ) + ((a : ℚ) + 1) + 2) *
                  (((m + a).choose a : ℚ) + ((m + a).choose (a + 1) : ℚ)) +
                (-1 : ℚ) ^ m * (((m + a).choose a : ℚ) * (m : ℚ) -
                  ((m + a).choose (a + 1) : ℚ) * ((a : ℚ) + 1)) := by
              rw [pow_succ (-1 : ℚ) m]; ring
          _ = _ := by rw [← pow_succ (-1 : ℚ) m, habs, sub_self, mul_zero, add_zero]

/-- **Explicit formal logarithm expansion of the maximal-height generating series**:
$$\log G(x, y) = \sum_{q \ge 1} \sum_{a \ge 0}
  \frac{(-1)^{q-1}}{q} \binom{q + a - 1}{a} \zeta_{\mathcal{A}}^{(2)}(2q + a)\, x^a y^q.$$ -/
theorem coeff_formalLog_maxHeightSeries (a q : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm ![a, q]) (formalLog maxHeightSeries) =
      if q = 0 then 0
      else algebraMap ℚ KanekoZagierRing
        (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) * ((q + a - 1).choose a : ℚ)) *
        finiteMultipleZetaLevelTwo ![2 * q + a] := by
  rw [formalLog_maxHeightSeries, coeff_maxHeightLogExponent]
  change (if mhDegPair a q 0 + 2 * mhDegPair a q 1 = 0 then 0 else _) = _
  rw [mhDegPair_zero, mhDegPair_one]
  rcases q with _ | k
  · simp only [↓reduceIte, mul_zero, add_zero]
    rcases a with _ | a
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← map_maxHeightPolyTerm (algebraMap ℚ KanekoZagierRing), coeff_map,
        maxHeightPolyTerm_def, map_sub, coeff_twoVarPowerSum_mhDegPair_zero_right a,
        MvPowerSeries.coeff_X_pow, ite_eq_left (by ext i; fin_cases i <;> simp), sub_self,
        map_zero, mul_zero]
  · simp only [show a + 2 * (k + 1) ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show a + 2 * (k + 1) = 2 * (k + 1) + a by omega,
      ← map_maxHeightPolyTerm (algebraMap ℚ KanekoZagierRing), coeff_map, maxHeightPolyTerm_def,
      map_sub, coeff_twoVarPowerSum_mhDegPair_pos (k + a) a k rfl, MvPowerSeries.coeff_X_pow,
      ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 1; simp at this), zero_sub]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : ((2 * (k + 1) + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show k + 1 + a - 1 = k + a by omega, mul_right_comm, ← map_mul,
      show ((2 * (k + 1) + a : ℕ) : ℚ)⁻¹ *
          -((-1 : ℚ) ^ (k + 1) * (((2 * (k + 1) + a : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)) *
            ((k + a).choose a : ℚ)) =
          ((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ)) * ((k + a).choose a : ℚ) by
        rw [pow_succ (-1 : ℚ) k]; field_simp [hk1, hn0]]

end

end ExplicitLogExpansion

/-! ### 3. Minimal-Excess Maximal-Height Sums -/

section MinimalExcessSums

noncomputable section

private lemma finiteMultipleZetaLevelTwo_congr_len {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    {v₁ : Fin r₁ → ℕ} {v₂ : Fin r₂ → ℕ} (hv : ∀ i : Fin r₁, v₁ i = v₂ (Fin.cast hr i)) :
    finiteMultipleZetaLevelTwo v₁ = finiteMultipleZetaLevelTwo v₂ := by
  subst hr; congr; ext i; exact hv i

private lemma finiteMultipleZetaLevelTwoList_replicate_insert (a m b : ℕ) :
    finiteMultipleZetaLevelTwoList (List.replicate a 2 ++ m :: List.replicate b 2) =
      finiteMultipleZetaLevelTwo
        (fun i : Fin (a + 1 + b) ↦ if i.1 < a then 2 else if i.1 = a then m else 2) := by
  rw [finiteMultipleZetaLevelTwoList_def]
  refine finiteMultipleZetaLevelTwo_congr_len (by simp; omega) fun i ↦ ?_
  rw [List.get_eq_getElem]; simp only [Fin.val_cast]
  by_cases hlt : i.1 < a
  · rw [ite_eq_left hlt, List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
  · rw [ite_eq_right hlt]
    by_cases heq : i.1 = a
    · rw [ite_eq_left heq, List.getElem_append_right (by simp [heq])]
      simp only [List.length_replicate, heq, Nat.sub_self, List.getElem_cons_zero]
    · rw [ite_eq_right heq, List.getElem_append_right (by simp; omega)]
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 - a ≠ 0)
      simp [hc]

/-- Explicit decomposition of `maxHeightSum (2 * r + 1) r` over the $r$ positions of the unique
entry equal to $3$ among $\{2\}^j, 3, \{2\}^{r - 1 - j}$. -/
theorem maxHeightSum_two_mul_add_one_eq_sum {r : ℕ} (hr : 1 ≤ r) :
    maxHeightSum (2 * r + 1) r =
      ∑ j ∈ Finset.range r,
        finiteMultipleZetaLevelTwoList
          (List.replicate j 2 ++ 3 :: List.replicate (r - 1 - j) 2) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [maxHeightSum_eq_sum]; symm
  refine Finset.sum_bij (fun j _ ↦ fun i : Fin (r' + 1) ↦ if i.1 = j then 3 else 2) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < r' + 1 := Finset.mem_range.mp hj
    rw [Finset.mem_filter, mem_weightIndexSet_iff]
    refine ⟨⟨fun i ↦ by split_ifs <;> omega, ?_⟩, fun i ↦ by dsimp only; split_ifs <;> omega⟩
    have hsplit : ∀ i : Fin (r' + 1),
        (if i.1 = j then 3 else 2) = 2 + if i = ⟨j, hj'⟩ then 1 else 0 := fun i ↦ by
      by_cases h : i.1 = j
      · simp [show i = ⟨j, hj'⟩ from Fin.ext h]
      · simp [h, show i ≠ ⟨j, hj'⟩ from fun he ↦ h (congrArg Fin.val he)]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp [mul_comm]
  · intro j₁ hj₁ j₂ _ heq
    have h1 := congrFun heq ⟨j₁, Finset.mem_range.mp hj₁⟩
    simp only [↓reduceIte] at h1; by_contra hne; simp [hne] at h1
  · intro v hv
    rw [Finset.mem_filter, mem_weightIndexSet_iff] at hv
    rcases hv with ⟨⟨_, hsum⟩, hge2⟩
    have hsub : (∑ i : Fin (r' + 1), (v i - 2)) = 1 := by
      have hadd : (∑ i : Fin (r' + 1), ((v i - 2) + 2)) = 2 * (r' + 1) + 1 := by
        simpa only [Nat.sub_add_cancel (hge2 _)] using hsum
      rw [Finset.sum_add_distrib] at hadd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
      omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r' + 1), v i₀ - 2 ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsub
    have hrest : ∀ i ∈ Finset.univ.erase i₀, v i - 2 = 0 := fun i hi ↦ by
      have hle := Finset.add_sum_erase Finset.univ (fun k ↦ v k - 2) (Finset.mem_univ i₀)
      rw [hsub] at hle
      have hsingle := Finset.single_le_sum (f := fun k ↦ v k - 2) (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hv0 : v i₀ - 2 = 1 := by
      have hle := Finset.add_sum_erase Finset.univ (fun k ↦ v k - 2) (Finset.mem_univ i₀)
      rw [hsub, Finset.sum_eq_zero hrest, add_zero] at hle; exact hle
    refine ⟨i₀.1, Finset.mem_range.mpr i₀.2, funext fun i ↦ ?_⟩
    by_cases h : i = i₀
    · subst h; simp; have := hge2 i; omega
    · have := hrest i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
      have := hge2 i; simp [show i.1 ≠ i₀.1 from fun he ↦ h (Fin.ext he)]; omega
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [Nat.succ_sub_one, finiteMultipleZetaLevelTwoList_replicate_insert]
    refine finiteMultipleZetaLevelTwo_congr_len (by omega) fun i ↦ ?_
    simp only [Fin.val_cast]; split_ifs <;> omega

private lemma coeff_formalLog_maxHeightSeries_of_even {d : Fin 2 →₀ ℕ} (h : Even (d 0)) :
    coeff d (formalLog maxHeightSeries) = 0 := by
  rw [show d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] by ext i; fin_cases i <;> simp,
    coeff_formalLog_maxHeightSeries]
  split_ifs with hq
  · rfl
  · rw [finiteMultipleZetaLevelTwo_of_even_pos (by omega) ((even_two_mul (d 1)).add h), mul_zero]

private lemma coeff_formalLog_maxHeightSeries_pow_eq_zero_of_lt {s : ℕ} {d : Fin 2 →₀ ℕ}
    (h : d 0 < s) : coeff d (formalLog maxHeightSeries ^ s) = 0 := by
  induction s generalizing d with
  | zero => omega
  | succ s ih =>
    classical
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp0 : p.1 0 + p.2 0 = d 0 := by
      simpa only [Finsupp.add_apply] using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
    rcases Nat.eq_zero_or_pos (p.2 0) with h20 | h2pos
    · rw [coeff_formalLog_maxHeightSeries_of_even (by simp [h20]), mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_formalLog_maxHeightSeries_one (q : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm ![1, q]) (formalLog maxHeightSeries) =
      if q = 0 then 0
      else (-1 : KanekoZagierRing) ^ (q - 1) * finiteMultipleZetaLevelTwo ![2 * q + 1] := by
  rw [coeff_formalLog_maxHeightSeries]
  split_ifs with hq
  · rfl
  · rw [show q + 1 - 1 = q by omega, Nat.choose_one_right,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), map_pow, map_neg, map_one]

/-- **Minimal-excess maximal-height formula at weight $2r + 1$**:
for every $r \ge 1$, $M(2r + 1, r) = (-1)^{r-1} \zeta_{\mathcal{A}}^{(2)}(2r + 1)$. -/
theorem maxHeightSum_two_mul_add_one {r : ℕ} (hr : 1 ≤ r) :
    maxHeightSum (2 * r + 1) r =
      (-1 : KanekoZagierRing) ^ (r - 1) * finiteMultipleZetaLevelTwo ![2 * r + 1] := by
  set d : Fin 2 →₀ ℕ := mhDegPair 1 r
  have hcL : constantCoeff (formalLog maxHeightSeries) = 0 :=
    constantCoeff_formalLog constantCoeff_maxHeightSeries
  rw [show maxHeightSum (2 * r + 1) r = coeff d maxHeightSeries by
      rw [coeff_maxHeightSeries, mhDegPair_zero, mhDegPair_one, add_comm],
    ← formalExp_formalLog constantCoeff_maxHeightSeries, formalExp_def,
    PowerSeries.coeff_subst_eq_sum_range_degree hcL, Finset.sum_eq_single 1]
  · rw [PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one, div_one, map_one, one_smul,
      pow_one, coeff_formalLog_maxHeightSeries_one, ite_eq_right (by omega : r ≠ 0)]
  · intro s _ hs1
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [pow_zero, MvPowerSeries.coeff_one,
        ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp [d] at this), smul_zero]
    · rw [coeff_formalLog_maxHeightSeries_pow_eq_zero_of_lt (by simp [d]; omega), smul_zero]
  · intro hnot
    have : d.degree = 1 + r := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simp [d]
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- **Minimal-excess maximal-height formula at weight $2r + 2$**:
for every $r \ge 1$,
$$M(2r + 2, r) = \frac{(-1)^r}{2} \sum_{j=1}^{r-1}
  \zeta_{\mathcal{A}}^{(2)}(2j + 1)\, \zeta_{\mathcal{A}}^{(2)}(2r - 2j + 1).$$ -/
theorem maxHeightSum_two_mul_add_two {r : ℕ} (hr : 1 ≤ r) :
    maxHeightSum (2 * r + 2) r =
      algebraMap ℚ KanekoZagierRing ((-1 : ℚ) ^ r / 2) *
        ∑ j ∈ Finset.Icc 1 (r - 1),
          finiteMultipleZetaLevelTwo ![2 * j + 1] *
            finiteMultipleZetaLevelTwo ![2 * r - 2 * j + 1] := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  set d : Fin 2 →₀ ℕ := mhDegPair 2 (r' + 1)
  have hcL : constantCoeff (formalLog maxHeightSeries) = 0 :=
    constantCoeff_formalLog constantCoeff_maxHeightSeries
  rw [show maxHeightSum (2 * (r' + 1) + 2) (r' + 1) = coeff d maxHeightSeries by
      rw [coeff_maxHeightSeries, mhDegPair_zero, mhDegPair_one, add_comm],
    ← formalExp_formalLog constantCoeff_maxHeightSeries, formalExp_def,
    PowerSeries.coeff_subst_eq_sum_range_degree hcL, Finset.sum_eq_single 2]
  · rw [PowerSeries.coeff_exp, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat, smul_eq_mul,
      sq, MvPowerSeries.coeff_mul]
    let g : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
      fun j ↦ (mhDegPair 1 j, mhDegPair 1 (r' + 1 - j))
    have hsub : (Finset.Icc 1 r').image g ⊆ Finset.antidiagonal d := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have := Finset.mem_Icc.mp hj
      exact Finset.mem_antidiagonal.mpr (by ext i; (fin_cases i <;> simp [g, d]); omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun j₁ _ j₂ _ h ↦ by
        simpa [g] using DFunLike.congr_fun (congrArg Prod.fst h) 1]
      have hterm : ∀ j ∈ Finset.Icc 1 r',
          coeff (g j).1 (formalLog maxHeightSeries) * coeff (g j).2 (formalLog maxHeightSeries) =
            (-1 : KanekoZagierRing) ^ (r' + 1) * (finiteMultipleZetaLevelTwo ![2 * j + 1] *
              finiteMultipleZetaLevelTwo ![2 * (r' + 1) - 2 * j + 1]) := fun j hj ↦ by
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        dsimp only [g]
        rw [coeff_formalLog_maxHeightSeries_one j,
          coeff_formalLog_maxHeightSeries_one (r' + 1 - j),
          ite_eq_right (by omega), ite_eq_right (by omega),
          show 2 * (r' + 1 - j) + 1 = 2 * (r' + 1) - 2 * j + 1 by omega]
        have hsign : (-1 : KanekoZagierRing) ^ (j - 1) *
            (-1 : KanekoZagierRing) ^ (r' + 1 - j - 1) = (-1 : KanekoZagierRing) ^ (r' + 1) := by
          rw [← pow_add, show (j - 1) + (r' + 1 - j - 1) = r' - 1 by omega,
            show r' + 1 = (r' - 1) + 2 by omega, pow_add]; simp
        calc _ = ((-1 : KanekoZagierRing) ^ (j - 1) * (-1) ^ (r' + 1 - j - 1)) *
                  (finiteMultipleZetaLevelTwo ![2 * j + 1] *
                    finiteMultipleZetaLevelTwo ![2 * (r' + 1) - 2 * j + 1]) := by ring
          _ = _ := by rw [hsign]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
      congr 1
      rw [show (-1 : KanekoZagierRing) = algebraMap ℚ KanekoZagierRing (-1) by
        rw [map_neg, map_one], ← map_pow, ← map_mul]
      congr 1; ring
    · intro p hp hnot
      rw [Finset.mem_antidiagonal] at hp
      have hp0 : p.1 0 + p.2 0 = 2 := by
        simpa only [Finsupp.add_apply, d, mhDegPair_zero] using DFunLike.congr_fun hp 0
      have hp1 : p.1 1 + p.2 1 = r' + 1 := by
        simpa only [Finsupp.add_apply, d, mhDegPair_one] using DFunLike.congr_fun hp 1
      by_cases h10 : p.1 0 = 1
      · have h20 : p.2 0 = 1 := by omega
        by_cases hj1 : 1 ≤ p.1 1 ∧ p.1 1 ≤ r'
        · exfalso; refine hnot (Finset.mem_image.mpr ⟨p.1 1, Finset.mem_Icc.mpr hj1, ?_⟩)
          exact Prod.ext (by ext i; fin_cases i <;> simp [g, h10])
            (by ext i; fin_cases i <;> simp [g, h20]; omega)
        · rcases Nat.eq_zero_or_pos (p.1 1) with hz | hpos
          · rw [show p.1 = Finsupp.equivFunOnFinite.symm ![1, 0] by
              ext i; fin_cases i <;> simp [h10, hz],
              coeff_formalLog_maxHeightSeries_one, ite_eq_left rfl, zero_mul]
          · have hz2 : p.2 1 = 0 := by omega
            rw [show p.2 = Finsupp.equivFunOnFinite.symm ![1, 0] by
              ext i; fin_cases i <;> simp [h20, hz2],
              coeff_formalLog_maxHeightSeries_one, ite_eq_left rfl, mul_zero]
      · rw [coeff_formalLog_maxHeightSeries_of_even
          (by rcases (show p.1 0 = 0 ∨ p.1 0 = 2 by omega) with h | h <;> simp [h]), zero_mul]
  · intro s _ hs2
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [pow_zero, MvPowerSeries.coeff_one,
        ite_eq_right (fun h ↦ by have := DFunLike.congr_fun h 0; simp [d] at this), smul_zero]
    · rcases eq_or_ne s 1 with rfl | hs1
      · rw [pow_one, coeff_formalLog_maxHeightSeries_of_even (by simp [d]), smul_zero]
      · rw [coeff_formalLog_maxHeightSeries_pow_eq_zero_of_lt (by simp [d]; omega), smul_zero]
  · intro hnot
    have : d.degree = 2 + (r' + 1) := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simp [d]
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

end

end MinimalExcessSums

/-! ### 4. Generating-Series Proof of the Two-Block Insertion Formula -/

section BlockInsertion

noncomputable section

private lemma Ioo_succ_right_eq_insert {M N : ℕ} (hMN : M < N) :
    Finset.Ioo M (N + 1) = insert N (Finset.Ioo M N) := by
  ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega

private lemma Ioo_eq_empty_of_le_succ' {M N : ℕ} (h : N ≤ M + 1) : Finset.Ioo M N = ∅ := by
  ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega

private lemma prod_one_add_inv_sq_mul_X_Ioo (K : Type*) [Field K] (M N : ℕ) :
    ∏ l ∈ Finset.Ioo M N, (1 + PowerSeries.C (((l : K) ^ 2)⁻¹) * PowerSeries.X) =
      PowerSeries.mk fun q ↦ intervalMultipleHarmonicSum K M N (List.replicate q 2) := by
  induction N with
  | zero =>
    rw [Ioo_eq_empty_of_le_succ' (Nat.zero_le _), Finset.prod_empty]
    ext q; rw [PowerSeries.coeff_one, PowerSeries.coeff_mk]
    rcases q with _ | q <;>
      simp [intervalMultipleHarmonicSum_nil,
        intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.zero_le _)]
  | succ N ih =>
    rcases le_or_gt N M with hle | hlt
    · rw [Ioo_eq_empty_of_le_succ' (Nat.succ_le_succ hle), Finset.prod_empty]
      ext q; rw [PowerSeries.coeff_one, PowerSeries.coeff_mk]
      rcases q with _ | q <;>
        simp [intervalMultipleHarmonicSum_nil,
          intervalMultipleHarmonicSum_eq_zero_of_le_succ K (Nat.succ_le_succ hle)]
    · rw [Ioo_succ_right_eq_insert hlt, Finset.prod_insert (by simp), ih]
      ext q; rw [PowerSeries.coeff_mk]
      set S : PowerSeries K :=
        PowerSeries.mk fun q ↦ intervalMultipleHarmonicSum K M N (List.replicate q 2)
      rw [show (1 + PowerSeries.C (((N : K) ^ 2)⁻¹) * PowerSeries.X) * S =
          S + PowerSeries.C (((N : K) ^ 2)⁻¹) * (PowerSeries.X * S) by ring,
        map_add, PowerSeries.coeff_C_mul]
      rcases q with _ | q
      · simp [S, PowerSeries.coeff_zero_X_mul, intervalMultipleHarmonicSum_nil]
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          List.replicate_succ', intervalMultipleHarmonicSum_succ_append_singleton K hlt
            (List.replicate q 2) 2, mul_comm]

/-- Primewise square-factor product
$B_p(y) = \prod_{l=1}^{(p-1)/2} (1 + y / l^2) \in (\mathbb{Z}/p\mathbb{Z})[[y]]$. -/
def blockSquareProdPrime (p : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  ∏ l ∈ Finset.Icc 1 ((p - 1) / 2), (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X)

lemma blockSquareProdPrime_def (p : ℕ) [Fact p.Prime] :
    blockSquareProdPrime p =
      ∏ l ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X) := (rfl)

/-- Each coefficient of `blockSquareProdPrime p` is the truncated harmonic sum at $\{2\}^q$. -/
theorem coeff_blockSquareProdPrime (p : ℕ) [Fact p.Prime] (q : ℕ) :
    PowerSeries.coeff q (blockSquareProdPrime p) =
      truncatedMultipleHarmonicList (ZMod p) ((p - 1) / 2) (List.replicate q 2) := by
  rw [blockSquareProdPrime_def,
    show Finset.Icc 1 ((p - 1) / 2) = Finset.Ioo 0 ((p - 1) / 2 + 1) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega,
    prod_one_add_inv_sq_mul_X_Ioo, PowerSeries.coeff_mk,
    truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum]

/-- Formal power series $(B_p(y))_p \in \mathcal{A}[[y]]$ assembled primewise from
`blockSquareProdPrime`. -/
def blockSquareProdSeries : PowerSeries KanekoZagierRing :=
  PowerSeries.mk fun q ↦ mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩; PowerSeries.coeff q (blockSquareProdPrime p.1)

@[simp] theorem coeff_blockSquareProdSeries (q : ℕ) :
    PowerSeries.coeff q blockSquareProdSeries =
      finiteMultipleZetaLevelTwoList (List.replicate q 2) := by
  rw [blockSquareProdSeries, PowerSeries.coeff_mk,
    finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier]
  exact congrArg mkKanekoZagier (funext fun p ↦ by
    let : Fact p.1.Prime := ⟨p.2⟩; exact coeff_blockSquareProdPrime p.1 q)

private lemma heightIndexSet_two_mul_self (q : ℕ) :
    heightIndexSet (2 * q) q q = {fun _ : Fin q ↦ 2} := by
  ext v; simp only [mem_heightIndexSet_iff, indexHeight_eq_depth_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hsum, hge2⟩ ↦ funext fun i ↦ ?_,
    fun h ↦ h ▸ ⟨fun _ ↦ Nat.le_add_left 1 1, by simp [mul_comm], fun _ ↦ le_rfl⟩⟩
  by_contra hne
  have hgt : 2 * q < ∑ j : Fin q, v j := by
    rw [show 2 * q = ∑ _ : Fin q, 2 by simp [mul_comm]]
    exact Finset.sum_lt_sum (fun j _ ↦ hge2 j) ⟨i, Finset.mem_univ i, by have := hge2 i; omega⟩
  omega

/-- **Vanishing of the non-constant part of $(B_p(y))_p$**: in $\mathcal{A}[[y]]$,
`blockSquareProdSeries = 1`. -/
theorem blockSquareProdSeries_eq_one : blockSquareProdSeries = 1 := by
  ext q; rw [coeff_blockSquareProdSeries, PowerSeries.coeff_one]
  have hrep : finiteMultipleZetaLevelTwoList (List.replicate q 2) =
      coeff (mhDegPair 0 q) maxHeightSeries := by
    rw [coeff_maxHeightSeries, mhDegPair_zero, mhDegPair_one, zero_add, maxHeightSum_def,
      heightSum_def, heightIndexSet_two_mul_self, Finset.sum_singleton,
      finiteMultipleZetaLevelTwoList_def]
    exact finiteMultipleZetaLevelTwo_congr_len List.length_replicate fun i ↦ by
      rw [List.get_eq_getElem, List.getElem_replicate]
  rw [hrep, ← formalExp_formalLog constantCoeff_maxHeightSeries, formalExp_def,
    PowerSeries.coeff_subst_eq_sum_range_degree
      (constantCoeff_formalLog constantCoeff_maxHeightSeries), Finset.sum_eq_single 0]
  · rw [PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul,
      pow_zero, MvPowerSeries.coeff_one]
    by_cases hq : q = 0
    · subst hq; rw [ite_eq_left (by ext i; fin_cases i <;> simp), ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hq (by simpa using DFunLike.congr_fun h 1)), ite_eq_right hq]
  · intro s _ hs0
    rw [coeff_formalLog_maxHeightSeries_pow_eq_zero_of_lt (by simp; omega), smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

/-- Primewise two-block insertion generating series
$H_p(y) = \sum_{q \ge 0} \sum_{a + b = q} \zeta_p^{(2)}(\{2\}^a, m, \{2\}^b) y^q
  \in (\mathbb{Z}/p\mathbb{Z})[[y]]$. -/
def blockInsertionSeriesPrime (p : ℕ) [Fact p.Prime] (m : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun q ↦ ∑ ab ∈ Finset.antidiagonal q,
    truncatedMultipleHarmonicList (ZMod p) ((p - 1) / 2)
      (List.replicate ab.1 2 ++ m :: List.replicate ab.2 2)

@[simp] theorem coeff_blockInsertionSeriesPrime (p : ℕ) [Fact p.Prime] (m q : ℕ) :
    PowerSeries.coeff q (blockInsertionSeriesPrime p m) =
      ∑ ab ∈ Finset.antidiagonal q,
        truncatedMultipleHarmonicList (ZMod p) ((p - 1) / 2)
          (List.replicate ab.1 2 ++ m :: List.replicate ab.2 2) :=
  PowerSeries.coeff_mk q _

/-- **Primewise erased-product decomposition of $H_p(y)$**:
$$H_p(y) = \sum_{n=1}^{(p-1)/2} \frac{1}{n^m}
  \prod_{\substack{1 \le l \le (p-1)/2 \\ l \ne n}} \left(1 + \frac{y}{l^2}\right)$$
in $(\mathbb{Z}/p\mathbb{Z})[[y]]$. -/
theorem blockInsertionSeriesPrime_eq_sum_prod_erase (p : ℕ) [Fact p.Prime] (m : ℕ) :
    blockInsertionSeriesPrime p m =
      ∑ n ∈ Finset.Icc 1 ((p - 1) / 2),
        PowerSeries.C (((n : ZMod p) ^ m)⁻¹) *
          ∏ l ∈ (Finset.Icc 1 ((p - 1) / 2)).erase n,
            (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X) := by
  set N := (p - 1) / 2
  ext q; rw [coeff_blockInsertionSeriesPrime, map_sum]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      PowerSeries.coeff q (PowerSeries.C (((n : ZMod p) ^ m)⁻¹) *
        ∏ l ∈ (Finset.Icc 1 N).erase n,
          (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X)) =
      ∑ ab ∈ Finset.antidiagonal q,
        intervalMultipleHarmonicSum (ZMod p) 0 n (List.replicate ab.1 2) *
          (((n : ZMod p) ^ m)⁻¹) *
          intervalMultipleHarmonicSum (ZMod p) n (N + 1) (List.replicate ab.2 2) := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have herase : (Finset.Icc 1 N).erase n = Finset.Ioo 0 n ∪ Finset.Ioo n (N + 1) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]; omega
    have hdisj : Disjoint (Finset.Ioo 0 n) (Finset.Ioo n (N + 1)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have := (Finset.mem_Ioo.mp hx1).2; have := (Finset.mem_Ioo.mp hx2).1; omega
    rw [PowerSeries.coeff_C_mul, herase, Finset.prod_union hdisj, prod_one_add_inv_sq_mul_X_Ioo,
      prod_one_add_inv_sq_mul_X_Ioo, PowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [show Finset.Icc 1 N = Finset.Ioo 0 (N + 1) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega,
    ← intervalMultipleHarmonicSum_append_cons (ZMod p) (Nat.zero_le _),
    truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum]

private lemma one_add_C_mul_X_mul_geom {R : Type*} [CommRing R] (a : R) :
    (1 + PowerSeries.C a * PowerSeries.X) * (PowerSeries.mk fun q ↦ (-a) ^ q) = 1 := by
  ext q
  set g : PowerSeries R := PowerSeries.mk fun q ↦ (-a) ^ q
  rw [show (1 + PowerSeries.C a * PowerSeries.X) * g =
      g + PowerSeries.C a * (PowerSeries.X * g) by ring,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases q with _ | q
  · simp [g, PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
      ite_eq_right (Nat.succ_ne_zero q)]; ring

/-- **Factorization of $H_p(y)$ via $B_p(y)$**:
$$H_p(y) = B_p(y) \sum_{n=1}^{(p-1)/2} \frac{1}{n^m}
  \left(1 + \frac{y}{n^2}\right)^{-1}$$
in $(\mathbb{Z}/p\mathbb{Z})[[y]]$. -/
theorem blockInsertionSeriesPrime_eq_blockSquareProdPrime_mul (p : ℕ) [Fact p.Prime] (m : ℕ) :
    blockInsertionSeriesPrime p m =
      blockSquareProdPrime p *
        ∑ n ∈ Finset.Icc 1 ((p - 1) / 2),
          PowerSeries.C (((n : ZMod p) ^ m)⁻¹) *
            Ring.inverse (1 + PowerSeries.C (((n : ZMod p) ^ 2)⁻¹) * PowerSeries.X) := by
  rw [blockInsertionSeriesPrime_eq_sum_prod_erase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  set fn : PowerSeries (ZMod p) := 1 + PowerSeries.C (((n : ZMod p) ^ 2)⁻¹) * PowerSeries.X
  have hunit : IsUnit fn := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [fn])
  apply hunit.mul_right_cancel
  have hprod : (∏ l ∈ (Finset.Icc 1 ((p - 1) / 2)).erase n,
      (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X)) * fn =
      blockSquareProdPrime p := by
    rw [mul_comm, blockSquareProdPrime_def]
    exact Finset.mul_prod_erase (Finset.Icc 1 ((p - 1) / 2))
      (fun l ↦ (1 + PowerSeries.C (((l : ZMod p) ^ 2)⁻¹) * PowerSeries.X : PowerSeries (ZMod p)))
      hn
  calc _ = PowerSeries.C (((n : ZMod p) ^ m)⁻¹) * blockSquareProdPrime p *
            (Ring.inverse fn * fn) := by
          rw [Ring.inverse_mul_cancel fn hunit, mul_assoc, hprod, mul_one]
    _ = _ := by ring

/-- **Two-block $\{2\}$-insertion identity (antidiagonal form)**:
for all $q, m \in \mathbb{N}$,
$$\sum_{\substack{a + b = q \\ a, b \ge 0}}
  \zeta_{\mathcal{A}}^{(2)}(\{2\}^a, m, \{2\}^b) =
  (-1)^q \zeta_{\mathcal{A}}^{(2)}(m + 2q).$$ -/
theorem sum_antidiagonal_replicate_two_insert (q m : ℕ) :
    ∑ ab ∈ Finset.antidiagonal q,
        finiteMultipleZetaLevelTwoList
          (List.replicate ab.1 2 ++ m :: List.replicate ab.2 2) =
      (-1 : KanekoZagierRing) ^ q * finiteMultipleZetaLevelTwo ![m + 2 * q] := by
  have hinv_eq : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      Ring.inverse (1 + PowerSeries.C (((n : ZMod p) ^ 2)⁻¹) * PowerSeries.X) =
        PowerSeries.mk fun j ↦ (-(((n : ZMod p) ^ 2)⁻¹)) ^ j := fun p _ n ↦ by
    set fn : PowerSeries (ZMod p) := 1 + PowerSeries.C (((n : ZMod p) ^ 2)⁻¹) * PowerSeries.X
    have hunit : IsUnit fn := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [fn])
    exact hunit.mul_left_cancel
      ((Ring.mul_inverse_cancel fn hunit).trans (one_add_C_mul_X_mul_geom _).symm)
  have hprime_coeff : ∀ (p : ℕ) [Fact p.Prime],
      PowerSeries.coeff q (blockInsertionSeriesPrime p m) =
        ∑ jk ∈ Finset.antidiagonal q, PowerSeries.coeff jk.1 (blockSquareProdPrime p) *
          ((-1 : ZMod p) ^ jk.2 *
            truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![m + 2 * jk.2]) := fun p _ ↦ by
    rw [blockInsertionSeriesPrime_eq_blockSquareProdPrime_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jk _ ↦ congrArg (_ * ·) ?_
    rw [map_sum, truncatedMultipleHarmonicSum_depth_one]
    simp only [Matrix.cons_val_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, hinv_eq, PowerSeries.coeff_mk,
      neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul, mul_left_comm, ← mul_inv, ← pow_add]
  have hB0 : ∀ k : ℕ, (mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩; PowerSeries.coeff k (blockSquareProdPrime p.1)) =
      if k = 0 then 1 else 0 := fun k ↦ by
    have := congrArg (PowerSeries.coeff k) blockSquareProdSeries_eq_one
    rwa [blockSquareProdSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one] at this
  have hLHS : (∑ ab ∈ Finset.antidiagonal q, finiteMultipleZetaLevelTwoList
      (List.replicate ab.1 2 ++ m :: List.replicate ab.2 2)) =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩; PowerSeries.coeff q (blockInsertionSeriesPrime p.1 m) := by
    simp_rw [finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier, ← map_sum]
    exact congrArg mkKanekoZagier (funext fun p ↦ by
      let : Fact p.1.Prime := ⟨p.2⟩; simp [coeff_blockInsertionSeriesPrime])
  rw [hLHS, show (fun p : Nat.Primes ↦
        let : Fact p.1.Prime := ⟨p.2⟩; PowerSeries.coeff q (blockInsertionSeriesPrime p.1 m)) =
      ∑ jk ∈ Finset.antidiagonal q,
        (fun p : Nat.Primes ↦
          let : Fact p.1.Prime := ⟨p.2⟩; PowerSeries.coeff jk.1 (blockSquareProdPrime p.1)) *
        (fun p : Nat.Primes ↦
          let : Fact p.1.Prime := ⟨p.2⟩
          (-1 : ZMod p.1) ^ jk.2 *
            truncatedMultipleHarmonicSum (ZMod p.1) ((p.1 - 1) / 2) ![m + 2 * jk.2]) by
      ext p; let : Fact p.1.Prime := ⟨p.2⟩
      simp only [Finset.sum_apply, Pi.mul_apply, hprime_coeff],
    map_sum, Finset.sum_eq_single (0, q)]
  · simp only [map_mul, hB0 0, ↓reduceIte, one_mul]
    have hneg1 : (-1 : KanekoZagierRing) ^ q = mkKanekoZagier fun p ↦ (-1 : ZMod p.1) ^ q := by
      rw [show (-1 : KanekoZagierRing) = ((-1 : ℤ) : KanekoZagierRing) by simp,
        intCast_kanekoZagierRing, ← map_pow mkKanekoZagier]
      exact congrArg mkKanekoZagier (funext fun p ↦ by simp)
    rw [hneg1, finiteMultipleZetaLevelTwo_def, ← map_mul]; rfl
  · intro jk hjk hne
    have hk0 : jk.1 ≠ 0 := fun h1 ↦ by
      rw [Finset.mem_antidiagonal] at hjk; exact hne (Prod.ext h1 (by omega))
    rw [map_mul, hB0 jk.1, ite_eq_right hk0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add q)) hnot

/-- **Two-block $\{2\}$-insertion identity (range form)**:
for all $q, m \in \mathbb{N}$,
$$\sum_{j=0}^{q} \zeta_{\mathcal{A}}^{(2)}(\{2\}^j, m, \{2\}^{q-j}) =
  (-1)^q \zeta_{\mathcal{A}}^{(2)}(m + 2q).$$ -/
theorem sum_range_replicate_two_insert (q m : ℕ) :
    ∑ j ∈ Finset.range (q + 1),
        finiteMultipleZetaLevelTwoList
          (List.replicate j 2 ++ m :: List.replicate (q - j) 2) =
      (-1 : KanekoZagierRing) ^ q * finiteMultipleZetaLevelTwo ![m + 2 * q] := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ finiteMultipleZetaLevelTwoList (List.replicate a 2 ++ m :: List.replicate b 2)),
    sum_antidiagonal_replicate_two_insert]

end

end BlockInsertion

/-! ### 5. Single-One Insertion Sum and Vanishing of Pure Repeated Twos -/

section RepeatedTwosAndExtremalSum

noncomputable section

/-- **Sum over all positions of a single $1$ among twos**:
for every $r \ge 1$,
$$\sum_{j=0}^{r-1} \zeta_{\mathcal{A}}^{(2)}(\{2\}^j, 1, \{2\}^{r-1-j}) =
  (-1)^{r-1} \zeta_{\mathcal{A}}^{(2)}(2r - 1).$$ -/
theorem sum_replicate_two_one_replicate_two {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r,
        finiteMultipleZetaLevelTwoList
          (List.replicate j 2 ++ 1 :: List.replicate (r - 1 - j) 2) =
      (-1 : KanekoZagierRing) ^ (r - 1) * finiteMultipleZetaLevelTwo ![2 * r - 1] := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simpa only [Nat.succ_sub_one, Nat.succ_eq_add_one,
    show 2 * (r' + 1) - 1 = 1 + 2 * r' by omega] using sum_range_replicate_two_insert r' 1

private lemma sum_map_indexStuffle_singleton_replicate {M : Type*} [AddCommMonoid M]
    (F : List ℕ → M) (a : ℕ+) (k : ℕ) :
    ((indexStuffle [a] (List.replicate k (⟨2, by decide⟩ : ℕ+))).map
        fun w ↦ F (w.map PNat.val)).sum =
      (∑ i ∈ Finset.range (k + 1),
        F (List.replicate i 2 ++ a.val :: List.replicate (k - i) 2)) +
      ∑ i ∈ Finset.range k,
        F (List.replicate i 2 ++ (a.val + 2) :: List.replicate (k - 1 - i) 2) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    let two : ℕ+ := ⟨2, by decide⟩
    change ((indexStuffle [a] (List.replicate (k + 1) two)).map
      fun w ↦ F (w.map PNat.val)).sum = _
    rw [List.replicate_succ, indexStuffle_cons_cons, indexStuffle_nil_left, indexStuffle_nil_left,
      List.map_append, List.map_append, List.sum_append, List.sum_append,
      show (((indexStuffle [a] (List.replicate k two)).map (two :: ·)).map
          fun w ↦ F (w.map PNat.val)).sum =
        ((indexStuffle [a] (List.replicate k two)).map fun w ↦ F (2 :: w.map PNat.val)).sum by
        rw [List.map_map]; rfl,
      ih (fun xs ↦ F (2 :: xs))]
    have hmap2 : (List.replicate k two).map PNat.val = List.replicate k 2 := by
      rw [List.map_replicate]; rfl
    rw [show (([two :: List.replicate k two].map (a :: ·)).map fun w ↦ F (w.map PNat.val)).sum =
          F (a.val :: 2 :: List.replicate k 2) by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmap2]
        rfl,
      show (([List.replicate k two].map ((a + two) :: ·)).map fun w ↦ F (w.map PNat.val)).sum =
          F ((a.val + 2) :: List.replicate k 2) by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmap2,
          PNat.add_coe]; rfl]
    have h1 : F (a.val :: 2 :: List.replicate k 2) +
        (∑ i ∈ Finset.range (k + 1),
          F (2 :: (List.replicate i 2 ++ a.val :: List.replicate (k - i) 2))) =
        ∑ i ∈ Finset.range (k + 1 + 1),
          F (List.replicate i 2 ++ a.val :: List.replicate (k + 1 - i) 2) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [add_comm]
      simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Nat.succ_sub_succ_eq_sub, List.cons_append]
    have h2 : (∑ i ∈ Finset.range k,
          F (2 :: (List.replicate i 2 ++ (a.val + 2) :: List.replicate (k - 1 - i) 2))) +
        F ((a.val + 2) :: List.replicate k 2) =
        ∑ i ∈ Finset.range (k + 1),
          F (List.replicate i 2 ++ (a.val + 2) :: List.replicate (k - i) 2) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show k - (i + 1) = k - 1 - i by omega]; simp only [List.cons_append]
    rw [Nat.add_sub_cancel, ← h1, ← h2]; ac_rfl

/-- **Harmonic-product Newton recurrence for pure repeated twos**:
for every $q \ge 1$,
$$q\, \zeta_{\mathcal{A}}^{(2)}(\{2\}^q) =
  \sum_{j=1}^q (-1)^{j-1} \zeta_{\mathcal{A}}^{(2)}(2j)\,
    \zeta_{\mathcal{A}}^{(2)}(\{2\}^{q-j}).$$ -/
theorem mul_finiteMultipleZetaLevelTwo_replicate_two {q : ℕ} (hq : 1 ≤ q) :
    (q : KanekoZagierRing) * finiteMultipleZetaLevelTwoList (List.replicate q 2) =
      ∑ j ∈ Finset.Icc 1 q,
        (-1 : KanekoZagierRing) ^ (j - 1) *
          finiteMultipleZetaLevelTwo ![2 * j] *
          finiteMultipleZetaLevelTwoList (List.replicate (q - j) 2) := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_eq_add_one]
  let two : ℕ+ := ⟨2, by decide⟩
  let T : ℕ → KanekoZagierRing := fun m ↦ if m ≤ q' then
    ∑ i ∈ Finset.range (q' - m + 1),
      finiteMultipleZetaLevelTwoList
        (List.replicate i 2 ++ (2 * (m + 1)) :: List.replicate (q' - m - i) 2) else 0
  have hstuf : ∀ j ∈ Finset.Icc 1 (q' + 1),
      finiteMultipleZetaLevelTwo ![2 * j] *
        finiteMultipleZetaLevelTwoList (List.replicate (q' + 1 - j) 2) =
      T (j - 1) + T j := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    let aj : ℕ+ := ⟨2 * j, by omega⟩
    have haj : aj.val = 2 * j := rfl
    rw [show List.replicate (q' + 1 - j) 2 = (List.replicate (q' + 1 - j) two).map PNat.val by
        rw [List.map_replicate]; rfl, ← haj,
      finiteMultipleZetaLevelTwo_singleton_mul_list aj (List.replicate (q' + 1 - j) two),
      sum_map_indexStuffle_singleton_replicate, haj]
    dsimp only [T]
    rw [ite_eq_left (by omega : j - 1 ≤ q'), show q' - (j - 1) = q' + 1 - j by omega,
      show 2 * (j - 1 + 1) = 2 * j by omega]
    by_cases hlt : j ≤ q'
    · rw [ite_eq_left hlt, show q' + 1 - j = q' - j + 1 by omega, Nat.add_sub_cancel,
        show 2 * j + 2 = 2 * (j + 1) by omega]
    · obtain rfl : j = q' + 1 := by omega
      rw [ite_eq_right hlt]; simp
  have hsum : (∑ j ∈ Finset.Icc 1 (q' + 1), (-1 : KanekoZagierRing) ^ (j - 1) *
        finiteMultipleZetaLevelTwo ![2 * j] *
        finiteMultipleZetaLevelTwoList (List.replicate (q' + 1 - j) 2)) =
      ∑ m ∈ Finset.range (q' + 1),
        ((-1 : KanekoZagierRing) ^ m * T m - (-1 : KanekoZagierRing) ^ (m + 1) * T (m + 1)) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hm; omega⟩, by omega⟩) (fun j hj ↦ ?_)
    have hj_eq : j - 1 + 1 = j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hp : (-1 : KanekoZagierRing) ^ j = (-1) ^ (j - 1) * (-1) := by
      conv_lhs => rw [← hj_eq, pow_succ]
    rw [mul_assoc, hstuf j hj, hj_eq, hp]; ring
  rw [hsum, Finset.sum_range_sub', pow_zero, one_mul, show T (q' + 1) = 0 by simp [T],
    mul_zero, sub_zero]
  dsimp only [T]; rw [ite_eq_left (Nat.zero_le q'), Nat.sub_zero]
  have hT0 : ∀ i ∈ Finset.range (q' + 1),
      finiteMultipleZetaLevelTwoList (List.replicate i 2 ++ 2 :: List.replicate (q' - i) 2) =
        finiteMultipleZetaLevelTwoList (List.replicate (q' + 1) 2) := fun i hi ↦ by
    have := Finset.mem_range.mp hi
    rw [← List.replicate_succ, ← List.replicate_add, show i + (q' - i + 1) = q' + 1 by omega]
  rw [Finset.sum_congr rfl hT0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Vanishing of pure repeated-$2$ level-two finite multiple zeta values (list form)**:
for every $q \ge 1$, $\zeta_{\mathcal{A}}^{(2)}(\{2\}^q) = 0$. -/
theorem finiteMultipleZetaLevelTwoList_replicate_two {q : ℕ} (hq : 1 ≤ q) :
    finiteMultipleZetaLevelTwoList (List.replicate q 2) = 0 := by
  have hmul := mul_finiteMultipleZetaLevelTwo_replicate_two hq
  rw [Finset.sum_eq_zero fun j hj ↦ by
    rw [finiteMultipleZetaLevelTwo_two_mul (Finset.mem_Icc.mp hj).1, mul_zero, zero_mul]] at hmul
  exact (show IsUnit (q : KanekoZagierRing) by
    simpa using isUnit_intCast_kanekoZagierRing (n := (q : ℤ)) (by omega)).mul_right_eq_zero.mp
      hmul

/-- **Vanishing of pure repeated-$2$ level-two finite multiple zeta values (tuple form)**:
for every $q \ge 1$, $\zeta_{\mathcal{A}}^{(2)}(2, \dots, 2) = 0$. -/
theorem finiteMultipleZetaLevelTwo_const_two {q : ℕ} (hq : 1 ≤ q) :
    finiteMultipleZetaLevelTwo (fun _ : Fin q ↦ 2) = 0 := by
  rw [← finiteMultipleZetaLevelTwoList_replicate_two hq, finiteMultipleZetaLevelTwoList_def]
  exact (finiteMultipleZetaLevelTwo_congr_len List.length_replicate fun i ↦ by
    rw [List.get_eq_getElem, List.getElem_replicate]).symm

end

end RepeatedTwosAndExtremalSum

end Papers.arxiv_2609_23562
