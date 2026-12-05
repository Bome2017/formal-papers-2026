module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Introductory Bounds, Residue-Sieve Notation, and Prime-Product Estimates

Foundational definitions, introductory counting-function bounds, integer-interval and `ℕ`/`ℤ`
finset bridges, rapidly growing prime sequences, residue-isolation conditions, and prime-product
estimates for Shi-Qiang Chen's solution to Nathanson's problem on strongly minimal asymptotic bases
of order `h`.

## Main declarations

- `Papers.arxiv_2609_38865.countingFun`, `countingFun_eq_posRealCount_add`,
  `countingFun_isTheta_iff_posRealCount_isTheta`, `countingFun_isTheta_iff_eventually_bounds`,
  `IsStronglyMinimalBasis`, `isStronglyMinimalBasis_iff_isStronglyMinimalAsymptoticAddBasisOfOrder`,
  `asymptoticBasis_countingFun_lower`, `stronglyMinimalBasis_countingFun_upper`,
  `countingFun_univ`, `not_isStronglyMinimalBasis_univ`.
- `Papers.arxiv_2609_38865.intInterval`, `toIntFinset`, `toNatFinset`, `intervalMid`,
  `intervalBoundary`, `distToBoundary`, `le_distToBoundary_iff`.
- `Papers.arxiv_2609_38865.primeProd`, `PrimeGrowthSeq`, `PairwiseResidueIsolated`,
  `maxProdIndex`, `maxProdIndex_spec`, `AvoidsPrefixResidues`, `exists_primeGrowthSeq_one`,
  `lem21_prod_lower`, `lem21_euler_bound`, `lem21_k_upper`, `lem21_next_prime`,
  `lem21_threshold`, `lem21_union_isolation`, `lem21_large_prime_isolation`, `lem21`.

## Source correspondence

- `Chen20260930.tex`, Section 1 (lines 48–72) and Section 2
  (lines 96–267, `(2.1)`–`(2.5)` –, Lemma 2.1 ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Pointwise Asymptotics Topology Finset

/-! ### 1. Nonnegative Counting Function and Strongly Minimal Asymptotic Bases -/

private lemma finite_countingSet (A : Set ℕ) (x : ℝ) : {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ ha ↦ Nat.le_floor ha.2

/-- Nonnegative counting function `A(x) = |{a ∈ A : (a : ℝ) ≤ x}|` of `A ⊆ ℕ` up to `x : ℝ`. -/
noncomputable def countingFun (A : Set ℕ) (x : ℝ) : ℕ := {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.ncard

/-- Definitional unfolding of `countingFun`. -/
theorem countingFun_def (A : Set ℕ) (x : ℝ) :
    countingFun A x = {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.ncard := by rfl

/-- The empty set has counting function identically zero. -/
@[simp, grind =]
theorem countingFun_empty (x : ℝ) : countingFun ∅ x = 0 := by simp [countingFun]

/-- For `x < 0`, no natural number satisfies `(a : ℝ) ≤ x`, so `countingFun A x = 0`. -/
theorem countingFun_of_neg {A : Set ℕ} {x : ℝ} (hx : x < 0) : countingFun A x = 0 := by
  rw [countingFun, Set.ncard_eq_zero (finite_countingSet A x)]
  ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hax⟩; linarith [Nat.cast_nonneg (α := ℝ) a]

/-- The counting function `countingFun A` is monotone on `ℝ`. -/
theorem countingFun_mono {A : Set ℕ} : Monotone (countingFun A) := fun _ y hxy ↦
  Set.ncard_le_ncard (fun _ ha ↦ ⟨ha.1, ha.2.trans hxy⟩) (finite_countingSet A y)

/-- Inclusion `A ⊆ B` implies `countingFun A x ≤ countingFun B x` for every `x : ℝ`. -/
theorem countingFun_subset_le {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    countingFun A x ≤ countingFun B x :=
  Set.ncard_le_ncard (fun _ ha ↦ ⟨hAB ha.1, ha.2⟩) (finite_countingSet B x)

/-- For `0 ≤ x`, `countingFun A x` equals `A.posRealCount x` plus the indicator of `0 ∈ A`. -/
theorem countingFun_eq_posRealCount_add {A : Set ℕ} [Decidable (0 ∈ A)] {x : ℝ} (hx : 0 ≤ x) :
    countingFun A x = A.posRealCount x + if 0 ∈ A then 1 else 0 := by
  let P : Set ℕ := {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}
  let Z : Set ℕ := {a : ℕ | a ∈ A ∧ a = 0}
  have hunion : {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} = P ∪ Z := by
    ext a; rcases eq_or_ne a 0 with rfl | ha0
    · simp [P, Z, hx]
    · simp [P, Z, ha0, Nat.one_le_iff_ne_zero.mpr ha0]
  have hdisj : Disjoint P Z :=
    Set.disjoint_left.mpr fun _ haP haZ ↦ by have := haP.2.1; have := haZ.2; omega
  have hZcard : Z.ncard = if 0 ∈ A then 1 else 0 := by
    by_cases h0 : 0 ∈ A
    · have hZeq : Z = {0} := Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
      simp [h0, hZeq]
    · have hZeq : Z = ∅ := Set.ext fun _ ↦ ⟨fun ⟨haA, h⟩ ↦ False.elim (h0 (h ▸ haA)), False.elim⟩
      simp [h0, hZeq]
  rw [countingFun, hunion, Set.ncard_union_eq hdisj
    ((Set.finite_Icc 1 ⌊x⌋₊).subset fun _ ha ↦ ⟨ha.2.1, Nat.le_floor ha.2.2⟩)
    ((Set.finite_singleton 0).subset fun _ ha ↦ ha.2), Set.posRealCount_def, hZcard]

/-- For `0 ≤ x`, the counting function of `Set.univ` equals `⌊x⌋₊ + 1`. -/
theorem countingFun_univ {x : ℝ} (hx : 0 ≤ x) : countingFun Set.univ x = ⌊x⌋₊ + 1 := by
  rw [countingFun_eq_posRealCount_add hx, Set.posRealCount_eq_posNatCount_floor hx,
    Set.posNatCount_univ]; simp

/-- For `0 ≤ x`, every subset `A ⊆ ℕ` satisfies `countingFun A x ≤ ⌊x⌋₊ + 1`. -/
theorem countingFun_le_floor_add_one {A : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    countingFun A x ≤ ⌊x⌋₊ + 1 :=
  (countingFun_subset_le (Set.subset_univ A) x).trans_eq (countingFun_univ hx)

/-- If `A ⊆ ℕ` is infinite, then `countingFun A x → ∞` as `x → ∞`. -/
theorem tendsto_countingFun_atTop_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    Filter.Tendsto (countingFun A) Filter.atTop Filter.atTop := by
  classical
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Set.tendsto_posRealCount_atTop_of_infinite hA)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  rw [countingFun_eq_posRealCount_add hx]; exact Nat.le_add_right _ _

/-- For `0 < θ`, `countingFun A x = Θ(x ^ θ)` iff eventual positive constant bounds hold. -/
theorem countingFun_isTheta_iff_eventually_bounds {A : Set ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ((fun x : ℝ ↦ (countingFun A x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
        c₁ * x ^ θ ≤ (countingFun A x : ℝ) ∧ (countingFun A x : ℝ) ≤ c₂ * x ^ θ := by
  have hev_rpow := (tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (1 : ℝ))
  constructor
  · rintro ⟨hupper, hlower⟩
    obtain ⟨c₂, hc₂, hc₂_ev⟩ := hupper.exists_pos
    obtain ⟨C₁, hC₁, hC₁_ev⟩ := hlower.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hc₂_ev hC₁_ev
    refine ⟨1 / C₁, div_pos one_pos hC₁, c₂, hc₂, ?_⟩
    filter_upwards [hc₂_ev, hC₁_ev, hev_rpow] with x hx₂ hx₁ hxr
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by linarith : 0 ≤ x ^ θ)] at hx₂ hx₁
    exact ⟨by rwa [one_div_mul_eq_div, div_le_iff₀' hC₁], hx₂⟩
  · rintro ⟨c₁, hc₁, c₂, _, hev⟩
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₂, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨1 / c₁, ?_⟩⟩
    · filter_upwards [hev, hev_rpow] with x hx hxr
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith : 0 ≤ x ^ θ)]
      exact hx.2
    · filter_upwards [hev, hev_rpow] with x hx hxr
      rw [Real.norm_of_nonneg (by linarith : 0 ≤ x ^ θ), Real.norm_of_nonneg (Nat.cast_nonneg _),
        one_div_mul_eq_div, le_div_iff₀' hc₁]; exact hx.1

/-- For `0 < θ`, `countingFun A x = Θ(x ^ θ)` along `atTop` iff `A.posRealCount x = Θ(x ^ θ)`. -/
theorem countingFun_isTheta_iff_posRealCount_isTheta {A : Set ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ((fun x : ℝ ↦ (countingFun A x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) ↔
      ((fun x : ℝ ↦ (A.posRealCount x : ℝ)) =Θ[Filter.atTop] (fun x : ℝ ↦ x ^ θ)) := by
  classical
  have hev_diff : ∀ᶠ x : ℝ in Filter.atTop, (A.posRealCount x : ℝ) ≤ (countingFun A x : ℝ) ∧
      (countingFun A x : ℝ) ≤ (A.posRealCount x : ℝ) + 1 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [countingFun_eq_posRealCount_add hx]; split_ifs <;> simp
  constructor
  · intro htheta
    obtain ⟨c₁, hc₁, c₂, _, hev⟩ := (countingFun_isTheta_iff_eventually_bounds hθ).mp htheta
    have hev_big := (tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (2 / c₁))
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₂, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨2 / c₁, ?_⟩⟩
    · filter_upwards [hev, hev_diff, hev_big] with x hx hdiff hbig
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (le_trans (by positivity) hbig)]
      exact hdiff.1.trans hx.2
    · filter_upwards [hev, hev_diff, hev_big] with x hx hdiff hbig
      rw [Real.norm_of_nonneg (le_trans (by positivity) hbig),
        Real.norm_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div, le_div_iff₀' hc₁]
      linarith [(div_le_iff₀' hc₁).mp hbig, hx.1, hdiff.2]
  · rintro ⟨hup, hlow⟩
    obtain ⟨c₂, _, hc₂_ev⟩ := hup.exists_pos
    obtain ⟨C₁, hC₁, hC₁_ev⟩ := hlow.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hc₂_ev hC₁_ev
    rw [countingFun_isTheta_iff_eventually_bounds hθ]
    refine ⟨1 / C₁, div_pos one_pos hC₁, c₂ + 1, by positivity, ?_⟩
    filter_upwards [hc₂_ev, hC₁_ev, hev_diff,
      (tendsto_rpow_atTop hθ).eventually (Filter.eventually_ge_atTop (1 : ℝ))] with
      x hx₂ hx₁ hdiff hxr
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by linarith : 0 ≤ x ^ θ)] at hx₂ hx₁
    exact ⟨((one_div_mul_eq_div _ _).trans_le ((div_le_iff₀' hC₁).mpr hx₁)).trans hdiff.1,
      by linarith [hdiff.2]⟩

/-- A set `A ⊆ ℕ` is a *strongly minimal asymptotic basis of order `h`* if `A` is an asymptotic
additive basis of order `h` and `c * A(x) ^ (h - 1) ≤ E_a(x)` eventually for each `a ∈ A`. -/
def IsStronglyMinimalBasis (A : Set ℕ) (h : ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder h ∧ ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
    c * (countingFun A x : ℝ) ^ (h - 1) ≤ (countingFun (A.essentialSumset h a) x : ℝ)

/-- Definitional unfolding of `IsStronglyMinimalBasis`. -/
theorem isStronglyMinimalBasis_def (A : Set ℕ) (h : ℕ) :
    IsStronglyMinimalBasis A h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧ ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
        c * (countingFun A x : ℝ) ^ (h - 1) ≤ (countingFun (A.essentialSumset h a) x : ℝ) := by rfl

/-- Characterization of `IsStronglyMinimalBasis`. -/
@[simp, grind =]
theorem isStronglyMinimalBasis_iff {A : Set ℕ} {h : ℕ} :
    IsStronglyMinimalBasis A h ↔
      A.IsAsymptoticAddBasisOfOrder h ∧ ∀ a ∈ A, ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
        c * (countingFun A x : ℝ) ^ (h - 1) ≤ (countingFun (A.essentialSumset h a) x : ℝ) := by rfl

/-- For `h ≥ 2`, `IsStronglyMinimalBasis A h` is equivalent to
`Set.IsStronglyMinimalAsymptoticAddBasisOfOrder A h`. -/
theorem isStronglyMinimalBasis_iff_isStronglyMinimalAsymptoticAddBasisOfOrder
    {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h) :
    IsStronglyMinimalBasis A h ↔ A.IsStronglyMinimalAsymptoticAddBasisOfOrder h := by
  classical
  constructor
  · rintro ⟨hA, hmin⟩
    refine Set.IsStronglyMinimalAsymptoticAddBasisOfOrder.of_eventually_le (by omega) hA ?_
    have htend := tendsto_countingFun_atTop_of_infinite (hA.infinite (by omega))
    intro a ha; obtain ⟨c, hc, hac⟩ := hmin a ha
    let M : ℕ := max 1 (⌈2 / c⌉₊ + 1)
    refine ⟨c / 2, half_pos hc, ?_⟩
    filter_upwards [hac, htend.eventually (Filter.eventually_ge_atTop M),
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hxM hx0
    have hc1 : (1 : ℝ) ≤ (countingFun A x : ℝ) := by
      exact_mod_cast (le_max_left 1 (⌈2 / c⌉₊ + 1)).trans hxM
    have hc2 : 2 / c ≤ (countingFun A x : ℝ) := by
      have hceil : 2 / c ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
      have hMle : ((⌈2 / c⌉₊ + 1 : ℕ) : ℝ) ≤ (countingFun A x : ℝ) := by
        exact_mod_cast (le_max_right 1 (⌈2 / c⌉₊ + 1)).trans hxM
      push_cast at hMle; linarith
    have hpow_ge : (countingFun A x : ℝ) ≤ (countingFun A x : ℝ) ^ (h - 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hc1 (by omega : 1 ≤ h - 1)
    have hhalf_ge_one : 1 ≤ c / 2 * (countingFun A x : ℝ) ^ (h - 1) := by
      have hmul : 1 ≤ c / 2 * (countingFun A x : ℝ) := by
        have := mul_le_mul_of_nonneg_left hc2 (half_pos hc).le
        have hsimpl : c / 2 * (2 / c) = 1 := by field_simp
        linarith
      exact hmul.trans (mul_le_mul_of_nonneg_left hpow_ge (half_pos hc).le)
    have hpos_le_cnt : (A.posRealCount x : ℝ) ≤ (countingFun A x : ℝ) := by
      rw [countingFun_eq_posRealCount_add hx0]; exact_mod_cast Nat.le_add_right _ _
    have hE_upper : (countingFun (A.essentialSumset h a) x : ℝ) ≤
        ((A.essentialSumset h a).posRealCount x : ℝ) + 1 := by
      rw [countingFun_eq_posRealCount_add hx0]; split_ifs <;> simp
    linarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hpos_le_cnt (h - 1)) (half_pos hc).le]
  · rintro ⟨hA, hmin⟩
    have htend := Set.tendsto_posRealCount_atTop_of_infinite (hA.infinite (by omega))
    refine ⟨hA, fun a ha ↦ ?_⟩
    obtain ⟨c, hc, hac⟩ := hmin a ha
    refine ⟨c / (2 : ℝ) ^ (h - 1), div_pos hc (by positivity), ?_⟩
    filter_upwards [hac, htend.eventually (Filter.eventually_ge_atTop 1),
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx1 hx0
    have hcnt_le : (countingFun A x : ℝ) ≤ 2 * (A.posRealCount x : ℝ) := by
      rw [countingFun_eq_posRealCount_add hx0]
      have hx1' : (1 : ℝ) ≤ (A.posRealCount x : ℝ) := by exact_mod_cast hx1
      split_ifs <;> push_cast <;> linarith
    have hpow : (countingFun A x : ℝ) ^ (h - 1) ≤
        (2 : ℝ) ^ (h - 1) * (A.posRealCount x : ℝ) ^ (h - 1) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcnt_le (h - 1)).trans_eq (mul_pow _ _ _)
    have hE_le : ((A.essentialSumset h a).posRealCount x : ℝ) ≤
        (countingFun (A.essentialSumset h a) x : ℝ) := by
      rw [countingFun_eq_posRealCount_add hx0]; exact_mod_cast Nat.le_add_right _ _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (h - 1) := by positivity
    calc
      c / (2 : ℝ) ^ (h - 1) * (countingFun A x : ℝ) ^ (h - 1)
          ≤ c / (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ (h - 1) * (A.posRealCount x : ℝ) ^ (h - 1)) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hc.le h2pos.le)
      _ = c * (A.posRealCount x : ℝ) ^ (h - 1) := by field_simp
      _ ≤ (countingFun (A.essentialSumset h a) x : ℝ) := hx.le.trans hE_le

private lemma card_monotone_tuples_le_choose {F : Finset ℕ} {h : ℕ} (hh : 1 ≤ h) (hF : 1 ≤ #F) :
    {v : Fin h → ℕ | (∀ j, v j ∈ F) ∧ Monotone v}.ncard ≤ Nat.choose (#F + h - 1) h := by
  classical
  let m : ℕ := #F
  let e : Fin m ↪o ℕ := F.orderEmbOfFin rfl
  let S : Set (Fin h → ℕ) := {v : Fin h → ℕ | (∀ j, v j ∈ F) ∧ Monotone v}
  have hSfin : S.Finite :=
    (Set.Finite.pi (t := fun _ : Fin h ↦ (F : Set ℕ)) fun _ ↦ F.finite_toSet).subset
      fun _ hv j _ ↦ hv.1 j
  have hexists_idx : ∀ {n : ℕ}, n ∈ F → ∃ u : Fin m, e u = n := by
    intro n hn; have hmem : n ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    exact hmem
  let idx : (Fin h → ℕ) → Fin h → Fin m := fun v j ↦
    if hj : v j ∈ F then (hexists_idx hj).choose else ⟨0, hF⟩
  have hidx_spec : ∀ {v : Fin h → ℕ}, (∀ j, v j ∈ F) → ∀ j, e (idx v j) = v j := by
    intro v hv j; simp only [idx, hv j, ↓reduceDIte]; exact (hexists_idx (hv j)).choose_spec
  let shift : (Fin h → ℕ) → Fin h → Fin (m + h - 1) := fun v j ↦
    ⟨(idx v j : ℕ) + (j : ℕ), by have := (idx v j).2; have := j.2; omega⟩
  have hshift_strict : ∀ {v : Fin h → ℕ}, v ∈ S → StrictMono (shift v) := by
    rintro v ⟨hvF, hvmono⟩ i j hij
    change (idx v i : ℕ) + (i : ℕ) < (idx v j : ℕ) + (j : ℕ)
    have hle : idx v i ≤ idx v j := by
      rw [← e.le_iff_le, hidx_spec hvF, hidx_spec hvF]; exact hvmono hij.le
    have hle' : (idx v i : ℕ) ≤ (idx v j : ℕ) := hle
    have hlt : (i : ℕ) < (j : ℕ) := hij; omega
  let φ : (Fin h → ℕ) → Finset (Fin (m + h - 1)) := fun v ↦ Finset.univ.image (shift v)
  have hφ_mem : ∀ v ∈ hSfin.toFinset,
      φ v ∈ ((Finset.univ : Finset (Fin (m + h - 1))).powersetCard h : Set _) := by
    intro v hv; have hvS := (Set.Finite.mem_toFinset hSfin).mp hv
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (hshift_strict hvS).injective, Finset.card_fin]⟩
  have hcard_le :
      #(hSfin.toFinset) ≤ #((Finset.univ : Finset (Fin (m + h - 1))).powersetCard h) := by
    refine Finset.card_le_card_of_injOn φ hφ_mem fun v₁ hv₁ v₂ hv₂ hφeq ↦ ?_
    have hv₁S := (Set.Finite.mem_toFinset hSfin).mp hv₁
    have hv₂S := (Set.Finite.mem_toFinset hSfin).mp hv₂
    have hcard₁ : #(φ v₁) = h := (Finset.mem_powersetCard.mp (hφ_mem v₁ hv₁)).2
    have hshifteq : shift v₁ = shift v₂ :=
      (Finset.orderEmbOfFin_unique hcard₁
        (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hshift_strict hv₁S)).trans
        (Finset.orderEmbOfFin_unique hcard₁
          (fun j ↦ hφeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
          (hshift_strict hv₂S)).symm
    ext j; have hj := congrArg Fin.val (congrFun hshifteq j)
    have hidxeq : idx v₁ j = idx v₂ j := Fin.ext (by dsimp [shift] at hj; omega)
    rw [← hidx_spec hv₁S.1 j, ← hidx_spec hv₂S.1 j, hidxeq]
  rw [Finset.card_powersetCard, Finset.card_fin] at hcard_le
  rwa [Set.ncard_eq_toFinset_card S hSfin]

/-- If `A ⊆ ℕ` is an asymptotic additive basis of order `h ≥ 1`, then
`x - C ≤ C(A(x) + h - 1, h)` and `c * x ^ (1 / h) ≤ A(x)` eventually for some `C` and `c > 0`. -/
theorem asymptoticBasis_countingFun_lower {A : Set ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hA : A.IsAsymptoticAddBasisOfOrder h) :
    (∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
      x - C ≤ (Nat.choose (countingFun A x + h - 1) h : ℝ)) ∧
    (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * x ^ (1 / (h : ℝ)) ≤ (countingFun A x : ℝ)) := by
  classical
  have hev_cnt1 := (tendsto_countingFun_atTop_of_infinite (hA.infinite hh)).eventually
    (Filter.eventually_ge_atTop 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Set.isAsymptoticAddBasisOfOrder_iff_eventually.mp hA)
  have hpart1 : ∀ᶠ x : ℝ in Filter.atTop,
      x - (N₀ : ℝ) ≤ (Nat.choose (countingFun A x + h - 1) h : ℝ) := by
    filter_upwards [hev_cnt1, Filter.eventually_ge_atTop (N₀ : ℝ)] with x hx1 hxN
    have hx0 : 0 ≤ x := (Nat.cast_nonneg N₀).trans hxN
    let F : Finset ℕ := (finite_countingSet A x).toFinset
    have hFcard : #F = countingFun A x :=
      (Set.ncard_eq_toFinset_card _ (finite_countingSet A x)).symm
    let M : Set (Fin h → ℕ) := {v : Fin h → ℕ | (∀ j, v j ∈ F) ∧ Monotone v}
    have hMfin : M.Finite :=
      (Set.Finite.pi (t := fun _ : Fin h ↦ (F : Set ℕ)) fun _ ↦ F.finite_toSet).subset
        fun _ hv j _ ↦ hv.1 j
    have hsurj : (Finset.Icc N₀ ⌊x⌋₊ : Set ℕ) ⊆ (fun v : Fin h → ℕ ↦ ∑ j, v j) '' M := by
      intro n hn; simp only [Finset.coe_Icc, Set.mem_Icc] at hn
      obtain ⟨w, hwA, rfl⟩ := (Set.mem_nsmul_iff_exists_fin_sum A h n).mp (hN₀ n hn.1)
      let v : Fin h → ℕ := w ∘ Tuple.sort w
      have hvsum : ∑ j, v j = ∑ j, w j := Equiv.sum_comp (Tuple.sort w) w
      refine ⟨v, ⟨fun j ↦ (Set.Finite.mem_toFinset _).mpr ⟨hwA _, ?_⟩, Tuple.monotone_sort w⟩,
        hvsum⟩
      have hjle : v j ≤ ⌊x⌋₊ := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans (hvsum.trans_le hn.2)
      exact (Nat.cast_le.mpr hjle).trans (Nat.floor_le hx0)
    have hchoose_nat : #(Finset.Icc N₀ ⌊x⌋₊) ≤ Nat.choose (countingFun A x + h - 1) h := by
      rw [← hFcard, ← Set.ncard_coe_finset]
      exact ((Set.ncard_le_ncard hsurj (hMfin.image _)).trans (Set.ncard_image_le hMfin)).trans
        (card_monotone_tuples_le_choose hh (hFcard.symm ▸ hx1))
    have hNfloor : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hxN
    have hreal_sub : x - (N₀ : ℝ) ≤ ((⌊x⌋₊ + 1 - N₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith [Nat.lt_floor_add_one x]
    rw [Nat.card_Icc] at hchoose_nat; exact hreal_sub.trans (by exact_mod_cast hchoose_nat)
  refine ⟨⟨(N₀ : ℝ), hpart1⟩, ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  refine ⟨(1 / (2 * (h : ℝ) ^ h)) ^ (1 / (h : ℝ)), by positivity, ?_⟩
  filter_upwards [hpart1, hev_cnt1,
    Filter.eventually_ge_atTop (max (1 : ℝ) (2 * (N₀ : ℝ)))] with x hx hx1 hxmax
  have hx_ge1 : 1 ≤ x := (le_max_left _ _).trans hxmax
  have hx_ge2N : 2 * (N₀ : ℝ) ≤ x := (le_max_right _ _).trans hxmax
  let m : ℕ := countingFun A x
  have hm_lin : m + h - 1 ≤ h * m := by
    calc
      m + h - 1 = (h - 1) * 1 + m := by omega
      _ ≤ (h - 1) * m + m := Nat.add_le_add_right (Nat.mul_le_mul_left (h - 1) hx1) m
      _ = (h - 1 + 1) * m := by ring
      _ = h * m := by rw [Nat.sub_add_cancel hh]
  have hchoose_self : Nat.choose (m + h - 1) h ≤ (m + h - 1) ^ h := by
    refine le_trans ?_ (Nat.descFactorial_le_pow (m + h - 1) h)
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have hchoose_pow : Nat.choose (m + h - 1) h ≤ h ^ h * m ^ h := by
    simpa only [Nat.mul_pow] using hchoose_self.trans (Nat.pow_le_pow_left hm_lin h)
  have hdiv : 1 / (2 * (h : ℝ) ^ h) * x ≤ (m : ℝ) ^ h := by
    have hcast : (Nat.choose (m + h - 1) h : ℝ) ≤ (h : ℝ) ^ h * (m : ℝ) ^ h := by
      exact_mod_cast hchoose_pow
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ) ^ h)]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / (h : ℝ))
  rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast (m : ℝ) h,
    ← Real.rpow_mul (Nat.cast_nonneg m), mul_one_div_cancel hh_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- If `A ⊆ ℕ` is a strongly minimal asymptotic basis of order `h ≥ 2`, then `E_a(x) ≤ x + 1` for
all `a ∈ A` and `x ≥ 0`, and `A(x) ≤ C * x ^ (1 / (h - 1))` eventually for some `C > 0`. -/
theorem stronglyMinimalBasis_countingFun_upper {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hA : IsStronglyMinimalBasis A h) :
    (∀ a ∈ A, ∀ x : ℝ, 0 ≤ x → (countingFun (A.essentialSumset h a) x : ℝ) ≤ x + 1) ∧
    (∃ C > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      (countingFun A x : ℝ) ≤ C * x ^ (1 / ((h - 1 : ℕ) : ℝ))) := by
  have hupper : ∀ a ∈ A, ∀ x : ℝ, 0 ≤ x →
      (countingFun (A.essentialSumset h a) x : ℝ) ≤ x + 1 := by
    intro a _ x hx
    have h1 : (countingFun (A.essentialSumset h a) x : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact_mod_cast countingFun_le_floor_add_one (A := A.essentialSumset h a) hx
    linarith [Nat.floor_le hx]
  refine ⟨hupper, ?_⟩
  obtain ⟨a, ha⟩ := (hA.1.infinite (by omega)).nonempty
  obtain ⟨c, hc, hac⟩ := hA.2 a ha
  let p : ℕ := h - 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  refine ⟨(2 / c) ^ (1 / (p : ℝ)), by positivity, ?_⟩
  filter_upwards [hac, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have hpow : (countingFun A x : ℝ) ^ p ≤ 2 / c * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [hupper a ha x hx0]
  have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (p : ℝ))
  rw [← Real.rpow_natCast (countingFun A x : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.mul_rpow (by positivity) hx0] at hrpow
  exact hrpow

/-- For `h ≥ 2`, `Set.univ` is not a strongly minimal asymptotic basis of order `h`. -/
theorem not_isStronglyMinimalBasis_univ {h : ℕ} (hh : 2 ≤ h) :
    ¬ IsStronglyMinimalBasis Set.univ h := by
  rw [isStronglyMinimalBasis_iff_isStronglyMinimalAsymptoticAddBasisOfOrder hh]
  exact fun hsm ↦ Set.not_isMinimalAsymptoticAddBasisOfOrder_univ (by omega)
    (hsm.isMinimalAsymptoticAddBasisOfOrder hh)

/-! ### 2. Discrete Integer Intervals, `ℕ`/`ℤ` Finset Bridges, and Boundary Distance -/

/-- Discrete integer interval `[u, v] ∩ ℤ` represented as `Finset.Icc ⌈u⌉ ⌊v⌋`. -/
noncomputable def intInterval (u v : ℝ) : Finset ℤ := Finset.Icc ⌈u⌉ ⌊v⌋

/-- Definitional unfolding of `intInterval`. -/
theorem intInterval_def (u v : ℝ) : intInterval u v = Finset.Icc ⌈u⌉ ⌊v⌋ := by rfl

/-- An integer `z` belongs to `intInterval u v` if and only if `u ≤ (z : ℝ) ∧ (z : ℝ) ≤ v`. -/
@[simp, grind =]
theorem mem_intInterval {u v : ℝ} {z : ℤ} :
    z ∈ intInterval u v ↔ u ≤ (z : ℝ) ∧ (z : ℝ) ≤ v := by
  rw [intInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- Nested real endpoints induce inclusion of discrete integer intervals. -/
theorem intInterval_subset_intInterval {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    intInterval u₁ v₁ ⊆ intInterval u₂ v₂ := fun _ hz ↦
  mem_intInterval.mpr ⟨hu.trans (mem_intInterval.mp hz).1, (mem_intInterval.mp hz).2.trans hv⟩

private lemma lt_card_intInterval (u v : ℝ) : v - u - 1 < (#(intInterval u v) : ℝ) := by
  rw [intInterval, Int.card_Icc]
  have hceil := Int.ceil_lt_add_one u; have hfloor := Int.sub_one_lt_floor v
  by_cases hle : ⌈u⌉ ≤ ⌊v⌋
  · have hcast : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℕ) : ℝ) = (⌊v⌋ : ℝ) + 1 - (⌈u⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉)
    rw [hcast]; linarith
  · have hltR : (⌊v⌋ : ℝ) + 1 ≤ (⌈u⌉ : ℝ) := by exact_mod_cast (by omega : ⌊v⌋ + 1 ≤ ⌈u⌉)
    rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]; linarith

/-- Lower bound `v - u - 1 ≤ #(intInterval u v)` valid for all real `u, v : ℝ`. -/
theorem card_intInterval_lower (u v : ℝ) : v - u - 1 ≤ (#(intInterval u v) : ℝ) :=
  (lt_card_intInterval u v).le

/-- Whenever `1 ≤ v - u`, the discrete interval `intInterval u v` is nonempty. -/
theorem intInterval_nonempty_of_one_le_sub {u v : ℝ} (h : 1 ≤ v - u) :
    (intInterval u v).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have hlt := lt_card_intInterval u v
  rw [hemp, Finset.card_empty, Nat.cast_zero] at hlt; linarith

/-- Upper bound `#(intInterval u v) ≤ v - u + 1` whenever `u ≤ v`. -/
theorem card_intInterval_upper {u v : ℝ} (huv : u ≤ v) :
    (#(intInterval u v) : ℝ) ≤ v - u + 1 := by
  by_cases h : ⌈u⌉ ≤ ⌊v⌋
  · rw [intInterval, Int.card_Icc]
    have hcast : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℕ) : ℝ) = (⌊v⌋ : ℝ) + 1 - (⌈u⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉)
    rw [hcast]; linarith [Int.le_ceil u, Int.floor_le v]
  · rw [intInterval, Finset.Icc_eq_empty h, Finset.card_empty, Nat.cast_zero]; linarith

/-- If `0 ≤ u`, every integer in `intInterval u v` is nonnegative. -/
theorem intInterval_nonneg {u v : ℝ} (hu : 0 ≤ u) : ∀ z ∈ intInterval u v, 0 ≤ z := fun _ hz ↦ by
  exact_mod_cast hu.trans (mem_intInterval.mp hz).1

/-- Canonical embedding of a `Finset ℕ` into `Finset ℤ` via `Nat.cast`. -/
def toIntFinset (S : Finset ℕ) : Finset ℤ := S.map ⟨Nat.cast, Nat.cast_injective⟩

/-- Projection of a `Finset ℤ` to `Finset ℕ` via `Int.toNat`. -/
def toNatFinset (S : Finset ℤ) : Finset ℕ := S.image Int.toNat

/-- Definitional unfolding of `toIntFinset`. -/
theorem toIntFinset_def (S : Finset ℕ) :
    toIntFinset S = S.map ⟨Nat.cast, Nat.cast_injective⟩ := by rfl

/-- Definitional unfolding of `toNatFinset`. -/
theorem toNatFinset_def (S : Finset ℤ) : toNatFinset S = S.image Int.toNat := by rfl

/-- Membership characterization for `toIntFinset`. -/
@[simp]
theorem mem_toIntFinset {S : Finset ℕ} {z : ℤ} :
    z ∈ toIntFinset S ↔ ∃ n ∈ S, (n : ℤ) = z := by simp [toIntFinset]

/-- `toIntFinset` preserves cardinality. -/
@[simp]
theorem card_toIntFinset (S : Finset ℕ) : #(toIntFinset S) = #S := Finset.card_map _

/-- Every element of `toIntFinset S` is nonnegative. -/
theorem toIntFinset_nonneg (S : Finset ℕ) : ∀ z ∈ toIntFinset S, 0 ≤ z := by
  intro z hz; obtain ⟨n, _, rfl⟩ := mem_toIntFinset.mp hz; exact Nat.cast_nonneg n

/-- `toIntFinset` commutes with binary union. -/
theorem toIntFinset_union (S₁ S₂ : Finset ℕ) :
    toIntFinset (S₁ ∪ S₂) = toIntFinset S₁ ∪ toIntFinset S₂ := by
  classical exact Finset.map_union _ _

/-- `toIntFinset` commutes with set difference. -/
theorem toIntFinset_sdiff (S₁ S₂ : Finset ℕ) :
    toIntFinset (S₁ \ S₂) = toIntFinset S₁ \ toIntFinset S₂ := by
  classical exact Finset.map_sdiff _ _

/-- `toIntFinset` sends `{n}` to `{(n : ℤ)}`. -/
theorem toIntFinset_singleton (n : ℕ) : toIntFinset {n} = {(n : ℤ)} := Finset.map_singleton _ n

/-- `toIntFinset` commutes with Minkowski addition of finsets. -/
theorem toIntFinset_add (S₁ S₂ : Finset ℕ) :
    toIntFinset (S₁ + S₂) = toIntFinset S₁ + toIntFinset S₂ := by
  classical
  ext z; simp only [mem_toIntFinset, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, (b : ℤ), ⟨b, hb, rfl⟩, Nat.cast_add a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (Nat.cast_add a b).symm⟩

/-- `toIntFinset` commutes with iterated Minkowski sumsets `n • S`. -/
theorem toIntFinset_nsmul (n : ℕ) (S : Finset ℕ) :
    toIntFinset (n • S) = n • toIntFinset S := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact toIntFinset_singleton 0
  | succ n ih => rw [succ_nsmul, succ_nsmul, toIntFinset_add, ih]

/-- On a finset `S : Finset ℤ` of nonnegative integers, `toIntFinset (toNatFinset S) = S`. -/
theorem toIntFinset_toNatFinset_of_nonneg {S : Finset ℤ} (hS : ∀ z ∈ S, 0 ≤ z) :
    toIntFinset (toNatFinset S) = S := by
  ext z; simp only [mem_toIntFinset, toNatFinset, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [Int.toNat_of_nonneg (hS w hw)]
  · intro hz; exact ⟨z.toNat, ⟨z, hz, rfl⟩, Int.toNat_of_nonneg (hS z hz)⟩

/-- On a finset `S : Finset ℤ` of nonnegative integers, `toNatFinset` preserves cardinality. -/
theorem card_toNatFinset_of_nonneg {S : Finset ℤ} (hS : ∀ z ∈ S, 0 ≤ z) :
    #(toNatFinset S) = #S := by
  rw [← card_toIntFinset (toNatFinset S), toIntFinset_toNatFinset_of_nonneg hS]

/-- On a finset `S : Finset ℤ` of nonnegative integers, `n ∈ toNatFinset S ↔ (n : ℤ) ∈ S`. -/
theorem mem_toNatFinset_of_nonneg {S : Finset ℤ} (hS : ∀ z ∈ S, 0 ≤ z) {n : ℕ} :
    n ∈ toNatFinset S ↔ (n : ℤ) ∈ S := by
  have hcast : ((n : ℤ) ∈ toIntFinset (toNatFinset S)) ↔ n ∈ toNatFinset S := by simp
  rw [← hcast, toIntFinset_toNatFinset_of_nonneg hS]

/-- Real midpoint `(u + v) / 2` of an integer interval `[u, v]`. -/
noncomputable def intervalMid (u v : ℤ) : ℝ := ((u : ℝ) + (v : ℝ)) / 2

/-- Definitional unfolding of `intervalMid`. -/
theorem intervalMid_def (u v : ℤ) : intervalMid u v = ((u : ℝ) + (v : ℝ)) / 2 := by rfl

/-- Boundary `{u, v}` of a closed integer interval with endpoints `u, v : ℤ`. -/
def intervalBoundary (u v : ℤ) : Finset ℤ := {u, v}

/-- Definitional unfolding of `intervalBoundary`. -/
theorem intervalBoundary_def (u v : ℤ) : intervalBoundary u v = {u, v} := by rfl

/-- Membership characterization for `intervalBoundary`. -/
@[simp, grind =]
theorem mem_intervalBoundary {u v x : ℤ} : x ∈ intervalBoundary u v ↔ x = u ∨ x = v := by
  simp [intervalBoundary]

/-- Distance `min {|x - y| : x ∈ S, y ∈ {u, v}}` from a nonempty `S : Finset ℤ` to `{u, v}`
(defaulting to `0` when `S = ∅`). -/
def distToBoundary (S : Finset ℤ) (u v : ℤ) : ℤ :=
  if h : S.Nonempty then
    ((S ×ˢ intervalBoundary u v).image (fun p ↦ |p.1 - p.2|)).min'
      ((h.product ⟨u, by simp [intervalBoundary]⟩).image _)
  else 0

/-- For a nonempty `S : Finset ℤ`, `d ≤ distToBoundary S u v` holds if and only if every `x ∈ S`
is at distance at least `d` from both `u` and `v`. -/
theorem le_distToBoundary_iff {S : Finset ℤ} (hS : S.Nonempty) {u v d : ℤ} :
    d ≤ distToBoundary S u v ↔ ∀ x ∈ S, d ≤ |x - u| ∧ d ≤ |x - v| := by
  rw [distToBoundary]; split_ifs; rw [Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_product, mem_intervalBoundary, Prod.exists]
  exact ⟨fun h x hx ↦ ⟨h |x - u| ⟨x, u, ⟨hx, Or.inl rfl⟩, rfl⟩,
      h |x - v| ⟨x, v, ⟨hx, Or.inr rfl⟩, rfl⟩⟩,
    by rintro h _ ⟨x, y, ⟨hx, rfl | rfl⟩, rfl⟩; exacts [(h x hx).1, (h x hx).2]⟩

/-! ### 3. Prefix Prime Products, Rapidly Growing Primes, and Residue-Isolation Conditions -/

/-- Prefix product `Q_i = ∏_{1 ≤ ν ≤ i} q_ν` of an arithmetic sequence `q : ℕ → ℕ`. -/
def primeProd (q : ℕ → ℕ) (i : ℕ) : ℕ := ∏ ν ∈ Finset.Icc 1 i, q ν

/-- Definitional unfolding of `primeProd`. -/
theorem primeProd_def (q : ℕ → ℕ) (i : ℕ) : primeProd q i = ∏ ν ∈ Finset.Icc 1 i, q ν := by rfl

/-- Empty prefix product `primeProd q 0 = 1`. -/
@[simp]
theorem primeProd_zero (q : ℕ → ℕ) : primeProd q 0 = 1 := by simp [primeProd]

/-- Singleton prefix product `primeProd q 1 = q 1`. -/
@[simp]
theorem primeProd_one (q : ℕ → ℕ) : primeProd q 1 = q 1 := by simp [primeProd]

/-- Step recurrence `primeProd q (i + 1) = primeProd q i * q (i + 1)`. -/
theorem primeProd_succ (q : ℕ → ℕ) (i : ℕ) :
    primeProd q (i + 1) = primeProd q i * q (i + 1) := by
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext ν; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [primeProd, primeProd, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Every factor `q ν` with `1 ≤ ν ≤ i` divides `primeProd q i`. -/
theorem dvd_primeProd (q : ℕ → ℕ) {ν i : ℕ} (h1 : 1 ≤ ν) (h2 : ν ≤ i) : q ν ∣ primeProd q i :=
  Finset.dvd_prod_of_mem q (Finset.mem_Icc.mpr ⟨h1, h2⟩)

/-- If `q ν > 0` for `1 ≤ ν ≤ i`, then `primeProd q i > 0`. -/
theorem primeProd_pos {q : ℕ → ℕ} {i : ℕ} (hq : ∀ ν ∈ Finset.Icc 1 i, 0 < q ν) :
    0 < primeProd q i := Finset.prod_pos hq

/-- If `1 ≤ q ν` for `1 ≤ ν ≤ j` and `i ≤ j`, then `primeProd q i ≤ primeProd q j`. -/
theorem primeProd_mono {q : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j)
    (hq : ∀ ν ∈ Finset.Icc 1 j, 1 ≤ q ν) : primeProd q i ≤ primeProd q j :=
  Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Icc_subset_Icc_right hij)
    (fun _ _ ↦ Nat.zero_le _) (fun ν hν _ ↦ hq ν hν)

/-- If `q 1, ..., q (k + 1)` are pairwise distinct primes, then `primeProd q k` is coprime to
`q (k + 1)`. -/
theorem coprime_primeProd_succ {q : ℕ → ℕ} {k : ℕ}
    (hprime : ∀ i ∈ Finset.Icc 1 (k + 1), Nat.Prime (q i))
    (hinj : ∀ i ∈ Finset.Icc 1 (k + 1), ∀ j ∈ Finset.Icc 1 (k + 1), i ≠ j → q i ≠ q j) :
    Nat.Coprime (primeProd q k) (q (k + 1)) := by
  classical
  have hprod : ∀ S : Finset ℕ, (∀ i ∈ S, Nat.Coprime (q i) (q (k + 1))) →
      Nat.Coprime (∏ i ∈ S, q i) (q (k + 1)) := fun S ↦
    Finset.induction_on S (by simp) fun a s ha ih h ↦ by
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul_left
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  refine hprod (Finset.Icc 1 k) fun i hi ↦ ?_
  have hi_mem : i ∈ Finset.Icc 1 (k + 1) := Finset.Icc_subset_Icc_right (Nat.le_succ k) hi
  have hk_mem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  exact (Nat.coprime_primes (hprime i hi_mem) (hprime (k + 1) hk_mem)).mpr
    (hinj i hi_mem (k + 1) hk_mem (by have := (Finset.mem_Icc.mp hi).2; omega))

/-- Rapidly growing sequence `q 1, ..., q N` of pairwise distinct primes satisfying `q_i > q_0`,
`q_i ^ (-1 / h) < 2 ^ (-i - 10)`, and `C_* * Q_i ^ 4 < q_{i + 1}` for `1 ≤ i < N`. -/
def PrimeGrowthSeq (h : ℕ) (q₀ Cstar : ℝ) (N : ℕ) (q : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 N, Nat.Prime (q i)) ∧
    (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → q i ≠ q j) ∧
    (∀ i ∈ Finset.Icc 1 N, q₀ < (q i : ℝ)) ∧
    (∀ i ∈ Finset.Icc 1 N, (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) < (2 : ℝ) ^ (-(i : ℝ) - 10)) ∧
    (∀ i, 1 ≤ i → i < N → Cstar * (primeProd q i : ℝ) ^ 4 < (q (i + 1) : ℝ))

/-- Definitional unfolding of `PrimeGrowthSeq`. -/
theorem primeGrowthSeq_def (h : ℕ) (q₀ Cstar : ℝ) (N : ℕ) (q : ℕ → ℕ) :
    PrimeGrowthSeq h q₀ Cstar N q ↔
      (∀ i ∈ Finset.Icc 1 N, Nat.Prime (q i)) ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → q i ≠ q j) ∧
        (∀ i ∈ Finset.Icc 1 N, q₀ < (q i : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 N, (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) < (2 : ℝ) ^ (-(i : ℝ) - 10)) ∧
        (∀ i, 1 ≤ i → i < N → Cstar * (primeProd q i : ℝ) ^ 4 < (q (i + 1) : ℝ)) := by rfl

/-- Characterization of `PrimeGrowthSeq`. -/
@[simp]
theorem primeGrowthSeq_iff {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ} :
    PrimeGrowthSeq h q₀ Cstar N q ↔
      (∀ i ∈ Finset.Icc 1 N, Nat.Prime (q i)) ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → q i ≠ q j) ∧
        (∀ i ∈ Finset.Icc 1 N, q₀ < (q i : ℝ)) ∧
        (∀ i ∈ Finset.Icc 1 N, (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) < (2 : ℝ) ^ (-(i : ℝ) - 10)) ∧
        (∀ i, 1 ≤ i → i < N → Cstar * (primeProd q i : ℝ) ^ 4 < (q (i + 1) : ℝ)) := by rfl

/-- Under `PrimeGrowthSeq` and `h ≥ 2`, `2 ^ (h * (i + 10)) < q i` for `1 ≤ i ≤ N`. -/
theorem PrimeGrowthSeq.two_pow_lt {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ}
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hh : 2 ≤ h) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (2 : ℝ) ^ (h * (i + 10)) < (q i : ℝ) := by
  have hi : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi1, hiN⟩
  have hqi_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (hq.1 i hi).pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hmul : (2 : ℝ) ^ ((i : ℝ) + 10) < (q i : ℝ) ^ (1 / (h : ℝ)) := by
    have hstep := mul_lt_mul_of_pos_right (hq.2.2.2.1 i hi)
      (by positivity : (0 : ℝ) < (q i : ℝ) ^ (1 / (h : ℝ)) * (2 : ℝ) ^ ((i : ℝ) + 10))
    rw [← mul_assoc, ← Real.rpow_add hqi_pos, show -(1 : ℝ) / (h : ℝ) + 1 / (h : ℝ) = 0 by ring,
      Real.rpow_zero, one_mul, mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -(i : ℝ) - 10 + ((i : ℝ) + 10) = 0 by ring, Real.rpow_zero, mul_one] at hstep
    exact hstep
  have hpow := pow_lt_pow_left₀ hmul (by positivity) (by omega : h ≠ 0)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((i : ℝ) + 10)) h,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show ((i : ℝ) + 10) * (h : ℝ) = ((h * (i + 10) : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    ← Real.rpow_natCast ((q i : ℝ) ^ (1 / (h : ℝ))) h, ← Real.rpow_mul hqi_pos.le,
    one_div_mul_cancel hh_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- Under `PrimeGrowthSeq` and `h ≥ 2`, every `q i` (`1 ≤ i ≤ N`) satisfies `5 ≤ q i`. -/
theorem PrimeGrowthSeq.five_le {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ}
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hh : 2 ≤ h) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    5 ≤ q i := by
  have h5 : (5 : ℝ) < (q i : ℝ) :=
    (lt_of_lt_of_le (by norm_num : (5 : ℝ) < (2 : ℝ) ^ 22)
      (pow_le_pow_right₀ (by norm_num) (by nlinarith : 22 ≤ h * (i + 10)))).trans
      (hq.two_pow_lt hh hi1 hiN)
  exact_mod_cast h5.le

/-- Under `PrimeGrowthSeq` and `h ≥ 2`, every `q i` (`1 ≤ i ≤ N`) satisfies `2 < q i`. -/
theorem PrimeGrowthSeq.odd {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ}
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hh : 2 ≤ h) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    2 < q i := by have := hq.five_le hh hi1 hiN; omega

/-- Under `PrimeGrowthSeq`, `1 ≤ Cstar`, and `h ≥ 2`, `q` is strictly increasing on `[1, N]`. -/
theorem PrimeGrowthSeq.strictMono {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ}
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hC : 1 ≤ Cstar) (hh : 2 ≤ h) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjN : j ≤ N) : q i < q j := by
  have hstep : ∀ m, 1 ≤ m → m < N → q m < q (m + 1) := by
    intro m hm1 hmN
    have hqm5 : 5 ≤ q m := hq.five_le hh hm1 hmN.le
    have hpos : 0 < primeProd q m := primeProd_pos fun ν hν ↦
      (hq.1 ν (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hν).1,
        (Finset.mem_Icc.mp hν).2.trans hmN.le⟩)).pos
    have hdvdR : (q m : ℝ) ≤ (primeProd q m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hpos (dvd_primeProd q hm1 le_rfl)
    have hpow4_nat : q m < q m ^ 4 := by
      have h3 : 5 ^ 3 ≤ q m ^ 3 := Nat.pow_le_pow_left hqm5 3
      calc
        q m = q m * 1 := (Nat.mul_one _).symm
        _ < q m * q m ^ 3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = q m ^ 4 := by ring
    have hltR : (q m : ℝ) < (q (m + 1) : ℝ) :=
      ((by exact_mod_cast hpow4_nat : (q m : ℝ) < (q m : ℝ) ^ 4).trans_le
        ((pow_le_pow_left₀ (by positivity) hdvdR 4).trans
          (le_mul_of_one_le_left (by positivity) hC))).trans (hq.2.2.2.2 m hm1 hmN)
    exact_mod_cast hltR
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hstep i hi1 (by omega)
    · exact (ih hlt (by omega)).trans (hstep j (by omega) (by omega))

/-- Pairwise residue-isolation condition on `B = {e_1, ..., e_N}`: `e_1, ..., e_N` are pairwise
distinct and `B ∩ (e_i + q_i ℤ) = {e_i}` for every `1 ≤ i ≤ N`. -/
def PairwiseResidueIsolated (N : ℕ) (e q : ℕ → ℕ) (B : Finset ℕ) : Prop :=
  B = (Finset.Icc 1 N).image e ∧
    (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → e i ≠ e j) ∧
    ∀ i ∈ Finset.Icc 1 N, ∀ b ∈ B, (b : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → b = e i

/-- Definitional unfolding of `PairwiseResidueIsolated`. -/
theorem pairwiseResidueIsolated_def (N : ℕ) (e q : ℕ → ℕ) (B : Finset ℕ) :
    PairwiseResidueIsolated N e q B ↔
      B = (Finset.Icc 1 N).image e ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → e i ≠ e j) ∧
        ∀ i ∈ Finset.Icc 1 N, ∀ b ∈ B, (b : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → b = e i := by rfl

/-- Characterization of `PairwiseResidueIsolated`. -/
@[simp]
theorem pairwiseResidueIsolated_iff {N : ℕ} {e q : ℕ → ℕ} {B : Finset ℕ} :
    PairwiseResidueIsolated N e q B ↔
      B = (Finset.Icc 1 N).image e ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → e i ≠ e j) ∧
        ∀ i ∈ Finset.Icc 1 N, ∀ b ∈ B, (b : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → b = e i := by rfl

/-- Maximal index `k ∈ [1, N]` satisfying `primeProd q k ≤ bound` (defaulting to `0` if empty). -/
noncomputable def maxProdIndex (N : ℕ) (q : ℕ → ℕ) (bound : ℝ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i ↦ (primeProd q i : ℝ) ≤ bound)).max.unbotD 0

/-- Definitional unfolding of `maxProdIndex`. -/
theorem maxProdIndex_def (N : ℕ) (q : ℕ → ℕ) (bound : ℝ) :
    maxProdIndex N q bound =
      ((Finset.Icc 1 N).filter (fun i ↦ (primeProd q i : ℝ) ≤ bound)).max.unbotD 0 := by rfl

/-- Specification of `k = maxProdIndex N q bound` when `1 ≤ N` and `primeProd q 1 ≤ bound`. -/
theorem maxProdIndex_spec {N : ℕ} {q : ℕ → ℕ} {bound : ℝ}
    (hN : 1 ≤ N) (h1 : (primeProd q 1 : ℝ) ≤ bound) :
    1 ≤ maxProdIndex N q bound ∧ maxProdIndex N q bound ≤ N ∧
      (primeProd q (maxProdIndex N q bound) : ℝ) ≤ bound ∧
      (∀ i ∈ Finset.Icc 1 N, (primeProd q i : ℝ) ≤ bound → i ≤ maxProdIndex N q bound) ∧
      (maxProdIndex N q bound < N → bound < (primeProd q (maxProdIndex N q bound + 1) : ℝ)) := by
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun i ↦ (primeProd q i : ℝ) ≤ bound)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, h1⟩
  have hS : S.Nonempty := ⟨1, h1S⟩
  have heq : maxProdIndex N q bound = S.max' hS := by
    rw [maxProdIndex, ← Finset.coe_max' hS, WithBot.unbotD_coe]
  rw [heq]
  obtain ⟨hIcc, hbound⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hdom : ∀ i ∈ Finset.Icc 1 N, (primeProd q i : ℝ) ≤ bound → i ≤ S.max' hS :=
    fun i hi hib ↦ Finset.le_max' S i (Finset.mem_filter.mpr ⟨hi, hib⟩)
  refine ⟨Finset.le_max' S 1 h1S, (Finset.mem_Icc.mp hIcc).2, hbound, hdom, fun hlt ↦ ?_⟩
  by_contra hnot
  have := hdom (S.max' hS + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (le_of_not_gt hnot)
  omega

/-- Prefix residue-avoidance condition on `x : ℤ`: `x ≢ e_i (mod q_i)` for `1 ≤ i ≤ k`, and
`x ≢ e_{k + 1} (mod q_{k + 1})` whenever `k < N` and `q_{k + 1} ≤ 2 * L`. -/
def AvoidsPrefixResidues (N k : ℕ) (e q : ℕ → ℕ) (L : ℝ) (x : ℤ) : Prop :=
  (∀ i ∈ Finset.Icc 1 k, ¬ (x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) ∧
    (k < N → (q (k + 1) : ℝ) ≤ 2 * L → ¬ (x ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)]))

/-- Definitional unfolding of `AvoidsPrefixResidues`. -/
theorem avoidsPrefixResidues_def (N k : ℕ) (e q : ℕ → ℕ) (L : ℝ) (x : ℤ) :
    AvoidsPrefixResidues N k e q L x ↔
      (∀ i ∈ Finset.Icc 1 k, ¬ (x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) ∧
        (k < N → (q (k + 1) : ℝ) ≤ 2 * L → ¬ (x ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])) := by
  rfl

/-- Characterization of `AvoidsPrefixResidues`. -/
@[simp, grind =]
theorem avoidsPrefixResidues_iff {N k : ℕ} {e q : ℕ → ℕ} {L : ℝ} {x : ℤ} :
    AvoidsPrefixResidues N k e q L x ↔
      (∀ i ∈ Finset.Icc 1 k, ¬ (x ≡ (e i : ℤ) [ZMOD (q i : ℤ)])) ∧
        (k < N → (q (k + 1) : ℝ) ≤ 2 * L → ¬ (x ≡ (e (k + 1) : ℤ) [ZMOD (q (k + 1) : ℤ)])) := by
  rfl

/-- Non-vacuity witness: for every `h ≥ 1` and real parameters `q₀, Cstar`, there exists `q`
satisfying `PrimeGrowthSeq h q₀ Cstar 1 q` and `PairwiseResidueIsolated 1 (fun _ ↦ 0) q {0}`. -/
theorem exists_primeGrowthSeq_one {h : ℕ} (hh : 1 ≤ h) (q₀ Cstar : ℝ) :
    ∃ q : ℕ → ℕ, PrimeGrowthSeq h q₀ Cstar 1 q ∧
      PairwiseResidueIsolated 1 (fun _ ↦ 0) q {0} := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max (⌈q₀⌉₊ + 1) (2 ^ (11 * h) + 1))
  refine ⟨fun _ ↦ p, ⟨fun _ _ ↦ hp, ?_, ?_, ?_, fun _ h1 h2 ↦ by omega⟩,
    ⟨by simp, ?_, fun _ _ _ hb _ ↦ Finset.mem_singleton.mp hb⟩⟩
  · intro i hi j hj hij
    rw [Finset.Icc_self, Finset.mem_singleton] at hi hj; exact (hij (hi.trans hj.symm)).elim
  · intro _ _
    have hp1 : ((⌈q₀⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left _ _).trans hpB
    exact (Nat.le_ceil q₀).trans_lt ((by exact_mod_cast Nat.lt_succ_self ⌈q₀⌉₊ :
      (⌈q₀⌉₊ : ℝ) < ((⌈q₀⌉₊ + 1 : ℕ) : ℝ)).trans_le hp1)
  · intro i hi
    rw [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi
    have hp2 : 2 ^ (11 * h) < p := by
      have := (le_max_right (⌈q₀⌉₊ + 1) (2 ^ (11 * h) + 1)).trans hpB; omega
    have hp2R : ((2 : ℝ) ^ 11) ^ h < (p : ℝ) := by
      have : ((2 ^ (11 * h) : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      rwa [Nat.cast_pow, Nat.cast_ofNat, pow_mul] at this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hrpow := Real.rpow_lt_rpow (by positivity) hp2R (by positivity : 0 < 1 / (h : ℝ))
    rw [← Real.rpow_natCast ((2 : ℝ) ^ 11) h, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hh_pos.ne', Real.rpow_one,
      show (2 : ℝ) ^ 11 = (2 : ℝ) ^ (11 : ℝ) by norm_num] at hrpow
    have hinv := inv_strictAnti₀ (by positivity) hrpow
    have h1 : (p : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) = ((p : ℝ) ^ (1 / (h : ℝ)))⁻¹ := by
      rw [neg_div, Real.rpow_neg hp_pos.le]
    have h2 : (2 : ℝ) ^ (-(1 : ℝ) - 10) = ((2 : ℝ) ^ (11 : ℝ))⁻¹ := by
      rw [show -(1 : ℝ) - 10 = -(11 : ℝ) by ring, Real.rpow_neg (by positivity)]
    simpa only [Nat.cast_one, h1, h2] using hinv
  · intro i hi j hj hij
    rw [Finset.Icc_self, Finset.mem_singleton] at hi hj; exact (hij (hi.trans hj.symm)).elim

/-! ### 4. Quantitative Prime-Product Bounds and Residue-Class Isolation -/

/-- Exponential lower bounds `2 ^ (h * ∑_{1 ≤ i ≤ k} (i + 10)) < Q_k` and
`2 ^ ((h / 2) * k ^ 2) ≤ 2 ^ (h * ∑_{1 ≤ i ≤ k} (i + 10))` for `1 ≤ k ≤ N`. -/
theorem lem21_prod_lower {h : ℕ} {q₀ Cstar : ℝ} {N k : ℕ} {q : ℕ → ℕ}
    (hh : 2 ≤ h) (hq : PrimeGrowthSeq h q₀ Cstar N q) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (2 : ℝ) ^ (h * ∑ i ∈ Finset.Icc 1 k, (i + 10)) < (primeProd q k : ℝ) ∧
      (2 : ℝ) ^ (((h : ℝ) / 2) * (k : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (h * ∑ i ∈ Finset.Icc 1 k, (i + 10)) := by
  have hprod_lt :
      ∏ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ (h * (i + 10)) < ∏ i ∈ Finset.Icc 1 k, (q i : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity)
      (fun i hi ↦ hq.two_pow_lt hh (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hkN))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at hprod_lt
  have hrhs_eq : ∏ i ∈ Finset.Icc 1 k, (q i : ℝ) = (primeProd q k : ℝ) := by simp [primeProd]
  refine ⟨hrhs_eq ▸ hprod_lt, ?_⟩
  have hsq : ∀ m : ℕ, m ^ 2 ≤ 2 * ∑ i ∈ Finset.Icc 1 m, (i + 10) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; nlinarith
  have hexp_le :
      ((h : ℝ) / 2) * (k : ℝ) ^ 2 ≤ ((h * ∑ i ∈ Finset.Icc 1 k, (i + 10) : ℕ) : ℝ) := by
    have hnat : h * k ^ 2 ≤ 2 * (h * ∑ i ∈ Finset.Icc 1 k, (i + 10)) := by
      have := Nat.mul_le_mul_left h (hsq k); linarith
    have hreal : (h : ℝ) * (k : ℝ) ^ 2 ≤ 2 * ((h * ∑ i ∈ Finset.Icc 1 k, (i + 10) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans_eq (Real.rpow_natCast _ _)

/-- Uniform Euler-product bound `∏_{1 ≤ i ≤ N} (1 + q_i ^ (-1 / h)) < exp(2 ^ (-10))` and
reciprocal-sum bound `∑_{1 ≤ i ≤ N} 1 / q_i < 2 ^ (-10)`. -/
theorem lem21_euler_bound {h : ℕ} {q₀ Cstar : ℝ} {N : ℕ} {q : ℕ → ℕ}
    (hh : 2 ≤ h) (hq : PrimeGrowthSeq h q₀ Cstar N q) :
    ∏ i ∈ Finset.Icc 1 N, (1 + (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ))) <
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) ∧
      ∑ i ∈ Finset.Icc 1 N, (1 / (q i : ℝ)) < (2 : ℝ) ^ (-10 : ℝ) := by
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]; ring
  have hsum_rpow :
      ∑ i ∈ Finset.Icc 1 N, (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) < (2 : ℝ) ^ (-10 : ℝ) := by
    have hterm : ∀ i ∈ Finset.Icc 1 N,
        (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) ≤ (2 : ℝ) ^ (-10 : ℝ) * (1 / 2 : ℝ) ^ i := by
      intro i hi; have hlt := (hq.2.2.2.1 i hi).le
      have hrhs : (2 : ℝ) ^ (-(i : ℝ) - 10) = (2 : ℝ) ^ (-10 : ℝ) * (1 / 2 : ℝ) ^ i := by
        rw [show -(i : ℝ) - 10 = (-10 : ℝ) + (-(i : ℝ)) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow,
          ← one_div]
      rwa [hrhs] at hlt
    calc
      ∑ i ∈ Finset.Icc 1 N, (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ))
          ≤ ∑ i ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-10 : ℝ) * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ (-10 : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by rw [← Finset.mul_sum, hgeom]
      _ < (2 : ℝ) ^ (-10 : ℝ) * 1 := mul_lt_mul_of_pos_left
        (by linarith [show (0 : ℝ) < (1 / 2) ^ N by positivity]) (by positivity)
      _ = (2 : ℝ) ^ (-10 : ℝ) := mul_one _
  refine ⟨((Finset.prod_le_prod₀
    (fun i _ ↦ by linarith [Real.rpow_nonneg (Nat.cast_nonneg (q i)) (-(1 : ℝ) / (h : ℝ))])
    (fun i _ ↦ by linarith [Real.add_one_le_exp ((q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ)))])).trans_eq
    (Real.exp_sum _ _).symm).trans_lt (Real.exp_lt_exp.mpr hsum_rpow),
    (Finset.sum_le_sum fun i hi ↦ ?_).trans_lt hsum_rpow⟩
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by
    have := hq.five_le hh hi1 hiN; exact_mod_cast (by omega : 1 ≤ q i)
  have hexp_le : (-1 : ℝ) ≤ -(1 : ℝ) / (h : ℝ) := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have : (1 : ℝ) / (h : ℝ) ≤ 1 := div_le_one_of_le₀ hh1 (by positivity)
    rw [neg_div]; linarith
  rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hqi1 hexp_le

/-- Logarithmic upper bound `k ≤ √(2 * log L / (h * log 2))` for `1 ≤ k ≤ N` and `Q_k ≤ L`. -/
theorem lem21_k_upper {h : ℕ} {q₀ Cstar L : ℝ} {N k : ℕ} {q : ℕ → ℕ}
    (hh : 2 ≤ h) (hq : PrimeGrowthSeq h q₀ Cstar N q) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hkL : (primeProd q k : ℝ) ≤ L) :
    (k : ℝ) ≤ Real.sqrt (2 * Real.log L / ((h : ℝ) * Real.log 2)) := by
  obtain ⟨h1, h2⟩ := lem21_prod_lower hh hq hk1 hkN
  have hlog_lt := Real.log_lt_log (by positivity) ((h2.trans_lt h1).trans_le hkL)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
  exact Real.sqrt_le_sqrt
    ((le_div_iff₀ (mul_pos hh_pos (Real.log_pos (by norm_num)))).mpr (by linarith))

/-- Lower bounds on `q (k + 1)` (when `k < N`) and `q (k + 2)` (when `k + 2 ≤ N`) for
`k = maxProdIndex N q (η * T)`. -/
theorem lem21_next_prime {h : ℕ} {q₀ Cstar η : ℝ} {N T : ℕ} {q : ℕ → ℕ}
    (hC : 0 < Cstar) (hN : 1 ≤ N) (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hQ1 : (primeProd q 1 : ℝ) ≤ η * (T : ℝ)) :
    (maxProdIndex N q (η * (T : ℝ)) < N →
      Cstar ^ (1 / (5 : ℝ)) * (η * (T : ℝ)) ^ (4 / (5 : ℝ)) <
        (q (maxProdIndex N q (η * (T : ℝ)) + 1) : ℝ)) ∧
    (maxProdIndex N q (η * (T : ℝ)) + 2 ≤ N →
      Cstar * η ^ 4 * (T : ℝ) ^ 4 < (q (maxProdIndex N q (η * (T : ℝ)) + 2) : ℝ)) := by
  obtain ⟨hk1, _, _, _, hsucc⟩ := maxProdIndex_spec hN hQ1
  let k : ℕ := maxProdIndex N q (η * (T : ℝ))
  have hηT_pos : 0 < η * (T : ℝ) := by
    have hq1_pos : (0 : ℝ) < (primeProd q 1 : ℝ) := by
      rw [primeProd_one]; exact_mod_cast (hq.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).pos
    exact hq1_pos.trans_le hQ1
  refine ⟨fun hk_lt ↦ ?_, fun hk2_le ↦ ?_⟩
  · have hQk1 : η * (T : ℝ) < (primeProd q k : ℝ) * (q (k + 1) : ℝ) := by
      simpa only [primeProd_succ, Nat.cast_mul] using hsucc hk_lt
    have hpow4 : (η * (T : ℝ)) ^ 4 < (primeProd q k : ℝ) ^ 4 * (q (k + 1) : ℝ) ^ 4 :=
      (pow_lt_pow_left₀ hQk1 hηT_pos.le (by norm_num)).trans_eq (mul_pow _ _ _)
    have hqk1_pos : (0 : ℝ) < (q (k + 1) : ℝ) := by
      exact_mod_cast (hq.1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).pos
    have hpow5 : Cstar * (η * (T : ℝ)) ^ 4 < (q (k + 1) : ℝ) ^ 5 := by
      calc
        Cstar * (η * (T : ℝ)) ^ 4
            < (Cstar * (primeProd q k : ℝ) ^ 4) * (q (k + 1) : ℝ) ^ 4 := by
          linarith [mul_lt_mul_of_pos_left hpow4 hC]
        _ < (q (k + 1) : ℝ) * (q (k + 1) : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_right (hq.2.2.2.2 k hk1 hk_lt) (by positivity)
        _ = (q (k + 1) : ℝ) ^ 5 := by ring
    have hrpow := Real.rpow_lt_rpow (by positivity) hpow5 (by positivity : 0 < 1 / (5 : ℝ))
    have hlhs : (Cstar * (η * (T : ℝ)) ^ 4) ^ (1 / (5 : ℝ)) =
        Cstar ^ (1 / (5 : ℝ)) * (η * (T : ℝ)) ^ (4 / (5 : ℝ)) := by
      rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast (η * (T : ℝ)) 4,
        ← Real.rpow_mul hηT_pos.le]; norm_num
    have hrhs : ((q (k + 1) : ℝ) ^ 5) ^ (1 / (5 : ℝ)) = (q (k + 1) : ℝ) := by
      rw [← Real.rpow_natCast (q (k + 1) : ℝ) 5, ← Real.rpow_mul hqk1_pos.le]; norm_num
    rwa [hlhs, hrhs] at hrpow
  · have hpow4 : η ^ 4 * (T : ℝ) ^ 4 < (primeProd q (k + 1) : ℝ) ^ 4 := by
      rw [← mul_pow]; exact pow_lt_pow_left₀ (hsucc (by omega)) hηT_pos.le (by norm_num)
    linarith [mul_lt_mul_of_pos_left hpow4 hC, hq.2.2.2.2 (k + 1) (by omega) (by omega)]

/-- Uniform threshold `L₀` (depending only on `h, θ, Cstar, σ, η`) above which
`T = ⌊σ * L ^ ((h - 1) * θ)⌋₊` satisfies `2 * L < Cstar * η ^ 4 * T ^ 4`. -/
theorem lem21_threshold {h : ℕ} {θ Cstar σ η : ℝ} (hh : 2 ≤ h) (hθ : 1 / (h : ℝ) < θ)
    (hC : 1 < Cstar) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      2 * L < Cstar * η ^ 4 * (⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊ : ℝ) ^ 4 := by
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hκ_gt : ((h - 1 : ℕ) : ℝ) / (h : ℝ) < κ := by
    dsimp only [κ]; rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hθ hp_pos
  have hhalf_le : (1 / 2 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) / (h : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hh_pos, Nat.cast_sub (by omega), Nat.cast_one]
    have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hκ_pos : 0 < κ := by linarith
  have h4κ_sub : 0 < 4 * κ - 1 := by linarith
  let c₀ : ℝ := η ^ 4 * (σ / 2) ^ 4
  have hc₀ : 0 < c₀ := by positivity
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [((tendsto_rpow_atTop hκ_pos).const_mul_atTop hσ).eventually
      (Filter.eventually_ge_atTop 2),
    ((tendsto_rpow_atTop h4κ_sub).const_mul_atTop hc₀).eventually
      (Filter.eventually_ge_atTop 2),
    Filter.eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hLge1
  have hLpos : 0 < L := by linarith
  have hfloor_ge : σ / 2 * L ^ κ ≤ (⌊σ * L ^ κ⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (σ * L ^ κ)]
  have hpow4_ge : (σ / 2) ^ 4 * L ^ (4 * κ) ≤ (⌊σ * L ^ κ⌋₊ : ℝ) ^ 4 := by
    have heq : (σ / 2) ^ 4 * L ^ (4 * κ) = (σ / 2 * L ^ κ) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ κ) 4, ← Real.rpow_mul hLpos.le]; ring_nf
    exact heq.trans_le (pow_le_pow_left₀ (by positivity) hfloor_ge 4)
  have hmulL : L ^ (4 * κ - 1) * L = L ^ (4 * κ) := by rw [← Real.rpow_add_one hLpos.ne']; ring_nf
  have h2L_le : 2 * L ≤ η ^ 4 * (⌊σ * L ^ κ⌋₊ : ℝ) ^ 4 := by
    calc
      2 * L ≤ c₀ * L ^ (4 * κ - 1) * L := mul_le_mul_of_nonneg_right hL2 hLpos.le
      _ = η ^ 4 * ((σ / 2) ^ 4 * L ^ (4 * κ)) := by
        dsimp only [c₀]; rw [mul_assoc _ (L ^ (4 * κ - 1)) L, hmulL]; ring
      _ ≤ η ^ 4 * (⌊σ * L ^ κ⌋₊ : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hpow4_ge (by positivity)
  have hT4_pos : 0 < η ^ 4 * (⌊σ * L ^ κ⌋₊ : ℝ) ^ 4 := by
    have : 0 < (⌊σ * L ^ κ⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hfloor_ge; positivity
  linarith [mul_lt_mul_of_pos_right hC hT4_pos]

/-- If `B ⊆ [0, L] ∩ ℕ`, `e ∈ B`, `1 < R`, `0 ≤ L`, and `R * L < q`, then `B ∩ (e + q ℤ) = {e}`. -/
theorem lem21_large_prime_isolation {R L : ℝ} {B : Finset ℕ} {e q : ℕ}
    (hR : 1 < R) (hL : 0 ≤ L) (hB : ∀ b ∈ B, (b : ℝ) ≤ L) (he : e ∈ B)
    (hq : R * L < (q : ℝ)) :
    B.filter (fun b : ℕ ↦ (b : ℤ) ≡ (e : ℤ) [ZMOD (q : ℤ)]) = {e} ∧
      (∀ b ∈ B, (b : ℤ) ≡ (e : ℤ) [ZMOD (q : ℤ)] → b = e) := by
  have hiso : ∀ b ∈ B, (b : ℤ) ≡ (e : ℤ) [ZMOD (q : ℤ)] → b = e := by
    intro b hb hmod; rcases eq_or_lt_of_le hL with rfl | hLpos
    · have hb_eq : b = 0 := by exact_mod_cast le_antisymm (hB b hb) (Nat.cast_nonneg b)
      have he_eq : e = 0 := by exact_mod_cast le_antisymm (hB e he) (Nat.cast_nonneg e)
      exact hb_eq.trans he_eq.symm
    · have hLq : L < (q : ℝ) := by linarith [mul_lt_mul_of_pos_right hR hLpos]
      have hbq : b < q := by exact_mod_cast (hB b hb).trans_lt hLq
      have heq : e < q := by exact_mod_cast (hB e he).trans_lt hLq
      have hdvd_nat : q ∣ ((b : ℤ) - (e : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hmod.symm.dvd
      have hzero : ((b : ℤ) - (e : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd_nat (by omega)
      exact Int.ofNat.inj (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero))
  refine ⟨?_, hiso⟩
  ext b; rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hb, hmod⟩ ↦ hiso b hb hmod, fun hbe ↦ ⟨hbe ▸ he, hbe ▸ Int.ModEq.refl _⟩⟩

/-- Residue-class isolation `(A₀ ∪ X) ∩ (e_i + q_i ℤ) = {e_i}` for every `1 ≤ i ≤ N` when `A₀`
satisfies `PairwiseResidueIsolated N e q A₀`, `X ⊆ [0, L] \ A₀` avoids the prefix residues up to
`k = maxProdIndex N q (η * T)`, and `2 * L < Cstar * η ^ 4 * T ^ 4`. -/
theorem lem21_union_isolation {h : ℕ} {q₀ Cstar η L : ℝ} {N T : ℕ} {e q : ℕ → ℕ}
    {A₀ X : Finset ℕ} (hh : 2 ≤ h) (hC : 1 < Cstar) (hN : 1 ≤ N)
    (hq : PrimeGrowthSeq h q₀ Cstar N q) (hQ1 : (primeProd q 1 : ℝ) ≤ η * (T : ℝ))
    (hTL : η * (T : ℝ) ≤ L) (h2L : 2 * L < Cstar * η ^ 4 * (T : ℝ) ^ 4)
    (hA₀ : PairwiseResidueIsolated N e q A₀) (hA₀L : ∀ a ∈ A₀, (a : ℝ) ≤ L)
    (hXL : ∀ x ∈ X, (x : ℝ) ≤ L) (hXA₀ : Disjoint X A₀)
    (hXres : ∀ x ∈ X, AvoidsPrefixResidues N (maxProdIndex N q (η * (T : ℝ))) e q L (x : ℤ)) :
    ∀ i ∈ Finset.Icc 1 N,
      (A₀ ∪ X).filter (fun y : ℕ ↦ (y : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)]) = {e i} ∧
        (∀ y ∈ A₀ ∪ X, (y : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → y = e i) := by
  classical
  let k : ℕ := maxProdIndex N q (η * (T : ℝ))
  obtain ⟨_, hnext2⟩ := lem21_next_prime (by linarith : 0 < Cstar) hN hq hQ1
  have hLpos : 0 < L := by
    have hq1_pos : (0 : ℝ) < (primeProd q 1 : ℝ) := by
      rw [primeProd_one]; exact_mod_cast (hq.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).pos
    exact hq1_pos.trans_le (hQ1.trans hTL)
  have hlarge : ∀ {x i : ℕ}, x ∈ X → e i ∈ A₀ → 2 * L < (q i : ℝ) →
      (x : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → False := by
    intro x i hx hei h2Lq hmod
    have hbound : ∀ b ∈ insert x A₀, (b : ℝ) ≤ L := fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with hbx | hbA₀; exacts [hbx ▸ hXL x hx, hA₀L b hbA₀]
    have hxe := (lem21_large_prime_isolation (by norm_num : (1 : ℝ) < 2) hLpos.le hbound
      (Finset.mem_insert_of_mem hei) h2Lq).2 x (Finset.mem_insert_self x A₀) hmod
    exact Finset.disjoint_left.mp hXA₀ hx (hxe ▸ hei)
  intro i hi; obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  have hei_mem : e i ∈ A₀ := hA₀.1 ▸ Finset.mem_image_of_mem e hi
  have hXnot : ∀ x ∈ X, ¬ ((x : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)]) := by
    intro x hx hmod; by_cases hik : i ≤ k
    · exact (hXres x hx).1 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩) hmod
    · by_cases hik1 : i = k + 1
      · subst hik1; by_cases hq2L : (q (k + 1) : ℝ) ≤ 2 * L
        · exact (hXres x hx).2 (by omega) hq2L hmod
        · exact hlarge hx hei_mem (lt_of_not_ge hq2L) hmod
      · have hik2 : k + 2 ≤ i := by omega
        have hqi_ge : q (k + 2) ≤ q i := by
          rcases eq_or_lt_of_le hik2 with h_eq | h_lt
          · exact h_eq ▸ le_rfl
          · exact (hq.strictMono hC.le hh (by omega) h_lt hiN).le
        exact hlarge hx hei_mem
          ((h2L.trans (hnext2 (hik2.trans hiN))).trans_le (by exact_mod_cast hqi_ge)) hmod
  have hiso : ∀ y ∈ A₀ ∪ X, (y : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)] → y = e i := fun y hy hmod ↦ by
    rcases Finset.mem_union.mp hy with hyA₀ | hyX
    · exact hA₀.2.2 i hi y hyA₀ hmod
    · exact (hXnot y hyX hmod).elim
  refine ⟨?_, hiso⟩
  ext y; rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hy, hmod⟩ ↦ hiso y hy hmod,
    fun hye ↦ ⟨hye ▸ Finset.mem_union_left X hei_mem, hye ▸ Int.ModEq.refl _⟩⟩

/-- Combined statement of the prime-product, Euler-product, index-growth, prime-gap, and
residue-class isolation estimates for `T = ⌊σ * L ^ ((h - 1) * θ)⌋₊` above a uniform threshold `L₀`
depending only on `h, θ, Cstar, σ, η`. -/
theorem lem21 {h : ℕ} {θ R Cstar σ η : ℝ} (hh : 2 ≤ h) (hθ : 1 / (h : ℝ) < θ)
    (hR : 1 < R) (hC : 1 < Cstar) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
      ∀ (q₀ : ℝ) (N : ℕ) (q : ℕ → ℕ), 1 ≤ N → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
        η * (T : ℝ) ≤ L → PrimeGrowthSeq h q₀ Cstar N q →
        let k : ℕ := maxProdIndex N q (η * (T : ℝ))
        (2 : ℝ) ^ (h * ∑ i ∈ Finset.Icc 1 k, (i + 10)) < (primeProd q k : ℝ) ∧
          (2 : ℝ) ^ (((h : ℝ) / 2) * (k : ℝ) ^ 2) ≤
            (2 : ℝ) ^ (h * ∑ i ∈ Finset.Icc 1 k, (i + 10)) ∧
          ∏ i ∈ Finset.Icc 1 N, (1 + (q i : ℝ) ^ (-(1 : ℝ) / (h : ℝ))) <
            Real.exp ((2 : ℝ) ^ (-10 : ℝ)) ∧
          (k : ℝ) ≤ Real.sqrt (2 * Real.log L / ((h : ℝ) * Real.log 2)) ∧
          ∑ i ∈ Finset.Icc 1 N, (1 / (q i : ℝ)) < (2 : ℝ) ^ (-10 : ℝ) ∧
          (k < N →
            Cstar ^ (1 / (5 : ℝ)) * (η * (T : ℝ)) ^ (4 / (5 : ℝ)) < (q (k + 1) : ℝ)) ∧
          (k + 2 ≤ N → Cstar * η ^ 4 * (T : ℝ) ^ 4 < (q (k + 2) : ℝ) ∧
            2 * L < Cstar * η ^ 4 * (T : ℝ) ^ 4) ∧
          (∀ (e : ℕ → ℕ) (A₀ X : Finset ℕ), PairwiseResidueIsolated N e q A₀ →
            (∀ a ∈ A₀, (a : ℝ) ≤ L) → (∀ x ∈ X, (x : ℝ) ≤ L) → Disjoint X A₀ →
            (∀ x ∈ X, AvoidsPrefixResidues N k e q L (x : ℤ)) →
            ∀ i ∈ Finset.Icc 1 N,
              (A₀ ∪ X).filter (fun y : ℕ ↦ (y : ℤ) ≡ (e i : ℤ) [ZMOD (q i : ℤ)]) = {e i}) ∧
          (∀ (B : Finset ℕ) (e₀ q' : ℕ), (∀ b ∈ B, (b : ℝ) ≤ L) → e₀ ∈ B → R * L < (q' : ℝ) →
            B.filter (fun b : ℕ ↦ (b : ℤ) ≡ (e₀ : ℤ) [ZMOD (q' : ℤ)]) = {e₀}) := by
  obtain ⟨L₀, hL₀⟩ := lem21_threshold hh hθ hC hσ hη
  refine ⟨L₀, fun L hL ↦ ?_⟩
  intro T q₀ N q hN hQ1 hTL hq k
  have h2L : 2 * L < Cstar * η ^ 4 * (T : ℝ) ^ 4 := hL₀ L hL
  obtain ⟨hk1, hkN, hk_bound, _, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨hprod1, hprod2⟩ := lem21_prod_lower hh hq hk1 hkN
  obtain ⟨heuler, hrecip⟩ := lem21_euler_bound hh hq
  obtain ⟨hnext1, hnext2⟩ := lem21_next_prime (by linarith : 0 < Cstar) hN hq hQ1
  have hL_nonneg : 0 ≤ L := by
    have hq1_pos : (0 : ℝ) < (primeProd q 1 : ℝ) := by
      rw [primeProd_one]; exact_mod_cast (hq.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).pos
    exact (hq1_pos.trans_le (hQ1.trans hTL)).le
  exact ⟨hprod1, hprod2, heuler, lem21_k_upper hh hq hk1 hkN (hk_bound.trans hTL), hrecip,
    hnext1, fun hk2 ↦ ⟨hnext2 hk2, h2L⟩,
    fun e A₀ X hA₀ hA₀L hXL hXA₀ hXres i hi ↦
      (lem21_union_isolation hh hC hN hq hQ1 hTL h2L hA₀ hA₀L hXL hXA₀ hXres i hi).1,
    fun B e₀ q' hBL he₀ hq' ↦ (lem21_large_prime_isolation hR hL_nonneg hBL he₀ hq').1⟩

end Papers.arxiv_2609_38865
