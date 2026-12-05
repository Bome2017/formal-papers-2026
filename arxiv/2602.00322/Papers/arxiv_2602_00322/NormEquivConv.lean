module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Defs
public import Papers.arxiv_2602_00322.RawNormCounterexamples

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Discrete Bourgain–Morrey Spaces: Equivalent Norms

This module formalizes Definition 3.5 (`\label{def:equivalent_norms}`) and the norm equivalence
theorem Lemma 3.6 (`\label{lem:norm_equivalence}`) of `arXiv:2602.00322` in Lean with standard
axioms, building on the unnormalized divergence counterexamples in
`Papers.«arxiv-2602.00322».RawNormCounterexamples`.

## Main declarations

* **Scale-normalized centered and dyadic-length norms**:
  - `Papers.«arxiv-2602.00322».centeredENorm`, `Papers.«arxiv-2602.00322».centeredNorm`:
    scale-normalized centered Bourgain–Morrey functional with weight $(2N + 1)^{r(1/q - 1/p) - 2}$.
  - `Papers.«arxiv-2602.00322».dyadicLengthENorm`,
    `Papers.«arxiv-2602.00322».dyadicLengthNorm`: scale-normalized dyadic-length Bourgain–Morrey
    functional with weight $(2^{N+1} + 1)^{r(1/q - 1/p) - 1}$.
* **Norm equivalence and norm axioms**:
  - `Papers.«arxiv-2602.00322».memBourgainMorrey_iff_centeredENorm_lt_top`,
    `Papers.«arxiv-2602.00322».memBourgainMorrey_iff_dyadicLengthENorm_lt_top`,
    `Papers.«arxiv-2602.00322».exists_centeredNorm_equiv`,
    `Papers.«arxiv-2602.00322».exists_dyadicLengthNorm_equiv`: exact membership equivalence and
    positive norm equivalence constants with the dyadic norm on `BourgainMorreySeq p q r`.
  - Norm properties (`centeredNorm_nonneg`, `centeredNorm_eq_zero_iff`, `centeredNorm_smul`,
    `centeredNorm_add_le`, `centeredNorm_le_of_abs_le`, and dyadic-length analogues).

## Source correspondence

* Section 3.2:
  - Definition 3.5 (`\label{def:equivalent_norms}`): `centeredENorm`, `centeredNorm`,
    `dyadicLengthENorm`, `dyadicLengthNorm`.
  - Lemma 3.6 (`\label{lem:norm_equivalence}`): `memBourgainMorrey_iff_centeredENorm_lt_top`,
    `memBourgainMorrey_iff_dyadicLengthENorm_lt_top`,
    `exists_centeredNorm_equiv`, `exists_dyadicLengthNorm_equiv`.

## Formalization notes

* Definition 3.5 (`\label{def:equivalent_norms}`): the unnormalized weights diverge on every
  nonzero sequence and are inequivalent to the dyadic norm (see `RawNormCounterexamples.lean`);
  dividing by the center-multiplicity factors $(2N+1)^2$ and $(2^{N+1}+1)$ restores exact norm
  equivalence in Lemma 3.6.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

private theorem inv_toReal_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp

/-! ### Section 2: Scale-normalized centered and dyadic-length norms and norm equivalence -/

/-- The scale-normalized centered Bourgain–Morrey extended norm on $\mathbb{Z} \to \mathbb{R}$,
with weight $(2N + 1)^{r(1/q - 1/p) - 2}$ when $r < \infty$ and
$(2N + 1)^{1/q - 1/p}$ supremum over $N \in \mathbb{N}, m \in \mathbb{Z}$ when $r = \infty$. -/
def centeredENorm (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ≥0∞ :=
  if r = ∞ then
    ⨆ Nm : ℕ × ℤ,
      ENNReal.ofReal
        (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (1 / p.toReal))
  else
    (∑' Nm : ℕ × ℤ,
      ENNReal.ofReal
        (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
          (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
      (1 / r.toReal)

/-- Explicit unfolding of `centeredENorm`. -/
theorem centeredENorm_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    centeredENorm p q r x =
      if r = ∞ then
        ⨆ Nm : ℕ × ℤ,
          ENNReal.ofReal
            (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (1 / p.toReal))
      else
        (∑' Nm : ℕ × ℤ,
          ENNReal.ofReal
            (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) ^
          (1 / r.toReal) := rfl

/-- Real-valued scale-normalized centered Bourgain–Morrey norm `(centeredENorm p q r x).toReal`. -/
def centeredNorm (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ :=
  (centeredENorm p q r x).toReal

/-- Explicit unfolding of `centeredNorm`. -/
theorem centeredNorm_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    centeredNorm p q r x = (centeredENorm p q r x).toReal := rfl

/-- The scale-normalized dyadic-length Bourgain–Morrey extended norm on $\mathbb{Z} \to \mathbb{R}$,
with weight $(2^{N+1} + 1)^{r(1/q - 1/p) - 1}$ when $r < \infty$ and
$(2^{N+1} + 1)^{1/q - 1/p}$ supremum over $N \in \mathbb{N}, m \in \mathbb{Z}$ when $r = \infty$. -/
def dyadicLengthENorm (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ≥0∞ :=
  if r = ∞ then
    ⨆ Nm : ℕ × ℤ,
      ENNReal.ofReal
        (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (1 / p.toReal))
  else
    (∑' Nm : ℕ × ℤ,
      ENNReal.ofReal
        (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
          (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^
            (r.toReal / p.toReal))) ^
      (1 / r.toReal)

/-- Explicit unfolding of `dyadicLengthENorm`. -/
theorem dyadicLengthENorm_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    dyadicLengthENorm p q r x =
      if r = ∞ then
        ⨆ Nm : ℕ × ℤ,
          ENNReal.ofReal
            (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (1 / p.toReal))
      else
        (∑' Nm : ℕ × ℤ,
          ENNReal.ofReal
            (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^
                (r.toReal / p.toReal))) ^
          (1 / r.toReal) := rfl

/-- Real-valued scale-normalized dyadic-length Bourgain–Morrey norm
`(dyadicLengthENorm p q r x).toReal`. -/
def dyadicLengthNorm (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ :=
  (dyadicLengthENorm p q r x).toReal

/-- Explicit unfolding of `dyadicLengthNorm`. -/
theorem dyadicLengthNorm_def (p q r : ℝ≥0∞) (x : ℤ → ℝ) :
    dyadicLengthNorm p q r x = (dyadicLengthENorm p q r x).toReal := rfl

private noncomputable def dyadicENorm (p q r : ℝ≥0∞) (x : ℤ → ℝ) : ℝ≥0∞ :=
  if r = ∞ then
    ⨆ jk : ℕ × ℤ, ENNReal.ofReal ‖dyadicSlice p q x jk‖
  else
    (∑' jk : ℕ × ℤ, ENNReal.ofReal (‖dyadicSlice p q x jk‖ ^ r.toReal)) ^ (1 / r.toReal)

private theorem centered_covers_dyadic {j N : ℕ} {k m : ℤ}
    (hN : 2 ^ j ≤ N + 1) (hm : m ∈ dyadicInterval j k) :
    dyadicInterval j k ⊆ centeredInterval m N := by
  intro l hl
  rw [mem_dyadicInterval] at hm hl
  rw [mem_centeredInterval]
  have hNj : (2 : ℤ) ^ j ≤ (N : ℤ) + 1 := by exact_mod_cast hN
  have hpow1 : (2 : ℤ) ^ j * (k + 1) = (2 : ℤ) ^ j * k + (2 : ℤ) ^ j := by ring
  rw [hpow1] at hm hl
  omega

private theorem centeredInterval_subset_dyadic_union_le {N : ℕ} (j : ℕ)
    (hN : N ≤ 2 ^ j) (m : ℤ) :
    centeredInterval m N ⊆
      dyadicInterval j (dyadicIndex j m - 2) ∪
        dyadicInterval j (dyadicIndex j m - 1) ∪
        dyadicInterval j (dyadicIndex j m) ∪
        dyadicInterval j (dyadicIndex j m + 1) ∪
        dyadicInterval j (dyadicIndex j m + 2) := by
  intro l hl
  have hm := mem_dyadicInterval_iff_dyadicIndex.mpr (rfl : dyadicIndex j m = dyadicIndex j m)
  rw [mem_dyadicInterval] at hm
  have hpow1 : (2 : ℤ) ^ j * (dyadicIndex j m + 1) =
      (2 : ℤ) ^ j * dyadicIndex j m + (2 : ℤ) ^ j := by ring
  rw [hpow1] at hm
  rw [mem_centeredInterval] at hl
  have hN2 : (N : ℤ) ≤ (2 : ℤ) ^ j := by exact_mod_cast hN
  have hpowm2 : (2 : ℤ) ^ j * (dyadicIndex j m - 2) =
      (2 : ℤ) ^ j * dyadicIndex j m - 2 * (2 : ℤ) ^ j := by ring
  have hpowm1 : (2 : ℤ) ^ j * (dyadicIndex j m - 1) =
      (2 : ℤ) ^ j * dyadicIndex j m - (2 : ℤ) ^ j := by ring
  have hpowp1 : (2 : ℤ) ^ j * (dyadicIndex j m + 1) =
      (2 : ℤ) ^ j * dyadicIndex j m + (2 : ℤ) ^ j := by ring
  have hpowp2 : (2 : ℤ) ^ j * (dyadicIndex j m + 2) =
      (2 : ℤ) ^ j * dyadicIndex j m + 2 * (2 : ℤ) ^ j := by ring
  have hpowp3 : (2 : ℤ) ^ j * (dyadicIndex j m + 2 + 1) =
      (2 : ℤ) ^ j * dyadicIndex j m + 3 * (2 : ℤ) ^ j := by ring
  have hl_lo : (2 : ℤ) ^ j * (dyadicIndex j m - 2) ≤ l := by linarith
  have hl_hi : l < (2 : ℤ) ^ j * (dyadicIndex j m + 2 + 1) := by linarith
  simp only [Finset.mem_union, mem_dyadicInterval]
  by_cases h1 : l < (2 : ℤ) ^ j * (dyadicIndex j m - 1)
  · left; left; left; left; exact ⟨hl_lo, by linarith⟩
  · by_cases h2 : l < (2 : ℤ) ^ j * dyadicIndex j m
    · left; left; left; right; exact ⟨le_of_not_gt h1, by linarith⟩
    · by_cases h3 : l < (2 : ℤ) ^ j * (dyadicIndex j m + 1)
      · left; left; right; exact ⟨le_of_not_gt h2, by linarith⟩
      · by_cases h4 : l < (2 : ℤ) ^ j * (dyadicIndex j m + 2)
        · left; right; exact ⟨le_of_not_gt h3, by linarith⟩
        · right; exact ⟨le_of_not_gt h4, by linarith⟩

private theorem finset_sum_union_le_add {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have hle : ∑ i ∈ s ∪ t, f i + ∑ i ∈ s ∩ t, f i = ∑ i ∈ s, f i + ∑ i ∈ t, f i :=
    Finset.sum_union_inter
  have hnn : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i _ ↦ hf i
  linarith

private theorem local_lp_sum_union3 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℤ → ℝ) (A B C D : Finset ℤ) (hsub : A ⊆ B ∪ C ∪ D) :
    (∑ l ∈ A, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ l ∈ B, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ C, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ D, |x l| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hp_ge1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hnn : ∀ l : ℤ, 0 ≤ |x l| ^ p.toReal := fun l ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsub_le : ∑ l ∈ A, |x l| ^ p.toReal ≤
      ∑ l ∈ B, |x l| ^ p.toReal + ∑ l ∈ C, |x l| ^ p.toReal + ∑ l ∈ D, |x l| ^ p.toReal := by
    calc
      ∑ l ∈ A, |x l| ^ p.toReal
          ≤ ∑ l ∈ B ∪ C ∪ D, |x l| ^ p.toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hnn l
      _ ≤ (∑ l ∈ B ∪ C, |x l| ^ p.toReal) + ∑ l ∈ D, |x l| ^ p.toReal :=
            finset_sum_union_le_add (B ∪ C) D hnn
      _ ≤ (∑ l ∈ B, |x l| ^ p.toReal + ∑ l ∈ C, |x l| ^ p.toReal) +
            ∑ l ∈ D, |x l| ^ p.toReal :=
            add_le_add (finset_sum_union_le_add B C hnn) le_rfl
  let a := (∑ l ∈ B, |x l| ^ p.toReal) ^ (1 / p.toReal)
  let b := (∑ l ∈ C, |x l| ^ p.toReal) ^ (1 / p.toReal)
  let c := (∑ l ∈ D, |x l| ^ p.toReal) ^ (1 / p.toReal)
  have ha : 0 ≤ a := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hb : 0 ≤ b := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hc : 0 ≤ c := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hpow_le : a ^ p.toReal + b ^ p.toReal + c ^ p.toReal ≤ (a + b + c) ^ p.toReal := by
    have hadd2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ p.toReal + v ^ p.toReal ≤ (u + v) ^ p.toReal := by
      intro u v hu hv
      by_cases huv : u + v = 0
      · have hu0 : u = 0 := by linarith
        have hv0 : v = 0 := by linarith
        simp [hu0, hv0, Real.zero_rpow hp_pos.ne']
      · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
        have h1u : (u / (u + v)) ^ p.toReal ≤ u / (u + v) :=
          Real.rpow_le_self_of_le_one (div_nonneg hu huv_pos.le)
            ((div_le_one huv_pos).mpr (le_add_of_nonneg_right hv)) hp_ge1
        have h1v : (v / (u + v)) ^ p.toReal ≤ v / (u + v) :=
          Real.rpow_le_self_of_le_one (div_nonneg hv huv_pos.le)
            ((div_le_one huv_pos).mpr (le_add_of_nonneg_left hu)) hp_ge1
        have hsum1 : (u / (u + v)) ^ p.toReal + (v / (u + v)) ^ p.toReal ≤ 1 := by
          calc
            (u / (u + v)) ^ p.toReal + (v / (u + v)) ^ p.toReal
                ≤ u / (u + v) + v / (u + v) := add_le_add h1u h1v
            _ = (u + v) / (u + v) := (add_div u v (u + v)).symm
            _ = 1 := div_self huv
        have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.rpow_nonneg huv_pos.le p.toReal)
        rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hu huv_pos.le) huv_pos.le,
          ← Real.mul_rpow (div_nonneg hv huv_pos.le) huv_pos.le,
          div_mul_cancel₀ _ huv, div_mul_cancel₀ _ huv] at hmul
        exact hmul
    calc
      a ^ p.toReal + b ^ p.toReal + c ^ p.toReal
          ≤ (a + b) ^ p.toReal + c ^ p.toReal := add_le_add (hadd2 a b ha hb) le_rfl
      _ ≤ (a + b + c) ^ p.toReal := hadd2 (a + b) c (add_nonneg ha hb) hc
  have ha' : a ^ p.toReal = ∑ l ∈ B, |x l| ^ p.toReal := by
    dsimp [a]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hb' : b ^ p.toReal = ∑ l ∈ C, |x l| ^ p.toReal := by
    dsimp [b]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hc' : c ^ p.toReal = ∑ l ∈ D, |x l| ^ p.toReal := by
    dsimp [c]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hrhs : (∑ l ∈ A, |x l| ^ p.toReal) ≤ (a + b + c) ^ p.toReal :=
    hsub_le.trans (ha' ▸ hb' ▸ hc' ▸ hpow_le)
  have hfin := Real.rpow_le_rpow (Finset.sum_nonneg fun l _ ↦ hnn l) hrhs
    (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul (add_nonneg (add_nonneg ha hb) hc),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hfin

private theorem local_lp_sum_union3_rpow {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞)
    (x : ℤ → ℝ) (A B C D : Finset ℤ) (hsub : A ⊆ B ∪ C ∪ D) :
    (∑ l ∈ A, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
      (3 : ℝ) ^ r.toReal *
        ((∑ l ∈ B, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ C, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ D, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hr_pos : 0 < r.toReal := inv_toReal_pos hr
  have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
  have hnn : ∀ l : ℤ, 0 ≤ |x l| ^ p.toReal := fun l ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h1 := local_lp_sum_union3 hp x A B C D hsub
  have hpow : ((∑ l ∈ A, |x l| ^ p.toReal) ^ (1 / p.toReal)) ^ r.toReal ≤
      ((∑ l ∈ B, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ C, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ D, |x l| ^ p.toReal) ^ (1 / p.toReal)) ^ r.toReal :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _) h1 hr_pos.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div] at hpow
  let u := (∑ l ∈ B, |x l| ^ p.toReal) ^ (1 / p.toReal)
  let v := (∑ l ∈ C, |x l| ^ p.toReal) ^ (1 / p.toReal)
  let w := (∑ l ∈ D, |x l| ^ p.toReal) ^ (1 / p.toReal)
  have hu : 0 ≤ u := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hv : 0 ≤ v := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hw : 0 ≤ w := Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hconv : (u + v + w) ^ r.toReal ≤
      (3 : ℝ) ^ r.toReal * (u ^ r.toReal + v ^ r.toReal + w ^ r.toReal) := by
    let F : Fin 3 → ℝ := ![u, v, w]
    have hF_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ F i := fun i _ ↦ by
      fin_cases i <;> simpa [F] using ‹_›
    have hsum_rpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 3))
      hr_ge1 hF_nn
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three,
      F] at hsum_rpow
    have hrpow_sub : (3 : ℝ) ^ (r.toReal - 1) ≤ (3 : ℝ) ^ r.toReal :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1' : (u + v + w) ^ r.toReal ≤
        (3 : ℝ) ^ (r.toReal - 1) * (u ^ r.toReal + v ^ r.toReal + w ^ r.toReal) := by
      simpa [add_assoc] using hsum_rpow
    exact h1'.trans (mul_le_mul_of_nonneg_right hrpow_sub (by positivity))
  refine hpow.trans ?_
  have hpowu : u ^ r.toReal = (∑ l ∈ B, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
    dsimp [u]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div]
  have hpowv : v ^ r.toReal = (∑ l ∈ C, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
    dsimp [v]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div]
  have hpoww : w ^ r.toReal = (∑ l ∈ D, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := by
    dsimp [w]; rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div]
  rw [hpowu, hpowv, hpoww] at hconv
  exact hconv

private theorem q_inv_sub_p_inv_nonpos {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p ≤ q) :
    q⁻¹.toReal - p⁻¹.toReal ≤ 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  by_cases hp : p = ∞
  · subst hp
    have hq : q = ∞ := top_unique hpq
    subst hq; simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
    by_cases hq : q = ∞
    · subst hq; simp [ENNReal.toReal_nonneg]
    · have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, sub_nonpos]
      exact inv_anti₀ hp_pos hle

private theorem tsum_dyadic_ennreal (j : ℕ) (f : ℤ → ℝ≥0∞) :
    (∑' k : ℤ, ∑ m ∈ dyadicInterval j k, f m) = ∑' m : ℤ, f m := by
  let g : ℤ ≃ Σ k : ℤ, dyadicInterval j k :=
    { toFun := fun m ↦ ⟨dyadicIndex j m, ⟨m, mem_dyadicInterval_iff_dyadicIndex.mpr rfl⟩⟩
      invFun := fun km ↦ km.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨k, ⟨m, hm⟩⟩
        have hk : dyadicIndex j m = k := mem_dyadicInterval_iff_dyadicIndex.mp hm
        subst hk; rfl }
  rw [← g.symm.tsum_eq f]
  have hsig : (∑' (k : ℤ) (m : dyadicInterval j k), f (g.symm ⟨k, m⟩)) =
      ∑' c : Σ k : ℤ, dyadicInterval j k, f (g.symm c) :=
    (tsum_sigma' (fun c : Σ k : ℤ, dyadicInterval j k ↦ f (g.symm c))).symm
  rw [← hsig]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact (Finset.sum_attach (dyadicInterval j k) f).symm

private theorem dyadicENorm_eq_bourgainMorrey_norm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (x : BourgainMorreySeq p q r) :
    dyadicENorm p q r x = ENNReal.ofReal ‖x‖ := by
  rw [← BourgainMorreySeq.norm_toDyadicLp x]
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicENorm, ↓reduceIte, lp.norm_eq_ciSup]
    have hbdd : BddAbove (Set.range fun jk : ℕ × ℤ ↦ ‖BourgainMorreySeq.toDyadicLp x jk‖) :=
      (lp.memℓp (BourgainMorreySeq.toDyadicLp x)).bddAbove
    obtain ⟨C, hC⟩ := hbdd
    have htop : (⨆ jk : ℕ × ℤ, ENNReal.ofReal ‖BourgainMorreySeq.toDyadicLp x jk‖) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun jk ↦ ENNReal.ofReal_le_ofReal (hC ⟨jk, rfl⟩))
    refine le_antisymm ?_ ?_
    · refine iSup_le fun jk ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨C, hC⟩ jk)
    · refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr ?_
      refine ciSup_le fun jk ↦ ?_
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun jk' : ℕ × ℤ ↦ ENNReal.ofReal ‖BourgainMorreySeq.toDyadicLp x jk'‖) jk)
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    simp only [dyadicENorm, hr, ↓reduceIte]
    have hsum : Summable fun jk : ℕ × ℤ ↦ ‖BourgainMorreySeq.toDyadicLp x jk‖ ^ r.toReal :=
      (lp.memℓp (BourgainMorreySeq.toDyadicLp x)).summable hr_pos
    have hsum_nn : ∀ jk : ℕ × ℤ, 0 ≤ ‖BourgainMorreySeq.toDyadicLp x jk‖ ^ r.toReal :=
      fun _ ↦ by positivity
    rw [lp.norm_eq_tsum_rpow hr_pos,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hsum_nn) (one_div_nonneg.mpr hr_pos.le)]
    congr 1
    have hts := ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum
    change (∑' jk : ℕ × ℤ, ENNReal.ofReal (‖dyadicSlice p q (⇑x) jk‖ ^ r.toReal)) =
      ENNReal.ofReal (∑' i : ℕ × ℤ, ‖(BourgainMorreySeq.toDyadicLp x) i‖ ^ r.toReal)
    rw [hts]
    rfl

private theorem memBourgainMorrey_iff_dyadicENorm_lt_top {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (x : ℤ → ℝ) :
    MemBourgainMorrey p q r x ↔ dyadicENorm p q r x < ∞ := by
  rw [memBourgainMorrey_def]
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicENorm, ↓reduceIte, memℓp_infty_iff]
    constructor
    · rintro ⟨C, hC⟩
      refine lt_of_le_of_lt (iSup_le fun jk ↦ ENNReal.ofReal_le_ofReal (hC ⟨jk, rfl⟩)) ?_
      exact ENNReal.ofReal_lt_top
    · intro hlt
      refine ⟨(⨆ jk : ℕ × ℤ, ENNReal.ofReal ‖dyadicSlice p q x jk‖).toReal, ?_⟩
      rintro _ ⟨jk, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
        (le_iSup (fun jk' : ℕ × ℤ ↦ ENNReal.ofReal ‖dyadicSlice p q x jk'‖) jk)
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    simp only [dyadicENorm, hr, ↓reduceIte, memℓp_gen_iff hr_pos]
    constructor
    · intro hs
      have hnn : ∀ jk : ℕ × ℤ, 0 ≤ ‖dyadicSlice p q x jk‖ ^ r.toReal := fun _ ↦ by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr_pos.le) ENNReal.ofReal_ne_top
    · intro hlt
      have hsum_ne_top :
          (∑' jk : ℕ × ℤ, ENNReal.ofReal (‖dyadicSlice p q x jk‖ ^ r.toReal)) ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos)] at hlt
        exact lt_irrefl ∞ hlt
      have hts := ENNReal.summable_toNNReal_of_tsum_ne_top hsum_ne_top
      refine (NNReal.summable_coe.mpr hts).congr fun jk ↦ ?_
      change (ENNReal.ofReal (‖dyadicSlice p q x jk‖ ^ r.toReal)).toReal = _
      exact ENNReal.toReal_ofReal (by positivity)

private theorem dyadicENorm_le_dyadicLengthENorm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : ℤ → ℝ) :
    dyadicENorm p q r x ≤
      ENNReal.ofReal ((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) * dyadicLengthENorm p q r x := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hexp_np : q⁻¹.toReal - p⁻¹.toReal ≤ 0 := q_inv_sub_p_inv_nonpos hpq
  have hexp_nn : 0 ≤ p⁻¹.toReal - q⁻¹.toReal := by linarith
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) := by positivity
  have h4ge : (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) ≤
      (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsum_nn : ∀ A : Finset ℤ, 0 ≤ ∑ l ∈ A, |x l| ^ p.toReal :=
    fun A ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsingle_term : ∀ j : ℕ, ∀ k : ℤ, ∀ m ∈ dyadicInterval j k,
      (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
      (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
        (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (1 / p.toReal)) := by
    intro j k m hm
    have hsum_le : (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
        (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow (hsum_nn _)
        (Finset.sum_le_sum_of_subset_of_nonneg (centered_covers_dyadic (Nat.le_succ _) hm)
          fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr hp_pos.le)
    have hlen_le : ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one, pow_succ]; linarith
    have hw_le : (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) ≤
        (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
          ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) := by
      have h1 : (4 * (2 : ℝ) ^ j) ^ (q⁻¹.toReal - p⁻¹.toReal) ≤
          ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlen_le hexp_np
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h4inv : (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
          (4 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) = 1 := by
        rw [← Real.rpow_add (by norm_num),
          show (p⁻¹.toReal - q⁻¹.toReal) + (q⁻¹.toReal - p⁻¹.toReal) = 0 by ring, Real.rpow_zero]
      calc (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)
          = (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) * ((4 : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)) := by rw [← mul_assoc, h4inv, one_mul]
        _ ≤ (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
              ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) :=
            mul_le_mul_of_nonneg_left h1 h4pos.le
    calc (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
            ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal)) *
            (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (1 / p.toReal) :=
          mul_le_mul hw_le hsum_le (Real.rpow_nonneg (hsum_nn _) _) (by positivity)
      _ = (4 : ℝ) ^ (p⁻¹.toReal - q⁻¹.toReal) *
            (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (1 / p.toReal)) := by ring
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [dyadicENorm, dyadicLengthENorm, ↓reduceIte]
    refine iSup_le fun ⟨j, k⟩ ↦ ?_
    let m₀ : ℤ := 2 ^ j * k
    have hm₀ : m₀ ∈ dyadicInterval j k := mem_dyadicInterval.mpr ⟨le_rfl, by
      have : (0 : ℤ) < 2 ^ j := by positivity
      linarith⟩
    have hnorm_eq : ‖dyadicSlice p q x (j, k)‖ = (2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal) := by
      rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow p q j k, card_dyadicInterval]
      simp [Nat.cast_pow]
    have hle1 : ‖dyadicSlice p q x (j, k)‖ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m₀ (2 ^ j), |x l| ^ p.toReal) ^ (1 / p.toReal)) :=
      (hnorm_eq ▸ hsingle_term j k m₀ hm₀).trans <| mul_le_mul_of_nonneg_right h4ge
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hsum_nn _) _))
    refine (ENNReal.ofReal_le_ofReal hle1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_iSup (fun Nm : ℕ × ℤ ↦ ENNReal.ofReal
      (((2 ^ (Nm.1 + 1) + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ centeredInterval Nm.2 (2 ^ Nm.1), |x l| ^ p.toReal) ^ (1 / p.toReal)))
      (j, m₀)) bot_le
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
    have h4pow_le : (4 : ℝ) * (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) ≤
        ((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal := by
      have h41 : (4 : ℝ) ≤ (4 : ℝ) ^ r.toReal := by
        nth_rw 1 [← Real.rpow_one 4]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_ge1
      rw [← Real.rpow_mul (by norm_num), add_mul, one_mul, mul_comm (p⁻¹.toReal - q⁻¹.toReal),
        Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_right h41 (by positivity)
    simp only [dyadicENorm, dyadicLengthENorm, hr, ↓reduceIte]
    have hmul_c : ENNReal.ofReal ((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) =
        (ENNReal.ofReal (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal)) ^
          (1 / r.toReal) := by
      conv_lhs => rw [show (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) =
        (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal) ^ (1 / r.toReal) by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]]
      exact (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_div_nonneg.mpr hr_pos.le)).symm
    rw [hmul_c, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr_pos.le)
    rw [tsum_prod', tsum_prod']
    refine _root_.tsum_le_tsum fun j ↦ ?_
    conv_rhs => rw [← tsum_dyadic_ennreal j _]
    refine _root_.tsum_le_tsum fun k ↦ ?_
    have hterm_m : ∀ m ∈ dyadicInterval j k,
        ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal) ≤
          ENNReal.ofReal ((2 ^ j : ℕ) : ℝ) *
            (ENNReal.ofReal (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal) *
              ENNReal.ofReal
                (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                  (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal))) := by
      intro m hm
      have hterm_nn : 0 ≤
          ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
            (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hsum_nn _) _)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_dyadicSlice_rpow_eq hp x (j, k), card_dyadicInterval]
      have hsing := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hsum_nn _) _))
        (hsingle_term j k m hm) hr_pos.le
      have hnorm_lhs :
          ((2 ^ j : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
              (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) =
            ((2 ^ j : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
              (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal)) ^ r.toReal := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hsum_nn _) _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (hsum_nn _),
          mul_comm (q⁻¹.toReal - p⁻¹.toReal), one_div_mul_eq_div]
        simp [Nat.cast_pow]
      have hlen_le : ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ≤ 4 * ((2 ^ j : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
        rw [Nat.cast_add, Nat.cast_one, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      have hpos1 : (0 : ℝ) < ((2 ^ (j + 1) + 1 : ℕ) : ℝ) := by positivity
      have hratio_ge : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) * 4 * ((2 ^ (j + 1) + 1 : ℕ) : ℝ)⁻¹ :=
        (le_mul_inv_iff₀ hpos1).mpr (by linarith)
      rw [hnorm_lhs]
      refine hsing.trans ?_
      rw [Real.mul_rpow (by positivity)
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hsum_nn _) _)),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hsum_nn _) _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul (hsum_nn _), mul_comm (q⁻¹.toReal - p⁻¹.toReal),
        mul_comm (p⁻¹.toReal - q⁻¹.toReal), one_div_mul_eq_div]
      have hpow_split :
          ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) =
            ((2 ^ (j + 1) + 1 : ℕ) : ℝ) *
              ((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) := by
        have h := Real.rpow_add hpos1 1 (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1)
        rw [Real.rpow_one, add_sub_cancel] at h; exact h
      calc
        (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) *
            (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
              (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
            ≤ (((2 ^ j : ℕ) : ℝ) * 4 * ((2 ^ (j + 1) + 1 : ℕ) : ℝ)⁻¹) *
                ((4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) *
                  (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
                    (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                      (r.toReal / p.toReal))) :=
              le_mul_of_one_le_left (mul_nonneg (by positivity)
                (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (Real.rpow_nonneg (hsum_nn _) _))) hratio_ge
        _ = ((2 ^ j : ℕ) : ℝ) * ((4 * (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal))) *
              (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                  (r.toReal / p.toReal))) := by rw [hpow_split]; field_simp [hpos1.ne']
        _ ≤ ((2 ^ j : ℕ) : ℝ) * (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal *
              (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                  (r.toReal / p.toReal))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4pow_le hterm_nn)
                (Nat.cast_nonneg _)
    have hsum_m :
        ((2 ^ j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal) ≤
          ((2 ^ j : ℕ) : ℝ≥0∞) * ∑ m ∈ dyadicInterval j k,
            ENNReal.ofReal (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal) *
              ENNReal.ofReal
                (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                  (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal)) := by
      calc ((2 ^ j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)
          = ∑ _m ∈ dyadicInterval j k, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal) := by
              rw [Finset.sum_const, card_dyadicInterval, nsmul_eq_mul]
        _ ≤ ∑ m ∈ dyadicInterval j k, ENNReal.ofReal ((2 ^ j : ℕ) : ℝ) *
              (ENNReal.ofReal (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal) *
                ENNReal.ofReal
                  (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                    (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                      (r.toReal / p.toReal))) := Finset.sum_le_sum hterm_m
        _ = ((2 ^ j : ℕ) : ℝ≥0∞) * ∑ m ∈ dyadicInterval j k,
              ENNReal.ofReal (((4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))) ^ r.toReal) *
                ENNReal.ofReal
                  (((2 ^ (j + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                    (∑ l ∈ centeredInterval m (2 ^ j), |x l| ^ p.toReal) ^
                      (r.toReal / p.toReal)) := by
              rw [Finset.mul_sum, ENNReal.ofReal_natCast]
    have h2j_ne_zero : ((2 ^ j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pow_ne_zero j two_ne_zero)
    have h2j_ne_top : ((2 ^ j : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    exact (ENNReal.mul_le_mul_iff_right h2j_ne_zero h2j_ne_top).mp hsum_m

private theorem dyadicLengthENorm_le_centeredENorm {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p ≤ q) (hp : p ≠ ∞) (x : ℤ → ℝ) :
    dyadicLengthENorm p q r x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))) * centeredENorm p q r x := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hexp_np : q⁻¹.toReal - p⁻¹.toReal ≤ 0 := q_inv_sub_p_inv_nonpos hpq
  have hexp_nn : 0 ≤ p⁻¹.toReal - q⁻¹.toReal := by linarith
  have hsum_nn : ∀ A : Finset ℤ, 0 ≤ ∑ l ∈ A, |x l| ^ p.toReal :=
    fun A ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_ne r ∞ with rfl | hr
  · have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    simp only [dyadicLengthENorm, centeredENorm, ↓reduceIte]
    refine iSup_le fun ⟨N, m⟩ ↦ ?_
    rw [show 2 ^ (N + 1) + 1 = 2 * 2 ^ N + 1 by ring]
    exact (one_mul _).symm.trans_le <|
      mul_le_mul (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal h2ge))
        (le_iSup (fun Nm : ℕ × ℤ ↦ ENNReal.ofReal
          (((2 * Nm.1 + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
            (∑ l ∈ centeredInterval Nm.2 Nm.1, |x l| ^ p.toReal) ^ (1 / p.toReal)))
          (2 ^ N, m)) bot_le bot_le
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
    let C : ℝ := (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
    have hC_pos : 0 < C := by positivity
    have hC_ge : (12 : ℝ) * (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) ≤ C ^ r.toReal := by
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (4 * r.toReal) := by
        calc (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (4 * r.toReal) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h4_eq : (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) =
          (2 : ℝ) ^ (2 * r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hC_eq : C ^ r.toReal =
          (2 : ℝ) ^ (4 * r.toReal) * (2 : ℝ) ^ (2 * r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) := by
        dsimp [C]; rw [← Real.rpow_mul (by norm_num), add_mul, Real.rpow_add (by norm_num)]
        congr 2; ring
      rw [hC_eq, h4_eq]; exact mul_le_mul_of_nonneg_right h12 (by positivity)
    simp only [dyadicLengthENorm, centeredENorm, hr, ↓reduceIte]
    have hmul_c : ENNReal.ofReal C = (ENNReal.ofReal (C ^ r.toReal)) ^ (1 / r.toReal) := by
      conv_lhs => rw [show C = (C ^ r.toReal) ^ (1 / r.toReal) by
        rw [← Real.rpow_mul hC_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]]
      exact (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_pos.le _)
        (one_div_nonneg.mpr hr_pos.le)).symm
    rw [hmul_c, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr_pos.le)
    rw [tsum_prod', tsum_prod']
    let g : ℕ → ℤ → ℝ≥0∞ := fun K m ↦
      ENNReal.ofReal (C ^ r.toReal) * ENNReal.ofReal
        (((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
          (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
    have hblock_le : ∀ N : ℕ, ∀ m : ℤ,
        ENNReal.ofReal
          (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
            (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
        ∑ K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), g K m := by
      intro N m
      have hterm_K : ∀ K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)),
          ENNReal.ofReal
            (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
          ENNReal.ofReal ((2 ^ N : ℕ) : ℝ) * g K m := by
        intro K hK
        rw [Finset.mem_Ico] at hK
        have hsub : centeredInterval m (2 ^ N) ⊆ centeredInterval m K := fun l hl ↦ by
          rw [mem_centeredInterval] at hl ⊢
          have h1 : (2 ^ N : ℤ) ≤ K := by exact_mod_cast hK.1
          omega
        have hsum_le :
            (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
              (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
          Real.rpow_le_rpow (hsum_nn _)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg hr_pos.le hp_pos.le)
        have h2K_le : ((2 * K + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ (N + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * K + 1 ≤ 2 * (2 ^ (N + 1) + 1))
        have hposN : (0 : ℝ) < ((2 ^ (N + 1) + 1 : ℕ) : ℝ) := by positivity
        have hposK : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
        have hexp2_np : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2 ≤ 0 := by
          have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hr_pos.le hexp_np
          linarith
        have hw_le : ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) ≤
            (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) * 4 *
              ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) := by
          have h1 : (2 * ((2 ^ (N + 1) + 1 : ℕ) : ℝ)) ^
                (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) ≤
              ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) :=
            Real.rpow_le_rpow_of_nonpos hposK h2K_le hexp2_np
          rw [Real.mul_rpow (by norm_num) hposN.le] at h1
          have h2inv : (2 : ℝ) ^ (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
              (2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) = 1 := by
            rw [← Real.rpow_add (by norm_num),
              show (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) +
                (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) = 0 by ring, Real.rpow_zero]
          have h2eq : (2 : ℝ) ^ (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) ≤
              (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) * 4 := by
            rw [show (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) =
              r.toReal * (p⁻¹.toReal - q⁻¹.toReal) + 2 by ring, Real.rpow_add (by norm_num),
              show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by norm_num) (by norm_num) (mul_nonneg hr_pos.le hexp_nn))
              (by norm_num)
          calc
            ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2)
                = (2 : ℝ) ^ (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
                    ((2 : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
                      ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^
                        (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2)) := by
                    rw [← mul_assoc, h2inv, one_mul]
            _ ≤ (2 : ℝ) ^ (2 - r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
                  ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ ((4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) * 4) *
                  ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) :=
                mul_le_mul_of_nonneg_right h2eq (Real.rpow_nonneg hposK.le _)
        have hratio_le : ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((2 ^ N : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow N 2 (by norm_num)
          rw [Nat.cast_add, Nat.cast_one, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hpow_split :
            ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) =
              ((2 ^ (N + 1) + 1 : ℕ) : ℝ) *
                ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) := by
          have h := Real.rpow_add hposN 1 (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2)
          rw [Real.rpow_one] at h
          rw [show r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1 =
            1 + (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) by ring]
          exact h
        dsimp [g]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htermK_nn : 0 ≤ ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
            (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) :=
          mul_nonneg (Real.rpow_nonneg hposK.le _) (Real.rpow_nonneg (hsum_nn _) _)
        calc ((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal)
            = ((2 ^ (N + 1) + 1 : ℕ) : ℝ) *
                (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
                  (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal)) := by rw [hpow_split]; ring
          _ ≤ (3 * ((2 ^ N : ℕ) : ℝ)) *
                (((4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal)) * 4 *
                  ((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2)) *
                    (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) :=
                mul_le_mul hratio_le
                  (mul_le_mul hw_le hsum_le (Real.rpow_nonneg (hsum_nn _) _) (by positivity))
                  (mul_nonneg (Real.rpow_nonneg hposN.le _) (Real.rpow_nonneg (hsum_nn _) _))
                  (by positivity)
          _ = ((2 ^ N : ℕ) : ℝ) *
                ((12 * (4 : ℝ) ^ (r.toReal * (p⁻¹.toReal - q⁻¹.toReal))) *
                  (((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
                    (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) := by
                ring
          _ ≤ ((2 ^ N : ℕ) : ℝ) * (C ^ r.toReal *
                (((2 * K + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
                  (∑ l ∈ centeredInterval m K, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_ge htermK_nn)
                  (Nat.cast_nonneg _)
      have hcard_Ico : (Finset.Ico (2 ^ N) (2 ^ (N + 1))).card = 2 ^ N := by
        rw [Nat.card_Ico, pow_succ]; omega
      have hsum_K : ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal
            (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
              (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
          ((2 ^ N : ℕ) : ℝ≥0∞) * ∑ K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), g K m := by
        calc ((2 ^ N : ℕ) : ℝ≥0∞) * ENNReal.ofReal
              (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
            = ∑ _K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), ENNReal.ofReal
                (((2 ^ (N + 1) + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 1) *
                  (∑ l ∈ centeredInterval m (2 ^ N), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal)) := by rw [Finset.sum_const, hcard_Ico, nsmul_eq_mul]
          _ ≤ ∑ K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), ENNReal.ofReal ((2 ^ N : ℕ) : ℝ) * g K m :=
                Finset.sum_le_sum hterm_K
          _ = ((2 ^ N : ℕ) : ℝ≥0∞) * ∑ K ∈ Finset.Ico (2 ^ N) (2 ^ (N + 1)), g K m := by
                rw [Finset.mul_sum, ENNReal.ofReal_natCast]
      exact (ENNReal.mul_le_mul_iff_right
        (by exact_mod_cast (pow_ne_zero N two_ne_zero)) (ENNReal.natCast_ne_top _)).mp hsum_K
    rw [tsum_comm]; conv_rhs => rw [tsum_comm]
    refine _root_.tsum_le_tsum fun m ↦ ( _root_.tsum_le_tsum (fun N ↦ hblock_le N m) ).trans ?_
    have hdisj : Pairwise (Disjoint on fun N : ℕ ↦ Finset.Ico (2 ^ N) (2 ^ (N + 1))) :=
      fun a b hab ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro K hKa hKb; rw [Finset.mem_Ico] at hKa hKb
        rcases lt_or_gt_of_ne hab with h | h
        · have : 2 ^ (a + 1) ≤ 2 ^ b := pow_right_mono₀ (by norm_num) h; omega
        · have : 2 ^ (b + 1) ≤ 2 ^ a := pow_right_mono₀ (by norm_num) h; omega
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M ↦ ?_
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj hab)]
    exact sum_le_tsum _

private theorem local_lp_sum_union5 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℤ → ℝ) (A B₁ B₂ B₃ B₄ B₅ : Finset ℤ)
    (hsub : A ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) :
    (∑ l ∈ A, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ l ∈ B₁, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ B₂, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ B₃, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ B₄, |x l| ^ p.toReal) ^ (1 / p.toReal) +
        (∑ l ∈ B₅, |x l| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hp_ge1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hnn : ∀ l : ℤ, 0 ≤ |x l| ^ p.toReal := fun l ↦ Real.rpow_nonneg (abs_nonneg _) _
  let s : Fin 5 → Finset ℤ := ![B₁, B₂, B₃, B₄, B₅]
  have hsub_le : ∑ l ∈ A, |x l| ^ p.toReal ≤ ∑ i : Fin 5, ∑ l ∈ s i, |x l| ^ p.toReal := by
    have hsub' : A ⊆ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))) := fun l hl ↦ by
      have h := hsub hl
      simp only [Finset.mem_union] at h ⊢; tauto
    have h1 : ∑ l ∈ A, |x l| ^ p.toReal ≤ ∑ l ∈ B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))), |x l| ^ p.toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub' fun l _ _ ↦ hnn l
    have u1 := finset_sum_union_le_add B₁ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))) hnn
    have u2 := finset_sum_union_le_add B₂ (B₃ ∪ (B₄ ∪ B₅)) hnn
    have u3 := finset_sum_union_le_add B₃ (B₄ ∪ B₅) hnn
    have u4 := finset_sum_union_le_add B₄ B₅ hnn
    rw [Fin.sum_univ_five]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  let a : Fin 5 → ℝ := fun i ↦ (∑ l ∈ s i, |x l| ^ p.toReal) ^ (1 / p.toReal)
  have ha_nn : ∀ i : Fin 5, 0 ≤ a i := fun i ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hpow_le : (∑ i : Fin 5, (a i) ^ p.toReal) ≤ (∑ i : Fin 5, a i) ^ p.toReal := by
    have hadd2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        u ^ p.toReal + v ^ p.toReal ≤ (u + v) ^ p.toReal := by
      intro u v hu hv
      by_cases huv : u + v = 0
      · have hu0 : u = 0 := by linarith
        have hv0 : v = 0 := by linarith
        simp [hu0, hv0, Real.zero_rpow hp_pos.ne']
      · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
        have h1u : (u / (u + v)) ^ p.toReal ≤ u / (u + v) :=
          Real.rpow_le_self_of_le_one (div_nonneg hu huv_pos.le)
            ((div_le_one huv_pos).mpr (le_add_of_nonneg_right hv)) hp_ge1
        have h1v : (v / (u + v)) ^ p.toReal ≤ v / (u + v) :=
          Real.rpow_le_self_of_le_one (div_nonneg hv huv_pos.le)
            ((div_le_one huv_pos).mpr (le_add_of_nonneg_left hu)) hp_ge1
        have hsum1 : (u / (u + v)) ^ p.toReal + (v / (u + v)) ^ p.toReal ≤ 1 := by
          calc (u / (u + v)) ^ p.toReal + (v / (u + v)) ^ p.toReal
              ≤ u / (u + v) + v / (u + v) := add_le_add h1u h1v
            _ = (u + v) / (u + v) := (add_div u v (u + v)).symm
            _ = 1 := div_self huv
        have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.rpow_nonneg huv_pos.le p.toReal)
        rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hu huv_pos.le) huv_pos.le,
          ← Real.mul_rpow (div_nonneg hv huv_pos.le) huv_pos.le,
          div_mul_cancel₀ _ huv, div_mul_cancel₀ _ huv] at hmul
        exact hmul
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    have h01 := hadd2 (a 0) (a 1) (ha_nn 0) (ha_nn 1)
    have h012 := hadd2 (a 0 + a 1) (a 2) (add_nonneg (ha_nn 0) (ha_nn 1)) (ha_nn 2)
    have h0123 := hadd2 (a 0 + a 1 + a 2) (a 3)
      (add_nonneg (add_nonneg (ha_nn 0) (ha_nn 1)) (ha_nn 2)) (ha_nn 3)
    have h01234 := hadd2 (a 0 + a 1 + a 2 + a 3) (a 4)
      (add_nonneg (add_nonneg (add_nonneg (ha_nn 0) (ha_nn 1)) (ha_nn 2)) (ha_nn 3)) (ha_nn 4)
    linarith
  have ha_pow : ∀ i : Fin 5, (a i) ^ p.toReal = ∑ l ∈ s i, |x l| ^ p.toReal := fun i ↦ by
    dsimp [a]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  have hrhs : ∑ l ∈ A, |x l| ^ p.toReal ≤ (∑ i : Fin 5, a i) ^ p.toReal := by
    refine hsub_le.trans ?_
    simpa [ha_pow] using hpow_le
  have hfin := Real.rpow_le_rpow (Finset.sum_nonneg fun l _ ↦ hnn l) hrhs
    (one_div_nonneg.mpr hp_pos.le)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ ha_nn i),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Fin.sum_univ_five] at hfin
  simpa [a, s, add_assoc] using hfin

private theorem local_lp_sum_union5_rpow {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hp : p ≠ ∞) (hr : r ≠ ∞) (x : ℤ → ℝ) (A B₁ B₂ B₃ B₄ B₅ : Finset ℤ)
    (hsub : A ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) :
    (∑ l ∈ A, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
      (5 : ℝ) ^ r.toReal *
        ((∑ l ∈ B₁, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ B₂, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ B₃, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ B₄, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) +
          (∑ l ∈ B₅, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hr_pos : 0 < r.toReal := inv_toReal_pos hr
  have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
  have hnn : ∀ l : ℤ, 0 ≤ |x l| ^ p.toReal := fun l ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h1 := local_lp_sum_union5 hp x A B₁ B₂ B₃ B₄ B₅ hsub
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _)
    h1 hr_pos.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div] at hpow
  let s : Fin 5 → Finset ℤ := ![B₁, B₂, B₃, B₄, B₅]
  let F : Fin 5 → ℝ := fun i ↦ (∑ l ∈ s i, |x l| ^ p.toReal) ^ (1 / p.toReal)
  have hF_nn : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ F i := fun i _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun l _ ↦ hnn l) _
  have hsum_rpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 5))
    hr_ge1 hF_nn
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hsum_rpow
  have hrpow_sub : (5 : ℝ) ^ (r.toReal - 1) ≤ (5 : ℝ) ^ r.toReal :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hconv : (∑ i : Fin 5, F i) ^ r.toReal ≤ (5 : ℝ) ^ r.toReal * ∑ i : Fin 5, (F i) ^ r.toReal :=
    hsum_rpow.trans (mul_le_mul_of_nonneg_right hrpow_sub
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hF_nn i (Finset.mem_univ i)) _))
  have hF_pow : ∀ i : Fin 5, (F i) ^ r.toReal =
      (∑ l ∈ s i, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := fun i ↦ by
    dsimp [F]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun l _ ↦ hnn l), one_div_mul_eq_div]
  have hconv' : (F 0 + F 1 + F 2 + F 3 + F 4) ^ r.toReal ≤
      (5 : ℝ) ^ r.toReal *
        ((F 0) ^ r.toReal + (F 1) ^ r.toReal + (F 2) ^ r.toReal +
          (F 3) ^ r.toReal + (F 4) ^ r.toReal) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five] at hconv
    linarith
  have hpow' : (∑ l ∈ A, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
      (F 0 + F 1 + F 2 + F 3 + F 4) ^ r.toReal := by
    simpa [F, s, add_assoc] using hpow
  refine hpow'.trans (hconv'.trans_eq ?_)
  simp only [hF_pow, s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private def dyadicScaleIdx (N : ℕ) : ℕ :=
  if N = 0 then 0 else Nat.log 2 N + 1

private theorem dyadicScaleIdx_le_pow (N : ℕ) : N ≤ 2 ^ dyadicScaleIdx N := by
  by_cases hN : N = 0
  · subst hN; simp [dyadicScaleIdx]
  · simp only [dyadicScaleIdx, hN, ↓reduceIte]
    exact (Nat.lt_pow_succ_log_self (by norm_num) N).le

private theorem pow_dyadicScaleIdx_le (N : ℕ) : 2 ^ dyadicScaleIdx N ≤ 2 * N + 1 := by
  by_cases hN : N = 0
  · subst hN; simp [dyadicScaleIdx]
  · simp only [dyadicScaleIdx, hN, ↓reduceIte, pow_succ']
    have hlog := Nat.pow_log_le_self 2 hN
    omega

private theorem dyadicScaleIdx_eq_iff (j N : ℕ) :
    dyadicScaleIdx N = j ↔
      (j = 0 ∧ N = 0) ∨ (1 ≤ j ∧ 2 ^ (j - 1) ≤ N ∧ N < 2 ^ j) := by
  by_cases hN : N = 0
  · subst hN; simp [dyadicScaleIdx]; omega
  · simp only [dyadicScaleIdx, hN, ↓reduceIte, and_false, false_or]
    constructor
    · intro hj
      have hj1 : 1 ≤ j := by omega
      have hlog : Nat.log 2 N = j - 1 := by omega
      refine ⟨hj1, hlog ▸ Nat.pow_log_le_self 2 hN, ?_⟩
      rw [show j = Nat.log 2 N + 1 by omega]
      exact Nat.lt_pow_succ_log_self (by norm_num) N
    · rintro ⟨hj1, hlo, hhi⟩
      have hlog : Nat.log 2 N = j - 1 := by
        refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, hN⟩)).mpr ?_
        rw [show j - 1 + 1 = j by omega]
        exact ⟨hlo, hhi⟩
      omega

private def dyadicScaleFiber (j : ℕ) : Finset ℕ :=
  if j = 0 then {0} else Finset.Ico (2 ^ (j - 1)) (2 ^ j)

private theorem mem_dyadicScaleFiber (j N : ℕ) :
    N ∈ dyadicScaleFiber j ↔ dyadicScaleIdx N = j := by
  rw [dyadicScaleIdx_eq_iff]
  by_cases hj : j = 0
  · subst hj; simp [dyadicScaleFiber]
  · simp only [dyadicScaleFiber, hj, ↓reduceIte, Finset.mem_Ico, false_and, false_or]
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    exact ⟨fun h ↦ ⟨hj1, h⟩, fun h ↦ h.2⟩

private theorem card_dyadicScaleFiber_le (j : ℕ) : (dyadicScaleFiber j).card ≤ 2 ^ j := by
  by_cases hj : j = 0
  · subst hj; simp [dyadicScaleFiber]
  · simp only [dyadicScaleFiber, hj, ↓reduceIte, Nat.card_Ico]
    exact Nat.sub_le _ _

private theorem tsum_dyadicScaleIdx (f : ℕ → ℝ≥0∞) :
    (∑' N : ℕ, f N) = ∑' j : ℕ, ∑ N ∈ dyadicScaleFiber j, f N := by
  let e : ℕ ≃ Σ j : ℕ, dyadicScaleFiber j :=
    { toFun := fun N ↦ ⟨dyadicScaleIdx N, ⟨N, (mem_dyadicScaleFiber _ _).mpr rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨j, ⟨N, hN⟩⟩
        have hj : dyadicScaleIdx N = j := (mem_dyadicScaleFiber j N).mp hN
        subst hj; rfl }
  rw [← e.symm.tsum_eq f]
  have hsig : (∑' (j : ℕ) (N : dyadicScaleFiber j), f N.1) =
      ∑' p : Σ j : ℕ, dyadicScaleFiber j, f (e.symm p) :=
    (tsum_sigma' (fun p : Σ j : ℕ, dyadicScaleFiber j ↦ f (e.symm p))).symm
  rw [← hsig]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach (dyadicScaleFiber j) f

private theorem tsum_dyadic_const_shift (j : ℕ) (δ : ℤ) (a : ℤ → ℝ≥0∞) :
    (∑' m : ℤ, a (dyadicIndex j m + δ)) = ((2 ^ j : ℕ) : ℝ≥0∞) * ∑' k : ℤ, a k := by
  rw [← tsum_dyadic_ennreal j (fun m ↦ a (dyadicIndex j m + δ))]
  have hk : ∀ k₀ : ℤ, ∑ m ∈ dyadicInterval j k₀, a (dyadicIndex j m + δ) =
      ((2 ^ j : ℕ) : ℝ≥0∞) * a (k₀ + δ) := fun k₀ ↦ by
    have hcongr : ∑ m ∈ dyadicInterval j k₀, a (dyadicIndex j m + δ) =
        ∑ _m ∈ dyadicInterval j k₀, a (k₀ + δ) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [mem_dyadicInterval_iff_dyadicIndex.mp hm]
    rw [hcongr, Finset.sum_const, card_dyadicInterval, nsmul_eq_mul]
  simp_rw [hk, ENNReal.tsum_mul_left]
  congr 1
  exact (Equiv.addRight δ).tsum_eq a

private theorem centeredENorm_le_dyadicENorm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : ℤ → ℝ) :
    centeredENorm p q r x ≤ ENNReal.ofReal 25 * dyadicENorm p q r x := by
  have hp_pos : 0 < p.toReal := inv_toReal_pos hp
  have hexp_np : q⁻¹.toReal - p⁻¹.toReal ≤ 0 := q_inv_sub_p_inv_nonpos hpq
  have hsum_nn : ∀ A : Finset ℤ, 0 ≤ ∑ l ∈ A, |x l| ^ p.toReal :=
    fun A ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_ne r ∞ with rfl | hr
  · simp only [centeredENorm, dyadicENorm, ↓reduceIte]
    refine iSup_le fun ⟨N, m⟩ ↦ ?_
    let j : ℕ := dyadicScaleIdx N
    let k₀ : ℤ := dyadicIndex j m
    have hN_le : N ≤ 2 ^ j := dyadicScaleIdx_le_pow N
    have hj_le : ((2 ^ j : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast pow_dyadicScaleIdx_le N
    have hw_le : ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) ≤
        ((2 ^ j : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hj_le hexp_np
    have hsum_le : (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
        (∑ l ∈ dyadicInterval j (k₀ - 2), |x l| ^ p.toReal) ^ (1 / p.toReal) +
          (∑ l ∈ dyadicInterval j (k₀ - 1), |x l| ^ p.toReal) ^ (1 / p.toReal) +
          (∑ l ∈ dyadicInterval j k₀, |x l| ^ p.toReal) ^ (1 / p.toReal) +
          (∑ l ∈ dyadicInterval j (k₀ + 1), |x l| ^ p.toReal) ^ (1 / p.toReal) +
          (∑ l ∈ dyadicInterval j (k₀ + 2), |x l| ^ p.toReal) ^ (1 / p.toReal) :=
      local_lp_sum_union5 hp x _ _ _ _ _ _ (centeredInterval_subset_dyadic_union_le j hN_le m)
    have hterm_le : ∀ k : ℤ,
        ENNReal.ofReal (((2 ^ j : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal)) ≤
        ⨆ jk : ℕ × ℤ, ENNReal.ofReal ‖dyadicSlice p q x jk‖ := fun k ↦ by
      refine le_trans ?_ (le_iSup (fun jk : ℕ × ℤ ↦ ENNReal.ofReal ‖dyadicSlice p q x jk‖) (j, k))
      rw [norm_dyadicSlice_eq hp, dyadicWeight_eq_card_rpow p q j k, card_dyadicInterval]
    have ha_nn : ∀ k : ℤ, 0 ≤ ((2 ^ j : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
        (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (1 / p.toReal) := fun k ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (hsum_nn _) _)
    have hprod_le :
        ENNReal.ofReal (((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
          (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (1 / p.toReal)) ≤
        ENNReal.ofReal 5 * ⨆ jk : ℕ × ℤ, ENNReal.ofReal ‖dyadicSlice p q x jk‖ := by
      have hreal : ((2 * N + 1 : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
            (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (1 / p.toReal) ≤
          ((2 ^ j : ℕ) : ℝ) ^ (q⁻¹.toReal - p⁻¹.toReal) *
            ((∑ l ∈ dyadicInterval j (k₀ - 2), |x l| ^ p.toReal) ^ (1 / p.toReal) +
              (∑ l ∈ dyadicInterval j (k₀ - 1), |x l| ^ p.toReal) ^ (1 / p.toReal) +
              (∑ l ∈ dyadicInterval j k₀, |x l| ^ p.toReal) ^ (1 / p.toReal) +
              (∑ l ∈ dyadicInterval j (k₀ + 1), |x l| ^ p.toReal) ^ (1 / p.toReal) +
              (∑ l ∈ dyadicInterval j (k₀ + 2), |x l| ^ p.toReal) ^ (1 / p.toReal)) :=
        mul_le_mul hw_le hsum_le (Real.rpow_nonneg (hsum_nn _) _) (by positivity)
      refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
      simp only [mul_add]
      rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (ha_nn _) (ha_nn _))
          (ha_nn _)) (ha_nn _)) (ha_nn _),
        ENNReal.ofReal_add (add_nonneg (add_nonneg (ha_nn _) (ha_nn _)) (ha_nn _)) (ha_nn _),
        ENNReal.ofReal_add (add_nonneg (ha_nn _) (ha_nn _)) (ha_nn _),
        ENNReal.ofReal_add (ha_nn _) (ha_nn _)]
      have h5 := add_le_add (add_le_add (add_le_add (add_le_add
        (hterm_le (k₀ - 2)) (hterm_le (k₀ - 1))) (hterm_le k₀))
        (hterm_le (k₀ + 1))) (hterm_le (k₀ + 2))
      refine h5.trans_eq ?_
      rw [show ENNReal.ofReal 5 = (5 : ℝ≥0∞) by norm_num]
      ring
    exact hprod_le.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) bot_le)
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
    have hr_ge1 : 1 ≤ r.toReal := ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)
    have h25 : (5 : ℝ) * (5 : ℝ) ^ r.toReal ≤ (25 : ℝ) ^ r.toReal := by
      have h5le : (5 : ℝ) ≤ (5 : ℝ) ^ r.toReal := by
        nth_rw 1 [← Real.rpow_one 5]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_ge1
      rw [show (25 : ℝ) = 5 * 5 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
      exact mul_le_mul_of_nonneg_right h5le (by positivity)
    simp only [centeredENorm, dyadicENorm, hr, ↓reduceIte]
    have hmul_c : ENNReal.ofReal 25 = (ENNReal.ofReal ((25 : ℝ) ^ r.toReal)) ^ (1 / r.toReal) := by
      conv_lhs => rw [show (25 : ℝ) = ((25 : ℝ) ^ r.toReal) ^ (1 / r.toReal) by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hr_pos.ne', Real.rpow_one]]
      exact (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _)
        (one_div_nonneg.mpr hr_pos.le)).symm
    rw [hmul_c, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr_pos.le),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr_pos.le)
    rw [tsum_prod', tsum_dyadicScaleIdx]
    have hN_bound : ∀ j : ℕ, ∀ N ∈ dyadicScaleFiber j,
        ∑' m : ℤ,
          ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
        ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) *
            ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)) := by
      intro j N hN
      have hjN : dyadicScaleIdx N = j := (mem_dyadicScaleFiber j N).mp hN
      have hNj : N ≤ 2 ^ j := hjN ▸ dyadicScaleIdx_le_pow N
      have hj_le : ((2 ^ j : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hjN ▸ pow_dyadicScaleIdx_le N)
      have hexp2_np : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2 ≤ 0 := by
        have : r.toReal * (q⁻¹.toReal - p⁻¹.toReal) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hr_pos.le hexp_np
        linarith
      have hw_le : ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) ≤
          ((2 ^ j : ℕ) : ℝ) ^ (-2 : ℝ) *
            ((2 ^ j : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hj_le hexp2_np
        refine h1.trans_eq ?_
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      let a : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)
      have hterm_m : ∀ m : ℤ,
          ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
          (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ * ENNReal.ofReal ((5 : ℝ) ^ r.toReal) *
            (a (dyadicIndex j m - 2) + a (dyadicIndex j m - 1) + a (dyadicIndex j m) +
              a (dyadicIndex j m + 1) + a (dyadicIndex j m + 2)) := by
        intro m
        have hsum_le := local_lp_sum_union5_rpow hp hr x _ _ _ _ _ _
          (centeredInterval_subset_dyadic_union_le j hNj m)
        have ha_eq : ∀ k : ℤ, a k = ENNReal.ofReal
            (((2 ^ j : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
              (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) := fun k ↦ by
          dsimp [a]
          rw [norm_dyadicSlice_rpow_eq hp x (j, k), card_dyadicInterval]
        have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have hreal :
            ((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) ≤
            (((2 ^ j : ℕ) : ℝ) ^ (-2 : ℝ) * (5 : ℝ) ^ r.toReal) *
              (((2 ^ j : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
                ((∑ l ∈ dyadicInterval j (dyadicIndex j m - 2), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal) +
                  (∑ l ∈ dyadicInterval j (dyadicIndex j m - 1), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal) +
                  (∑ l ∈ dyadicInterval j (dyadicIndex j m), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal) +
                  (∑ l ∈ dyadicInterval j (dyadicIndex j m + 1), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal) +
                  (∑ l ∈ dyadicInterval j (dyadicIndex j m + 2), |x l| ^ p.toReal) ^
                    (r.toReal / p.toReal))) := by
          have hm1 := mul_le_mul hw_le hsum_le (Real.rpow_nonneg (hsum_nn _) _) (by positivity)
          refine hm1.trans_eq ?_; ring
        refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
        have h2j_z : ENNReal.ofReal (((2 ^ j : ℕ) : ℝ) ^ (-2 : ℝ) * (5 : ℝ) ^ r.toReal) =
            (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ *
              ENNReal.ofReal ((5 : ℝ) ^ r.toReal) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
            zpow_two, ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        have hb_nn : ∀ k : ℤ, 0 ≤ ((2 ^ j : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal)) *
            (∑ l ∈ dyadicInterval j k, |x l| ^ p.toReal) ^ (r.toReal / p.toReal) := fun k ↦
          mul_nonneg (Real.rpow_nonneg h2j_pos.le _) (Real.rpow_nonneg (hsum_nn _) _)
        rw [ENNReal.ofReal_mul (by positivity), h2j_z]
        simp only [mul_add]
        rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (hb_nn _) (hb_nn _))
            (hb_nn _)) (hb_nn _)) (hb_nn _),
          ENNReal.ofReal_add (add_nonneg (add_nonneg (hb_nn _) (hb_nn _)) (hb_nn _)) (hb_nn _),
          ENNReal.ofReal_add (add_nonneg (hb_nn _) (hb_nn _)) (hb_nn _),
          ENNReal.ofReal_add (hb_nn _) (hb_nn _)]
        simp_rw [← ha_eq]
        rw [mul_add, mul_add, mul_add, mul_add]
      calc
        ∑' m : ℤ, ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal))
            ≤ ∑' m : ℤ, (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ *
                ENNReal.ofReal ((5 : ℝ) ^ r.toReal) *
                (a (dyadicIndex j m - 2) + a (dyadicIndex j m - 1) + a (dyadicIndex j m) +
                  a (dyadicIndex j m + 1) + a (dyadicIndex j m + 2)) :=
              _root_.tsum_le_tsum hterm_m
        _ = (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ * ENNReal.ofReal ((5 : ℝ) ^ r.toReal) *
              ((∑' m : ℤ, a (dyadicIndex j m + (-2))) + (∑' m : ℤ, a (dyadicIndex j m + (-1))) +
                (∑' m : ℤ, a (dyadicIndex j m + 0)) + (∑' m : ℤ, a (dyadicIndex j m + 1)) +
                (∑' m : ℤ, a (dyadicIndex j m + 2))) := by
              rw [ENNReal.tsum_mul_left]
              congr 1
              simp only [sub_eq_add_neg, add_zero]
              rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
                CompleteLattice.summable.tsum_add CompleteLattice.summable,
                CompleteLattice.summable.tsum_add CompleteLattice.summable,
                CompleteLattice.summable.tsum_add CompleteLattice.summable]
        _ = (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ * ENNReal.ofReal ((5 : ℝ) ^ r.toReal) *
              (5 * (((2 ^ j : ℕ) : ℝ≥0∞) * ∑' k : ℤ, a k)) := by
              simp_rw [tsum_dyadic_const_shift]
              ring
        _ = ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) * ∑' k : ℤ, a k) := by
              have h5eq : ENNReal.ofReal ((5 : ℝ) ^ r.toReal) * 5 =
                  ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) := by
                rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
                  ← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by norm_num),
                  Real.rpow_one]
              have h2j0 : ((2 ^ j : ℕ) : ℝ≥0∞) ≠ 0 := by
                exact_mod_cast pow_ne_zero j two_ne_zero
              have h2jt : ((2 ^ j : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
              calc (((2 ^ j : ℕ) : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞))⁻¹ *
                    ENNReal.ofReal ((5 : ℝ) ^ r.toReal) *
                    (5 * (((2 ^ j : ℕ) : ℝ≥0∞) * ∑' k : ℤ, a k))
                  = ((((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
                      (((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ j : ℕ) : ℝ≥0∞))) *
                      (ENNReal.ofReal ((5 : ℝ) ^ r.toReal) * 5)) * ∑' k : ℤ, a k := by
                      rw [ENNReal.mul_inv (Or.inl h2j0) (Or.inl h2jt)]; ring
                _ = ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
                      (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) * ∑' k : ℤ, a k) := by
                    rw [ENNReal.inv_mul_cancel h2j0 h2jt, mul_one, h5eq, mul_assoc]
    have hj_bound : ∀ j : ℕ,
        ∑ N ∈ dyadicScaleFiber j, ∑' m : ℤ,
          ENNReal.ofReal
            (((2 * N + 1 : ℕ) : ℝ) ^ (r.toReal * (q⁻¹.toReal - p⁻¹.toReal) - 2) *
              (∑ l ∈ centeredInterval m N, |x l| ^ p.toReal) ^ (r.toReal / p.toReal)) ≤
        ENNReal.ofReal ((25 : ℝ) ^ r.toReal) *
          ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal) := by
      intro j
      calc
        ∑ N ∈ dyadicScaleFiber j, _
            ≤ ∑ _N ∈ dyadicScaleFiber j,
                ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) *
                    ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)) :=
              Finset.sum_le_sum fun N hN ↦ hN_bound j N hN
        _ = ((dyadicScaleFiber j).card : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) *
                ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ 1 * (ENNReal.ofReal ((5 : ℝ) ^ (r.toReal + 1)) *
                ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal)) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              have hcard : ((dyadicScaleFiber j).card : ℝ≥0∞) ≤ ((2 ^ j : ℕ) : ℝ≥0∞) := by
                exact_mod_cast card_dyadicScaleFiber_le j
              exact (mul_le_mul_of_nonneg_right hcard bot_le).trans
                (ENNReal.mul_inv_le_one ((2 ^ j : ℕ) : ℝ≥0∞))
        _ ≤ ENNReal.ofReal ((25 : ℝ) ^ r.toReal) *
              ∑' k : ℤ, ENNReal.ofReal (‖dyadicSlice p q x (j, k)‖ ^ r.toReal) := by
              rw [one_mul]
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              refine ENNReal.ofReal_le_ofReal ?_
              rwa [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm _ 5]
    refine (_root_.tsum_le_tsum hj_bound).trans ?_
    rw [tsum_prod']
    refine _root_.tsum_le_tsum fun j ↦ ?_
    rw [ENNReal.tsum_mul_left]

/-- Exact membership equivalence between `MemBourgainMorrey p q r x` and finiteness of the
scale-normalized centered functional `centeredENorm p q r x`. -/
theorem memBourgainMorrey_iff_centeredENorm_lt_top {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p ≤ q) (hp : p ≠ ∞) (x : ℤ → ℝ) :
    MemBourgainMorrey p q r x ↔ centeredENorm p q r x < ∞ := by
  rw [memBourgainMorrey_iff_dyadicENorm_lt_top (p := p) (q := q) (r := r) x]
  constructor
  · intro h
    refine lt_of_le_of_lt (centeredENorm_le_dyadicENorm hpq hp x) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h
  · intro h
    have h1 := (dyadicENorm_le_dyadicLengthENorm (p := p) (q := q) (r := r) hpq hp x).trans
      (mul_le_mul_of_nonneg_left
        (dyadicLengthENorm_le_centeredENorm (p := p) (q := q) (r := r) hpq hp x) bot_le)
    refine lt_of_le_of_lt h1 ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

/-- Exact membership equivalence between `MemBourgainMorrey p q r x` and finiteness of the
scale-normalized dyadic-length functional `dyadicLengthENorm p q r x`. -/
theorem memBourgainMorrey_iff_dyadicLengthENorm_lt_top {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpq : p ≤ q) (hp : p ≠ ∞) (x : ℤ → ℝ) :
    MemBourgainMorrey p q r x ↔ dyadicLengthENorm p q r x < ∞ := by
  rw [memBourgainMorrey_iff_dyadicENorm_lt_top (p := p) (q := q) (r := r) x]
  constructor
  · intro h
    have h1 := (dyadicLengthENorm_le_centeredENorm (p := p) (q := q) (r := r) hpq hp x).trans
      (mul_le_mul_of_nonneg_left
        (centeredENorm_le_dyadicENorm (p := p) (q := q) (r := r) hpq hp x) bot_le)
    refine lt_of_le_of_lt h1 ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · intro h
    refine lt_of_le_of_lt (dyadicENorm_le_dyadicLengthENorm hpq hp x) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- Explicit upper bound `centeredNorm p q r x ≤ 25 * ‖x‖` on `BourgainMorreySeq p q r`
(Lemma 3.6, `\label{lem:norm_equivalence}`). -/
theorem centeredNorm_le_mul_norm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    centeredNorm p q r x ≤ 25 * ‖x‖ := by
  have hd_eq : dyadicENorm p q r x = ENNReal.ofReal ‖x‖ := dyadicENorm_eq_bourgainMorrey_norm x
  have hup_enn : centeredENorm p q r x ≤ ENNReal.ofReal (25 * ‖x‖) := by
    refine (centeredENorm_le_dyadicENorm hpq hp x).trans ?_
    rw [hd_eq, ENNReal.ofReal_mul (by norm_num)]
  rw [centeredNorm_def]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Explicit lower comparison bound
`‖x‖ ≤ 4^(1 + 1/p - 1/q) * 2^(4 + 2(1/p - 1/q)) * centeredNorm p q r x`
on `BourgainMorreySeq p q r` (Lemma 3.6, `\label{lem:norm_equivalence}`). -/
theorem norm_le_mul_centeredNorm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    ‖x‖ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * centeredNorm p q r x := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))
  let B : ℝ := (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hc_lt : centeredENorm p q r x < ∞ :=
    (memBourgainMorrey_iff_centeredENorm_lt_top hpq hp x).mp x.mem
  have hd_eq : dyadicENorm p q r x = ENNReal.ofReal ‖x‖ := dyadicENorm_eq_bourgainMorrey_norm x
  have hlow_enn : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal (A * B) * centeredENorm p q r x := by
    rw [← hd_eq]
    calc dyadicENorm p q r x
        ≤ ENNReal.ofReal A * dyadicLengthENorm p q r x :=
          dyadicENorm_le_dyadicLengthENorm hpq hp x
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * centeredENorm p q r x) :=
          mul_le_mul_of_nonneg_left (dyadicLengthENorm_le_centeredENorm hpq hp x) bot_le
      _ = ENNReal.ofReal (A * B) * centeredENorm p q r x := by
          rw [← mul_assoc, ENNReal.ofReal_mul hA.le]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_lt.ne) hlow_enn
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_pos hA hB).le] at hto
  exact hto

/-- Explicit upper bound on `dyadicLengthNorm p q r x` in terms of `‖x‖`. -/
theorem dyadicLengthNorm_le_mul_norm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    dyadicLengthNorm p q r x ≤
      25 * (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖x‖ := by
  let B : ℝ := (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hB : 0 < B := by positivity
  have hd_eq : dyadicENorm p q r x = ENNReal.ofReal ‖x‖ := dyadicENorm_eq_bourgainMorrey_norm x
  have hup_enn : dyadicLengthENorm p q r x ≤ ENNReal.ofReal (25 * B * ‖x‖) := by
    calc dyadicLengthENorm p q r x
        ≤ ENNReal.ofReal B * centeredENorm p q r x :=
          dyadicLengthENorm_le_centeredENorm hpq hp x
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal 25 * dyadicENorm p q r x) :=
          mul_le_mul_of_nonneg_left (centeredENorm_le_dyadicENorm hpq hp x) bot_le
      _ = ENNReal.ofReal (25 * B * ‖x‖) := by
          rw [hd_eq, ← mul_assoc, ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  rw [dyadicLengthNorm_def]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Explicit lower comparison bound `‖x‖ ≤ 4^(1 + 1/p - 1/q) * dyadicLengthNorm p q r x`. -/
theorem norm_le_mul_dyadicLengthNorm {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) (x : BourgainMorreySeq p q r) :
    ‖x‖ ≤ (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) * dyadicLengthNorm p q r x := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))
  have hA : 0 < A := by positivity
  have hl_lt : dyadicLengthENorm p q r x < ∞ :=
    (memBourgainMorrey_iff_dyadicLengthENorm_lt_top hpq hp x).mp x.mem
  have hd_eq : dyadicENorm p q r x = ENNReal.ofReal ‖x‖ := dyadicENorm_eq_bourgainMorrey_norm x
  have hlow_enn : ENNReal.ofReal ‖x‖ ≤ ENNReal.ofReal A * dyadicLengthENorm p q r x :=
    hd_eq ▸ dyadicENorm_le_dyadicLengthENorm hpq hp x
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl_lt.ne) hlow_enn
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA.le] at hto
  exact hto

/-- Equivalence between `centeredNorm p q r` and the dyadic norm `‖·‖` on `BourgainMorreySeq p q r`
(Lemma 3.6, `\label{lem:norm_equivalence}`). -/
theorem exists_centeredNorm_equiv (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : BourgainMorreySeq p q r,
      c₁ * ‖x‖ ≤ centeredNorm p q r x ∧ centeredNorm p q r x ≤ c₂ * ‖x‖ := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))
  let B : ℝ := (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hAB : 0 < A * B := by positivity
  refine ⟨(A * B)⁻¹, inv_pos.mpr hAB, 25, by norm_num,
    fun x ↦ ⟨?_, centeredNorm_le_mul_norm hpq hp x⟩⟩
  rw [inv_mul_le_iff₀ hAB]
  exact norm_le_mul_centeredNorm hpq hp x

/-- Equivalence between `dyadicLengthNorm p q r` and the dyadic norm `‖·‖` on
`BourgainMorreySeq p q r` (Lemma 3.6, `\label{lem:norm_equivalence}`). -/
theorem exists_dyadicLengthNorm_equiv (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hpq : p ≤ q) (hp : p ≠ ∞) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : BourgainMorreySeq p q r,
      c₁ * ‖x‖ ≤ dyadicLengthNorm p q r x ∧ dyadicLengthNorm p q r x ≤ c₂ * ‖x‖ := by
  let A : ℝ := (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal))
  let B : ℝ := (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨A⁻¹, inv_pos.mpr hA, 25 * B, by positivity,
    fun x ↦ ⟨?_, dyadicLengthNorm_le_mul_norm hpq hp x⟩⟩
  rw [inv_mul_le_iff₀ hA]
  exact norm_le_mul_dyadicLengthNorm hpq hp x

end Papers.arxiv_2602_00322
