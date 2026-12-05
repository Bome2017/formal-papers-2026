module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.RationalCorrespondences
public import Papers.arxiv_2601_18039.SmallerCorrespondence
public import Papers.arxiv_2601_18039.SonnetEquation18

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Birational Sonnet Coincidence and 15-Dimensional Fiber Structure (§7.2–7.25)

This module proves the birational coincidence and exact dimension count for the two-parameter
$R$-correspondence paths `smallCPlusOpen` and `smallCMinusOpen` from Section 7 of the paper under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lower-path parametrization & fiber maps**: Membership characterization
   `mem_smallCMinusOpen_iff` and explicit birational fiber bijections `smallUpperToLower` and
   `smallLowerToUpper`.
2. **Zariski irreducibility & birational equivalence**: Zariski irreducibility of
   `smallCPlusOpen` and `smallCMinusOpen` and the main coincidence theorem
   `small_sonnet12_birationalEq` in $\mathbb{A}^{24}_K =
   \mathbb{A}^{12}_K \times \mathbb{A}^{12}_K$.
3. **Exact 15-dimensionality**: Faithful open embedding `smallUpper15` (`smallUpper15_injOn`)
   showing `C_+^m` (and `C_-^m`) is $15$-dimensional rather than $12$-dimensional due to the
   three independent fiber parameters (`u₁, u₂, u₃` after setting `u₀ = 1`).

## Main declarations

* `Papers.arxiv_2601_18039.mem_smallCMinusOpen_iff`,
  `smallUpperToLower`, `smallLowerToUpper`,
  `smallLower12_smallUpperToLower`, `smallUpper12_smallLowerToUpper`.
* `Papers.arxiv_2601_18039.isIrreducible_affineZariski_smallCPlusOpen`,
  `isIrreducible_affineZariski_smallCMinusOpen`, `small_sonnet12_birationalEq`,
  `isGoodAffineCorr_smallCPlusOpen`, `isGoodAffineCorr_smallCMinusOpen`.
* `Papers.arxiv_2601_18039.smallUpper15`, `smallUpper15Dom`,
  `smallUpper15_mem_smallCPlusOpen`, `smallUpper15_injOn`.

## Source correspondence

* Section 7.12--7.25 (`bz-wronskians6.tex:1825-2173`).

## Formalization Notes

* Section 7 (`L1681`, `L1722`, `L1748`, `L1932`, `L1954`, `L1973`, `L1980`, `L2005`, `L2028`,
  `L2055–2167`): typos substituting `b_6^{iv}` for `b_5^{iv}`, `a_2^v` for `a_2^{vi}`, and `b_1`
  for `a_6 b_4 b_5 b_6 / (a_2''' b_2 b_3)` introduce spurious constraints `(1b1)`, `(2b2)`, `(4a1)`,
  `(4b2)` whose omission preserves `small_sonnet12_birationalEq` while leaving a $3$-dimensional
  fiber (`15` dimensions total; see `ErrataCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

section Sonnet12Birational

/-- Membership characterization of the lower composite correspondence `smallCMinusOpen K`. -/
theorem mem_smallCMinusOpen_iff {K : Type*} [Field K] {x z : Fin 12 → K} :
    (x, z) ∈ smallCMinusOpen K ↔
      ∃ v : Fin 4 → K, (x, v) ∈ smallLower12Dom K ∧ z = smallLower12 x v := by
  constructor
  · rintro ⟨t5, ⟨t4, ⟨t3, ⟨t2, ⟨t1, ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hz⟩
    dsimp only at ht1 ht2 ht3 ht4 ht5 hz
    rw [mem_smallL12_iff] at ht1
    rw [mem_smallR12Open_iff 3] at ht2 hz
    rw [mem_smallR12Open_iff 1] at ht3 ht5
    rcases ht4 with ⟨t3a, ht3a, ht4b⟩
    rw [mem_smallL12_iff] at ht3a ht4b
    dsimp only at ht3a ht4b
    rcases ht2 with ⟨ht1_nz, ht2_6, hp2_raw, ht2_eq⟩
    rcases ht3 with ⟨ht2_nz, ht3_2, hp4_raw, ht3_eq⟩
    rcases ht5 with ⟨ht4_nz, ht5_2, hp5_raw, ht5_eq⟩
    rcases hz with ⟨ht5_nz, hz_6, hp1_raw, hz_eq⟩
    simp only [show (1 : Fin 4).val = 1 from rfl, show (3 : Fin 4).val = 3 from rfl,
      Nat.reduceMul, Nat.reduceAdd,
      Fin.reduceFinMk] at ht2_6 hp2_raw ht2_eq ht3_2 hp4_raw ht3_eq ht5_2 hp5_raw
    simp only [show (1 : Fin 4).val = 1 from rfl, show (3 : Fin 4).val = 3 from rfl,
      Nat.reduceMul, Nat.reduceAdd, Fin.reduceFinMk] at ht5_eq hz_6 hp1_raw hz_eq
    have hx : ∀ i, x i ≠ 0 := fun i ↦ by
      have h' : ∀ j, smallSwapPairs 2 (of12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
          (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)) j ≠ 0 := by
        simpa only [of12_self, ← ht1] using ht1_nz
      rw [smallSwapPairs2_of12] at h'
      fin_cases i
      · exact h' 0
      · exact h' 1
      · exact h' 2
      · exact h' 3
      · exact h' 6
      · exact h' 7
      · exact h' 4
      · exact h' 5
      · exact h' 8
      · exact h' 9
      · exact h' 10
      · exact h' 11
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
    have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6; have hx7 := hx 7
    have hx8 := hx 8; have hx9 := hx 9; have hx10 := hx 10; have hx11 := hx 11
    have hp2 : smallP2 x ≠ 0 := by
      rw [ht1, ← of12_self x, smallSwapPairs2_of12] at hp2_raw
      simp only [of12_6, of12_7, of12_8, of12_10, of12_11] at hp2_raw
      rw [smallP2_def]
      simpa [add_comm] using hp2_raw
    have hp4 : smallP4 x ≠ 0 := by
      rw [ht2_eq, ht1, ← of12_self x, smallSwapPairs2_of12, smallStep3_of12] at hp4_raw
      simp only [of12_2, of12_3, of12_4, of12_6, of12_7] at hp4_raw
      have hne : smallP4 x / x 5 ≠ 0 := by
        rw [smallP4_def]; convert hp4_raw using 1; field_simp
      intro h0; apply hne; rw [h0]; simp
    have hp5 : smallP5 x ≠ 0 := by
      rw [ht4b, ht3a, ht3_eq, ht2_eq, ht1, ← of12_self x, smallSwapPairs2_of12, smallStep3_of12,
        smallStep1_of12, smallSwapPairs3_of12, smallSwapPairs0_of12] at hp5_raw
      simp only [of12_2, of12_3, of12_4, of12_6, of12_7] at hp5_raw
      have hne : t2 6 * smallP5 x / (x 10 * x 9 * x 11) ≠ 0 := by
        rw [smallP5_def]; convert hp5_raw using 1; field_simp; ring
      intro h0; apply hne; rw [h0]; simp
    have hp1 : smallP1 x ≠ 0 := by
      rw [ht5_eq, ht4b, ht3a, ht3_eq, ht2_eq, ht1, ← of12_self x, smallSwapPairs2_of12,
        smallStep3_of12, smallStep1_of12, smallSwapPairs3_of12, smallSwapPairs0_of12,
        smallStep1_of12] at hp1_raw
      simp only [of12_6, of12_7, of12_8, of12_10, of12_11] at hp1_raw
      have hne : x 10 * x 9 * smallP1 x * smallP2 x / (t5 2 * t2 6 * x 1 * x 5) ≠ 0 := by
        rw [smallP1_def, smallP2_def]; convert hp1_raw using 1; field_simp
      intro h0; apply hne; rw [h0]; simp
    refine ⟨![t2 6, t3 2, t5 2, z 6], ⟨hx, fun j ↦ ?_, hp1, hp2, hp4, hp5⟩, ?_⟩
    · fin_cases j <;> assumption
    · rw [smallLower12_def]
      rw [hz_eq, ht5_eq, ht4b, ht3a, ht3_eq, ht2_eq, ht1]
      rfl
  · rintro ⟨v, ⟨hx, hv, hp1, hp2, hp4, hp5⟩, rfl⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
    have hx4 := hx 4; have hx5 := hx 5; have hx6 := hx 6; have hx7 := hx 7
    have hx8 := hx 8; have hx9 := hx 9; have hx10 := hx 10; have hx11 := hx 11
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
    have hp2_sum : x 4 * x 10 * x 11 + x 8 * x 5 ≠ 0 := hp2
    let t1 := smallSwapPairs 2 x
    let t2 := smallStep 3 t1 (v 0)
    let t3 := smallStep 1 t2 (v 1)
    let t4 := smallSwapPairs 0 (smallSwapPairs 3 t3)
    let t5 := smallStep 1 t4 (v 2)
    let t6 := smallStep 3 t5 (v 3)
    have ht1 : (x, t1) ∈ smallL12 K 2 := rfl
    have ht1_nz : ∀ i, t1 i ≠ 0 := smallSwapPairs_ne_zero 2 hx
    have ht2_det : t1 ⟨6, by decide⟩ * t1 ⟨10, by decide⟩ * t1 ⟨11, by decide⟩ +
        t1 ⟨8, by decide⟩ * t1 ⟨7, by decide⟩ ≠ 0 := by
      dsimp only [t1]; rw [← of12_self x, smallSwapPairs2_of12]
      rw [smallP2_def] at hp2
      simpa [add_comm] using hp2
    have ht2 : (t1, t2) ∈ smallR12Open K 3 :=
      (mem_smallR12Open_iff 3).mpr ⟨ht1_nz, hv0, ht2_det, rfl⟩
    have ht2_nz : ∀ i, t2 i ≠ 0 := fun i ↦ by
      dsimp only [t2, t1]
      rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12]
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
      · exact hx3
      · exact hx6
      · exact hx7
      · exact hv0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx10 hx9) hx11) (mul_ne_zero hv0 hx5)
      · exact div_ne_zero hp2_sum hx11
      · exact div_ne_zero (mul_ne_zero hv0 hx5) hx10
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx10) hx11) (mul_ne_zero hv0 hx5)
      · exact div_ne_zero (mul_ne_zero hx10 hx9) hv0
    have ht3_det : t2 ⟨2, by decide⟩ * t2 ⟨6, by decide⟩ * t2 ⟨7, by decide⟩ +
        t2 ⟨4, by decide⟩ * t2 ⟨3, by decide⟩ ≠ 0 := by
      have heq : t2 ⟨2, by decide⟩ * t2 ⟨6, by decide⟩ * t2 ⟨7, by decide⟩ +
          t2 ⟨4, by decide⟩ * t2 ⟨3, by decide⟩ = smallP4 x / x 5 := by
        dsimp only [t2, t1]; rw [smallP4_def]
        conv_lhs => rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12]
        simp only [of12_2, of12_3, of12_4, of12_6, of12_7, Fin.isValue, Fin.reduceFinMk]
        field_simp
      rw [heq]; exact div_ne_zero hp4 hx5
    have ht3 : (t2, t3) ∈ smallR12Open K 1 :=
      (mem_smallR12Open_iff 1).mpr ⟨ht2_nz, hv1, ht3_det, rfl⟩
    have ht4 : (t3, t4) ∈ smallL1L4 K := ⟨smallSwapPairs 3 t3, rfl, rfl⟩
    have ht3_nz : ∀ i, t3 i ≠ 0 := fun i ↦ by
      dsimp only [t3, t2, t1]
      rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12, smallStep1_of12]
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hv1
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hv0 hx7) (div_ne_zero (mul_ne_zero (mul_ne_zero
          hx10 hx9) hx11) (mul_ne_zero hv0 hx5))) (mul_ne_zero hv1 hx3)
      · exact div_ne_zero (by
          rw [show x 2 * v 0 * (x 10 * x 9 * x 11 / (v 0 * x 5)) + x 6 * x 3 =
              smallP4 x / x 5 by rw [smallP4_def]; field_simp]
          exact div_ne_zero hp4 hx5) (div_ne_zero (mul_ne_zero (mul_ne_zero hx10 hx9) hx11)
            (mul_ne_zero hv0 hx5))
      · exact div_ne_zero (mul_ne_zero hv1 hx3) hv0
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx2 hv0) (div_ne_zero (mul_ne_zero (mul_ne_zero
          hx10 hx9) hx11) (mul_ne_zero hv0 hx5))) (mul_ne_zero hv1 hx3)
      · exact div_ne_zero (mul_ne_zero hv0 hx7) hv1
      · exact div_ne_zero hp2_sum hx11
      · exact div_ne_zero (mul_ne_zero hv0 hx5) hx10
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx10) hx11) (mul_ne_zero hv0 hx5)
      · exact div_ne_zero (mul_ne_zero hx10 hx9) hv0
    have ht4_nz : ∀ i, t4 i ≠ 0 :=
      smallSwapPairs_ne_zero 0 (smallSwapPairs_ne_zero 3 ht3_nz)
    have ht5_det : t4 ⟨2, by decide⟩ * t4 ⟨6, by decide⟩ * t4 ⟨7, by decide⟩ +
        t4 ⟨4, by decide⟩ * t4 ⟨3, by decide⟩ ≠ 0 := by
      have heq : t4 ⟨2, by decide⟩ * t4 ⟨6, by decide⟩ * t4 ⟨7, by decide⟩ +
          t4 ⟨4, by decide⟩ * t4 ⟨3, by decide⟩ = v 0 * smallP5 x / (x 10 * x 9 * x 11) := by
        dsimp only [t4, t3, t2, t1]; rw [smallP5_def]
        conv_lhs =>
          rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12, smallStep1_of12,
            smallSwapPairs3_of12, smallSwapPairs0_of12]
        simp only [of12_2, of12_3, of12_4, of12_6, of12_7, Fin.isValue, Fin.reduceFinMk]
        field_simp; ring
      rw [heq]; exact div_ne_zero (mul_ne_zero hv0 hp5) (mul_ne_zero (mul_ne_zero hx10 hx9) hx11)
    have ht5 : (t4, t5) ∈ smallR12Open K 1 :=
      (mem_smallR12Open_iff 1).mpr ⟨ht4_nz, hv2, ht5_det, rfl⟩
    have ht5_nz : ∀ i, t5 i ≠ 0 := fun i ↦ by
      dsimp only [t5, t4, t3, t2, t1]
      rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12, smallStep1_of12,
        smallSwapPairs3_of12, smallSwapPairs0_of12, smallStep1_of12]
      fin_cases i
      · exact hv1
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hv0 hx7) (div_ne_zero (mul_ne_zero (mul_ne_zero
          hx10 hx9) hx11) (mul_ne_zero hv0 hx5))) (mul_ne_zero hv1 hx3)
      · exact hv2
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hp2_sum hx11)
          (div_ne_zero (mul_ne_zero hv1 hx3) hv0))
          (div_ne_zero (mul_ne_zero hv0 hx5) hx10)) (mul_ne_zero hv2 hx1)
      · exact div_ne_zero (by
          rw [show x 0 * ((x 4 * x 10 * x 11 + x 8 * x 5) / x 11) * (v 0 * x 5 / x 10) +
              (x 2 * v 0 * (x 10 * x 9 * x 11 / (v 0 * x 5)) + x 6 * x 3) /
                (x 10 * x 9 * x 11 / (v 0 * x 5)) * x 1 = v 0 * smallP5 x / (x 10 * x 9 * x 11) by
            rw [smallP5_def]; field_simp; ring]
          exact div_ne_zero (mul_ne_zero hv0 hp5) (mul_ne_zero (mul_ne_zero hx10 hx9) hx11))
          (div_ne_zero (mul_ne_zero hv0 hx5) hx10)
      · exact div_ne_zero (mul_ne_zero hv2 hx1) (div_ne_zero hp2_sum hx11)
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx0 (div_ne_zero hp2_sum hx11))
          (div_ne_zero (mul_ne_zero hv0 hx5) hx10)) (mul_ne_zero hv2 hx1)
      · exact div_ne_zero (mul_ne_zero (div_ne_zero hp2_sum hx11)
          (div_ne_zero (mul_ne_zero hv1 hx3) hv0)) hv2
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx2 hv0) (div_ne_zero (mul_ne_zero (mul_ne_zero
          hx10 hx9) hx11) (mul_ne_zero hv0 hx5))) (mul_ne_zero hv1 hx3)
      · exact div_ne_zero (mul_ne_zero hv0 hx7) hv1
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx10) hx11) (mul_ne_zero hv0 hx5)
      · exact div_ne_zero (mul_ne_zero hx10 hx9) hv0
    have ht6_det : t5 ⟨6, by decide⟩ * t5 ⟨10, by decide⟩ * t5 ⟨11, by decide⟩ +
        t5 ⟨8, by decide⟩ * t5 ⟨7, by decide⟩ ≠ 0 := by
      have heq : t5 ⟨6, by decide⟩ * t5 ⟨10, by decide⟩ * t5 ⟨11, by decide⟩ +
          t5 ⟨8, by decide⟩ * t5 ⟨7, by decide⟩ =
          x 10 * x 9 * smallP1 x * smallP2 x / (v 2 * v 0 * x 1 * x 5) := by
        dsimp only [t5, t4, t3, t2, t1]; rw [smallP1_def, smallP2_def]
        conv_lhs =>
          rw [← of12_self x, smallSwapPairs2_of12, smallStep3_of12, smallStep1_of12,
            smallSwapPairs3_of12, smallSwapPairs0_of12, smallStep1_of12]
        simp only [of12_6, of12_7, of12_8, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk]
        field_simp
      rw [heq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx10 hx9) hp1) hp2)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hv2 hv0) hx1) hx5)
    have ht6 : (t5, t6) ∈ smallR12Open K 3 :=
      (mem_smallR12Open_iff 3).mpr ⟨ht5_nz, hv3, ht6_det, rfl⟩
    exact ⟨t5, ⟨t4, ⟨t3, ⟨t2, ⟨t1, ht1, ht2⟩, ht3⟩, ht4⟩, ht5⟩, ht6⟩

/-- Forward fiber map from upper parameters `u` to lower parameters `v`. -/
def smallUpperToLower {K : Type*} [Field K] (x : Fin 12 → K) (u : Fin 4 → K) : Fin 4 → K :=
  ![1, u 3, u 2 * u 0 * smallP2 x / (x 4 * x 10 * x 11),
    x 4 * x 10 * u 1 * x 11 / (x 8 * u 3 * x 5)]

/-- Definitional formula for `smallUpperToLower`. -/
theorem smallUpperToLower_def {K : Type*} [Field K] (x : Fin 12 → K) (u : Fin 4 → K) :
    smallUpperToLower x u =
      ![1, u 3, u 2 * u 0 * smallP2 x / (x 4 * x 10 * x 11),
        x 4 * x 10 * u 1 * x 11 / (x 8 * u 3 * x 5)] :=
  rfl

/-- Backward fiber map from lower parameters `v` to upper parameters `u`. -/
def smallLowerToUpper {K : Type*} [Field K] (x : Fin 12 → K) (v : Fin 4 → K) : Fin 4 → K :=
  ![1, v 3 * x 8 * v 1 * x 5 / (x 4 * x 10 * x 11),
    v 2 * x 4 * x 10 * x 11 / smallP2 x, v 1]

/-- Under `smallUpperToLower`, `smallLower12` agrees identically with `smallUpper12` (`L2159`). -/
theorem smallLower12_smallUpperToLower {K : Type*} [Field K] {x : Fin 12 → K} {u : Fin 4 → K}
    (hu : (x, u) ∈ smallUpper12Dom K) (hp4 : smallP4 x ≠ 0) :
    (x, smallUpperToLower x u) ∈ smallLower12Dom K ∧
      smallLower12 x (smallUpperToLower x u) = smallUpper12 x u := by
  rcases hu with ⟨hx, hu_nz, hp1, hp2, _, hp5⟩
  have hx4 := hx 4; have hx5 := hx 5; have hx8 := hx 8; have hx10 := hx 10; have hx11 := hx 11
  have hu0 := hu_nz 0; have hu1 := hu_nz 1; have hu2 := hu_nz 2; have hu3 := hu_nz 3
  have hv_nz : ∀ j, smallUpperToLower x u j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [smallUpperToLower]
    · exact one_ne_zero
    · exact hu3
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero hu2 hu0) hp2)
        (mul_ne_zero (mul_ne_zero hx4 hx10) hx11)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx4 hx10) hu1) hx11)
        (mul_ne_zero (mul_ne_zero hx8 hu3) hx5)
  refine ⟨⟨hx, hv_nz, hp1, hp2, hp4, hp5⟩, ?_⟩
  rw [smallUpper12_eq_closed hx hu_nz, smallLower12_eq_closed hx hv_nz hp2]
  have hx1 := hx 1; have hx3 := hx 3; have hx7 := hx 7; have hx9 := hx 9
  ext j
  fin_cases j <;>
    simp only [smallUpper12Closed_def, smallLower12Closed_def, smallUpperToLower,
      Matrix.cons_val, Fin.isValue,
      of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10,
      of12_11, Fin.reduceFinMk] <;>
    field_simp

/-- Under `smallLowerToUpper`, `smallUpper12` agrees identically with `smallLower12` (`L2159`). -/
theorem smallUpper12_smallLowerToUpper {K : Type*} [Field K] {x : Fin 12 → K} {v : Fin 4 → K}
    (hv : (x, v) ∈ smallLower12Dom K) (hp3 : smallP3 x ≠ 0) :
    (x, smallLowerToUpper x v) ∈ smallUpper12Dom K ∧
      smallUpper12 x (smallLowerToUpper x v) = smallLower12 x v := by
  rcases hv with ⟨hx, hv_nz, hp1, hp2, _, hp5⟩
  have hx4 := hx 4; have hx5 := hx 5; have hx8 := hx 8; have hx10 := hx 10; have hx11 := hx 11
  have hv1 := hv_nz 1; have hv2 := hv_nz 2; have hv3 := hv_nz 3
  have hu_nz : ∀ j, smallLowerToUpper x v j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [smallLowerToUpper]
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv3 hx8) hv1) hx5)
        (mul_ne_zero (mul_ne_zero hx4 hx10) hx11)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv2 hx4) hx10) hx11) hp2
    · exact hv1
  refine ⟨⟨hx, hu_nz, hp1, hp2, hp3, hp5⟩, ?_⟩
  rw [smallUpper12_eq_closed hx hu_nz, smallLower12_eq_closed hx hv_nz hp2]
  have hx1 := hx 1; have hx3 := hx 3; have hx7 := hx 7; have hx9 := hx 9
  ext j
  fin_cases j <;>
    simp only [smallUpper12Closed_def, smallLower12Closed_def, smallLowerToUpper,
      Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue,
      of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10,
      of12_11, Fin.reduceFinMk] <;>
    field_simp

private lemma exists_small12_common_pt (K : Type*) [Field K] [Infinite K] :
    ∃ x : Fin 12 → K,
      ((x, fun _ ↦ (1 : K)) ∈ smallUpper12Dom K) ∧
      ((x, fun _ ↦ (1 : K)) ∈ smallLower12Dom K) := by
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  let x : Fin 12 → K := of12 1 1 t 1 1 1 t 1 1 1 t 1
  have hx : ∀ i, x i ≠ 0 := fun i ↦ by fin_cases i <;> simp [x, ht0]
  have hp1 : smallP1 x ≠ 0 := by
    simp only [x, smallP1_def, of12_0, of12_1, of12_2, of12_4, of12_5]
    intro h; apply ht1; linear_combination h
  have hp2 : smallP2 x ≠ 0 := by
    simp only [x, smallP2_def, of12_4, of12_5, of12_8, of12_10, of12_11]
    intro h; apply ht1; linear_combination h
  have hp3 : smallP3 x ≠ 0 := by
    simp only [x, smallP3_def, of12_0, of12_1, of12_3, of12_5, of12_6, of12_8, of12_9]
    intro h; apply ht1; linear_combination h
  have hp4 : smallP4 x ≠ 0 := by
    simp only [x, smallP4_def, of12_2, of12_3, of12_5, of12_6, of12_9, of12_10, of12_11]
    have hne : t * (t + 1) ≠ 0 := mul_ne_zero ht0 (fun h ↦ ht1 (by linear_combination h))
    intro h; exact hne (by linear_combination h)
  have hp5 : smallP5 x ≠ 0 := by
    simp only [x, smallP5_def, of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_8,
      of12_9, of12_10, of12_11]
    have hpow : (t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h ↦ ht1 (by linear_combination h))
    intro h; apply hpow; linear_combination h
  exact ⟨x, ⟨hx, fun _ ↦ one_ne_zero, hp1, hp2, hp3, hp5⟩,
    ⟨hx, fun _ ↦ one_ne_zero, hp1, hp2, hp4, hp5⟩⟩

private noncomputable def mvSmallP1 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 4 * X 5 + X 2 * X 1

private noncomputable def mvSmallP2 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 4 * X 10 * X 11 + X 8 * X 5

private noncomputable def mvSmallP3 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 8 * X 5 * X 9 + X 6 * X 1 * X 3

private noncomputable def mvSmallP4 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 2 * X 10 * X 9 * X 11 + X 6 * X 3 * X 5

private noncomputable def mvSmallP5 (K : Type*) [CommRing K] : MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 4 * X 10 * X 5 * X 9 * X 11 + X 0 * X 8 * X 5 ^ 2 * X 9 +
    X 2 * X 10 * X 1 * X 9 * X 11 + X 6 * X 1 * X 3 * X 5

private noncomputable def smallUpper12NumCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  of12 (X 15) (X 10 * X 7 * X 9 * X 11) (X 14 * X 12 * mvSmallP2 K)
    (X 15 * X 4 * X 3 * X 5) (mvSmallP5 K) (X 14 * X 12 * X 1)
    (X 4 * X 10 * X 13 * X 11) (X 14 * X 8 * X 12 * X 7 * X 9)
    (X 4 * X 10 * X 11 * mvSmallP1 K) (X 4 * X 10 * X 13 * X 3)
    (X 0 * X 8 * X 5 * X 9) (X 8 * X 7)

private noncomputable def smallUpper12DenCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  of12 1 (X 15 * X 3 * X 5) (X 4 * X 10 * X 11) (X 14 * X 12 * X 1)
    (X 5 * X 9 * X 11) (X 4 * X 10) (X 15 * X 8 * X 5)
    (X 15 * X 4 * X 13 * X 3) (X 14 * X 12 * X 1 * X 5)
    (X 14 * X 8 * X 12) (X 13 * X 1 * X 3) (X 13)

private noncomputable def smallLower12NumCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  of12 (X 13) (X 10 * X 7 * X 9 * X 11) (X 14)
    (X 13 * X 3 * X 5 * mvSmallP2 K) (mvSmallP5 K) (X 14 * X 1 * X 11)
    (X 15) (X 14 * X 4 * X 10 ^ 2 * X 7 * X 9 * X 11 ^ 2)
    (mvSmallP1 K * mvSmallP2 K) (X 15 * X 13 * X 3 * X 5 * mvSmallP2 K)
    (X 0 * X 4 * X 10 * X 9 * X 11) (X 4 * X 10 * X 7 * X 11)

private noncomputable def smallLower12DenCore (K : Type*) [CommRing K] :
    Fin 12 → MvPolynomial (Fin 16) K :=
  let X := MvPolynomial.X (R := K)
  of12 1 (X 13 * X 3 * X 5) 1 (X 14 * X 10 * X 1 * X 11)
    (X 5 * X 9 * X 11) (mvSmallP2 K) 1
    (X 15 * X 13 ^ 2 * X 3 * X 5 * mvSmallP2 K)
    (X 14 * X 1 * X 5) (X 14 * X 4 * X 10 * X 11 ^ 2)
    (X 15 * X 13 * X 1 * X 3) (X 15 * X 13 * X 5)

private noncomputable def smallUpper12Num (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then MvPolynomial.X ⟨i.val, Nat.lt_trans hi (by decide)⟩
    else smallUpper12NumCore K ⟨i.val - 12, by omega⟩

private noncomputable def smallUpper12Den (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then 1 else smallUpper12DenCore K ⟨i.val - 12, by omega⟩

private noncomputable def smallLower12Num (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then MvPolynomial.X ⟨i.val, Nat.lt_trans hi (by decide)⟩
    else smallLower12NumCore K ⟨i.val - 12, by omega⟩

private noncomputable def smallLower12Den (K : Type*) [CommRing K] :
    Fin 24 → MvPolynomial (Fin 16) K :=
  fun i ↦ if hi : i.val < 12 then 1 else smallLower12DenCore K ⟨i.val - 12, by omega⟩

private lemma pairFinEquiv_12_4_apply {K : Type*} (x : Fin 12 → K) (u : Fin 4 → K)
    (i : Fin 16) :
    pairFinEquiv 12 4 K (x, u) i =
      if h : i.val < 12 then x ⟨i.val, h⟩ else u ⟨i.val - 12, by omega⟩ :=
  pairFinEquiv_apply (x, u) i

private lemma pairFinEquiv_12_12_apply {K : Type*} (x z : Fin 12 → K) (i : Fin 24) :
    pairFinEquiv 12 12 K (x, z) i =
      if h : i.val < 12 then x ⟨i.val, h⟩ else z ⟨i.val - 12, by omega⟩ :=
  pairFinEquiv_apply (x, z) i

/-- Over an infinite field `K`, the graph of `smallCPlusOpen K` in $\mathbb{A}^{24}_K$ is Zariski
irreducible (`§7`). -/
theorem isIrreducible_affineZariski_smallCPlusOpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 24 → K) (affineZariskiTopology K (Fin 24))
      (pairFinEquiv 12 12 K '' smallCPlusOpen K) := by
  let D : Set (Fin 16 → K) := pairFinEquiv 12 4 K '' smallUpper12Dom K
  have hD_open : @IsOpen (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 16, MvPolynomial.X i) *
        mvSmallP1 K * mvSmallP2 K * mvSmallP3 K * mvSmallP5 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, u, ⟨hx, hu, hp1, hp2, hp3, hp5⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_12_4_apply]
        split_ifs
        · exact hx _
        · exact hu _
      · simpa [mvSmallP1, smallP1_def, pairFinEquiv_12_4_apply] using hp1
      · simpa [mvSmallP2, smallP2_def, pairFinEquiv_12_4_apply] using hp2
      · simpa [mvSmallP3, smallP3_def, pairFinEquiv_12_4_apply] using hp3
      · simpa [mvSmallP5, smallP5_def, pairFinEquiv_12_4_apply] using hp5
    · rintro ⟨⟨⟨⟨hw, hp1⟩, hp2⟩, hp3⟩, hp5⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun i ↦ w ⟨12 + i.val, by omega⟩,
        ⟨fun i ↦ hw _, fun i ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvSmallP1, smallP1_def] using hp1
      · simpa [mvSmallP2, smallP2_def] using hp2
      · simpa [mvSmallP3, smallP3_def] using hp3
      · simpa [mvSmallP5, smallP5_def] using hp5
      · ext i; rw [pairFinEquiv_12_4_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨x₀, hx₀, -⟩ := exists_small12_common_pt K
  have hD_irr : @IsIrreducible (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 12 4 K (x₀, fun _ ↦ 1), ⟨(x₀, fun _ ↦ 1), hx₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 24, MvPolynomial.aeval w (smallUpper12Den K i) ≠ 0 := by
    rintro _ ⟨⟨x, u⟩, ⟨hx, hu, _, _, _, _⟩, rfl⟩ i
    by_cases hi : i.val < 12
    · simp [smallUpper12Den, hi]
    · simp only [smallUpper12Den, hi, ↓reduceDIte]
      have hsub : ∀ j : Fin 12,
          MvPolynomial.aeval (pairFinEquiv 12 4 K (x, u)) (smallUpper12DenCore K j) ≠ 0 := by
        intro j; fin_cases j <;> simp [smallUpper12DenCore, pairFinEquiv_12_4_apply, hx, hu]
      exact hsub ⟨i.val - 12, by omega⟩
  have himg : pairFinEquiv 12 12 K '' smallCPlusOpen K =
      (fun w i ↦ MvPolynomial.aeval w (smallUpper12Num K i) /
        MvPolynomial.aeval w (smallUpper12Den K i)) '' D := by
    have hpt : ∀ x u, (x, u) ∈ smallUpper12Dom K →
        pairFinEquiv 12 12 K (x, smallUpper12 x u) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 12 4 K (x, u)) (smallUpper12Num K i) /
            MvPolynomial.aeval (pairFinEquiv 12 4 K (x, u)) (smallUpper12Den K i) := by
      intro x u hu
      rw [smallUpper12_eq_closed hu.1 hu.2.1]
      ext i
      by_cases hi : i.val < 12
      · simp [pairFinEquiv_12_12_apply, pairFinEquiv_12_4_apply, smallUpper12Num,
          smallUpper12Den, hi]
      · simp only [pairFinEquiv_12_12_apply, smallUpper12Num,
          smallUpper12Den, hi, ↓reduceDIte]
        have hsub : ∀ j : Fin 12, smallUpper12Closed x u j =
            MvPolynomial.aeval (pairFinEquiv 12 4 K (x, u)) (smallUpper12NumCore K j) /
              MvPolynomial.aeval (pairFinEquiv 12 4 K (x, u)) (smallUpper12DenCore K j) := by
          intro j
          fin_cases j <;> simp [smallUpper12Closed_def, smallUpper12NumCore, smallUpper12DenCore,
            mvSmallP1, mvSmallP2, mvSmallP5, smallP1_def, smallP2_def, smallP5_def,
            pairFinEquiv_12_4_apply]
        exact hsub ⟨i.val - 12, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨x, z'⟩, hmem, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_smallCPlusOpen_iff.mp hmem
      exact ⟨pairFinEquiv 12 4 K (x, u), ⟨(x, u), hu, rfl⟩, (hpt x u hu).symm⟩
    · rintro ⟨_, ⟨⟨x, u⟩, hu, rfl⟩, rfl⟩
      exact ⟨(x, smallUpper12 x u), mem_smallCPlusOpen_iff.mpr ⟨u, hu, rfl⟩, hpt x u hu⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (smallUpper12Num K) (smallUpper12Den K) hD_irr hQ

/-- Over an infinite field `K`, the graph of `smallCMinusOpen K` in $\mathbb{A}^{24}_K$ is Zariski
irreducible (`§7`). -/
theorem isIrreducible_affineZariski_smallCMinusOpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 24 → K) (affineZariskiTopology K (Fin 24))
      (pairFinEquiv 12 12 K '' smallCMinusOpen K) := by
  let D : Set (Fin 16 → K) := pairFinEquiv 12 4 K '' smallLower12Dom K
  have hD_open : @IsOpen (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 16, MvPolynomial.X i) *
        mvSmallP1 K * mvSmallP2 K * mvSmallP4 K * mvSmallP5 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, v, ⟨hx, hv, hp1, hp2, hp4, hp5⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_12_4_apply]
        split_ifs
        · exact hx _
        · exact hv _
      · simpa [mvSmallP1, smallP1_def, pairFinEquiv_12_4_apply] using hp1
      · simpa [mvSmallP2, smallP2_def, pairFinEquiv_12_4_apply] using hp2
      · simpa [mvSmallP4, smallP4_def, pairFinEquiv_12_4_apply] using hp4
      · simpa [mvSmallP5, smallP5_def, pairFinEquiv_12_4_apply] using hp5
    · rintro ⟨⟨⟨⟨hw, hp1⟩, hp2⟩, hp4⟩, hp5⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun i ↦ w ⟨12 + i.val, by omega⟩,
        ⟨fun i ↦ hw _, fun i ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvSmallP1, smallP1_def] using hp1
      · simpa [mvSmallP2, smallP2_def] using hp2
      · simpa [mvSmallP4, smallP4_def] using hp4
      · simpa [mvSmallP5, smallP5_def] using hp5
      · ext i; rw [pairFinEquiv_12_4_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨x₀, -, hx₀⟩ := exists_small12_common_pt K
  have hD_irr : @IsIrreducible (Fin 16 → K) (affineZariskiTopology K (Fin 16)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 12 4 K (x₀, fun _ ↦ 1), ⟨(x₀, fun _ ↦ 1), hx₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 24, MvPolynomial.aeval w (smallLower12Den K i) ≠ 0 := by
    rintro _ ⟨⟨x, v⟩, ⟨hx, hv, _, hp2, _, _⟩, rfl⟩ i
    by_cases hi : i.val < 12
    · simp [smallLower12Den, hi]
    · simp only [smallLower12Den, hi, ↓reduceDIte]
      have hsub : ∀ j : Fin 12,
          MvPolynomial.aeval (pairFinEquiv 12 4 K (x, v)) (smallLower12DenCore K j) ≠ 0 := by
        intro j
        rw [smallP2_def] at hp2
        fin_cases j <;>
          simp [smallLower12DenCore, mvSmallP2, pairFinEquiv_12_4_apply, hx, hv, hp2]
      exact hsub ⟨i.val - 12, by omega⟩
  have himg : pairFinEquiv 12 12 K '' smallCMinusOpen K =
      (fun w i ↦ MvPolynomial.aeval w (smallLower12Num K i) /
        MvPolynomial.aeval w (smallLower12Den K i)) '' D := by
    have hpt : ∀ x v, (x, v) ∈ smallLower12Dom K →
        pairFinEquiv 12 12 K (x, smallLower12 x v) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 12 4 K (x, v)) (smallLower12Num K i) /
            MvPolynomial.aeval (pairFinEquiv 12 4 K (x, v)) (smallLower12Den K i) := by
      intro x v hv
      rw [smallLower12_eq_closed hv.1 hv.2.1 hv.2.2.2.1]
      ext i
      by_cases hi : i.val < 12
      · simp [pairFinEquiv_12_12_apply, pairFinEquiv_12_4_apply, smallLower12Num,
          smallLower12Den, hi]
      · simp only [pairFinEquiv_12_12_apply, smallLower12Num,
          smallLower12Den, hi, ↓reduceDIte]
        have hsub : ∀ j : Fin 12, smallLower12Closed x v j =
            MvPolynomial.aeval (pairFinEquiv 12 4 K (x, v)) (smallLower12NumCore K j) /
              MvPolynomial.aeval (pairFinEquiv 12 4 K (x, v)) (smallLower12DenCore K j) := by
          intro j
          fin_cases j <;> simp [smallLower12Closed_def, smallLower12NumCore, smallLower12DenCore,
            mvSmallP1, mvSmallP2, mvSmallP5, smallP1_def, smallP2_def, smallP5_def,
            pairFinEquiv_12_4_apply]
        exact hsub ⟨i.val - 12, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨x, z'⟩, hmem, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_smallCMinusOpen_iff.mp hmem
      exact ⟨pairFinEquiv 12 4 K (x, v), ⟨(x, v), hv, rfl⟩, (hpt x v hv).symm⟩
    · rintro ⟨_, ⟨⟨x, v⟩, hv, rfl⟩, rfl⟩
      exact ⟨(x, smallLower12 x v), mem_smallCMinusOpen_iff.mpr ⟨v, hv, rfl⟩, hpt x v hv⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (smallLower12Num K) (smallLower12Den K) hD_irr hQ

/-- **Main Theorem (§7.25, repaired)**: Over any infinite field `K`, the two-parameter
sonnet correspondences `smallCPlusOpen K` and `smallCMinusOpen K` coincide birationally
(`BirationalEq`) in $\mathbb{A}^{24}_K = \mathbb{A}^{12}_K \times \mathbb{A}^{12}_K$. -/
theorem small_sonnet12_birationalEq (K : Type*) [Field K] [Infinite K] :
    BirationalEq K (pairFinEquiv 12 12 K '' smallCPlusOpen K)
      (pairFinEquiv 12 12 K '' smallCMinusOpen K) := by
  let S₁ := pairFinEquiv 12 12 K '' smallCPlusOpen K
  let S₂ := pairFinEquiv 12 12 K '' smallCMinusOpen K
  let P1 : MvPolynomial (Fin 24) K :=
    MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 + MvPolynomial.X 2 * MvPolynomial.X 1
  let P2 : MvPolynomial (Fin 24) K :=
    MvPolynomial.X 4 * MvPolynomial.X 10 * MvPolynomial.X 11 + MvPolynomial.X 8 * MvPolynomial.X 5
  let P3 : MvPolynomial (Fin 24) K :=
    MvPolynomial.X 0 * MvPolynomial.X 8 * MvPolynomial.X 5 * MvPolynomial.X 9 +
      MvPolynomial.X 6 * MvPolynomial.X 1 * MvPolynomial.X 3
  let P4 : MvPolynomial (Fin 24) K :=
    MvPolynomial.X 2 * MvPolynomial.X 10 * MvPolynomial.X 9 * MvPolynomial.X 11 +
      MvPolynomial.X 6 * MvPolynomial.X 3 * MvPolynomial.X 5
  let P5 : MvPolynomial (Fin 24) K :=
    MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 10 * MvPolynomial.X 5 *
      MvPolynomial.X 9 * MvPolynomial.X 11 +
      MvPolynomial.X 0 * MvPolynomial.X 8 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 9 +
      MvPolynomial.X 2 * MvPolynomial.X 10 * MvPolynomial.X 1 * MvPolynomial.X 9 *
        MvPolynomial.X 11 +
      MvPolynomial.X 6 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 5
  let W : Set (Fin 24 → K) :=
    {w | (∀ i : Fin 12, w ⟨i.val, by omega⟩ ≠ 0) ∧
      smallP1 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      smallP2 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      smallP3 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      smallP4 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      smallP5 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0}
  have hW_open : @IsOpen (Fin 24 → K) (affineZariskiTopology K (Fin 24)) W := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, MvPolynomial.X ⟨i.val, by omega⟩) * P1 * P2 * P3 * P4 * P5) using 1
    ext w
    simp [W, P1, P2, P3, P4, P5, smallP1_def, smallP2_def, smallP3_def, smallP4_def, smallP5_def,
      Finset.prod_ne_zero_iff, and_assoc]
  have heq : S₁ ∩ W = S₂ ∩ W := by
    ext w
    constructor
    · rintro ⟨⟨⟨x, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨u, hu, rfl⟩ := mem_smallCPlusOpen_iff.mp hmem
      have hp4 : smallP4 x ≠ 0 := by simpa [W, pairFinEquiv_12_12_apply] using hwW.2.2.2.2.1
      obtain ⟨hv, hlow⟩ := smallLower12_smallUpperToLower hu hp4
      refine ⟨⟨(x, smallLower12 x (smallUpperToLower x u)),
        mem_smallCMinusOpen_iff.mpr ⟨smallUpperToLower x u, hv, rfl⟩, ?_⟩, hwW⟩
      rw [hlow]
    · rintro ⟨⟨⟨x, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨v, hv, rfl⟩ := mem_smallCMinusOpen_iff.mp hmem
      have hp3 : smallP3 x ≠ 0 := by simpa [W, pairFinEquiv_12_12_apply] using hwW.2.2.2.1
      obtain ⟨hu, hup⟩ := smallUpper12_smallLowerToUpper hv hp3
      refine ⟨⟨(x, smallUpper12 x (smallLowerToUpper x v)),
        mem_smallCPlusOpen_iff.mpr ⟨smallLowerToUpper x v, hu, rfl⟩, ?_⟩, hwW⟩
      rw [hup]
  obtain ⟨x₀, hx₀1, hx₀2⟩ := exists_small12_common_pt K
  have hne1 : (S₁ ∩ W).Nonempty := by
    refine ⟨pairFinEquiv 12 12 K (x₀, smallUpper12 x₀ (fun _ ↦ 1)),
      ⟨(x₀, smallUpper12 x₀ (fun _ ↦ 1)), mem_smallCPlusOpen_iff.mpr ⟨fun _ ↦ 1, hx₀1, rfl⟩, rfl⟩,
      ?_⟩
    refine ⟨fun i ↦ ?_, hx₀1.2.2.1, hx₀1.2.2.2.1, hx₀1.2.2.2.2.1,
      hx₀2.2.2.2.2.1, hx₀1.2.2.2.2.2⟩
    simpa [pairFinEquiv_12_12_apply] using hx₀1.1 i
  exact ⟨W, hW_open, heq,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_smallCPlusOpen K) hW_open hne1,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_smallCMinusOpen K) hW_open (heq ▸ hne1)⟩

/-- Exact $15$-dimensional faithful parametrization of `smallCPlusOpen K` (with input `w 0..11`
and three independent fiber coordinates `u₁ = w 12`, `u₂ = w 13`, `u₃ = w 14`, setting `u₀ = 1`).
Because `smallUpper12` depends on `(u₀, u₂)` only via `u₀ * u₂`, the graph in $\mathbb{A}^{24}_K$
has dimension $15$ rather than $12$. -/
def smallUpper15 {K : Type*} [Field K] (w : Fin 15 → K) : Fin 24 → K :=
  let x : Fin 12 → K := fun i ↦ w ⟨i.val, by omega⟩
  pairFinEquiv 12 12 K (x, smallUpper12 x ![1, w 12, w 13, w 14])

/-- Evaluation formula for `smallUpper15`. -/
theorem smallUpper15_apply {K : Type*} [Field K] (w : Fin 15 → K) (i : Fin 24) :
    smallUpper15 w i =
      if h : i.val < 12 then w ⟨i.val, by omega⟩
      else smallUpper12 (fun j : Fin 12 ↦ w ⟨j.val, by omega⟩) ![1, w 12, w 13, w 14]
        ⟨i.val - 12, by omega⟩ :=
  rfl

/-- Open domain for the $15$-dimensional parametrization `smallUpper15`. -/
def smallUpper15Dom (K : Type*) [Field K] : Set (Fin 15 → K) :=
  {w | (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩, ![1, w 12, w 13, w 14]) ∈ smallUpper12Dom K}

theorem smallUpper15_mem_smallCPlusOpen {K : Type*} [Field K] {w : Fin 15 → K}
    (hw : w ∈ smallUpper15Dom K) :
    smallUpper15 w ∈ pairFinEquiv 12 12 K '' smallCPlusOpen K :=
  ⟨(_, _), mem_smallCPlusOpen_iff.mpr ⟨![1, w 12, w 13, w 14], hw, rfl⟩, rfl⟩

/-- Injectivity of `smallUpper15` on the open set `smallUpper15Dom K`. -/
theorem smallUpper15_injOn (K : Type*) [Field K] :
    Set.InjOn (smallUpper15 (K := K)) (smallUpper15Dom K) := by
  intro w hw w' hw' heq
  have hx_eq : (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩) =
      (fun i : Fin 12 ↦ w' ⟨i.val, by omega⟩) := by
    ext i
    have hi := congrFun heq ⟨i.val, by omega⟩
    simpa [smallUpper15_apply, i.isLt] using hi
  have hz_eq : smallUpper12 (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩) ![1, w 12, w 13, w 14] =
      smallUpper12 (fun i : Fin 12 ↦ w' ⟨i.val, by omega⟩) ![1, w' 12, w' 13, w' 14] := by
    ext i
    have hi := congrFun heq ⟨12 + i.val, by omega⟩
    simpa [smallUpper15_apply] using hi
  rw [smallUpper12_eq_closed hw.1 hw.2.1, smallUpper12_eq_closed hw'.1 hw'.2.1] at hz_eq
  have hx := hw.1
  have hu := hw.2.1
  have hu' := hw'.2.1
  have hp2 : smallP2 (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩) ≠ 0 := hw.2.2.2.1
  have hw14 : w 14 = w' 14 := by
    have h0 := congrFun hz_eq 0
    simpa [smallUpper12Closed_def] using h0
  have hw12 : w 12 = w' 12 := by
    have h11 := congrFun hz_eq 11
    simp only [smallUpper12Closed_def, of12_11, Matrix.cons_val_one] at h11
    have h11' : w 8 * w 7 / w 12 = w 8 * w 7 / w' 12 := by
      have hw8 : w' ⟨8, by omega⟩ = w 8 := (congrFun hx_eq 8).symm
      have hw7 : w' ⟨7, by omega⟩ = w 7 := (congrFun hx_eq 7).symm
      simpa [← hw8, ← hw7] using h11
    have hx8 := hx 8; have hx7 := hx 7; have hu1 := hu 1; have hu1' := hu' 1
    dsimp at hx8 hx7 hu1 hu1'
    field_simp at h11'
    exact h11'.symm
  have hw13 : w 13 = w' 13 := by
    have h2 := congrFun hz_eq 2
    simp only [smallUpper12Closed_def, of12_2, Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue,
      Nat.succ_eq_add_one, Nat.reduceAdd, mul_one,
      show (4 : Fin 12).val = 4 from rfl, show (10 : Fin 12).val = 10 from rfl,
      show (11 : Fin 12).val = 11 from rfl] at h2
    have hx4 := hx 4; have hx10 := hx 10; have hx11 := hx 11
    dsimp at hx4 hx10 hx11
    have h2' : w 13 * smallP2 (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩) /
          (w 4 * w 10 * w 11) =
        w' 13 * smallP2 (fun i : Fin 12 ↦ w ⟨i.val, by omega⟩) /
          (w 4 * w 10 * w 11) := by
      have hw4 : w' ⟨4, by omega⟩ = w ⟨4, by omega⟩ := (congrFun hx_eq 4).symm
      have hw10 : w' ⟨10, by omega⟩ = w ⟨10, by omega⟩ := (congrFun hx_eq 10).symm
      have hw11 : w' ⟨11, by omega⟩ = w ⟨11, by omega⟩ := (congrFun hx_eq 11).symm
      rw [← hx_eq, hw4, hw10, hw11] at h2
      exact h2
    field_simp at h2'
    exact h2'
  ext i
  by_cases hi : i.val < 12
  · exact congrFun hx_eq ⟨i.val, hi⟩
  · have hi' : i = 12 ∨ i = 13 ∨ i = 14 := by
      rcases (by omega : i.val = 12 ∨ i.val = 13 ∨ i.val = 14) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hi' with rfl | rfl | rfl <;> assumption

private def smallBackX {K : Type*} [Field K] (z : Fin 12 → K) : Fin 12 → K :=
  of12 (z 10 * z 11 * z 5 * z 9 / (z 3 * z 7)) 1
    (-z 5 * z 9 * (z 10 * z 11 * z 6 - z 7 * z 8) / z 1) 1 (z 3 * z 6 * z 7 / z 1) 1
    ((z 0 * z 10 * z 11 * z 6 * z 7 * z 9 - z 0 * z 7 ^ 2 * z 8 * z 9 -
      z 1 * z 10 * z 11 * z 2 * z 9 + z 1 * z 3 * z 4 * z 7) / (z 11 * z 7 * z 9))
    (z 11 * z 5 * z 9) (-(z 0 * z 6 * z 7 - z 1 * z 2) / (z 5 * z 7 * z 9))
    (z 3 * z 7 / z 11) (z 0 / (z 3 * z 5)) (z 1 / (z 7 * z 9))

private def smallBackU {K : Type*} [Field K] (z : Fin 12 → K) : Fin 4 → K :=
  ![z 3 * z 6 * z 7 / z 1, -(z 0 * z 6 * z 7 - z 1 * z 2) / z 7, z 0 / z 3, z 0]

private lemma smallUpper12Closed_smallBack {K : Type*} [Field K] {z : Fin 12 → K}
    (hz : ∀ i, z i ≠ 0)
    (hq1 : z 10 * z 11 * z 6 - z 7 * z 8 ≠ 0)
    (hq2 : z 0 * z 6 * z 7 - z 1 * z 2 ≠ 0)
    (hq3 : z 0 * z 7 * z 8 * z 9 - z 1 * z 3 * z 4 ≠ 0)
    (hq4 : z 10 * z 11 * z 2 * z 9 - z 3 * z 4 * z 7 ≠ 0)
    (hq5 : z 0 * z 10 * z 11 * z 6 * z 7 * z 9 - z 0 * z 7 ^ 2 * z 8 * z 9 -
      z 1 * z 10 * z 11 * z 2 * z 9 + z 1 * z 3 * z 4 * z 7 ≠ 0) :
    (smallBackX z, smallBackU z) ∈ smallUpper12Dom K ∧
      smallP4 (smallBackX z) ≠ 0 ∧
      smallUpper12 (smallBackX z) (smallBackU z) = z := by
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
  have z4 := hz 4; have z5 := hz 5; have z6 := hz 6; have z7 := hz 7
  have z8 := hz 8; have z9 := hz 9; have z10 := hz 10; have z11 := hz 11
  have hq2' : z 6 * z 7 * z 0 - z 1 * z 2 ≠ 0 := fun h ↦ hq2 (by linear_combination h)
  have hq2'' : z 7 * z 0 * z 6 - z 1 * z 2 ≠ 0 := fun h ↦ hq2 (by linear_combination h)
  have hx : ∀ i, smallBackX z i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [smallBackX, of12_0, of12_1, of12_2, of12_3, of12_4, of12_5,
      of12_6, of12_7, of12_8, of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk]
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z10 z11) z5) z9) (mul_ne_zero z3 z7)
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr z5) z9) hq1) z1
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero z3 z6) z7) z1
    · exact one_ne_zero
    · exact div_ne_zero hq5 (mul_ne_zero (mul_ne_zero z11 z7) z9)
    · exact mul_ne_zero (mul_ne_zero z11 z5) z9
    · exact div_ne_zero (neg_ne_zero.mpr hq2) (mul_ne_zero (mul_ne_zero z5 z7) z9)
    · exact div_ne_zero (mul_ne_zero z3 z7) z11
    · exact div_ne_zero z0 (mul_ne_zero z3 z5)
    · exact div_ne_zero z1 (mul_ne_zero z7 z9)
  have hu : ∀ j, smallBackU z j ≠ 0 := by
    intro j
    fin_cases j <;> simp only [smallBackU]
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero z3 z6) z7) z1
    · exact div_ne_zero (neg_ne_zero.mpr hq2) z7
    · exact div_ne_zero z0 z3
    · exact z0
  have hp1_eq : smallP1 (smallBackX z) = z 5 * z 7 * z 8 * z 9 / z 1 := by
    simp only [smallP1_def, smallBackX, of12_0, of12_1, of12_2, of12_4, of12_5]
    field_simp; ring
  have hp2_eq : smallP2 (smallBackX z) = z 1 * z 2 / (z 5 * z 7 * z 9) := by
    simp only [smallP2_def, smallBackX, of12_4, of12_5, of12_8, of12_10, of12_11]
    field_simp; ring
  have hp3_eq : smallP3 (smallBackX z) =
      -(z 0 * z 7 * z 8 * z 9 - z 1 * z 3 * z 4) / (z 11 * z 9) := by
    simp only [smallP3_def, smallBackX, of12_0, of12_1, of12_3, of12_5, of12_6, of12_8, of12_9]
    field_simp; ring
  have hp4_eq : smallP4 (smallBackX z) =
      -z 1 * (z 10 * z 11 * z 2 * z 9 - z 3 * z 4 * z 7) / (z 11 * z 7 * z 9) := by
    simp only [smallP4_def, smallBackX, of12_2, of12_3, of12_5, of12_6, of12_9, of12_10, of12_11]
    field_simp; ring
  have hp5_eq : smallP5 (smallBackX z) = z 1 * z 3 * z 4 / (z 11 * z 9) := by
    simp only [smallP5_def, smallBackX, of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6,
      of12_8, of12_9, of12_10, of12_11]
    field_simp; ring
  have hp1 : smallP1 (smallBackX z) ≠ 0 := by
    rw [hp1_eq]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z5 z7) z8) z9) z1
  have hp2 : smallP2 (smallBackX z) ≠ 0 := by
    rw [hp2_eq]; exact div_ne_zero (mul_ne_zero z1 z2) (mul_ne_zero (mul_ne_zero z5 z7) z9)
  have hp3 : smallP3 (smallBackX z) ≠ 0 := by
    rw [hp3_eq]; exact div_ne_zero (neg_ne_zero.mpr hq3) (mul_ne_zero z11 z9)
  have hp4 : smallP4 (smallBackX z) ≠ 0 := by
    rw [hp4_eq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr z1) hq4) (mul_ne_zero (mul_ne_zero z11 z7) z9)
  have hp5 : smallP5 (smallBackX z) ≠ 0 := by
    rw [hp5_eq]; exact div_ne_zero (mul_ne_zero (mul_ne_zero z1 z3) z4) (mul_ne_zero z11 z9)
  refine ⟨⟨hx, hu, hp1, hp2, hp3, hp5⟩, hp4, ?_⟩
  rw [smallUpper12_eq_closed hx hu, smallUpper12Closed_def, hp1_eq, hp2_eq, hp5_eq]
  ext i
  fin_cases i <;>
    simp only [smallBackX, smallBackU, of12_0, of12_1, of12_2, of12_3, of12_4, of12_5,
      of12_6, of12_7, of12_8, of12_9, of12_10, of12_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

private lemma isGoodAffineCorr_small12_both (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (smallCPlusOpen K) ∧ IsGoodAffineCorr K (smallCMinusOpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 12)
  let U : Set (Fin 12 → K) :=
    {x | (∀ i, x i ≠ 0) ∧ smallP1 x ≠ 0 ∧ smallP2 x ≠ 0 ∧ smallP3 x ≠ 0 ∧
      smallP4 x ≠ 0 ∧ smallP5 x ≠ 0}
  have hU_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) U := by
    let P1 := X 0 * X 4 * X 5 + X 2 * X 1
    let P2 := X 4 * X 10 * X 11 + X 8 * X 5
    let P3 := X 0 * X 8 * X 5 * X 9 + X 6 * X 1 * X 3
    let P4 := X 2 * X 10 * X 9 * X 11 + X 6 * X 3 * X 5
    let P5 := X 0 * X 4 * X 10 * X 5 * X 9 * X 11 + X 0 * X 8 * X 5 ^ 2 * X 9 +
      X 2 * X 10 * X 1 * X 9 * X 11 + X 6 * X 1 * X 3 * X 5
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 12, X i) * P1 * P2 * P3 * P4 * P5)
      using 1
    ext x
    simp [U, X, P1, P2, P3, P4, P5, smallP1_def, smallP2_def, smallP3_def, smallP4_def,
      smallP5_def, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨x₀, hx₀1, hx₀2⟩ := exists_small12_common_pt K
  have hU_ne : U.Nonempty :=
    ⟨x₀, hx₀1.1, hx₀1.2.2.1, hx₀1.2.2.2.1, hx₀1.2.2.2.2.1, hx₀2.2.2.2.2.1, hx₀1.2.2.2.2.2⟩
  let Q1 : MvPolynomial (Fin 12) K := X 10 * X 11 * X 6 - X 7 * X 8
  let Q2 : MvPolynomial (Fin 12) K := X 0 * X 6 * X 7 - X 1 * X 2
  let Q3 : MvPolynomial (Fin 12) K := X 0 * X 7 * X 8 * X 9 - X 1 * X 3 * X 4
  let Q4 : MvPolynomial (Fin 12) K := X 10 * X 11 * X 2 * X 9 - X 3 * X 4 * X 7
  let Q5 : MvPolynomial (Fin 12) K :=
    X 0 * X 10 * X 11 * X 6 * X 7 * X 9 - X 0 * X 7 ^ 2 * X 8 * X 9 -
      X 1 * X 10 * X 11 * X 2 * X 9 + X 1 * X 3 * X 4 * X 7
  let V : Set (Fin 12 → K) :=
    {z | (∀ i, z i ≠ 0) ∧ MvPolynomial.aeval z Q1 ≠ 0 ∧ MvPolynomial.aeval z Q2 ≠ 0 ∧
      MvPolynomial.aeval z Q3 ≠ 0 ∧ MvPolynomial.aeval z Q4 ≠ 0 ∧ MvPolynomial.aeval z Q5 ≠ 0}
  have hV_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) V := by
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 12, X i) * Q1 * Q2 * Q3 * Q4 * Q5)
      using 1
    ext z; simp [V, X, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, ht1, htm1⟩
  have htm : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have htp : t + 1 ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  let z₀ : Fin 12 → K := of12 t t 1 1 1 1 1 (t ^ 2) 1 1 1 1
  have hV_ne : V.Nonempty := by
    refine ⟨z₀, fun i ↦ by fin_cases i <;> simp [z₀, ht0], ?_, ?_, ?_, ?_, ?_⟩
    · have hQ1 : MvPolynomial.aeval z₀ Q1 = -(t - 1) * (t + 1) := by
        simp [Q1, X, z₀]; ring
      rw [hQ1]; exact mul_ne_zero (neg_ne_zero.mpr htm) htp
    · have hQ2 : MvPolynomial.aeval z₀ Q2 = t * (t - 1) * (t + 1) := by
        simp [Q2, X, z₀]; ring
      rw [hQ2]; exact mul_ne_zero (mul_ne_zero ht0 htm) htp
    · have hQ3 : MvPolynomial.aeval z₀ Q3 = t * (t - 1) * (t + 1) := by
        simp [Q3, X, z₀]; ring
      rw [hQ3]; exact mul_ne_zero (mul_ne_zero ht0 htm) htp
    · have hQ4 : MvPolynomial.aeval z₀ Q4 = -(t - 1) * (t + 1) := by
        simp [Q4, X, z₀]; ring
      rw [hQ4]; exact mul_ne_zero (neg_ne_zero.mpr htm) htp
    · have hQ5 : MvPolynomial.aeval z₀ Q5 = -(t * (t - 1) ^ 2 * (t + 1) ^ 2) := by
        simp [Q5, X, z₀]; ring
      rw [hQ5]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero 2 htm))
        (pow_ne_zero 2 htp))
  have hV_sub : ∀ z ∈ V, (smallBackX z, z) ∈ smallCPlusOpen K ∧
      (smallBackX z, z) ∈ smallCMinusOpen K := by
    rintro z ⟨hz, hq1, hq2, hq3, hq4, hq5⟩
    have hq1' : z 10 * z 11 * z 6 - z 7 * z 8 ≠ 0 := by simpa [Q1, X] using hq1
    have hq2' : z 0 * z 6 * z 7 - z 1 * z 2 ≠ 0 := by simpa [Q2, X] using hq2
    have hq3' : z 0 * z 7 * z 8 * z 9 - z 1 * z 3 * z 4 ≠ 0 := by simpa [Q3, X] using hq3
    have hq4' : z 10 * z 11 * z 2 * z 9 - z 3 * z 4 * z 7 ≠ 0 := by simpa [Q4, X] using hq4
    have hq5' : z 0 * z 10 * z 11 * z 6 * z 7 * z 9 - z 0 * z 7 ^ 2 * z 8 * z 9 -
        z 1 * z 10 * z 11 * z 2 * z 9 + z 1 * z 3 * z 4 * z 7 ≠ 0 := by
      simpa [Q5, X] using hq5
    obtain ⟨hu, hp4, hup⟩ := smallUpper12Closed_smallBack hz hq1' hq2' hq3' hq4' hq5'
    obtain ⟨hv, hlow⟩ := smallLower12_smallUpperToLower hu hp4
    refine ⟨mem_smallCPlusOpen_iff.mpr ⟨smallBackU z, hu, hup.symm⟩,
      mem_smallCMinusOpen_iff.mpr ⟨smallUpperToLower (smallBackX z) (smallBackU z), hv, ?_⟩⟩
    exact (hlow.trans hup).symm
  refine ⟨⟨⟨U, hU_open, hU_ne, fun x hx ↦
        ⟨(x, smallUpper12 x (fun _ ↦ 1)),
          mem_smallCPlusOpen_iff.mpr ⟨fun _ ↦ 1,
            ⟨hx.1, fun _ ↦ one_ne_zero, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(smallBackX z, z), (hV_sub z hz).1, rfl⟩⟩⟩,
    ⟨⟨U, hU_open, hU_ne, fun x hx ↦
        ⟨(x, smallLower12 x (fun _ ↦ 1)),
          mem_smallCMinusOpen_iff.mpr ⟨fun _ ↦ 1,
            ⟨hx.1, fun _ ↦ one_ne_zero, hx.2.1, hx.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(smallBackX z, z), (hV_sub z hz).2, rfl⟩⟩⟩⟩

/-- Over any infinite field `K`, `smallCPlusOpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_smallCPlusOpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (smallCPlusOpen K) :=
  (isGoodAffineCorr_small12_both K).1

/-- Over any infinite field `K`, `smallCMinusOpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_smallCMinusOpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (smallCMinusOpen K) :=
  (isGoodAffineCorr_small12_both K).2

end Sonnet12Birational

end Papers.arxiv_2601_18039
