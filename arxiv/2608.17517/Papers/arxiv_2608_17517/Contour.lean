module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_17517.Asymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Contour Linearity and Concluding Open Conjecture (§7–§8)

Formalization of Corollary `cor:contour` (§1.4 & §7), the column-`0` counting-function corollary
from Remark `rem:edges`, and the finer-error open conjecture `eq:conjecture` (§8) in Shisheng Li,
*Asymptotics of the Tchoukaillon array and a conjecture of Beluhov*
(`tchoukaillon.tex`, lines 223–233, 800–802, 1135–1240):

1. **Contour linearity (§1.4 & §7)**: linear form `tchoukaillonRho i j = π i + 2 j` and level
   regions `tchoukaillonLevelRegion V = {(i, j) | Ч_{i, j} ≤ V}`, together with inner and outer
   triangle inclusions `contour_linearity` of boundary-layer width `O(V^{1/6})`, and the implied
   column-`0` counting-function asymptotic `2 √(V / π) + O(V^{1/6})`.
2. **Concluding conjecture (§8)**: named open-conjecture definitions
   `tchoukaillonSqrtErrorConjecture` (`√Ч_{i, j} - L_{i, j} = O(1)`) and
   `tchoukaillonEntryErrorConjecture` (`Ч_{i, j} - (π i + 2 j + 2)^2 / (4 π) = O(N)`), their
   equivalence `tchoukaillonSqrtErrorConjecture_iff`, and the conditional `O(1)`-width contour
   linearity theorem under `eq:conjecture`.

## Main declarations

- `tchoukaillonRho`, `tchoukaillonLevelRegion`: contour linear form `π i + 2 j` and sublevel set.
- `contour_linearity`: Corollary `cor:contour` showing `R_V` lies between the triangles
  `ρ ≤ 2 √(π V) - 2 ± K V^{1/6}` for all large integers `V`.
- `tchoukaillon_col_zero_count_sub_isBigO`: column-`0` counting function `2 √(V / π) + O(V^{1/6})`.
- `tchoukaillonSqrtErrorConjecture`, `tchoukaillonEntryErrorConjecture`: open conjecture
  `\eqref{eq:conjecture}` in square-root and entry forms.
- `tchoukaillonSqrtErrorConjecture_iff`: equivalence between the two forms of
  `\eqref{eq:conjecture}`.
- `contour_linearity_of_entryErrorConjecture`, `contour_linearity_of_sqrtErrorConjecture`:
  conditional `O(1)` contour boundary width under `\eqref{eq:conjecture}`.

## Source correspondence

- §4.3 (`lines 800–802`): `tchoukaillonRemE_five_nine_three` (`E_3 = -2` for `M = 100`).
- §1.4 & §7 (, , lines 223–233 and 1144–1173):
  `tchoukaillonRho`, `tchoukaillonLevelRegion`, `contour_linearity`.
- §6 (, lines 1135–1141): `tchoukaillon_col_zero_count_sub_isBigO`.
- §8 (, `\eqref{eq:conjecture}`, lines 1176–1205):
  `tchoukaillonSqrtErrorConjecture`, `tchoukaillonEntryErrorConjecture`,
  `tchoukaillonSqrtErrorConjecture_iff`, `contour_linearity_of_entryErrorConjecture`,
  `contour_linearity_of_sqrtErrorConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

open scoped Asymptotics

/-! ### §7 Contour linear form and level regions -/

/-- Linear contour coordinate `ρ(i, j) = π i + 2 j` for the Tchoukaillon array. -/
noncomputable def tchoukaillonRho (i j : ℕ) : ℝ :=
  Real.pi * (i : ℝ) + 2 * (j : ℝ)

/-- Defining formula for `tchoukaillonRho`. -/
theorem tchoukaillonRho_def (i j : ℕ) :
    tchoukaillonRho i j = Real.pi * (i : ℝ) + 2 * (j : ℝ) := by rfl

/-- Column-`0` specialization `tchoukaillonRho i 0 = π i`. -/
@[simp]
theorem tchoukaillonRho_col_zero (i : ℕ) :
    tchoukaillonRho i 0 = Real.pi * (i : ℝ) := by
  rw [tchoukaillonRho_def]
  ring

/-- Lower comparison `2 (i + j + 1) ≤ ρ(i, j) + 2`. -/
theorem two_mul_add_le_tchoukaillonRho_add_two (i j : ℕ) :
    2 * ((i + j + 1 : ℕ) : ℝ) ≤ tchoukaillonRho i j + 2 := by
  rw [tchoukaillonRho_def]
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2i : 2 * (i : ℝ) ≤ Real.pi * (i : ℝ) := mul_le_mul_of_nonneg_right hpi hi
  push_cast
  linarith

/-- Upper comparison `ρ(i, j) + 2 ≤ π (i + j + 1)`. -/
theorem tchoukaillonRho_add_two_le_pi_mul (i j : ℕ) :
    tchoukaillonRho i j + 2 ≤ Real.pi * ((i + j + 1 : ℕ) : ℝ) := by
  rw [tchoukaillonRho_def]
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2j : 2 * ((j : ℝ) + 1) ≤ Real.pi * ((j : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hpi hj1
  push_cast
  linarith

/-- Relation `L_{i, j} = (ρ(i, j) + 2) / (2 √π)`. -/
theorem tchoukaillonLinear_eq_tchoukaillonRho (i j : ℕ) :
    tchoukaillonLinear i j = (tchoukaillonRho i j + 2) / (2 * Real.sqrt Real.pi) := by
  rw [tchoukaillonLinear_def, tchoukaillonRho_def]

/-- Squared contour form `(ρ(i, j) + 2)^2 / (4 π) = (π i + 2 j + 2)^2 / (4 π)`. -/
theorem tchoukaillonRho_add_two_sq_div (i j : ℕ) :
    (tchoukaillonRho i j + 2) ^ 2 / (4 * Real.pi) =
      (Real.pi * (i : ℝ) + 2 * (j : ℝ) + 2) ^ 2 / (4 * Real.pi) := by
  rw [tchoukaillonRho_def]

/-- Integer level region `R_V = {(i, j) ∈ ℕ × ℕ | tchoukaillon i j ≤ V}`. -/
def tchoukaillonLevelRegion (V : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ V}

/-- Defining formula for `tchoukaillonLevelRegion`. -/
theorem tchoukaillonLevelRegion_def (V : ℕ) :
    tchoukaillonLevelRegion V = {p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ V} := by rfl

/-- Membership characterization for `tchoukaillonLevelRegion`. -/
@[simp]
theorem mem_tchoukaillonLevelRegion {V : ℕ} {p : ℕ × ℕ} :
    p ∈ tchoukaillonLevelRegion V ↔ tchoukaillon p.1 p.2 ≤ V := by rfl

/-- Finiteness of `tchoukaillonLevelRegion V`. -/
theorem finite_tchoukaillonLevelRegion (V : ℕ) : (tchoukaillonLevelRegion V).Finite :=
  finite_tchoukaillon_le_nat V

/-- Exact cardinality of `tchoukaillonLevelRegion V`: `#R_V = V`. -/
@[simp]
theorem ncard_tchoukaillonLevelRegion (V : ℕ) : (tchoukaillonLevelRegion V).ncard = V :=
  ncard_tchoukaillon_le_nat V

/-- Down-set property of `tchoukaillonLevelRegion V`. -/
theorem isLowerSet_tchoukaillonLevelRegion (V : ℕ) : IsLowerSet (tchoukaillonLevelRegion V) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hp
  have h := isLowerSet_tchoukaillon_le (V : ℝ) hle
    (by exact_mod_cast (mem_tchoukaillonLevelRegion.mp hp))
  exact mem_tchoukaillonLevelRegion.mpr (by exact_mod_cast h)

/-- Concrete check of the `M = 100`, `m = 3` rounding remainder
(`\eqref{eq:Eident}`–`\eqref{eq:Ebound}`): `tchoukaillonRemE 5 9 3 = -2`. -/
theorem tchoukaillonRemE_five_nine_three : tchoukaillonRemE 5 9 3 = -2 := by
  have hmul := tchoukaillonWidthR_mul_eq_add_remE 5 9 3
  obtain ⟨hwR, hwS⟩ := tchoukaillonWidth_five_nine
  have hR3 : tchoukaillonWidthR 5 9 3 = 6 := by
    have h := congrArg (fun l : List ℕ ↦ l[2]?) hwR
    simpa using h
  have hS1 : tchoukaillonWidthS 5 9 1 = 10 := by
    have h := congrArg (fun l : List ℕ ↦ l[0]?) hwS
    simpa using h
  have hS2 : tchoukaillonWidthS 5 9 2 = 7 := by
    have h := congrArg (fun l : List ℕ ↦ l[1]?) hwS
    simpa using h
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), hR3, hS1, hS2] at hmul
  omega

/-! ### Parametric contour band from uniform asymptotic bounds -/

private lemma global_bound_of_isBigO {β : ℝ}
    (h : (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        (tchoukaillonRho p.1 p.2 + 2) ^ 2 / (4 * Real.pi))
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ β)) :
    ∃ A > 0, ∀ i j : ℕ,
      |(tchoukaillon i j : ℝ) - (tchoukaillonRho i j + 2) ^ 2 / (4 * Real.pi)| ≤
        A * ((i + j + 1 : ℕ) : ℝ) ^ β := by
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Filter.Eventually, Filter.mem_cofinite] at hC
  let bad : Finset (ℕ × ℕ) := hC.toFinset
  let ratio : ℕ × ℕ → ℝ := fun p ↦
    |(tchoukaillon p.1 p.2 : ℝ) - (tchoukaillonRho p.1 p.2 + 2) ^ 2 / (4 * Real.pi)| /
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ β
  let A : ℝ := 1 + max C (∑ p ∈ bad, ratio p)
  have hsum_nn : 0 ≤ ∑ p ∈ bad, ratio p := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    dsimp [ratio]
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hA_pos : 0 < A := by
    dsimp [A]
    linarith [le_max_right C (∑ p ∈ bad, ratio p)]
  refine ⟨A, hA_pos, fun i j ↦ ?_⟩
  have hN_pos : (0 : ℝ) < ((i + j + 1 : ℕ) : ℝ) := by positivity
  have hpow_pos : 0 < ((i + j + 1 : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos hN_pos _
  by_cases hp : (i, j) ∈ bad
  · have hle_sum : ratio (i, j) ≤ ∑ p ∈ bad, ratio p := by
      refine Finset.single_le_sum (fun p _ ↦ ?_) hp
      dsimp [ratio]
      exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hratio_le : ratio (i, j) ≤ A := by
      dsimp [A]
      linarith [le_max_right C (∑ p ∈ bad, ratio p)]
    exact (div_le_iff₀ hpow_pos).mp hratio_le
  · have hnot : (i, j) ∉ {p : ℕ × ℕ |
        ¬‖(tchoukaillon p.1 p.2 : ℝ) - (tchoukaillonRho p.1 p.2 + 2) ^ 2 / (4 * Real.pi)‖ ≤
          C * ‖((p.1 + p.2 + 1 : ℕ) : ℝ) ^ β‖} := by
      simpa [bad] using hp
    simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs] at hnot
    rw [abs_of_pos hpow_pos] at hnot
    have hCA : C ≤ A := by dsimp [A]; linarith [le_max_left C (∑ p ∈ bad, ratio p)]
    exact hnot.trans (mul_le_mul_of_nonneg_right hCA hpow_pos.le)

private lemma contour_band_of_global_bound {β A : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) (hA : 0 < A)
    (hbound : ∀ i j : ℕ,
      |(tchoukaillon i j : ℝ) - (tchoukaillonRho i j + 2) ^ 2 / (4 * Real.pi)| ≤
        A * ((i + j + 1 : ℕ) : ℝ) ^ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ V : ℕ in Filter.atTop,
      {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K * (V : ℝ) ^ ((β - 1) / 2)} ⊆
        tchoukaillonLevelRegion V ∧
      tchoukaillonLevelRegion V ⊆
        {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K * (V : ℝ) ^ ((β - 1) / 2)} := by
  let B : ℝ := A * (4 : ℝ) ^ β
  let K : ℝ := 4 * Real.sqrt Real.pi * B / 3 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hT_nat : Filter.Tendsto (Nat.cast (R := ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht1 : ∀ᶠ V : ℕ in Filter.atTop, A * (V : ℝ) ^ (β / 2) ≤ (3 / 4 : ℝ) * (V : ℝ) := by
    have hpow := (tendsto_rpow_atTop (by linarith : 0 < 1 - β / 2)).comp hT_nat
    filter_upwards [(Filter.tendsto_atTop.mp hpow) ((4 / 3 : ℝ) * A),
      Filter.eventually_ge_atTop 1] with V hV hV1
    dsimp only [Function.comp_def] at hV
    have hVp : (0 : ℝ) < (V : ℝ) := by positivity
    calc
      A * (V : ℝ) ^ (β / 2) = (3 / 4 : ℝ) * ((4 / 3 : ℝ) * A) * (V : ℝ) ^ (β / 2) := by ring
      _ ≤ (3 / 4 : ℝ) * (V : ℝ) ^ (1 - β / 2) * (V : ℝ) ^ (β / 2) := by
          gcongr
      _ = (3 / 4 : ℝ) * ((V : ℝ) ^ (1 - β / 2) * (V : ℝ) ^ (β / 2)) := by ring
      _ = (3 / 4 : ℝ) * (V : ℝ) := by
          rw [← Real.rpow_add hVp, sub_add_cancel, Real.rpow_one]
  have ht2 : ∀ᶠ V : ℕ in Filter.atTop,
      8 * Real.pi * A ≤ (4 * Real.sqrt (Real.pi * (V : ℝ))) ^ (2 - β) := by
    have hs_tend :
        Filter.Tendsto (fun V : ℕ ↦ 4 * Real.sqrt (Real.pi * (V : ℝ)))
          Filter.atTop Filter.atTop := by
      have hmul := Filter.Tendsto.const_mul_atTop Real.pi_pos hT_nat
      have hsqrt : Filter.Tendsto (fun V : ℕ ↦ Real.sqrt (Real.pi * (V : ℝ)))
          Filter.atTop Filter.atTop := by
        have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hmul
        exact hr.congr fun V ↦ (Real.sqrt_eq_rpow _).symm
      exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hsqrt
    have hpow := (tendsto_rpow_atTop (by linarith : 0 < 2 - β)).comp hs_tend
    exact (Filter.tendsto_atTop.mp hpow) (8 * Real.pi * A)
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [ht1, ht2, Filter.eventually_ge_atTop 1] with V hV1 hV2 hVge
  have hVp : (0 : ℝ) < (V : ℝ) := by positivity
  have hsqrt_pi_lt2 : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_V_pos : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.mpr hVp
  have hKB : B < 3 * K / (4 * Real.sqrt Real.pi) := by
    have hK_gt : 4 * Real.sqrt Real.pi * B / 3 < K := by dsimp [K]; linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have band_diff_gt : ∀ x : ℝ,
      let s : ℝ := 2 * Real.sqrt (Real.pi * (V : ℝ))
      s / 2 < x → B * (V : ℝ) ^ (β / 2) <
        K * (V : ℝ) ^ ((β - 1) / 2) * (x + s) / (4 * Real.pi) := by
    intro x s hx_low
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hxs : (3 / 2 : ℝ) * s < x + s := by linarith
    have hs_eq : (3 / 2 : ℝ) * s = 3 * Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by
      dsimp [s]
      rw [Real.sqrt_mul Real.pi_pos.le]
      ring
    have hV_split : (V : ℝ) ^ ((β - 1) / 2) * Real.sqrt (V : ℝ) = (V : ℝ) ^ (β / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hVp]
      congr 1
      ring
    have hpow_pos : 0 < (V : ℝ) ^ ((β - 1) / 2) := Real.rpow_pos_of_pos hVp _
    have hmul_lt : 3 * K / (4 * Real.sqrt Real.pi) * ((V : ℝ) ^ ((β - 1) / 2) *
          Real.sqrt (V : ℝ)) <
        K * (V : ℝ) ^ ((β - 1) / 2) * (x + s) / (4 * Real.pi) := by
      have hdiv_lt : 3 * Real.sqrt Real.pi * Real.sqrt (V : ℝ) < x + s := by linarith
      have hnum_lt : 3 * Real.sqrt Real.pi * (K * (V : ℝ) ^ ((β - 1) / 2) *
            Real.sqrt (V : ℝ)) <
          K * (V : ℝ) ^ ((β - 1) / 2) * (x + s) := by
        nlinarith [mul_pos hK_pos hpow_pos]
      have hlhs_eq : 3 * K / (4 * Real.sqrt Real.pi) *
            ((V : ℝ) ^ ((β - 1) / 2) * Real.sqrt (V : ℝ)) =
          (3 * Real.sqrt Real.pi * (K * (V : ℝ) ^ ((β - 1) / 2) * Real.sqrt (V : ℝ))) /
            (4 * Real.pi) := by
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
          Real.mul_self_sqrt Real.pi_pos.le
        field_simp [hsqrt_pi_pos.ne', hpi_ne]
        nlinarith [hsq]
      rw [hlhs_eq]
      exact div_lt_div_of_pos_right hnum_lt (by positivity)
    rw [hV_split] at hmul_lt
    have hB_mul : B * (V : ℝ) ^ (β / 2) <
        3 * K / (4 * Real.sqrt Real.pi) * (V : ℝ) ^ (β / 2) :=
      mul_lt_mul_of_pos_right hKB (Real.rpow_pos_of_pos hVp _)
    exact hB_mul.trans hmul_lt
  constructor
  · rintro ⟨i, j⟩ hp
    change tchoukaillonRho i j ≤
        2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K * (V : ℝ) ^ ((β - 1) / 2) at hp
    rw [mem_tchoukaillonLevelRegion]
    let s : ℝ := 2 * Real.sqrt (Real.pi * (V : ℝ))
    let x : ℝ := tchoukaillonRho i j + 2
    let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hx_ge : 2 * N ≤ x := two_mul_add_le_tchoukaillonRho_add_two i j
    have hs_sq : s ^ 2 / (4 * Real.pi) = (V : ℝ) := by
      dsimp [s]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hpi_ne]
      norm_num
    have hM_up : (tchoukaillon i j : ℝ) ≤ x ^ 2 / (4 * Real.pi) + A * N ^ β := by
      have habs := (abs_sub_le_iff.mp (hbound i j)).1
      linarith
    have hM_le_V : (tchoukaillon i j : ℝ) ≤ (V : ℝ) := by
      by_cases hx_half : x ≤ s / 2
      · have hN_le_Vhalf : N ≤ (V : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          have hs_half : s / 2 = Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by
            dsimp [s]; rw [Real.sqrt_mul Real.pi_pos.le]; ring
          nlinarith
        have hN_pow : N ^ β ≤ (V : ℝ) ^ (β / 2) := by
          calc
            N ^ β ≤ ((V : ℝ) ^ ((1 : ℝ) / 2)) ^ β := Real.rpow_le_rpow hN_pos.le hN_le_Vhalf hβ0
            _ = (V : ℝ) ^ (((1 : ℝ) / 2) * β) := (Real.rpow_mul hVp.le _ _).symm
            _ = (V : ℝ) ^ (β / 2) := by congr 1; ring
        have hx_sq : x ^ 2 / (4 * Real.pi) ≤ (V : ℝ) / 4 := by
          have hx_nn : 0 ≤ x := by linarith
          have hsq : x ^ 2 ≤ (s / 2) ^ 2 := sq_le_sq' (by linarith) hx_half
          calc
            x ^ 2 / (4 * Real.pi) ≤ (s / 2) ^ 2 / (4 * Real.pi) :=
              div_le_div_of_nonneg_right hsq (by positivity)
            _ = (s ^ 2 / (4 * Real.pi)) / 4 := by ring
            _ = (V : ℝ) / 4 := by rw [hs_sq]
        have hAN : A * N ^ β ≤ (3 / 4 : ℝ) * (V : ℝ) :=
          (mul_le_mul_of_nonneg_left hN_pow hA.le).trans hV1
        linarith
      · have hx_low : s / 2 < x := lt_of_not_ge hx_half
        have hK_nn : 0 ≤ K * (V : ℝ) ^ ((β - 1) / 2) :=
          mul_nonneg hK_pos.le (Real.rpow_nonneg hVp.le _)
        have hx_le_s : x ≤ s - K * (V : ℝ) ^ ((β - 1) / 2) := by dsimp [x, s]; linarith
        have hx_le_2s : x ≤ 2 * s := by
          have hs_pos : 0 < s := by dsimp [s]; positivity
          linarith
        have hN_le_4V : N ≤ 4 * (V : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          have h2s : 2 * s = 4 * Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by
            dsimp [s]; rw [Real.sqrt_mul Real.pi_pos.le]; ring
          nlinarith
        have hAN : A * N ^ β ≤ B * (V : ℝ) ^ (β / 2) := by
          calc
            A * N ^ β ≤ A * (4 * (V : ℝ) ^ ((1 : ℝ) / 2)) ^ β :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hN_le_4V hβ0) hA.le
            _ = A * ((4 : ℝ) ^ β * ((V : ℝ) ^ ((1 : ℝ) / 2)) ^ β) := by
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hVp.le _)]
            _ = B * (V : ℝ) ^ (β / 2) := by
              rw [← Real.rpow_mul hVp.le]; dsimp [B]; ring_nf
        have hband := band_diff_gt x hx_low
        have hdiff_ge : K * (V : ℝ) ^ ((β - 1) / 2) ≤ s - x := by linarith
        have hx_nn : 0 ≤ x := by linarith
        have hs_pos : 0 < s := by dsimp [s]; positivity
        have hnum_ge : K * (V : ℝ) ^ ((β - 1) / 2) * (x + s) ≤ (s - x) * (x + s) :=
          mul_le_mul_of_nonneg_right hdiff_ge (by linarith)
        have hdiff_sq : (s ^ 2 - x ^ 2) / (4 * Real.pi) = (s - x) * (x + s) / (4 * Real.pi) := by
          ring
        have hlt_diff : B * (V : ℝ) ^ (β / 2) < (V : ℝ) - x ^ 2 / (4 * Real.pi) := by
          have hdiv_ge := div_le_div_of_nonneg_right hnum_ge (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
          have hlhs : (V : ℝ) - x ^ 2 / (4 * Real.pi) = (s ^ 2 - x ^ 2) / (4 * Real.pi) := by
            rw [← hs_sq]; ring
          linarith
        linarith
    exact_mod_cast hM_le_V
  · rintro ⟨i, j⟩ hp
    rw [mem_tchoukaillonLevelRegion] at hp
    have hM_le_V : (tchoukaillon i j : ℝ) ≤ (V : ℝ) := by exact_mod_cast hp
    change tchoukaillonRho i j ≤
        2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K * (V : ℝ) ^ ((β - 1) / 2)
    by_contra hgt
    push Not at hgt
    let s : ℝ := 2 * Real.sqrt (Real.pi * (V : ℝ))
    let x : ℝ := tchoukaillonRho i j + 2
    let N : ℝ := ((i + j + 1 : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hx_ge : 2 * N ≤ x := two_mul_add_le_tchoukaillonRho_add_two i j
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_sq : s ^ 2 / (4 * Real.pi) = (V : ℝ) := by
      dsimp [s]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hpi_ne]
      norm_num
    have hM_low : x ^ 2 / (4 * Real.pi) - A * N ^ β ≤ (tchoukaillon i j : ℝ) := by
      have habs := (abs_sub_le_iff.mp (hbound i j)).2
      linarith
    by_cases hx_2s : 2 * s ≤ x
    · have hN_le_x : N ≤ x := by linarith
      have hNx : N ^ β ≤ x ^ β := Real.rpow_le_rpow hN_pos.le hN_le_x hβ0
      have hx_pow_ge : (4 * Real.sqrt (Real.pi * (V : ℝ))) ^ (2 - β) ≤ x ^ (2 - β) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        dsimp [s] at hx_2s; linarith
      have hx_cmp : 8 * Real.pi * A ≤ x ^ (2 - β) := hV2.trans hx_pow_ge
      have hx_beta_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos _
      have hAx_le : A * x ^ β ≤ x ^ 2 / (8 * Real.pi) := by
        have hmul := mul_le_mul_of_nonneg_right hx_cmp hx_beta_pos.le
        have hpow_eq : x ^ (2 - β) * x ^ β = x ^ 2 := by
          rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_two]
        rw [hpow_eq] at hmul
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hAN_le : A * N ^ β ≤ x ^ 2 / (8 * Real.pi) :=
        (mul_le_mul_of_nonneg_left hNx hA.le).trans hAx_le
      have hx_sq_ge : (2 * s) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx_2s
      have h2s_sq : (2 * s) ^ 2 / (8 * Real.pi) = 2 * (V : ℝ) := by
        calc
          (2 * s) ^ 2 / (8 * Real.pi) = (s ^ 2 / (4 * Real.pi)) * 2 := by ring
          _ = 2 * (V : ℝ) := by rw [hs_sq]; ring
      have hM_gt_V : (V : ℝ) < (tchoukaillon i j : ℝ) := by
        have hx8 : (2 * s) ^ 2 / (8 * Real.pi) ≤ x ^ 2 / (8 * Real.pi) :=
          div_le_div_of_nonneg_right hx_sq_ge (by positivity)
        have hring : x ^ 2 / (4 * Real.pi) - x ^ 2 / (8 * Real.pi) = x ^ 2 / (8 * Real.pi) := by
          ring
        linarith
      linarith
    · have hx_lt_2s : x < 2 * s := lt_of_not_ge hx_2s
      have hK_nn : 0 ≤ K * (V : ℝ) ^ ((β - 1) / 2) :=
        mul_nonneg hK_pos.le (Real.rpow_nonneg hVp.le _)
      have hx_gt_band : s + K * (V : ℝ) ^ ((β - 1) / 2) < x := by dsimp [x, s]; linarith
      have hx_low : s / 2 < x := by linarith
      have hN_le_4V : N ≤ 4 * (V : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have h2s : 2 * s = 4 * Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by
          dsimp [s]; rw [Real.sqrt_mul Real.pi_pos.le]; ring
        nlinarith
      have hAN : A * N ^ β ≤ B * (V : ℝ) ^ (β / 2) := by
        calc
          A * N ^ β ≤ A * (4 * (V : ℝ) ^ ((1 : ℝ) / 2)) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hN_le_4V hβ0) hA.le
          _ = A * ((4 : ℝ) ^ β * ((V : ℝ) ^ ((1 : ℝ) / 2)) ^ β) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hVp.le _)]
          _ = B * (V : ℝ) ^ (β / 2) := by
            rw [← Real.rpow_mul hVp.le]; dsimp [B]; ring_nf
      have hband := band_diff_gt x hx_low
      have hdiff_gt : K * (V : ℝ) ^ ((β - 1) / 2) < x - s := by linarith
      have hnum_gt : K * (V : ℝ) ^ ((β - 1) / 2) * (x + s) < (x - s) * (x + s) :=
        mul_lt_mul_of_pos_right hdiff_gt (by linarith)
      have hlt_diff : B * (V : ℝ) ^ (β / 2) < x ^ 2 / (4 * Real.pi) - (V : ℝ) := by
        have hdiv_gt := div_lt_div_of_pos_right hnum_gt (by positivity : (0 : ℝ) < 4 * Real.pi)
        have hlhs : x ^ 2 / (4 * Real.pi) - (V : ℝ) = (x - s) * (x + s) / (4 * Real.pi) := by
          rw [← hs_sq]; ring
        linarith
      linarith

/-! ### Corollary `cor:contour` and column-`0` counting slice -/

/-- Contour linearity (`cor:contour`): for all large integers `V`, the level region
`tchoukaillonLevelRegion V` lies between the triangles `π i + 2 j ≤ 2 √(π V) - 2 ± K V^{1/6}`. -/
theorem contour_linearity :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ V : ℕ in Filter.atTop,
      {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K * (V : ℝ) ^ ((1 : ℝ) / 6)} ⊆
        tchoukaillonLevelRegion V ∧
      tchoukaillonLevelRegion V ⊆
        {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K * (V : ℝ) ^ ((1 : ℝ) / 6)} := by
  have hbound : ∀ i j : ℕ,
      |(tchoukaillon i j : ℝ) - (tchoukaillonRho i j + 2) ^ 2 / (4 * Real.pi)| ≤
        90 * ((i + j + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
    intro i j
    rw [tchoukaillonRho_add_two_sq_div]
    exact (abs_tchoukaillon_sub_main_lt i j).le
  simpa only [show ((4 : ℝ) / 3 - 1) / 2 = (1 : ℝ) / 6 by norm_num] using
    contour_band_of_global_bound (by norm_num) (by norm_num) (by norm_num) hbound

/-- Column-`0` (Flavius Josephus sieve) counting-function bound from `cor:contour` (`rem:edges`):
`#{i : ℕ | tchoukaillon i 0 ≤ V} - 2 √(V / π) = O(V^{1/6})` as `V → ∞`. -/
theorem tchoukaillon_col_zero_count_sub_isBigO :
    (fun V : ℕ ↦
        (({i : ℕ | tchoukaillon i 0 ≤ V}.ncard : ℝ) -
          2 * Real.sqrt ((V : ℝ) / Real.pi))) =O[Filter.atTop]
      (fun V : ℕ ↦ (V : ℝ) ^ ((1 : ℝ) / 6)) := by
  obtain ⟨K, hK_pos, hV⟩ := contour_linearity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hT_nat : Filter.Tendsto (Nat.cast (R := ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpow13 : ∀ᶠ V : ℕ in Filter.atTop,
      (K + 2) / Real.sqrt Real.pi ≤ (V : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hT_nat
    exact (Filter.tendsto_atTop.mp h) ((K + 2) / Real.sqrt Real.pi)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K / Real.pi + 2, ?_⟩
  filter_upwards [hV, hpow13, Filter.eventually_ge_atTop 1] with V ⟨hin, hout⟩ hV13 hVge1
  have hVp : (0 : ℝ) < (V : ℝ) := by positivity
  let u : ℝ := (2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K * (V : ℝ) ^ ((1 : ℝ) / 6)) / Real.pi
  let v : ℝ := (2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K * (V : ℝ) ^ ((1 : ℝ) / 6)) / Real.pi
  have hV16_ge1 : (1 : ℝ) ≤ (V : ℝ) ^ ((1 : ℝ) / 6) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    exact_mod_cast hVge1
  have hu_nn : 0 ≤ u := by
    have hmul : (K + 2) / Real.sqrt Real.pi * (V : ℝ) ^ ((1 : ℝ) / 6) ≤
        (V : ℝ) ^ ((1 : ℝ) / 3) * (V : ℝ) ^ ((1 : ℝ) / 6) :=
      mul_le_mul_of_nonneg_right hV13 (by positivity)
    have hpow_half : (V : ℝ) ^ ((1 : ℝ) / 3) * (V : ℝ) ^ ((1 : ℝ) / 6) =
        Real.sqrt (V : ℝ) := by
      rw [← Real.rpow_add hVp, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    have hmul2 : K * (V : ℝ) ^ ((1 : ℝ) / 6) + 2 ≤
        2 * Real.sqrt (Real.pi * (V : ℝ)) := by
      have hK2 : K * (V : ℝ) ^ ((1 : ℝ) / 6) + 2 ≤ (K + 2) * (V : ℝ) ^ ((1 : ℝ) / 6) := by
        nlinarith [hV16_ge1]
      have hmul_pi :
          (K + 2) * (V : ℝ) ^ ((1 : ℝ) / 6) ≤ Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by
        have hmul' :
            (K + 2) * (V : ℝ) ^ ((1 : ℝ) / 6) / Real.sqrt Real.pi ≤ Real.sqrt (V : ℝ) := by
          rw [← hpow_half, ← div_mul_eq_mul_div]
          exact hmul
        rw [mul_comm (Real.sqrt Real.pi)]
        exact (div_le_iff₀ hsqrt_pi_pos).mp hmul'
      rw [Real.sqrt_mul hpi_pos.le]
      have : 0 ≤ Real.sqrt Real.pi * Real.sqrt (V : ℝ) := by positivity
      linarith
    dsimp [u]
    exact div_nonneg (by linarith) hpi_pos.le
  have hsub1 : Set.Iic ⌊u⌋₊ ⊆ {i : ℕ | tchoukaillon i 0 ≤ V} := by
    intro i hi
    rw [Set.mem_Iic] at hi
    have hi_r : (i : ℝ) ≤ u := (Nat.le_floor_iff hu_nn).mp hi
    have hrho : tchoukaillonRho i 0 ≤
        2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K * (V : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [tchoukaillonRho_col_zero]
      exact (le_div_iff₀' hpi_pos).mp hi_r
    exact mem_tchoukaillonLevelRegion.mp
      (hin (show tchoukaillonRho (i, 0).1 (i, 0).2 ≤ _ from hrho))
  have hv_nn : 0 ≤ v := by
    have hKV : 0 ≤ K * (V : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hpi_pos.le
    exact hu_nn.trans huv
  have hsub2 : {i : ℕ | tchoukaillon i 0 ≤ V} ⊆ Set.Iic ⌊v⌋₊ := by
    intro i hi
    rw [Set.mem_Iic]
    refine (Nat.le_floor_iff hv_nn).mpr ?_
    have hrho : tchoukaillonRho i 0 ≤
        2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K * (V : ℝ) ^ ((1 : ℝ) / 6) :=
      hout (mem_tchoukaillonLevelRegion.mpr (show tchoukaillon (i, 0).1 (i, 0).2 ≤ V from hi))
    rw [tchoukaillonRho_col_zero] at hrho
    exact (le_div_iff₀' hpi_pos).mpr hrho
  have hfin : {i : ℕ | tchoukaillon i 0 ≤ V}.Finite := (Set.finite_Iic ⌊v⌋₊).subset hsub2
  have hcard_low : ⌊u⌋₊ + 1 ≤ {i : ℕ | tchoukaillon i 0 ≤ V}.ncard := by
    have h := Set.ncard_le_ncard hsub1 hfin
    rwa [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic] at h
  have hcard_up : {i : ℕ | tchoukaillon i 0 ≤ V}.ncard ≤ ⌊v⌋₊ + 1 := by
    have h := Set.ncard_le_ncard hsub2 (Set.finite_Iic ⌊v⌋₊)
    rwa [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic] at h
  have hcard_low_r : u < ({i : ℕ | tchoukaillon i 0 ≤ V}.ncard : ℝ) := by
    have h1 := Nat.lt_floor_add_one u
    have h2 : (⌊u⌋₊ + 1 : ℝ) ≤ ({i : ℕ | tchoukaillon i 0 ≤ V}.ncard : ℝ) := by
      exact_mod_cast hcard_low
    linarith
  have hcard_up_r : ({i : ℕ | tchoukaillon i 0 ≤ V}.ncard : ℝ) ≤ v + 1 := by
    have h1 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv_nn
    have h2 : ({i : ℕ | tchoukaillon i 0 ≤ V}.ncard : ℝ) ≤ (⌊v⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcard_up
    linarith
  have hsqrt_div : 2 * Real.sqrt (Real.pi * (V : ℝ)) / Real.pi =
      2 * Real.sqrt ((V : ℝ) / Real.pi) := by
    rw [Real.sqrt_mul hpi_pos.le, Real.sqrt_div hVp.le]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt hpi_pos.le
    have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
    field_simp [hpi_pos.ne', hsqrt_pi_pos.ne']
    nlinarith [hsq]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have h2div_lt : 2 / Real.pi < 1 := (div_lt_one hpi_pos).mpr (by linarith)
  have hu_low : 2 * Real.sqrt ((V : ℝ) / Real.pi) - (K / Real.pi + 2) * (V : ℝ) ^ ((1 : ℝ) / 6) ≤
      u := by
    have hu_eq : u = 2 * Real.sqrt ((V : ℝ) / Real.pi) - 2 / Real.pi -
        (K / Real.pi) * (V : ℝ) ^ ((1 : ℝ) / 6) := by
      dsimp [u]
      rw [← hsqrt_div]
      ring
    linarith
  have hv_up : v + 1 ≤ 2 * Real.sqrt ((V : ℝ) / Real.pi) +
      (K / Real.pi + 2) * (V : ℝ) ^ ((1 : ℝ) / 6) := by
    have hv_eq : v + 1 = 2 * Real.sqrt ((V : ℝ) / Real.pi) + (1 - 2 / Real.pi) +
        (K / Real.pi) * (V : ℝ) ^ ((1 : ℝ) / 6) := by
      dsimp [v]
      rw [← hsqrt_div]
      ring
    have h2div_nn : 0 ≤ 2 / Real.pi := by positivity
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hVp.le _), abs_le]
  constructor <;> linarith

/-! ### §8 Concluding open conjecture (`\eqref{eq:conjecture}`) -/

/-- Open conjecture (`\eqref{eq:conjecture}`, square-root form) from §8:
`√(tchoukaillon i j) - tchoukaillonLinear i j = O(1)` along `Filter.cofinite`. -/
def tchoukaillonSqrtErrorConjecture : Prop :=
  (fun p : ℕ × ℕ ↦ Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2)
    =O[Filter.cofinite] (fun _ : ℕ × ℕ ↦ (1 : ℝ))

/-- Defining equivalence for `tchoukaillonSqrtErrorConjecture`. -/
theorem tchoukaillonSqrtErrorConjecture_def :
    tchoukaillonSqrtErrorConjecture ↔
      (fun p : ℕ × ℕ ↦ Real.sqrt (tchoukaillon p.1 p.2 : ℝ) - tchoukaillonLinear p.1 p.2)
        =O[Filter.cofinite] (fun _ : ℕ × ℕ ↦ (1 : ℝ)) := by rfl

/-- Open conjecture (`\eqref{eq:conjecture}`, entry form) from §8:
`tchoukaillon i j - (π i + 2 j + 2)^2 / (4 π) = O(i + j + 1)` along `Filter.cofinite`. -/
def tchoukaillonEntryErrorConjecture : Prop :=
  (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
      (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi))
    =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ))

/-- Defining equivalence for `tchoukaillonEntryErrorConjecture`. -/
theorem tchoukaillonEntryErrorConjecture_def :
    tchoukaillonEntryErrorConjecture ↔
      (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
          (Real.pi * (p.1 : ℝ) + 2 * (p.2 : ℝ) + 2) ^ 2 / (4 * Real.pi))
        =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ)) := by rfl

/-- Equivalence (`\eqref{eq:conjecture}`) between the `O(1)` square-root error conjecture and the
`O(N)` entry error conjecture. -/
theorem tchoukaillonSqrtErrorConjecture_iff :
    tchoukaillonSqrtErrorConjecture ↔ tchoukaillonEntryErrorConjecture := by
  rw [tchoukaillonSqrtErrorConjecture_def, tchoukaillonEntryErrorConjecture_def]
  have heq := isBigO_tchoukaillon_sub_main_iff_sqrt 0
  simpa only [Real.rpow_zero, zero_add, Real.rpow_one] using heq

/-- Conditional `O(1)` contour-width implication (§8): assuming `tchoukaillonEntryErrorConjecture`,
`tchoukaillonLevelRegion V` lies between the triangles `π i + 2 j ≤ 2 √(π V) - 2 ± K` for all
large integers `V`. -/
theorem contour_linearity_of_entryErrorConjecture (h : tchoukaillonEntryErrorConjecture) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ V : ℕ in Filter.atTop,
      {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K} ⊆
        tchoukaillonLevelRegion V ∧
      tchoukaillonLevelRegion V ⊆
        {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K} := by
  rw [tchoukaillonEntryErrorConjecture_def] at h
  have h1 : (fun p : ℕ × ℕ ↦ (tchoukaillon p.1 p.2 : ℝ) -
        (tchoukaillonRho p.1 p.2 + 2) ^ 2 / (4 * Real.pi))
      =O[Filter.cofinite] (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by
    simpa only [tchoukaillonRho_add_two_sq_div, Real.rpow_one] using h
  obtain ⟨A, hA_pos, hbound⟩ := global_bound_of_isBigO h1
  obtain ⟨K, hK_pos, hband⟩ :=
    contour_band_of_global_bound (by norm_num) (by norm_num) hA_pos hbound
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [hband] with V hV
  simpa only [sub_self, zero_div, Real.rpow_zero, mul_one] using hV

/-- Conditional `O(1)` contour-width implication (§8) from `tchoukaillonSqrtErrorConjecture`. -/
theorem contour_linearity_of_sqrtErrorConjecture (h : tchoukaillonSqrtErrorConjecture) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ V : ℕ in Filter.atTop,
      {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 - K} ⊆
        tchoukaillonLevelRegion V ∧
      tchoukaillonLevelRegion V ⊆
        {p : ℕ × ℕ | tchoukaillonRho p.1 p.2 ≤
          2 * Real.sqrt (Real.pi * (V : ℝ)) - 2 + K} :=
  contour_linearity_of_entryErrorConjecture (tchoukaillonSqrtErrorConjecture_iff.mp h)

end Papers.arxiv_2608_17517

end
