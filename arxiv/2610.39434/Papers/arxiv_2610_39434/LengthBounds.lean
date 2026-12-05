module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Chen, Chuangqiang Hu, Guorui Ma,
   "Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus",
   arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_39434.NecessaryBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Length Bounds for MDS Algebraic Geometry Codes of Positive Genus (`arXiv:2610.39434v1`)

This module formalizes Section 3 and the asymptotic scope remark of Haojie Chen, Chuangqiang Hu,
and Guorui Ma, *Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
(`arXiv:2610.39434v1`), establishing:

* The main explicit length bound `mds_length_le_of_lt_codeCutoff`.
* The `ε`-loss threshold `epsilonThreshold`, the `ε`-loss length bound
  `mds_length_le_of_epsilonThreshold`, and the threshold asymptotic formula
  `abs_epsilonThreshold_sub_le`, `isBigO_epsilonThreshold_sub`.
* The linear-rate length bound `mds_length_le_of_rate_cutoff`.
* The fixed-genus logarithmic asymptotic length bound `mds_length_le_of_fixed_genus`,
  `exists_const_mds_length_le_of_fixed_genus`, and the `limsup n / q ≤ 1 / 2` asymptotic scope
  `limsup_length_div_card_le_half`.

## Main declarations

* `Papers.arxiv_2610_39434.mds_length_le_of_lt_codeCutoff`
* `Papers.arxiv_2610_39434.epsilonThreshold`, `Papers.arxiv_2610_39434.epsilonThreshold_def`,
  `Papers.arxiv_2610_39434.mds_length_le_of_epsilonThreshold`,
  `Papers.arxiv_2610_39434.abs_epsilonThreshold_sub_le`,
  `Papers.arxiv_2610_39434.isBigO_epsilonThreshold_sub`
* `Papers.arxiv_2610_39434.mds_length_le_of_rate_cutoff`
* `Papers.arxiv_2610_39434.fixedGenusLogConst`,
  `Papers.arxiv_2610_39434.fixedGenusLogConst_def`,
  `Papers.arxiv_2610_39434.fixedGenusLogConst_pos`,
  `Papers.arxiv_2610_39434.isBigO_fixedGenus_remainder`,
  `Papers.arxiv_2610_39434.mds_length_le_of_fixed_genus`,
  `Papers.arxiv_2610_39434.exists_const_mds_length_le_of_fixed_genus`
* `Papers.arxiv_2610_39434.limsup_length_div_card_le_half`

## Source correspondence

* Section 3 (`\label{thm:main}`, `\eqref{eq:main-bound}`): `mds_length_le_of_lt_codeCutoff`.
* Section 3 (`\label{cor:epsilon}`, `\eqref{eq:epsilon-threshold}`, `\eqref{eq:epsilon-bound}`,
  `\eqref{eq:threshold-asymptotic}`): `epsilonThreshold`, `mds_length_le_of_epsilonThreshold`,
  `abs_epsilonThreshold_sub_le`, `isBigO_epsilonThreshold_sub`.
* Section 3 (`\label{cor:rate}`, `\eqref{eq:rate-bound}`): `mds_length_le_of_rate_cutoff`.
* Section 3 (`\label{cor:fixed-genus}`, `\eqref{eq:rate-asymptotic}`): `fixedGenusLogConst`,
  `isBigO_fixedGenus_remainder`, `mds_length_le_of_fixed_genus`,
  `exists_const_mds_length_le_of_fixed_genus`.
* Section 3: `limsup_length_div_card_le_half`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Divisor Filter

namespace Papers.arxiv_2610_39434

section MainTheorems

variable {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]

private lemma codeCutoff_mul_one_sub_div_le [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    (hκ_ge : genus k F + 1 ≤ codeCutoff n k_c)
    (hT_lt : ((Fintype.card k : ℝ) + 1 +
        (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) / 2 < (n : ℝ)) :
    (codeCutoff n k_c : ℝ) *
        (1 - ((Fintype.card k : ℝ) + 1 +
            (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) / (2 * (n : ℝ))) ≤
      mdsLogBound (genus k F) (Fintype.card k) := by
  have hk_ge : genus k F + 1 ≤ k_c := hκ_ge.trans (min_le_left _ _)
  have hnk_ge : genus k F + 1 ≤ n - k_c := hκ_ge.trans (min_le_right _ _)
  have hunif := uniform_mds_length_ineq hF hex hg hPinj hPdeg hGdisj hkdim hmds hk_ge hnk_ge
  set T : ℝ :=
    (Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)
  set κ : ℕ := codeCutoff n k_c
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have h2n_T : 0 < 2 * (n : ℝ) - T := by linarith
  have hkn : k_c + (n - k_c) = n := Nat.add_sub_of_le (by omega)
  have hprod_eq : (k_c : ℝ) * ((n - k_c : ℕ) : ℝ) = (κ : ℝ) * ((n : ℝ) - (κ : ℝ)) := by
    rcases le_total k_c (n - k_c) with hle | hle
    · have hκ : κ = k_c := min_eq_left hle
      have hsub : ((n - k_c : ℕ) : ℝ) = (n : ℝ) - (k_c : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hκ, hsub]
    · have hκ : κ = n - k_c := min_eq_right hle
      have hsub : (k_c : ℝ) = (n : ℝ) - ((n - k_c : ℕ) : ℝ) := by
        have hcast : ((k_c : ℕ) : ℝ) + ((n - k_c : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hkn
        linarith
      rw [hκ, hsub, mul_comm]
  have hκ_half : (κ : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (κ : ℝ) ≤ k_c := Nat.cast_le.mpr (min_le_left _ _)
    have h2 : (κ : ℝ) ≤ ((n - k_c : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have hsum : (k_c : ℝ) + ((n - k_c : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hκ_prod : (κ : ℝ) * (n : ℝ) / 2 ≤ (k_c : ℝ) * ((n - k_c : ℕ) : ℝ) := by
    rw [hprod_eq]
    have hκ_nonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    calc (κ : ℝ) * (n : ℝ) / 2 = (κ : ℝ) * ((n : ℝ) / 2) := by ring
      _ ≤ (κ : ℝ) * ((n : ℝ) - (κ : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hκ_nonneg
  have hstep :
      (κ : ℝ) * (1 - T / (2 * (n : ℝ))) ≤
        ((k_c : ℝ) * ((n - k_c : ℕ) : ℝ) / (n : ℝ) ^ 2) * (2 * (n : ℝ) - T) := by
    have hid :
        (κ : ℝ) * (1 - T / (2 * (n : ℝ))) =
          ((κ : ℝ) * (n : ℝ) / 2) / (n : ℝ) ^ 2 * (2 * (n : ℝ) - T) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hκ_prod (by positivity)) h2n_T.le
  have hT_eq :
      2 * (n : ℝ) - T =
        2 * (n : ℝ) - (Fintype.card k : ℝ) - 1 -
          (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by
    dsimp only [T]
    ring
  rw [hT_eq] at hstep
  exact hstep.trans hunif

/-- Main length bound for MDS algebraic geometry codes:
if `C_L(D, G)` is MDS with `κ = min k_c (n - k_c) ≥ g + 1` and `κ > mdsLogBound g q`, then
`n ≤ (q + 1 + (4g - 2) √q) / (2 * (1 - mdsLogBound g q / κ))`. -/
theorem mds_length_le_of_lt_codeCutoff [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    (hκ_ge : genus k F + 1 ≤ codeCutoff n k_c)
    (hκ_gt : mdsLogBound (genus k F) (Fintype.card k) < (codeCutoff n k_c : ℝ)) :
    (n : ℝ) ≤
      ((Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) /
        (2 * (1 - mdsLogBound (genus k F) (Fintype.card k) / (codeCutoff n k_c : ℝ))) := by
  set T : ℝ :=
    (Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)
  set Λ : ℝ := mdsLogBound (genus k F) (Fintype.card k)
  set κ : ℝ := (codeCutoff n k_c : ℝ)
  have hΛ_pos : 0 < Λ := mdsLogBound_pos hg Fintype.one_lt_card
  have hκ_pos : 0 < κ := hΛ_pos.trans hκ_gt
  have hden_pos : 0 < 1 - Λ / κ := sub_pos.mpr ((div_lt_one hκ_pos).mpr hκ_gt)
  have hden_le : 1 - Λ / κ ≤ 1 := by
    have : 0 ≤ Λ / κ := by positivity
    linarith
  have hT_pos : 0 < T := by
    have hq : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card
    have hg1 : (1 : ℝ) ≤ genus k F := by exact_mod_cast hg
    have hsqrt : 0 ≤ Real.sqrt (Fintype.card k) := Real.sqrt_nonneg _
    have h4g : 0 ≤ (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by nlinarith
    dsimp only [T]
    linarith
  rcases le_or_gt (n : ℝ) (T / 2) with hle | hlt
  · calc (n : ℝ) ≤ T / 2 := hle
      _ = T / (2 * 1) := by ring
      _ ≤ T / (2 * (1 - Λ / κ)) :=
          div_le_div_of_nonneg_left hT_pos.le (by positivity) (by linarith)
  · have hrearr := codeCutoff_mul_one_sub_div_le hF hex hg hPinj hPdeg hGdisj hkdim hmds hκ_ge hlt
    have hn_pos : (0 : ℝ) < n := (div_pos hT_pos zero_lt_two).trans hlt
    have h1 : 1 - T / (2 * (n : ℝ)) ≤ Λ / κ := by
      rwa [mul_comm κ, ← le_div_iff₀ hκ_pos] at hrearr
    have h2 : 1 - Λ / κ ≤ T / (2 * (n : ℝ)) := by linarith
    have hmul : (n : ℝ) * (1 - Λ / κ) ≤ T / 2 := by
      calc (n : ℝ) * (1 - Λ / κ) ≤ (n : ℝ) * (T / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hn_pos.le
        _ = T / 2 := by field_simp
    calc (n : ℝ) ≤ (T / 2) / (1 - Λ / κ) := (le_div_iff₀ hden_pos).mpr hmul
      _ = T / (2 * (1 - Λ / κ)) := div_div T 2 (1 - Λ / κ)

/-- Dimension threshold for the `ε`-loss length bound:
`epsilonThreshold g q ε = max (g + 1) ⌈ ((1 + 2ε) / (2ε)) * mdsLogBound g q ⌉`. -/
noncomputable def epsilonThreshold (g q : ℕ) (ε : ℝ) : ℕ :=
  max (g + 1) (Nat.ceil (((1 + 2 * ε) / (2 * ε)) * mdsLogBound g q))

/-- Unfolding identity for `epsilonThreshold`. -/
theorem epsilonThreshold_def (g q : ℕ) (ε : ℝ) :
    epsilonThreshold g q ε =
      max (g + 1) (Nat.ceil (((1 + 2 * ε) / (2 * ε)) * mdsLogBound g q)) :=
  rfl

/-- Explicit `ε`-loss length bound: for `0 < ε < 1 / 2`, if `C_L(D, G)` is MDS with
`epsilonThreshold g q ε ≤ k_c ≤ n - epsilonThreshold g q ε`, then
`n ≤ (1 / 2 + ε) * (q + 1 + (4g - 2) √q)`. -/
theorem mds_length_le_of_epsilonThreshold [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hk_ge : epsilonThreshold (genus k F) (Fintype.card k) ε ≤ k_c)
    (hk_le : k_c ≤ n - epsilonThreshold (genus k F) (Fintype.card k) ε) :
    (n : ℝ) ≤ (1 / 2 + ε) *
      ((Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)) := by
  set K : ℕ := epsilonThreshold (genus k F) (Fintype.card k) ε
  set Λ : ℝ := mdsLogBound (genus k F) (Fintype.card k)
  set T : ℝ :=
    (Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)
  have hK_ge_g : genus k F + 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_le_nk : K ≤ n - k_c := by omega
  have hK_le_κ : K ≤ codeCutoff n k_c := le_min hk_ge hK_le_nk
  have hκ_ge : genus k F + 1 ≤ codeCutoff n k_c := hK_ge_g.trans hK_le_κ
  have hΛ_pos : 0 < Λ := mdsLogBound_pos hg Fintype.one_lt_card
  have hceil_ge : ((1 + 2 * ε) / (2 * ε)) * Λ ≤ (K : ℝ) := by
    calc ((1 + 2 * ε) / (2 * ε)) * Λ
        ≤ (Nat.ceil (((1 + 2 * ε) / (2 * ε)) * Λ) : ℝ) := Nat.le_ceil _
      _ ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hK_le_κ_real : (K : ℝ) ≤ codeCutoff n k_c := Nat.cast_le.mpr hK_le_κ
  have hmul_le_κ : ((1 + 2 * ε) / (2 * ε)) * Λ ≤ codeCutoff n k_c :=
    hceil_ge.trans hK_le_κ_real
  have hκ_gt : Λ < (codeCutoff n k_c : ℝ) := by
    have hcoeff : 1 < (1 + 2 * ε) / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : Λ < ((1 + 2 * ε) / (2 * ε)) * Λ := lt_mul_of_one_lt_left hΛ_pos hcoeff
    exact hlt.trans_le hmul_le_κ
  have hmain := mds_length_le_of_lt_codeCutoff hF hex hg hPinj hPdeg hGdisj hkdim hmds hκ_ge hκ_gt
  have hκ_pos : (0 : ℝ) < codeCutoff n k_c := hΛ_pos.trans hκ_gt
  have hratio_le : Λ / (codeCutoff n k_c : ℝ) ≤ (2 * ε) / (1 + 2 * ε) := by
    have h1 : Λ / ((1 + 2 * ε) / (2 * ε) * Λ) = (2 * ε) / (1 + 2 * ε) := by
      field_simp
    rw [← h1]
    exact div_le_div_of_nonneg_left hΛ_pos.le (by positivity) hmul_le_κ
  have hden_eq : (1 : ℝ) - (2 * ε) / (1 + 2 * ε) = 1 / (1 + 2 * ε) := by
    field_simp
    ring
  have hden_ge : 1 / (1 + 2 * ε) ≤ 1 - Λ / (codeCutoff n k_c : ℝ) := by
    linarith
  have hT_pos : 0 < T := by
    have hq : (2 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.one_lt_card
    have hg1 : (1 : ℝ) ≤ genus k F := by exact_mod_cast hg
    have hsqrt : 0 ≤ Real.sqrt (Fintype.card k) := Real.sqrt_nonneg _
    have h4g : 0 ≤ (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by nlinarith
    dsimp only [T]
    linarith
  have hinv_le : 1 / (2 * (1 - Λ / (codeCutoff n k_c : ℝ))) ≤ 1 / 2 + ε := by
    have h2 : 1 / (2 * (1 - Λ / (codeCutoff n k_c : ℝ))) ≤ 1 / (2 * (1 / (1 + 2 * ε))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : (1 : ℝ) / (2 * (1 / (1 + 2 * ε))) = 1 / 2 + ε := by
      field_simp
    exact h2.trans_eq h3
  calc (n : ℝ) ≤ T / (2 * (1 - Λ / (codeCutoff n k_c : ℝ))) := hmain
    _ = (1 / (2 * (1 - Λ / (codeCutoff n k_c : ℝ)))) * T := by ring
    _ ≤ (1 / 2 + ε) * T := mul_le_mul_of_nonneg_right hinv_le hT_pos.le

/-- Explicit uniform error bound on `epsilonThreshold g q ε`: for `1 ≤ q`, `0 < ε`, and all
`g : ℕ`, `|(epsilonThreshold g q ε : ℝ) - ((1 + 2ε) / (2ε)) * (g + 1) * log q|` is bounded by
an explicit constant depending only on `g` and `ε`. -/
theorem abs_epsilonThreshold_sub_le (g : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 < ε) :
    |(epsilonThreshold g q ε : ℝ) -
        ((1 + 2 * ε) / (2 * ε)) * ((g : ℝ) + 1) * Real.log q| ≤
      ((1 + 2 * ε) / (2 * ε)) * (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) +
        ((g : ℝ) + 2) := by
  set c : ℝ := (1 + 2 * ε) / (2 * ε)
  have hc_pos : 0 < c := by positivity
  obtain ⟨hΛ_lo, hΛ_hi⟩ := mdsLogBound_between_log (g := g) hq
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq_nonneg : 0 ≤ Real.log q := Real.log_nonneg hq_ge1
  have hΛ_nonneg : 0 ≤ mdsLogBound g q := by
    have hprod_nonneg : 0 ≤ ((g : ℝ) + 1) * Real.log q := by positivity
    linarith
  have hcΛ_nonneg : 0 ≤ c * mdsLogBound g q := mul_nonneg hc_pos.le hΛ_nonneg
  have hlo : c * ((g : ℝ) + 1) * Real.log q ≤ (epsilonThreshold g q ε : ℝ) := by
    calc c * ((g : ℝ) + 1) * Real.log q
        = c * (((g : ℝ) + 1) * Real.log q) := by ring
      _ ≤ c * mdsLogBound g q := mul_le_mul_of_nonneg_left hΛ_lo hc_pos.le
      _ ≤ (Nat.ceil (c * mdsLogBound g q) : ℝ) := Nat.le_ceil _
      _ ≤ (epsilonThreshold g q ε : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hceil_lt : (Nat.ceil (c * mdsLogBound g q) : ℝ) < c * mdsLogBound g q + 1 :=
    Nat.ceil_lt_add_one hcΛ_nonneg
  have hmax_le :
      (epsilonThreshold g q ε : ℝ) ≤
        (Nat.ceil (c * mdsLogBound g q) : ℝ) + ((g : ℝ) + 1) := by
    rw [epsilonThreshold_def]
    rcases le_total (g + 1) (Nat.ceil (c * mdsLogBound g q)) with h | h
    · rw [max_eq_right h]
      have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
      linarith
    · rw [max_eq_left h, Nat.cast_add, Nat.cast_one]
      have hceil_nonneg : (0 : ℝ) ≤ (Nat.ceil (c * mdsLogBound g q) : ℝ) := Nat.cast_nonneg _
      linarith
  have hhi :
      (epsilonThreshold g q ε : ℝ) - c * ((g : ℝ) + 1) * Real.log q ≤
        c * (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) + ((g : ℝ) + 2) := by
    have hmul_hi :
        c * mdsLogBound g q ≤
          c * (((g : ℝ) + 1) * Real.log q +
            (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ)))) :=
      mul_le_mul_of_nonneg_left hΛ_hi hc_pos.le
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact hhi

/-- Asymptotic formula for `epsilonThreshold g q ε`: for fixed `g` and `ε > 0`,
`epsilonThreshold g q ε = ((1 + 2ε) / (2ε)) * (g + 1) * log q + O_{g, ε}(1)` as `q → ∞`. -/
theorem isBigO_epsilonThreshold_sub (g : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    (fun q : ℕ ↦
        (epsilonThreshold g q ε : ℝ) -
          ((1 + 2 * ε) / (2 * ε)) * ((g : ℝ) + 1) * Real.log q) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  set C : ℝ :=
    ((1 + 2 * ε) / (2 * ε)) * (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) +
      ((g : ℝ) + 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_epsilonThreshold_sub_le g hq hε0

/-- Linear-rate length bound: for `0 < η`, if `C_L(D, G)` is MDS with `κ ≥ g + 1` and
`κ ≥ η * n`, then `n ≤ (q + 1) / 2 + (2g - 1) √q + mdsLogBound g q / η`. (Note that `κ ≤ n / 2`
automatically forces `η ≤ 1 / 2` whenever `n ≥ 1`.) -/
theorem mds_length_le_of_rate_cutoff [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    {η : ℝ} (hη0 : 0 < η)
    (hκ_ge : genus k F + 1 ≤ codeCutoff n k_c)
    (hκ_rate : η * (n : ℝ) ≤ (codeCutoff n k_c : ℝ)) :
    (n : ℝ) ≤
      ((Fintype.card k : ℝ) + 1) / 2 + (2 * (genus k F : ℝ) - 1) * Real.sqrt (Fintype.card k) +
        mdsLogBound (genus k F) (Fintype.card k) / η := by
  set T : ℝ :=
    (Fintype.card k : ℝ) + 1 + (4 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k)
  set Λ : ℝ := mdsLogBound (genus k F) (Fintype.card k)
  have hhalf_eq :
      T / 2 =
        ((Fintype.card k : ℝ) + 1) / 2 +
          (2 * (genus k F : ℝ) - 1) * Real.sqrt (Fintype.card k) := by
    dsimp only [T]
    ring
  rw [← hhalf_eq]
  have hΛ_pos : 0 < Λ := mdsLogBound_pos hg Fintype.one_lt_card
  rcases le_or_gt (n : ℝ) (T / 2) with hle | hlt
  · have hdiv_pos : 0 < Λ / η := div_pos hΛ_pos hη0
    linarith
  · have hrearr := codeCutoff_mul_one_sub_div_le hF hex hg hPinj hPdeg hGdisj hkdim hmds hκ_ge hlt
    have hn_pos : (0 : ℝ) < n := by
      have hcut : codeCutoff n k_c ≤ n := by
        rw [codeCutoff_def]
        exact (min_le_right _ _).trans (Nat.sub_le n k_c)
      exact Nat.cast_pos.mpr (by omega)
    have hηn_pos : 0 < η * (n : ℝ) := mul_pos hη0 hn_pos
    have hκ_pos : (0 : ℝ) < codeCutoff n k_c := hηn_pos.trans_le hκ_rate
    have h1_pos : 0 < 1 - T / (2 * (n : ℝ)) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    have hmul1 : (η * (n : ℝ)) * (1 - T / (2 * (n : ℝ))) ≤ Λ := by
      have hle' := mul_le_mul_of_nonneg_right hκ_rate h1_pos.le
      exact hle'.trans hrearr
    have hmul2 : η * ((n : ℝ) - T / 2) ≤ Λ := by
      have hid : (η * (n : ℝ)) * (1 - T / (2 * (n : ℝ))) = η * ((n : ℝ) - T / 2) := by
        field_simp
      rwa [hid] at hmul1
    have hdiv : (n : ℝ) - T / 2 ≤ Λ / η := (le_div_iff₀' hη0).mpr hmul2
    linarith

/-- Explicit constant `C(g, η)` for the fixed-genus logarithmic remainder term. -/
noncomputable def fixedGenusLogConst (g : ℕ) (η : ℝ) : ℝ :=
  1 / (2 * Real.log 2) +
    ((g : ℝ) + 1 + (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) / Real.log 2) / η

/-- Unfolding identity for `fixedGenusLogConst`. -/
theorem fixedGenusLogConst_def (g : ℕ) (η : ℝ) :
    fixedGenusLogConst g η =
      1 / (2 * Real.log 2) +
        ((g : ℝ) + 1 +
          (2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))) / Real.log 2) / η :=
  rfl

/-- Positivity of `fixedGenusLogConst g η` for all `g : ℕ` and `0 < η`. -/
theorem fixedGenusLogConst_pos (g : ℕ) {η : ℝ} (hη0 : 0 < η) :
    0 < fixedGenusLogConst g η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log (3 + 2 * (g : ℝ)) := Real.log_pos (by linarith)
  rw [fixedGenusLogConst_def]
  positivity

private lemma rate_remainder_le_fixedGenusLogConst {g q : ℕ} (hq : 2 ≤ q)
    {η : ℝ} (hη0 : 0 < η) :
    (1 : ℝ) / 2 + mdsLogBound g q / η ≤ fixedGenusLogConst g η * Real.log q := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log q :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hq)
  have hlogq_pos : 0 < Real.log q := hlog2_pos.trans_le hlog2_le
  obtain ⟨_, hΛ_hi⟩ := mdsLogBound_between_log (g := g) (by omega : 1 ≤ q)
  set E : ℝ := 2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))
  have hE_nonneg : 0 ≤ E := by
    have h1 : 0 ≤ 2 * (g : ℝ) * Real.log 2 := by positivity
    have h2 : 0 ≤ Real.log (3 + 2 * (g : ℝ)) := Real.log_nonneg (by linarith)
    exact add_nonneg h1 h2
  have hhalf_le : (1 : ℝ) / 2 ≤ (1 / (2 * Real.log 2)) * Real.log q := by
    calc (1 : ℝ) / 2 = (1 / (2 * Real.log 2)) * Real.log 2 := by field_simp
      _ ≤ (1 / (2 * Real.log 2)) * Real.log q :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  have hΛ_le : mdsLogBound g q ≤ ((g : ℝ) + 1 + E / Real.log 2) * Real.log q := by
    calc mdsLogBound g q ≤ ((g : ℝ) + 1) * Real.log q + E := hΛ_hi
      _ = ((g : ℝ) + 1) * Real.log q + (E / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ ((g : ℝ) + 1) * Real.log q + (E / Real.log 2) * Real.log q := by
          gcongr
      _ = ((g : ℝ) + 1 + E / Real.log 2) * Real.log q := by ring
  have hΛ_div_le :
      mdsLogBound g q / η ≤ (((g : ℝ) + 1 + E / Real.log 2) / η) * Real.log q := by
    calc mdsLogBound g q / η
        ≤ (((g : ℝ) + 1 + E / Real.log 2) * Real.log q) / η :=
          div_le_div_of_nonneg_right hΛ_le hη0.le
      _ = (((g : ℝ) + 1 + E / Real.log 2) / η) * Real.log q := by ring
  rw [fixedGenusLogConst_def]
  linarith

/-- Asymptotic Big-O bound on the logarithmic remainder term:
`(1 / 2 + mdsLogBound g q / η) = O_{g, η}(log q)` as `q → ∞`. -/
theorem isBigO_fixedGenus_remainder (g : ℕ) {η : ℝ} (hη0 : 0 < η) :
    (fun q : ℕ ↦ (1 : ℝ) / 2 + mdsLogBound g q / η) =O[atTop]
      (fun q : ℕ ↦ Real.log q) := by
  refine Asymptotics.IsBigO.of_bound (fixedGenusLogConst g η) ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hΛ_nonneg : 0 ≤ mdsLogBound g q := by
    obtain ⟨hlo, _⟩ := mdsLogBound_between_log (g := g) (by omega : 1 ≤ q)
    have : 0 ≤ ((g : ℝ) + 1) * Real.log q := by positivity
    linarith
  have hrem_pos : 0 ≤ (1 : ℝ) / 2 + mdsLogBound g q / η := by positivity
  rw [Real.norm_of_nonneg hrem_pos, Real.norm_of_nonneg hlogq_pos.le]
  exact rate_remainder_le_fixedGenusLogConst hq hη0

/-- Fixed-genus explicit logarithmic length bound: for fixed `g ≥ 1` and `0 < η`, every MDS code
`C_L(D, G)` of genus `g` with `κ ≥ g + 1` and `κ ≥ η * n` satisfies
`n ≤ q / 2 + (2g - 1) √q + fixedGenusLogConst g η * log q`. -/
theorem mds_length_le_of_fixed_genus [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {g : ℕ} (hg1 : 1 ≤ g) (hg : genus k F = g)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hmds : TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj))
    {η : ℝ} (hη0 : 0 < η)
    (hκ_ge : g + 1 ≤ codeCutoff n k_c)
    (hκ_rate : η * (n : ℝ) ≤ (codeCutoff n k_c : ℝ)) :
    (n : ℝ) ≤
      (Fintype.card k : ℝ) / 2 + (2 * (g : ℝ) - 1) * Real.sqrt (Fintype.card k) +
        fixedGenusLogConst g η * Real.log (Fintype.card k) := by
  subst hg
  have hrate := mds_length_le_of_rate_cutoff hF hex hg1 hPinj hPdeg hGdisj hkdim hmds hη0
    hκ_ge hκ_rate
  have hrem := rate_remainder_le_fixedGenusLogConst (g := genus k F)
    (q := Fintype.card k) Fintype.one_lt_card hη0
  linarith

/-- Existential-constant formulation of the fixed-genus bound: for fixed `g ≥ 1` and
`0 < η`, there exists `C > 0` depending only on `g` and `η` such that
`n ≤ q / 2 + (2g - 1) √q + C * log q` for every MDS code `C_L(D, G)` of genus `g` with
`κ ≥ g + 1` and `κ ≥ η * n`. -/
theorem exists_const_mds_length_le_of_fixed_genus.{u, v} {g : ℕ} (hg1 : 1 ≤ g)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : Type u} {F : Type v} [Field k] [Fintype k] [DecidableEq k] [Field F] [Algebra k F],
        IsFunctionField k F → IsIntegrallyClosedIn k F →
        genus k F = g →
        ∀ {n k_c : ℕ} {P : Fin n → Place k F}, Function.Injective P →
          ∀ (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0),
          Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c →
          TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj) →
          g + 1 ≤ codeCutoff n k_c →
          η * (n : ℝ) ≤ (codeCutoff n k_c : ℝ) →
          (n : ℝ) ≤
            (Fintype.card k : ℝ) / 2 + (2 * (g : ℝ) - 1) * Real.sqrt (Fintype.card k) +
              C * Real.log (Fintype.card k) := by
  refine ⟨fixedGenusLogConst g η, fixedGenusLogConst_pos g hη0, ?_⟩
  intro k F _ _ _ _ _ hF hex hg n k_c P hPinj hPdeg G hGdisj hkdim hmds hκ_ge hκ_rate
  exact mds_length_le_of_fixed_genus hF hex hg1 hg hPinj hPdeg hGdisj hkdim hmds hη0
    hκ_ge hκ_rate

end MainTheorems

section AsymptoticScope

/-- Asymptotic length-to-field-size ratio bound: for fixed genus `g ≥ 1`, along any family of
MDS functional Goppa codes for which `q → ∞` and `κ / log q → ∞`, one has
`limsup (n / q) ≤ 1 / 2`. -/
theorem limsup_length_div_card_le_half.{u, v} {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ℕ} (hg1 : 1 ≤ g)
    (k : ι → Type u) (F : ι → Type v)
    [∀ i, Field (k i)] [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    [∀ i, Field (F i)] [∀ i, Algebra (k i) (F i)]
    (hF : ∀ i, IsFunctionField (k i) (F i))
    (hex : ∀ i, IsIntegrallyClosedIn (k i) (F i))
    (hg : ∀ i, genus (k i) (F i) = g)
    (n k_c : ι → ℕ)
    (P : ∀ i, Fin (n i) → Place (k i) (F i))
    (hPinj : ∀ i, Function.Injective (P i))
    (hPdeg : ∀ i j, (P i j).degree = 1)
    (G : ∀ i, Divisor (k i) (F i))
    (hGdisj : ∀ i j, (G i).coeff (P i j) = 0)
    (hkdim : ∀ i, Module.finrank (k i) (goppaEvalCode (hPdeg i) (hGdisj i)) = k_c i)
    (hmds : ∀ i, TauCeti.IsMDS (goppaEvalCode (hPdeg i) (hGdisj i)))
    (hq_tendsto : Tendsto (fun i ↦ (Fintype.card (k i) : ℝ)) l atTop)
    (hκ_tendsto :
      Tendsto (fun i ↦ (codeCutoff (n i) (k_c i) : ℝ) / Real.log (Fintype.card (k i)))
        l atTop) :
    Filter.limsup (fun i ↦ (n i : ℝ) / (Fintype.card (k i) : ℝ)) l ≤ 1 / 2 := by
  let qR : ι → ℝ := fun i ↦ (Fintype.card (k i) : ℝ)
  let κR : ι → ℝ := fun i ↦ (codeCutoff (n i) (k_c i) : ℝ)
  set E : ℝ := 2 * (g : ℝ) * Real.log 2 + Real.log (3 + 2 * (g : ℝ))
  have hE_nonneg : 0 ≤ E := by
    have h1 : 0 ≤ 2 * (g : ℝ) * Real.log 2 := by positivity
    have h2 : 0 ≤ Real.log (3 + 2 * (g : ℝ)) := Real.log_nonneg (by linarith)
    exact add_nonneg h1 h2
  have hlog_ge1 : ∀ᶠ i in l, 1 ≤ Real.log (qR i) := by
    filter_upwards [hq_tendsto.eventually_ge_atTop (Real.exp 1)] with i hq_exp
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hq_exp
  have hκ_ge : ∀ᶠ i in l, g + 1 ≤ codeCutoff (n i) (k_c i) := by
    filter_upwards [hlog_ge1, hκ_tendsto.eventually_ge_atTop ((g : ℝ) + 1)] with i hlog1 hκ_div
    have hlog_pos : 0 < Real.log (qR i) := by linarith
    have hle_real : ((g + 1 : ℕ) : ℝ) ≤ κR i := by
      have h1 : (g : ℝ) + 1 ≤ ((g : ℝ) + 1) * Real.log (qR i) :=
        le_mul_of_one_le_right (by positivity) hlog1
      have h2 : ((g : ℝ) + 1) * Real.log (qR i) ≤ κR i :=
        (le_div_iff₀ hlog_pos).mp hκ_div
      exact_mod_cast h1.trans h2
    exact Nat.cast_le.mp hle_real
  have hκ_gt : ∀ᶠ i in l, mdsLogBound g (Fintype.card (k i)) < κR i := by
    filter_upwards [hlog_ge1, hκ_tendsto.eventually_gt_atTop ((g : ℝ) + 1 + E)]
      with i hlog1 hκ_div
    have hlog_pos : 0 < Real.log (qR i) := by linarith
    obtain ⟨_, hΛ_hi⟩ := mdsLogBound_between_log (g := g) (Fintype.card_pos (α := k i))
    have hΛ_le : mdsLogBound g (Fintype.card (k i)) ≤ ((g : ℝ) + 1 + E) * Real.log (qR i) := by
      have hE_le : E ≤ E * Real.log (qR i) := le_mul_of_one_le_right hE_nonneg hlog1
      dsimp only [qR]
      linarith
    have hlt_κ : ((g : ℝ) + 1 + E) * Real.log (qR i) < κR i := (lt_div_iff₀ hlog_pos).mp hκ_div
    exact hΛ_le.trans_lt hlt_κ
  let rhs : ι → ℝ := fun i ↦
    (1 + 1 / qR i + (4 * (g : ℝ) - 2) / Real.sqrt (qR i)) /
      (2 * (1 - mdsLogBound g (Fintype.card (k i)) / κR i))
  have hinvq : Tendsto (fun i ↦ 1 / qR i) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hq_tendsto
  have hsqrt_tendsto : Tendsto (fun i ↦ Real.sqrt (qR i)) l atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hq_tendsto
  have hsqrt_term : Tendsto (fun i ↦ (4 * (g : ℝ) - 2) / Real.sqrt (qR i)) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tendsto
  have hratio_tendsto :
      Tendsto (fun i ↦ mdsLogBound g (Fintype.card (k i)) / κR i) l (nhds 0) := by
    have hupper : Tendsto (fun i ↦ ((g : ℝ) + 1 + E) / (κR i / Real.log (qR i))) l (nhds 0) :=
      tendsto_const_nhds.div_atTop hκ_tendsto
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hκ_gt] with i hi
      have hΛ_pos : 0 < mdsLogBound g (Fintype.card (k i)) :=
        mdsLogBound_pos hg1 Fintype.one_lt_card
      have hκ_pos : 0 < κR i := hΛ_pos.trans hi
      exact div_nonneg hΛ_pos.le hκ_pos.le
    · filter_upwards [hlog_ge1, hκ_gt] with i hlog1 hi
      have hlog_pos : 0 < Real.log (qR i) := by linarith
      obtain ⟨_, hΛ_hi⟩ := mdsLogBound_between_log (g := g) (Fintype.card_pos (α := k i))
      have hΛ_pos : 0 < mdsLogBound g (Fintype.card (k i)) :=
        mdsLogBound_pos hg1 Fintype.one_lt_card
      have hκ_pos : 0 < κR i := hΛ_pos.trans hi
      have hΛ_le : mdsLogBound g (Fintype.card (k i)) ≤ ((g : ℝ) + 1 + E) * Real.log (qR i) := by
        have hE_le : E ≤ E * Real.log (qR i) := le_mul_of_one_le_right hE_nonneg hlog1
        dsimp only [qR]
        linarith
      calc mdsLogBound g (Fintype.card (k i)) / κR i
          ≤ (((g : ℝ) + 1 + E) * Real.log (qR i)) / κR i :=
            div_le_div_of_nonneg_right hΛ_le hκ_pos.le
        _ = ((g : ℝ) + 1 + E) / (κR i / Real.log (qR i)) := by
            field_simp
  have hrhs_tendsto : Tendsto rhs l (nhds (1 / 2)) := by
    have hnum : Tendsto (fun i ↦ 1 + 1 / qR i + (4 * (g : ℝ) - 2) / Real.sqrt (qR i)) l
        (nhds (1 + 0 + 0)) :=
      (tendsto_const_nhds.add hinvq).add hsqrt_term
    have hden : Tendsto (fun i ↦ 2 * (1 - mdsLogBound g (Fintype.card (k i)) / κR i)) l
        (nhds (2 * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hratio_tendsto)
    have hdiv := hnum.div hden (by norm_num)
    have hlim : (1 + 0 + 0 : ℝ) / (2 * (1 - 0)) = 1 / 2 := by norm_num
    rw [hlim] at hdiv
    exact hdiv
  have hle_rhs : ∀ᶠ i in l, (n i : ℝ) / qR i ≤ rhs i := by
    filter_upwards [hκ_ge, hκ_gt] with i hi_ge hi_gt
    have hmain := mds_length_le_of_lt_codeCutoff (hF i) (hex i) (hg i ▸ hg1)
      (hPinj i) (hPdeg i) (hGdisj i) (hkdim i) (hmds i) (hg i ▸ hi_ge) (hg i ▸ hi_gt)
    rw [hg i] at hmain
    have hq_pos : 0 < qR i := Nat.cast_pos.mpr Fintype.card_pos
    have hnum_eq :
        (qR i + 1 + (4 * (g : ℝ) - 2) * Real.sqrt (qR i)) / qR i =
          1 + 1 / qR i + (4 * (g : ℝ) - 2) / Real.sqrt (qR i) := by
      have hsq : Real.sqrt (qR i) * Real.sqrt (qR i) = qR i := Real.mul_self_sqrt hq_pos.le
      have hsqrt_ne : Real.sqrt (qR i) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      field_simp
      calc Real.sqrt (qR i) * (qR i + 1 + (4 * (g : ℝ) - 2) * Real.sqrt (qR i))
          = (qR i + 1) * Real.sqrt (qR i) +
              (Real.sqrt (qR i) * Real.sqrt (qR i)) * (4 * (g : ℝ) - 2) := by ring
        _ = (qR i + 1) * Real.sqrt (qR i) + qR i * (4 * (g : ℝ) - 2) := by rw [hsq]
    calc (n i : ℝ) / qR i
        ≤ ((qR i + 1 + (4 * (g : ℝ) - 2) * Real.sqrt (qR i)) /
            (2 * (1 - mdsLogBound g (Fintype.card (k i)) / κR i))) / qR i :=
          div_le_div_of_nonneg_right hmain hq_pos.le
      _ = ((qR i + 1 + (4 * (g : ℝ) - 2) * Real.sqrt (qR i)) / qR i) /
            (2 * (1 - mdsLogBound g (Fintype.card (k i)) / κR i)) :=
          div_right_comm _ _ _
      _ = rhs i := by rw [hnum_eq]
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) l (fun i ↦ (n i : ℝ) / qR i) :=
    Filter.isCoboundedUnder_le_of_eventually_le l (Eventually.of_forall fun i ↦ by positivity)
  exact (Filter.limsup_le_limsup hle_rhs hcob hrhs_tendsto.isBoundedUnder_le).trans_eq
    hrhs_tendsto.limsup_eq

end AsymptoticScope

end Papers.arxiv_2610_39434
