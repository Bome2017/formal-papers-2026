module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.LayerCoding

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Finite Realization and Golden-Rotation First-Return Map

Finite pattern realization (`lem:finite-realization`) and first-return times of the golden rotation
(`lem:return-map`) from Section 3 of Yaping Mao and Qinghong Zhao, *Gap spectra and densities of
slow Fibonacci walks* (`Manuscript.tex`, `arXiv:2608.19886`).

## Main declarations

* **Finite realization (`lem:finite-realization`)**: `exists_finite_realization`.
* **Golden-ratio identities & first-return map (`lem:return-map`)**: `inv_goldenRatio_sq`,
  `two_mul_inv_goldenRatio`, `three_mul_inv_goldenRatio`, `five_mul_inv_goldenRatio`,
  `eight_mul_inv_goldenRatio`, `thirteen_mul_inv_goldenRatio`, `rotPhi`, `rotPhi_def`,
  `rotPhi_iterate_of_pos`, `rotPhi_iterate`, `rotPhi_one_of_ge`, `rotPhi_two`,
  `rotPhi_three_of_ge`, `rotPhi_five_of_lt`, `firstReturnTime`, `firstReturnTime_def`,
  `firstReturnTime_case1`, `firstReturnTime_case2`, `firstReturnTime_case3`,
  `firstReturnTime_spec`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2608.19886`):
  * Section 3, Lemma `\label{lem:finite-realization}`: `exists_finite_realization`.
  * Section 3, Lemma `\label{lem:return-map}`: `rotPhi`, `firstReturnTime`,
    `firstReturnTime_spec`, `firstReturnTime_case1`, `firstReturnTime_case2`,
    `firstReturnTime_case3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_19886

open Filter Set
open scoped Topology goldenRatio

/-! ### 1. Finite realization (`lem:finite-realization`) -/
section FiniteRealization

private lemma exists_canonical_seq_of_mem_TcalOpen {ξ e : ℝ}
    (hmem : LLimitInv (ξ, e) ∈ TcalOpen) :
    ∃ x : ℕ → ℕ, (∀ᶠ s in atTop, 2 ≤ x s ∧ canonicalIndex (x s) = s) ∧
      Tendsto (fun s ↦ (x s : ℝ) / (Nat.fib s : ℝ) ^ 2) atTop (𝓝 ξ) ∧
      Tendsto (fun s ↦ eSeq s (x s)) atTop (𝓝 e) := by
  set A : ℝ := (LLimitInv (ξ, e)).1; set B : ℝ := (LLimitInv (ξ, e)).2
  have hAB : 0 < A ∧ A < B ∧ B < 1 := mem_TcalOpen_iff_coords.mp hmem
  let a : ℕ → ℕ := fun s ↦ ⌊A * (Nat.fib s : ℝ)⌋.toNat
  let b : ℕ → ℕ := fun s ↦ ⌊B * (Nat.fib s : ℝ)⌋.toNat
  let x : ℕ → ℕ := fun s ↦ a s * Nat.fib s + b s * Nat.fib (s - 1)
  have hcanon : ∀ᶠ s in atTop, 2 ≤ s ∧ 2 ≤ x s ∧ canonicalIndex (x s) = s ∧
      canonicalA (x s) = a s ∧ canonicalB (x s) = b s := by
    filter_upwards [eventually_ge_atTop 2,
      (Tendsto.const_mul_atTop hAB.1 tendsto_fib_real_atTop).eventually_ge_atTop 1,
      (Tendsto.const_mul_atTop (sub_pos.mpr hAB.2.1) tendsto_fib_real_atTop).eventually_ge_atTop 1]
      with s hs hA1 hBA1
    have ha_fl : (a s : ℤ) = ⌊A * (Nat.fib s : ℝ)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    have hb_fl : (b s : ℤ) = ⌊B * (Nat.fib s : ℝ)⌋ := Int.toNat_of_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg (hAB.1.trans hAB.2.1).le (Nat.cast_nonneg _)))
    have ha1 : 1 ≤ a s := by
      have : (1 : ℤ) ≤ ⌊A * (Nat.fib s : ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast hA1); omega
    have hab : a s ≤ b s := by
      have : ⌊A * (Nat.fib s : ℝ)⌋ ≤ ⌊B * (Nat.fib s : ℝ)⌋ := Int.floor_mono (by linarith); omega
    have hbF : b s ≤ Nat.fib s := by
      have hFs_pos : (0 : ℝ) < Nat.fib s := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have : ⌊B * (Nat.fib s : ℝ)⌋ ≤ (Nat.fib s : ℤ) :=
        Int.floor_le_iff.mpr (by push_cast; nlinarith)
      omega
    have hx2 : 2 ≤ x s := by
      have := Nat.fib_pos.mpr (show 0 < s by omega)
      have := Nat.fib_pos.mpr (show 0 < s - 1 by omega); dsimp [x]; nlinarith
    have hidx : canonicalIndex (x s) = s := canonicalIndex_eq_of_rep hs ha1 hab hbF rfl
    obtain ⟨_, _, huniq⟩ := existsUnique_canonicalRep hx2
    have hspec := canonicalRep_spec hx2
    have heq_p := (huniq (canonicalA (x s), canonicalB (x s), canonicalIndex (x s))
      ⟨two_le_canonicalIndex hx2, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩).trans
      (huniq (a s, b s, s) ⟨hs, ha1, hab, hbF, rfl⟩).symm
    exact ⟨hs, hx2, hidx, congrArg Prod.fst heq_p, congrArg (fun p ↦ p.2.1) heq_p⟩
  have hdiv_floor : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun s ↦ (⌊c * (Nat.fib s : ℝ)⌋.toNat : ℝ) / (Nat.fib s : ℝ)) atTop (𝓝 c) := by
    intro c hc
    have hlo : Tendsto (fun s ↦ c - 1 / (Nat.fib s : ℝ)) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_fib_real_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 1] with s hs
    · have hFs_pos : (0 : ℝ) < Nat.fib s := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hfl : (⌊c * (Nat.fib s : ℝ)⌋.toNat : ℝ) = (⌊c * (Nat.fib s : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
      rw [hfl, le_div_iff₀ hFs_pos, sub_mul, one_div_mul_cancel hFs_pos.ne']
      linarith [Int.sub_one_lt_floor (c * (Nat.fib s : ℝ))]
    · have hFs_pos : (0 : ℝ) < Nat.fib s := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have hfl : (⌊c * (Nat.fib s : ℝ)⌋.toNat : ℝ) = (⌊c * (Nat.fib s : ℝ)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
      rw [hfl, div_le_iff₀ hFs_pos]; exact Int.floor_le (c * (Nat.fib s : ℝ))
  have hL_lim : Tendsto (fun s ↦ LApprox s ((a s : ℝ) / Nat.fib s, (b s : ℝ) / Nat.fib s))
      atTop (𝓝 (ξ, e)) := by
    have h := tendsto_LApprox tendsto_id
      ((hdiv_floor hAB.1).prodMk_nhds (hdiv_floor (hAB.1.trans hAB.2.1)))
    rwa [show (A, B) = LLimitInv (ξ, e) from rfl, LLimit_LLimitInv] at h
  have hL_ev : ∀ᶠ s in atTop,
      LApprox s ((a s : ℝ) / Nat.fib s, (b s : ℝ) / Nat.fib s) =
        ((x s : ℝ) / (Nat.fib s : ℝ) ^ 2, eSeq s (x s)) := by
    filter_upwards [hcanon] with s ⟨hs, hx2, hidx, hca, hcb⟩
    have hcand := LApprox_cand (show 1 ≤ s by omega) (x s)
    have hA : (aCand s (x s) : ℝ) = a s := by
      have h1 := canonicalA_eq_aCand hx2; rw [hidx, hca] at h1; exact_mod_cast h1.symm
    have hB : (bCand s (x s) : ℝ) = b s := by
      have h1 := canonicalB_eq_bCand hx2; rw [hidx, hcb] at h1; exact_mod_cast h1.symm
    rw [hA, hB] at hcand; exact hcand
  exact ⟨x, hcanon.mono fun _ h ↦ ⟨h.2.1, h.2.2.1⟩,
    (continuous_fst.continuousAt.tendsto.comp hL_lim).congr'
      (hL_ev.mono fun _ h ↦ congrArg Prod.fst h),
    (continuous_snd.continuousAt.tendsto.comp hL_lim).congr'
      (hL_ev.mono fun _ h ↦ congrArg Prod.snd h)⟩

private lemma exists_pow_bracket {θ w : ℝ} (hw0 : 0 < w) (hwθ : w < θ)
    (havoid : ∀ q : ℕ, w ≠ θ * φ ^ (-(4 * (q : ℤ)))) :
    ∃ q : ℕ, θ * φ ^ (-(4 * (q : ℤ) + 4)) < w ∧ w < θ * φ ^ (-(4 * (q : ℤ))) := by
  have hbase : φ ^ (-4 : ℤ) < 1 := by
    rw [show (1 : ℝ) = φ ^ (0 : ℤ) from (zpow_zero φ).symm]
    exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ θ * (φ ^ (-4 : ℤ)) ^ (k + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos Real.goldenRatio_pos _).le hbase
    simpa using (tendsto_const_nhds (x := θ)).mul (h1.comp (tendsto_add_atTop_nat 1))
  have hex : ∃ k : ℕ, θ * φ ^ (-(4 * (k : ℤ) + 4)) ≤ w := by
    obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds hw0)).exists
    refine ⟨k, ?_⟩
    have hpow : (φ ^ (-4 : ℤ)) ^ (k + 1) = φ ^ (-(4 * (k : ℤ) + 4)) := by
      rw [← zpow_natCast (φ ^ (-4 : ℤ)) (k + 1), ← zpow_mul]
      congr 1
    rwa [← hpow]
  classical
  let q : ℕ := Nat.find hex
  have hq_lt : θ * φ ^ (-(4 * (q : ℤ) + 4)) < w :=
    lt_of_le_of_ne (Nat.find_spec hex) (Ne.symm (by
      have := havoid (q + 1); push_cast at this
      rwa [show -(4 * ((q : ℤ) + 1)) = -(4 * (q : ℤ) + 4) by ring] at this))
  refine ⟨q, hq_lt, ?_⟩
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · simp [hq0, hwθ]
  · have hmin := Nat.find_min hex (Nat.sub_lt hq_pos Nat.one_pos); push Not at hmin
    rwa [show -(4 * ((q - 1 : ℕ) : ℤ) + 4) = -(4 * (q : ℤ)) by omega] at hmin

private lemma mem_TcalOpen_of_pow_bracket {θ w : ℝ} {q : ℕ} (hθ0 : 0 < θ)
    (hθ2 : θ < betaConst) (hwθ : w < θ)
    (hlo : θ * φ ^ (-(4 * (q : ℤ) + 4)) < w) (hhi : w < θ * φ ^ (-(4 * (q : ℤ)))) :
    LLimitInv (φ ^ (-(4 * (q : ℤ))) * (√5 * θ / φ ^ 2), w) ∈ TcalOpen := by
  have hsqrt_ne : (√5 : ℝ) ≠ 0 := by positivity
  have hphi_ne := Real.goldenRatio_ne_zero; have hphi_pos := Real.goldenRatio_pos
  rw [mem_TcalOpen_iff, lt_min_iff]
  set ξ : ℝ := φ ^ (-(4 * (q : ℤ))) * (√5 * θ / φ ^ 2)
  have h1 : ξ / (√5 * φ ^ 2) = θ * φ ^ (-(4 * (q : ℤ) + 4)) := by
    have h4 : φ ^ (-4 : ℤ) = (φ ^ 2 * φ ^ 2)⁻¹ := by
      rw [show (φ ^ 2 * φ ^ 2 : ℝ) = φ ^ (4 : ℤ) by
        rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; ring, zpow_neg]
    dsimp [ξ]; rw [show -(4 * (q : ℤ) + 4) = -(4 * (q : ℤ)) + -4 by ring, zpow_add₀ hphi_ne, h4]
    field_simp [hsqrt_ne, hphi_ne]
  have h2 : φ ^ 2 * ξ / √5 = θ * φ ^ (-(4 * (q : ℤ))) := by
    dsimp [ξ]; field_simp [hsqrt_ne, hphi_ne]
  have h3 : ξ / √5 = θ * φ ^ (-(4 * (q : ℤ) + 2)) := by
    have h2' : φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ := by
      rw [show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm, zpow_neg]
    dsimp [ξ]; rw [show -(4 * (q : ℤ) + 2) = -(4 * (q : ℤ)) + -2 by ring, zpow_add₀ hphi_ne, h2']
    field_simp [hsqrt_ne, hphi_ne]
  refine ⟨by rw [h1]; exact hlo, by rw [h2]; exact hhi, ?_⟩
  rw [h3]
  have hpow_le : φ ^ (-(4 * (q : ℤ) + 2)) ≤ φ ^ (-2 : ℤ) :=
    (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by omega)
  have hbeta_inv : betaConst * (1 + φ ^ (-2 : ℤ)) = 1 := by
    rw [betaConst_eq, show φ ^ (-2 : ℤ) = (φ ^ 2)⁻¹ by
      rw [show (φ ^ 2 : ℝ) = φ ^ (2 : ℤ) from (zpow_natCast φ 2).symm, zpow_neg]]
    field_simp [hphi_ne, (by positivity : (0 : ℝ) < 1 + φ ^ 2).ne']; ring
  have hlt1 : θ * (1 + φ ^ (-2 : ℤ)) < 1 := by
    have hpos : 0 < 1 + φ ^ (-2 : ℤ) := by positivity [zpow_pos hphi_pos (-2 : ℤ)]
    calc θ * (1 + φ ^ (-2 : ℤ)) < betaConst * (1 + φ ^ (-2 : ℤ)) := by gcongr
      _ = 1 := hbeta_inv
  have hle2 := mul_le_mul_of_nonneg_left hpow_le hθ0.le
  linarith

private lemma fract_theta_sub_props {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hpθ : p ≠ θ) :
    Int.fract (θ - p) ≠ 0 ∧ Int.fract (θ - p) ≠ θ ∧ (Int.fract (θ - p) < θ ↔ p < θ) := by
  rcases lt_or_gt_of_ne hpθ with hlt | hgt
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith, ⟨fun _ ↦ hlt, fun _ ↦ by linarith⟩⟩
  · have heq : Int.fract (θ - p) = θ - p + 1 := by
      have := fract_eq_sub_int (x := θ - p) (k := -1) (by push_cast; linarith)
        (by push_cast; linarith)
      push_cast at this; linarith
    rw [heq]; exact ⟨by linarith, by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

private lemma tendsto_div_fib_sq_shift {x : ℕ → ℕ} {u : ℝ} {q c : ℕ}
    (hx : Tendsto (fun s ↦ (x s : ℝ) / (Nat.fib s : ℝ) ^ 2) atTop
      (𝓝 (φ ^ (-(4 * (q : ℤ))) * u))) :
    Tendsto (fun k ↦ (x (2 * k + 2 * q + c) : ℝ) / (Nat.fib (2 * k + c) : ℝ) ^ 2)
      atTop (𝓝 u) := by
  let s : ℕ → ℕ := fun k ↦ 2 * k + 2 * q + c; let t : ℕ → ℕ := fun k ↦ 2 * k + c
  have ht_top : Tendsto t atTop atTop := tendsto_two_mul_add c
  have hs_top : Tendsto s atTop atTop := by
    simpa [s, add_assoc] using tendsto_two_mul_add (2 * q + c)
  have hrat : Tendsto (fun k ↦ (Nat.fib (s k) : ℝ) / (Nat.fib (t k) : ℝ))
      atTop (𝓝 (φ ^ (2 * (q : ℤ)))) := by
    refine ((tendsto_fib_shift_div_fib (2 * (q : ℤ))).comp ht_top).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show ((t k : ℤ) + 2 * (q : ℤ)).toNat = s k by dsimp [s, t]; omega]
  have hprod := (hx.comp hs_top).mul (hrat.pow 2)
  rw [show φ ^ (-(4 * (q : ℤ))) * u * (φ ^ (2 * (q : ℤ))) ^ 2 = u by
    rw [← zpow_natCast (φ ^ (2 * (q : ℤ))) 2, ← zpow_mul, mul_right_comm,
      ← zpow_add₀ Real.goldenRatio_ne_zero]
    have : -(4 * (q : ℤ)) + 2 * (q : ℤ) * (2 : ℕ) = 0 := by push_cast; ring
    rw [this, zpow_zero, one_mul]] at hprod
  refine hprod.congr' ((hs_top.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only [Function.comp_apply]
  have hFs_ne : (Nat.fib (s k) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (by omega)).ne'
  dsimp only [s, t] at hFs_ne ⊢; field_simp [hFs_ne]

/-- **Finite Realization Lemma (`lem:finite-realization`)**: any admissible finite orbit pattern of
the golden rotation with threshold `θ ∈ (α, β)` and starting phase `z ∈ (0, θ)` occurs arbitrarily
far out in both `D` and `U`. -/
theorem exists_finite_realization {θ z : ℝ} {N : ℕ}
    (hθ1 : alphaConst < θ) (hθ2 : θ < betaConst) (hz0 : 0 < z) (hzθ : z < θ)
    (havoid : ∀ j ≤ N,
      Int.fract (z + (j : ℝ) * Real.goldenRatio⁻¹) ≠ 0 ∧
      Int.fract (z + (j : ℝ) * Real.goldenRatio⁻¹) ≠ θ) :
    ∀ M : ℕ, ∃ nD nU : ℕ, M ≤ nD ∧ M ≤ nU ∧
      (∀ j ≤ N, (nD + j ∈ downSet ↔ Int.fract (z + (j : ℝ) * Real.goldenRatio⁻¹) < θ)) ∧
      (∀ j ≤ N, (nU + j ∈ upSet ↔ Int.fract (z + (j : ℝ) * Real.goldenRatio⁻¹) < θ)) := by
  have hθ_pos : 0 < θ := alphaConst_pos.trans hθ1
  have hθ_lt1 : θ < 1 := hθ2.trans betaConst_lt_one
  have hpert : ∃ z' : ℝ, 0 < z' ∧ z' < θ ∧
      (∀ q : ℕ, z' ≠ θ * φ ^ (-(4 * (q : ℤ)))) ∧
      (∀ q : ℕ, θ - z' ≠ θ * φ ^ (-(4 * (q : ℤ)))) ∧
      (∀ j ≤ N, Int.fract (z' + (j : ℝ) * φ⁻¹) ≠ 0 ∧ Int.fract (z' + (j : ℝ) * φ⁻¹) ≠ θ ∧
        (Int.fract (z' + (j : ℝ) * φ⁻¹) < θ ↔ Int.fract (z + (j : ℝ) * φ⁻¹) < θ)) := by
    have hcond : ∀ᶠ y in 𝓝 z, 0 < y ∧ y < θ ∧ ∀ j ∈ Finset.range (N + 1),
        Int.fract (y + (j : ℝ) * φ⁻¹) ≠ 0 ∧ Int.fract (y + (j : ℝ) * φ⁻¹) ≠ θ ∧
          (Int.fract (y + (j : ℝ) * φ⁻¹) < θ ↔ Int.fract (z + (j : ℝ) * φ⁻¹) < θ) := by
      refine (eventually_gt_nhds hz0).and ((eventually_lt_nhds hzθ).and ?_)
      refine (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun j hj ↦ ?_
      obtain ⟨h0, hθj⟩ := havoid j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hadd : ContinuousAt (fun y : ℝ ↦ y + (j : ℝ) * φ⁻¹) z :=
        continuousAt_id.add continuousAt_const
      have hcont : ContinuousAt (fun y ↦ Int.fract (y + (j : ℝ) * φ⁻¹)) z :=
        ContinuousAt.comp (g := Int.fract) (f := fun y : ℝ ↦ y + (j : ℝ) * φ⁻¹)
          (continuousAt_fract (sub_ne_zero.mp h0)) hadd
      have hcmp : ∀ᶠ y in 𝓝 z,
          Int.fract (y + (j : ℝ) * φ⁻¹) < θ ↔ Int.fract (z + (j : ℝ) * φ⁻¹) < θ := by
        rcases lt_or_gt_of_ne hθj with hlt | hgt
        · exact (hcont.eventually (gt_mem_nhds hlt)).mono fun _ hy ↦ ⟨fun _ ↦ hlt, fun _ ↦ hy⟩
        · exact (hcont.eventually (lt_mem_nhds hgt)).mono fun _ hy ↦
            ⟨fun h ↦ absurd h (not_lt.mpr hy.le), fun h ↦ absurd h (not_lt.mpr hgt.le)⟩
      filter_upwards [hcont.eventually_ne h0, hcont.eventually_ne hθj, hcmp] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcond
    let a := max (z / 2) (z - δ / 2); let b := min ((z + θ) / 2) (z + δ / 2)
    have hab : a < b := by
      dsimp [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      constructor <;> constructor <;> linarith
    have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hb_lt : b < θ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hbase : φ ^ (-4 : ℤ) < 1 := by
      rw [show (1 : ℝ) = φ ^ (0 : ℤ) from (zpow_zero φ).symm]
      exact (zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr (by norm_num)
    have hlim : Tendsto (fun q : ℕ ↦ θ * φ ^ (-(4 * (q : ℤ)))) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos Real.goldenRatio_pos _).le hbase
      have h2 : Tendsto (fun q : ℕ ↦ θ * (φ ^ (-4 : ℤ)) ^ q) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := θ)).mul h1
      refine h2.congr fun q ↦ ?_
      rw [← zpow_natCast (φ ^ (-4 : ℤ)) q, ← zpow_mul, neg_mul]
    have hfin1 : (Set.Ioo a b ∩ Set.range (fun q : ℕ ↦ θ * φ ^ (-(4 * (q : ℤ))))).Finite := by
      obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ha_pos))
      refine ((Finset.range Q).finite_toSet.image
        (fun q : ℕ ↦ θ * φ ^ (-(4 * (q : ℤ))))).subset ?_
      rintro y ⟨⟨hya, _⟩, q, rfl⟩
      exact ⟨q, Finset.mem_range.mpr (by_contra fun hge ↦
        not_lt.mpr (hQ q (le_of_not_gt hge)).le hya), rfl⟩
    have hfin2 :
        (Set.Ioo a b ∩ Set.range (fun q : ℕ ↦ θ - θ * φ ^ (-(4 * (q : ℤ))))).Finite := by
      obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (sub_pos.mpr hb_lt)))
      refine ((Finset.range Q).finite_toSet.image
        (fun q : ℕ ↦ θ - θ * φ ^ (-(4 * (q : ℤ))))).subset ?_
      rintro y ⟨⟨_, hyb⟩, q, rfl⟩
      exact ⟨q, Finset.mem_range.mpr (by_contra fun hge ↦ by
        have := hQ q (le_of_not_gt hge); linarith), rfl⟩
    obtain ⟨z', hz'_ab, hz'_not⟩ := ((Set.Ioo_infinite hab).sdiff (hfin1.union hfin2)).nonempty
    have hdist : dist z' z < δ := by
      rw [Real.dist_eq, abs_lt]
      have := (le_max_right (z / 2) (z - δ / 2)).trans_lt hz'_ab.1
      have := hz'_ab.2.trans_le (min_le_right ((z + θ) / 2) (z + δ / 2))
      constructor <;> linarith
    obtain ⟨hz'0, hz'θ, hj_all⟩ := hδ hdist
    exact ⟨z', hz'0, hz'θ, fun q h ↦ hz'_not (Or.inl ⟨hz'_ab, q, h.symm⟩),
      fun q h ↦ hz'_not (Or.inr ⟨hz'_ab, q, by linarith⟩),
      fun j hj ↦ hj_all j (Finset.mem_range.mpr (by omega))⟩
  obtain ⟨z', hz'0, hz'θ, hav1, hav2, hj_pert⟩ := hpert
  let u : ℝ := √5 * θ / φ ^ 2
  have hu_pos : 0 < u := by positivity [Real.goldenRatio_pos]
  have hθ_eq : thetaFn u = θ := by
    have hu_lo : φ ^ (-3 : ℤ) ≤ u := by
      have h1 : √5 * alphaConst / φ ^ 2 = φ ^ (-3 : ℤ) := by
        rw [alphaConst_def, mul_div_cancel₀ _ (by positivity : (√5 : ℝ) ≠ 0), div_eq_mul_inv,
          ← zpow_neg_one, show (φ ^ 2)⁻¹ = φ ^ (-2 : ℤ) by rw [zpow_neg]; norm_cast,
          ← zpow_add₀ Real.goldenRatio_ne_zero]; norm_num
      rw [← h1]; dsimp [u]; gcongr
    have hu_hi : u ≤ φ⁻¹ := by
      have h1 : √5 * betaConst / φ ^ 2 = φ⁻¹ := by
        rw [betaConst_def, mul_div_cancel₀ _ (by positivity : (√5 : ℝ) ≠ 0), sq,
          div_mul_cancel_left₀ Real.goldenRatio_ne_zero, inv_eq_one_div]
      rw [← h1]; dsimp [u]; gcongr
    rw [thetaFn_eq_left hu_lo hu_hi]; dsimp [u]
    field_simp [(by positivity : (√5 : ℝ) ≠ 0), Real.goldenRatio_ne_zero]
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_pow_bracket hz'0 hz'θ hav1
  obtain ⟨q', hq'_lo, hq'_hi⟩ := exists_pow_bracket (sub_pos.mpr hz'θ) (by linarith) hav2
  obtain ⟨xD, hxD_c, hxD_sc, hxD_ph⟩ := exists_canonical_seq_of_mem_TcalOpen
    (mem_TcalOpen_of_pow_bracket hθ_pos hθ2 hz'θ hq_lo hq_hi)
  obtain ⟨xU, hxU_c, hxU_sc, hxU_ph⟩ := exists_canonical_seq_of_mem_TcalOpen
    (mem_TcalOpen_of_pow_bracket hθ_pos hθ2 (by linarith) hq'_lo hq'_hi)
  let sD : ℕ → ℕ := fun k ↦ 2 * k + 2 * q + 2; let tD : ℕ → ℕ := fun k ↦ 2 * k + 2
  let sU : ℕ → ℕ := fun k ↦ 2 * k + 2 * q' + 3; let tU : ℕ → ℕ := fun k ↦ 2 * k + 3
  have hsD_top : Tendsto sD atTop atTop := by
    simpa [sD, add_assoc] using tendsto_two_mul_add (2 * q + 2)
  have hsU_top : Tendsto sU atTop atTop := by
    simpa [sU, add_assoc] using tendsto_two_mul_add (2 * q' + 3)
  have hxD_scale : Tendsto (fun k ↦ (xD (sD k) : ℝ) / (Nat.fib (tD k) : ℝ) ^ 2) atTop (𝓝 u) :=
    tendsto_div_fib_sq_shift (c := 2) hxD_sc
  have hxU_scale : Tendsto (fun k ↦ (xU (sU k) : ℝ) / (Nat.fib (tU k) : ℝ) ^ 2) atTop (𝓝 u) :=
    tendsto_div_fib_sq_shift (c := 3) hxU_sc
  have hxD_ge2 : ∀ᶠ k in atTop, 2 ≤ xD (sD k) := (hsD_top.eventually hxD_c).mono fun _ h ↦ h.1
  have hxU_ge2 : ∀ᶠ k in atTop, 2 ≤ xU (sU k) := (hsU_top.eventually hxU_c).mono fun _ h ↦ h.1
  have hxD_phase : Tendsto (fun k ↦ delta (xD (sD k))) atTop (𝓝 z') :=
    (hxD_ph.comp hsD_top).congr fun k ↦ eSeq_even ⟨k + q + 1, by dsimp [sD]; ring⟩ _
  have hxU_phase : Tendsto (fun k ↦ 1 - delta (xU (sU k))) atTop (𝓝 (θ - z')) :=
    (hxU_ph.comp hsU_top).congr' (hxU_ge2.mono fun k hk ↦
      eSeq_odd ⟨k + q' + 1, by dsimp [sU]; ring⟩ (by omega))
  have hD_all : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (N + 1),
      xD (sD k) + j ∈ downSet ↔ Int.fract (z + (j : ℝ) * φ⁻¹) < θ := by
    refine (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun j hj ↦ ?_
    obtain ⟨h0', hθ', hiff⟩ := hj_pert j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact (layer_coding_even_nat j (tendsto_two_mul_add 2) (fun k ↦ ⟨k + 1, by ring⟩)
      hxD_ge2 hu_pos hxD_scale hxD_phase h0' (by rwa [hθ_eq])).mono fun _ hk ↦ by
        rwa [hθ_eq, hiff] at hk
  have hU_all : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (N + 1),
      xU (sU k) + j ∈ upSet ↔ Int.fract (z + (j : ℝ) * φ⁻¹) < θ := by
    refine (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun j hj ↦ ?_
    obtain ⟨h0', hθ', hiff⟩ := hj_pert j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    set pj := Int.fract (z' + (j : ℝ) * φ⁻¹)
    have hfr_eq : Int.fract ((θ - z') + ((-(j : ℤ) : ℤ) : ℝ) * φ⁻¹) = Int.fract (θ - pj) := by
      rw [show (θ - z') + ((-(j : ℤ) : ℤ) : ℝ) * φ⁻¹ = θ - (z' + (j : ℝ) * φ⁻¹) by
        push_cast; ring, ← fract_sub_fract_right]
    obtain ⟨h0_sub, hθ_sub, hiff_sub⟩ := fract_theta_sub_props hθ_pos hθ_lt1
      (lt_of_le_of_ne (Int.fract_nonneg _) h0'.symm) (Int.fract_lt_one _) hθ'
    refine (layer_coding_odd (h := -(j : ℤ)) (tendsto_two_mul_add 3)
      (fun k ↦ ⟨k + 1, by ring⟩) hxU_ge2 hu_pos hxU_scale hxU_phase
      (by rw [hfr_eq]; exact h0_sub) (by rw [hfr_eq, hθ_eq]; exact hθ_sub)).mono fun k ⟨_, hk⟩ ↦ ?_
    rw [show ((xU (sU k) : ℤ) - -(j : ℤ)).toNat = xU (sU k) + j by omega,
      hfr_eq, hθ_eq, hiff_sub, hiff] at hk
    exact hk
  intro M
  obtain ⟨kD, hkD_M, hkD_pat⟩ := (((tendsto_nat_of_div_fib_sq (tendsto_two_mul_add 2) hu_pos
    hxD_scale).eventually_ge_atTop (M : ℝ)).and hD_all).exists
  obtain ⟨kU, hkU_M, hkU_pat⟩ := (((tendsto_nat_of_div_fib_sq (tendsto_two_mul_add 3) hu_pos
    hxU_scale).eventually_ge_atTop (M : ℝ)).and hU_all).exists
  exact ⟨xD (sD kD), xU (sU kU), by exact_mod_cast hkD_M, by exact_mod_cast hkU_M,
    fun j hj ↦ hkD_pat j (Finset.mem_range.mpr (by omega)),
    fun j hj ↦ hkU_pat j (Finset.mem_range.mpr (by omega))⟩

end FiniteRealization

/-! ### 2. Golden-ratio identities and first-return map (`lem:return-map`) -/
section ReturnMap

/-- Reciprocal square identity `φ⁻¹ ^ 2 = 1 - φ⁻¹`. -/
theorem inv_goldenRatio_sq : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  have hne := Real.goldenRatio_ne_zero
  have h1 : φ * (φ⁻¹ ^ 2) = φ⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have h2 : φ * (1 - φ⁻¹) = φ - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hne]
  exact mul_left_cancel₀ hne (by linarith [goldenRatio_eq_one_add_inv])

private lemma inv_phi_pow_add (k : ℕ) : φ⁻¹ ^ (k + 2) + φ⁻¹ ^ (k + 1) = φ⁻¹ ^ k := by
  calc φ⁻¹ ^ (k + 2) + φ⁻¹ ^ (k + 1) = φ⁻¹ ^ k * (φ⁻¹ ^ 2 + φ⁻¹) := by ring
    _ = φ⁻¹ ^ k * 1 := by rw [inv_goldenRatio_sq]; ring
    _ = φ⁻¹ ^ k := mul_one _

/-- Multiple identity `2 * φ⁻¹ = 1 + φ⁻¹ ^ 3`. -/
theorem two_mul_inv_goldenRatio : 2 * Real.goldenRatio⁻¹ = 1 + Real.goldenRatio⁻¹ ^ 3 := by
  linarith [inv_goldenRatio_sq, inv_phi_pow_add 1]

/-- Multiple identity `3 * φ⁻¹ = 2 - φ⁻¹ ^ 4`. -/
theorem three_mul_inv_goldenRatio : 3 * Real.goldenRatio⁻¹ = 2 - Real.goldenRatio⁻¹ ^ 4 := by
  linarith [inv_goldenRatio_sq, two_mul_inv_goldenRatio, inv_phi_pow_add 2]

/-- Multiple identity `5 * φ⁻¹ = 3 + φ⁻¹ ^ 5`. -/
theorem five_mul_inv_goldenRatio : 5 * Real.goldenRatio⁻¹ = 3 + Real.goldenRatio⁻¹ ^ 5 := by
  linarith [two_mul_inv_goldenRatio, three_mul_inv_goldenRatio, inv_phi_pow_add 3]

/-- Multiple identity `8 * φ⁻¹ = 5 - φ⁻¹ ^ 6`. -/
theorem eight_mul_inv_goldenRatio : 8 * Real.goldenRatio⁻¹ = 5 - Real.goldenRatio⁻¹ ^ 6 := by
  linarith [three_mul_inv_goldenRatio, five_mul_inv_goldenRatio, inv_phi_pow_add 4]

/-- Multiple identity `13 * φ⁻¹ = 8 + φ⁻¹ ^ 7`. -/
theorem thirteen_mul_inv_goldenRatio : 13 * Real.goldenRatio⁻¹ = 8 + Real.goldenRatio⁻¹ ^ 7 := by
  linarith [five_mul_inv_goldenRatio, eight_mul_inv_goldenRatio, inv_phi_pow_add 5]

private lemma inv_phi_pow_cube_lt_alpha : φ⁻¹ ^ 3 < alphaConst := by
  have hsqrt : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : √5 < φ ^ 2 := by rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
  rw [alphaConst_def, show φ⁻¹ ^ 3 = φ⁻¹ / φ ^ 2 by field_simp [Real.goldenRatio_ne_zero]]
  exact div_lt_div_of_pos_left (inv_pos.mpr Real.goldenRatio_pos) (by positivity) hphi2

private lemma inv_phi_lt_beta : φ⁻¹ < betaConst := by
  have hsqrt : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : √5 < φ ^ 2 := by rw [Real.goldenRatio_sq, Real.goldenRatio]; linarith
  rw [betaConst_def, lt_div_iff₀ (by positivity)]
  calc φ⁻¹ * √5 < φ⁻¹ * φ ^ 2 := mul_lt_mul_of_pos_left hphi2 (inv_pos.mpr Real.goldenRatio_pos)
    _ = φ := by field_simp [Real.goldenRatio_ne_zero]

private lemma inv_phi_pow_pos (k : ℕ) : (0 : ℝ) < φ⁻¹ ^ k :=
  pow_pos (inv_pos.mpr Real.goldenRatio_pos) k

private lemma inv_phi_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

/-- Golden rotation `R(x) = {x + φ⁻¹}`. -/
noncomputable def rotPhi (x : ℝ) : ℝ := Int.fract (x + Real.goldenRatio⁻¹)

theorem rotPhi_def (x : ℝ) : rotPhi x = Int.fract (x + Real.goldenRatio⁻¹) := by rfl

/-- Explicit formula `R^j(x) = {x + j φ⁻¹}` for `j ≥ 1`. -/
theorem rotPhi_iterate_of_pos {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    rotPhi^[j] x = Int.fract (x + (j : ℝ) * Real.goldenRatio⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; clear hj
  induction m with
  | zero => simp [rotPhi_def]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih, rotPhi_def,
      fract_add_fract_left]
    congr 1; push_cast; ring

/-- Explicit formula `R^j(x) = {x + j φ⁻¹}` for `x ∈ [0, 1)` and any `j : ℕ`. -/
theorem rotPhi_iterate {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (j : ℕ) :
    rotPhi^[j] x = Int.fract (x + (j : ℝ) * Real.goldenRatio⁻¹) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · exact rotPhi_iterate_of_pos hj x

/-- First return time `r_θ(x) = min {j ≥ 1 | R^j(x) < θ}` into `[0, θ)`. -/
noncomputable def firstReturnTime (θ x : ℝ) : ℕ := sInf {j : ℕ | 1 ≤ j ∧ rotPhi^[j] x < θ}

theorem firstReturnTime_def (θ x : ℝ) :
    firstReturnTime θ x = sInf {j : ℕ | 1 ≤ j ∧ rotPhi^[j] x < θ} := by rfl

private lemma firstReturnTime_eq {θ x : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hk : rotPhi^[k] x < θ)
    (hmin : ∀ j, 1 ≤ j → j < k → θ ≤ rotPhi^[j] x) : firstReturnTime θ x = k := by
  rw [firstReturnTime_def]
  refine le_antisymm (Nat.sInf_le ⟨hk1, hk⟩) (le_csInf ⟨k, hk1, hk⟩ fun j ⟨hj1, hj⟩ ↦ ?_)
  by_contra hlt; exact not_lt.mpr (hmin j hj1 (by omega)) hj

private lemma rotPhi_one_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < φ⁻¹ ^ 2) :
    rotPhi^[1] x = x + φ⁻¹ := by
  rw [rotPhi_iterate_of_pos le_rfl, Nat.cast_one, one_mul]
  exact Int.fract_eq_self.mpr ⟨by linarith [inv_phi_pow_pos 1], by linarith [inv_goldenRatio_sq]⟩

/-- First iterate formula `R(x) = x - φ⁻¹ ^ 2` for `x ∈ [φ⁻¹ ^ 2, 1)`. -/
theorem rotPhi_one_of_ge {x : ℝ} (hx : Real.goldenRatio⁻¹ ^ 2 ≤ x) (hx1 : x < 1) :
    rotPhi^[1] x = x - Real.goldenRatio⁻¹ ^ 2 := by
  rw [rotPhi_iterate_of_pos le_rfl, Nat.cast_one, one_mul]
  have h := fract_eq_sub_int (x := x + φ⁻¹) (k := 1) (by push_cast; linarith [inv_goldenRatio_sq])
    (by push_cast; linarith [inv_phi_lt_one])
  push_cast at h; linarith [inv_goldenRatio_sq]

/-- Second iterate formula `R^2(x) = x + φ⁻¹ ^ 3` for `x ∈ [0, β)`. -/
theorem rotPhi_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x < betaConst) :
    rotPhi^[2] x = x + Real.goldenRatio⁻¹ ^ 3 := by
  rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat, two_mul_inv_goldenRatio]
  have h := fract_eq_sub_int (x := x + (1 + φ⁻¹ ^ 3)) (k := 1)
    (by push_cast; linarith [inv_phi_pow_pos 3])
    (by push_cast; linarith [alphaConst_add_betaConst, inv_phi_pow_cube_lt_alpha])
  push_cast at h; linarith

private lemma rotPhi_three_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < φ⁻¹ ^ 4) :
    rotPhi^[3] x = x + 1 - φ⁻¹ ^ 4 := by
  rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat, three_mul_inv_goldenRatio]
  have h4lt : φ⁻¹ ^ 4 < 1 := by
    linarith [inv_phi_pow_add 2, inv_phi_pow_add 1, inv_goldenRatio_sq,
      inv_phi_pow_pos 3, inv_phi_lt_one]
  have h := fract_eq_sub_int (x := x + (2 - φ⁻¹ ^ 4)) (k := 1)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at h; linarith

/-- Third iterate formula `R^3(x) = x - φ⁻¹ ^ 4` for `x ∈ [φ⁻¹ ^ 4, 1)`. -/
theorem rotPhi_three_of_ge {x : ℝ} (hx : Real.goldenRatio⁻¹ ^ 4 ≤ x) (hx1 : x < 1) :
    rotPhi^[3] x = x - Real.goldenRatio⁻¹ ^ 4 := by
  rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat, three_mul_inv_goldenRatio]
  have h := fract_eq_sub_int (x := x + (2 - φ⁻¹ ^ 4)) (k := 2)
    (by push_cast; linarith) (by push_cast; linarith [inv_phi_pow_pos 4])
  push_cast at h; linarith

private lemma rotPhi_four_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < φ⁻¹ ^ 4) :
    rotPhi^[4] x = x + 2 * φ⁻¹ ^ 3 := by
  rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat,
    show (4 : ℝ) * φ⁻¹ = 2 * (2 * φ⁻¹) by ring, two_mul_inv_goldenRatio]
  have hsum : φ⁻¹ ^ 4 + 2 * φ⁻¹ ^ 3 < 1 := by
    linarith [inv_phi_pow_add 2, inv_phi_pow_add 1, inv_phi_lt_one]
  have h := fract_eq_sub_int (x := x + 2 * (1 + φ⁻¹ ^ 3)) (k := 2)
    (by push_cast; linarith [inv_phi_pow_pos 3]) (by push_cast; linarith)
  push_cast at h; linarith

/-- Fifth iterate formula `R^5(x) = x + φ⁻¹ ^ 5` for `x ∈ [0, φ⁻¹ ^ 4)`. -/
theorem rotPhi_five_of_lt {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.goldenRatio⁻¹ ^ 4) :
    rotPhi^[5] x = x + Real.goldenRatio⁻¹ ^ 5 := by
  rw [rotPhi_iterate_of_pos (by decide), Nat.cast_ofNat, five_mul_inv_goldenRatio]
  have hsum : φ⁻¹ ^ 4 + φ⁻¹ ^ 5 < 1 := by
    linarith [inv_phi_pow_add 3, inv_phi_pow_cube_lt_alpha, alphaConst_lt_betaConst,
      betaConst_lt_one]
  have h := fract_eq_sub_int (x := x + (3 + φ⁻¹ ^ 5)) (k := 3)
    (by push_cast; linarith [inv_phi_pow_pos 5]) (by push_cast; linarith)
  push_cast at h; linarith

/-- **First-Return Map Lemma (`lem:return-map`(i))**: regime `α < θ ≤ φ⁻¹ ^ 2`. -/
theorem firstReturnTime_case1 {θ x : ℝ} (hθ1 : alphaConst < θ)
    (hθ2 : θ ≤ Real.goldenRatio⁻¹ ^ 2) (hx0 : 0 ≤ x) (hxθ : x < θ) :
    firstReturnTime θ x =
      if x < θ - Real.goldenRatio⁻¹ ^ 3 then 2
      else if x < Real.goldenRatio⁻¹ ^ 4 then 5 else 3 := by
  have hx_lt2 : x < φ⁻¹ ^ 2 := hxθ.trans_le hθ2
  have hx_beta : x < betaConst :=
    hx_lt2.trans (by linarith [inv_phi_pow_add 1, inv_phi_pow_pos 3, inv_phi_lt_beta])
  have hr1 : θ ≤ rotPhi^[1] x := by
    rw [rotPhi_one_of_lt hx0 hx_lt2]; linarith [inv_phi_pow_add 1, inv_phi_pow_pos 3]
  split_ifs with h1 h2
  · refine firstReturnTime_eq (by decide) (by rw [rotPhi_two hx0 hx_beta]; linarith)
      fun j hj1 hj2 ↦ ?_
    interval_cases j; exact hr1
  · refine firstReturnTime_eq (by decide)
      (by rw [rotPhi_five_of_lt hx0 h2]; linarith [inv_phi_pow_add 3, inv_phi_pow_cube_lt_alpha])
      fun j hj1 hj5 ↦ ?_
    interval_cases j
    · exact hr1
    · rw [rotPhi_two hx0 hx_beta]; linarith
    · rw [rotPhi_three_of_lt hx0 h2]
      linarith [inv_goldenRatio_sq, inv_phi_pow_add 2, inv_phi_pow_add 1, inv_phi_pow_pos 3,
        inv_phi_pow_pos 4]
    · rw [rotPhi_four_of_lt hx0 h2]; linarith [inv_phi_pow_pos 3]
  · refine firstReturnTime_eq (by decide)
      (by rw [rotPhi_three_of_ge (le_of_not_gt h2) (hx_beta.trans betaConst_lt_one)]
          linarith [inv_phi_pow_pos 4])
      fun j hj1 hj3 ↦ ?_
    interval_cases j
    · exact hr1
    · rw [rotPhi_two hx0 hx_beta]; linarith

/-- **First-Return Map Lemma (`lem:return-map`(ii))**: regime `φ⁻¹ ^ 2 < θ ≤ φ⁻¹`. -/
theorem firstReturnTime_case2 {θ x : ℝ} (hθ1 : Real.goldenRatio⁻¹ ^ 2 < θ)
    (hθ2 : θ ≤ Real.goldenRatio⁻¹) (hx0 : 0 ≤ x) (hxθ : x < θ) :
    firstReturnTime θ x =
      if x < θ - Real.goldenRatio⁻¹ ^ 3 then 2
      else if x < Real.goldenRatio⁻¹ ^ 2 then 3 else 1 := by
  have hx_beta : x < betaConst := hxθ.trans (hθ2.trans_lt inv_phi_lt_beta)
  have h12 : θ - φ⁻¹ ^ 3 ≤ φ⁻¹ ^ 2 := by linarith [inv_phi_pow_add 1]
  split_ifs with h1 h2
  · refine firstReturnTime_eq (by decide) (by rw [rotPhi_two hx0 hx_beta]; linarith)
      fun j hj1 hj2 ↦ ?_
    interval_cases j; rw [rotPhi_one_of_lt hx0 (h1.trans_le h12)]; linarith
  · refine firstReturnTime_eq (by decide)
      (by rw [rotPhi_three_of_ge (by linarith [inv_phi_pow_add 2])
            (hx_beta.trans betaConst_lt_one)]; linarith [inv_phi_pow_pos 4])
      fun j hj1 hj3 ↦ ?_
    interval_cases j
    · rw [rotPhi_one_of_lt hx0 h2]; linarith
    · rw [rotPhi_two hx0 hx_beta]; linarith
  · exact firstReturnTime_eq le_rfl
      (by rw [rotPhi_one_of_ge (le_of_not_gt h2) (hx_beta.trans betaConst_lt_one)]
          linarith [inv_phi_pow_pos 2])
      (fun j hj1 hj2 ↦ by omega)

/-- **First-Return Map Lemma (`lem:return-map`(iii))**: regime `φ⁻¹ < θ < β`. -/
theorem firstReturnTime_case3 {θ x : ℝ} (hθ1 : Real.goldenRatio⁻¹ < θ) (hθ2 : θ < betaConst)
    (hx0 : 0 ≤ x) (hxθ : x < θ) :
    firstReturnTime θ x =
      if x < θ - Real.goldenRatio⁻¹ ∨ Real.goldenRatio⁻¹ ^ 2 ≤ x then 1 else 2 := by
  have hx_beta : x < betaConst := hxθ.trans hθ2
  split_ifs with h1
  · refine firstReturnTime_eq le_rfl ?_ (fun j hj1 hj2 ↦ by omega)
    rcases lt_or_ge x (φ⁻¹ ^ 2) with hlt | hge
    · rw [rotPhi_one_of_lt hx0 hlt]
      rcases h1 with h1a | h1b
      · linarith
      · exact absurd hlt (not_lt.mpr h1b)
    · rw [rotPhi_one_of_ge hge (hx_beta.trans betaConst_lt_one)]; linarith [inv_phi_pow_pos 2]
  · push Not at h1
    refine firstReturnTime_eq (by decide)
      (by rw [rotPhi_two hx0 hx_beta]; linarith [inv_phi_pow_add 1]) fun j hj1 hj2 ↦ ?_
    interval_cases j; rw [rotPhi_one_of_lt hx0 h1.2]; linarith

/-- Specification of `firstReturnTime θ x` for `α < θ < β` and `0 ≤ x < θ`: it is the least
positive integer `j` such that `R^j(x) < θ`. -/
theorem firstReturnTime_spec {θ x : ℝ} (hθ1 : alphaConst < θ) (hθ2 : θ < betaConst)
    (hx0 : 0 ≤ x) (hxθ : x < θ) :
    1 ≤ firstReturnTime θ x ∧ rotPhi^[firstReturnTime θ x] x < θ ∧
      ∀ j, 1 ≤ j → j < firstReturnTime θ x → θ ≤ rotPhi^[j] x := by
  have hx1 : x < 1 := (hxθ.trans hθ2).trans betaConst_lt_one
  have hne : {j : ℕ | 1 ≤ j ∧ rotPhi^[j] x < θ}.Nonempty := by
    rcases le_or_gt θ (φ⁻¹ ^ 2) with h1 | h1
    · rcases lt_or_ge x (φ⁻¹ ^ 4) with hb | hb
      · exact ⟨5, by decide, by
          rw [rotPhi_five_of_lt hx0 hb]; linarith [inv_phi_pow_add 3, inv_phi_pow_cube_lt_alpha]⟩
      · exact ⟨3, by decide, by rw [rotPhi_three_of_ge hb hx1]; linarith [inv_phi_pow_pos 4]⟩
    · rcases lt_or_ge x (φ⁻¹ ^ 2) with ha | ha
      · rcases lt_or_ge x (φ⁻¹ ^ 4) with hb | hb
        · exact ⟨5, by decide, by
            rw [rotPhi_five_of_lt hx0 hb]; linarith [inv_phi_pow_add 3, inv_phi_pow_cube_lt_alpha]⟩
        · exact ⟨3, by decide, by rw [rotPhi_three_of_ge hb hx1]; linarith [inv_phi_pow_pos 4]⟩
      · exact ⟨1, le_rfl, by rw [rotPhi_one_of_ge ha hx1]; linarith [inv_phi_pow_pos 2]⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun j hj1 hjlt ↦
    by_contra fun hlt ↦ not_le.mpr hjlt (Nat.sInf_le ⟨hj1, lt_of_not_ge hlt⟩)⟩

end ReturnMap

end Papers.arxiv_2608_19886
