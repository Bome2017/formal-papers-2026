module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_2609_29469.GammaSublattice

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Minkowski Balancing Lemma for Multiplier Units

Formalization of the symmetric convex Minkowski box `B(L, ε)`, the uniform unit balancing lemma
inside finite-index subgroups `U ≤ Z_Λˣ` (Section 4), and `lem.Balance` (Section 2) of Dhanda,
Flynn, and Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.minkowskiBox`, `Papers.arxiv_2609_29469.volume_minkowskiBox`: the
  symmetric convex compact box `B(L, ε) ⊆ Fin d → ℝ` and its Lebesgue volume.
* `Papers.arxiv_2609_29469.exists_balanced_unit_subgroup`: uniform Minkowski balancing inside
  any finite-index subgroup `U ≤ Z_Λˣ` (Section 4).
* `Papers.arxiv_2609_29469.exists_balanced_unit`: specialization to `U = ⊤` (`lem.Balance`).

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 2 (`lem.Balance`, lines 241–280):
  `minkowskiBox`, `volume_minkowskiBox`, `exists_balanced_unit`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4 (lines 336–339):
  `exists_balanced_unit_subgroup`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Module NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2609_29469

section MinkowskiBox

/-- The symmetric coordinate box `B(L, ε) = {x : Fin d → ℝ | |x₀| ≤ L, |x_k| ≤ ε (k ≥ 1)}`. -/
def minkowskiBox (d : ℕ) (L ε : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, |x i| ≤ if i.val = 0 then L else ε}

/-- Definitional unfolding of `minkowskiBox`. -/
theorem minkowskiBox_def (d : ℕ) (L ε : ℝ) :
    minkowskiBox d L ε = {x | ∀ i : Fin d, |x i| ≤ if i.val = 0 then L else ε} := rfl

@[simp, grind =]
theorem mem_minkowskiBox {d : ℕ} {L ε : ℝ} {x : Fin d → ℝ} :
    x ∈ minkowskiBox d L ε ↔ ∀ i : Fin d, |x i| ≤ if i.val = 0 then L else ε := Iff.rfl

private theorem minkowskiBox_eq_Icc (d : ℕ) (L ε : ℝ) :
    minkowskiBox d L ε = Set.Icc (fun i : Fin d ↦ -(if i.val = 0 then L else ε))
      (fun i : Fin d ↦ if i.val = 0 then L else ε) := by
  ext x
  simp [mem_minkowskiBox, Pi.le_def, abs_le, forall_and]

theorem minkowskiBox_neg_mem {d : ℕ} {L ε : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ minkowskiBox d L ε) : -x ∈ minkowskiBox d L ε := by
  rw [mem_minkowskiBox] at hx ⊢
  intro i
  simpa using hx i

theorem convex_minkowskiBox (d : ℕ) (L ε : ℝ) : Convex ℝ (minkowskiBox d L ε) := by
  rw [minkowskiBox_eq_Icc]; exact convex_Icc _ _

theorem isCompact_minkowskiBox (d : ℕ) (L ε : ℝ) : IsCompact (minkowskiBox d L ε) := by
  rw [minkowskiBox_eq_Icc]; exact isCompact_Icc

/-- Volume of the Minkowski box `B(L, ε)` when `0 < d` and `0 ≤ L, 0 ≤ ε`:
`volume (B(L, ε)) = ENNReal.ofReal ((2 * L) * (2 * ε) ^ (d - 1))`. -/
theorem volume_minkowskiBox {d : ℕ} (hd : 0 < d) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    volume (minkowskiBox d L ε) = ENNReal.ofReal ((2 * L) * (2 * ε) ^ (d - 1)) := by
  rw [minkowskiBox_eq_Icc, Real.volume_Icc_pi]
  have hprod : ∏ i : Fin d,
        ENNReal.ofReal ((if i.val = 0 then L else ε) - -(if i.val = 0 then L else ε)) =
      ENNReal.ofReal (2 * L) * (ENNReal.ofReal (2 * ε)) ^ (d - 1) := by
    let e0 : Fin d := ⟨0, hd⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
    have h0 : ENNReal.ofReal ((if e0.val = 0 then L else ε) - -(if e0.val = 0 then L else ε)) =
        ENNReal.ofReal (2 * L) := by
      have he0 : e0.val = 0 := rfl
      simp [he0, two_mul]
    have hrest : ∏ i ∈ Finset.univ.erase e0,
          ENNReal.ofReal ((if i.val = 0 then L else ε) - -(if i.val = 0 then L else ε)) =
        (ENNReal.ofReal (2 * ε)) ^ (d - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase e0,
          ENNReal.ofReal ((if i.val = 0 then L else ε) - -(if i.val = 0 then L else ε)) =
            ENNReal.ofReal (2 * ε) := fun i hi ↦ by
        have hne : i.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
        simp [hne, two_mul]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_fin]
    rw [h0, hrest]
  rw [hprod, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private lemma pow_one_div_sub_one {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 2 ≤ d) :
    (x ^ ((1 : ℝ) / ((d : ℝ) - 1))) ^ (d - 1) = x := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hcast, one_div_mul_cancel hd1_pos.ne', Real.rpow_one]

private lemma norm_exp_sub_one_le_three_mul {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ :=
  (Complex.norm_exp_sub_one_le hw).trans (by nlinarith [norm_nonneg w])

private lemma norm_rpow_mul_complexPos_sub_one_le {d : ℕ} (hd : 0 < d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    {v : (multiplierRing Λ)ˣ} {j : Fin (nrComplexPlaces K)} {θ ε bound : ℝ}
    (hu_pos : (0 : ℝ) < ((v ^ 2 : (multiplierRing Λ)ˣ) : K)) (hθ_abs : |θ| ≤ ε)
    (hθ_exp : Complex.exp ((θ : ℂ) * Complex.I) =
      sigmaConj hdim (complexPosIdx hdim j) (v : K) /
        ‖sigmaConj hdim (complexPosIdx hdim j) (v : K)‖)
    (hlam : |lambdaCoord hdim (v ^ 2) (Fin.natAdd (nrRealPlaces K - 1) j)| ≤ 2 * (d : ℝ) * ε)
    (h4dε : 4 * (d : ℝ) * ε ≤ 1) (hbound : 12 * (d : ℝ) * ε = bound) :
    ‖((((v ^ 2 : (multiplierRing Λ)ˣ) : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) *
        sigmaConj hdim (complexPosIdx hdim j) ((v ^ 2 : (multiplierRing Λ)ˣ) : K) - 1‖ ≤
      bound := by
  let u : (multiplierRing Λ)ˣ := v ^ 2
  have hu_rpow : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) =
      Complex.exp (((1 / (d : ℝ)) * Real.log ((u : K) : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp]; congr 2; ring
  have hσv_eq : sigmaConj hdim (complexPosIdx hdim j) (v : K) =
      (‖sigmaConj hdim (complexPosIdx hdim j) (v : K)‖ : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnorm0 : (‖sigmaConj hdim (complexPosIdx hdim j) (v : K)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr
        ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero v))
    rw [eq_div_iff hnorm0, mul_comm] at hθ_exp
    exact hθ_exp.symm
  have hsq : sigmaConj hdim (complexPosIdx hdim j) (u : K) =
      (sigmaConj hdim (complexPosIdx hdim j) (v : K)) ^ 2 := by
    have hu2 : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
    rw [hu2, zpow_two, map_mul, sq]
  have hnorm_sq : ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ =
      ‖sigmaConj hdim (complexPosIdx hdim j) (v : K)‖ ^ 2 := by
    rw [hsq, Complex.norm_pow]
  have hσu_eq : sigmaConj hdim (complexPosIdx hdim j) (u : K) =
      (‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ : ℂ) *
        Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hnorm_sq]
    conv_lhs => rw [hsq, hσv_eq]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hnorm_u_pos : 0 < ‖sigmaConj hdim (complexPosIdx hdim j) (u : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero u))
  have hprod_exp : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
        sigmaConj hdim (complexPosIdx hdim j) (u : K) =
      Complex.exp ((lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) : ℂ) +
        ((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hσu_eq, ← Real.exp_log hnorm_u_pos, Complex.ofReal_exp, hu_rpow, ← mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add, lambdaCoord_natAdd]
    push_cast; ring_nf
  have hζ_le : ‖(lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) : ℂ) +
      ((2 * θ : ℝ) : ℂ) * Complex.I‖ ≤ 4 * (d : ℝ) * ε := by
    have h1d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans hθ_abs
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith [hlam, hθ_abs, h1d, hε0]
  rw [hprod_exp]
  calc ‖Complex.exp ((lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) : ℂ) +
        ((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ 3 * ‖(lambdaCoord hdim u (Fin.natAdd (nrRealPlaces K - 1) j) : ℂ) +
          ((2 * θ : ℝ) : ℂ) * Complex.I‖ :=
        norm_exp_sub_one_le_three_mul (hζ_le.trans h4dε)
    _ ≤ 3 * (4 * (d : ℝ) * ε) := by gcongr
    _ = bound := by linarith [hbound]

private lemma norm_rpow_mul_realIdx_sub_one_le {d : ℕ} {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) {Λ : Submodule ℤ K}
    {v : (multiplierRing Λ)ˣ} (m : Fin (nrRealPlaces K - 1)) {ε bound : ℝ} (hε : 0 < ε)
    (hu_pos : (0 : ℝ) < ((v ^ 2 : (multiplierRing Λ)ˣ) : K))
    (hlam : |lambdaCoord hdim (v ^ 2) (Fin.castAdd (nrComplexPlaces K) m)| ≤ 2 * (d : ℝ) * ε)
    (h4dε : 4 * (d : ℝ) * ε ≤ 1) (hbound : 12 * (d : ℝ) * ε = bound) :
    ‖((((v ^ 2 : (multiplierRing Λ)ˣ) : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) *
        sigmaConj hdim (realIdx hdim m) ((v ^ 2 : (multiplierRing Λ)ˣ) : K) - 1‖ ≤ bound := by
  let u : (multiplierRing Λ)ˣ := v ^ 2
  let x_v : ℝ := minkowskiEmb hdim (v : K) (realIdx hdim m).succ
  have hσv : sigmaConj hdim (realIdx hdim m) (v : K) = (x_v : ℂ) :=
    sigmaConj_real_apply hdim (v : K) m
  have hσu : sigmaConj hdim (realIdx hdim m) (u : K) = ((x_v ^ 2 : ℝ) : ℂ) := by
    have hu2 : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
    rw [hu2, zpow_two, map_mul, hσv, ← sq]
    push_cast; rfl
  have hxv0 : x_v ≠ 0 := fun h0 ↦
    (map_ne_zero _).mpr (multiplierRing_unit_coe_ne_zero v) (by rw [hσv, h0, Complex.ofReal_zero])
  have hσ_exp : sigmaConj hdim (realIdx hdim m) (u : K) =
      Complex.exp ((Real.log ‖sigmaConj hdim (realIdx hdim m) (u : K)‖ : ℝ) : ℂ) := by
    rw [hσu, Complex.norm_real, Real.norm_eq_abs, abs_sq, ← Complex.ofReal_exp,
      Real.exp_log (sq_pos_of_ne_zero hxv0)]
  have hu_rpow : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) =
      Complex.exp (((1 / (d : ℝ)) * Real.log ((u : K) : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp]; congr 2; ring
  have hprod_exp : ((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
        sigmaConj hdim (realIdx hdim m) (u : K) =
      Complex.exp ((lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) m) : ℝ) : ℂ) := by
    rw [hu_rpow, hσ_exp, ← Complex.exp_add, lambdaCoord_castAdd]; push_cast; ring_nf
  have hζ1 : ‖(lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) m) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hlam.trans (by nlinarith [hε, h4dε])
  rw [hprod_exp]
  calc ‖Complex.exp ((lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) m) : ℝ) : ℂ) - 1‖
      ≤ 3 * ‖(lambdaCoord hdim u (Fin.castAdd (nrComplexPlaces K) m) : ℂ)‖ :=
        norm_exp_sub_one_le_three_mul hζ1
    _ ≤ 3 * (4 * (d : ℝ) * ε) := by
        rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [hlam, hε]
    _ = bound := by linarith [hbound]

/-- **Section 4 uniform Minkowski balancing lemma**: there exist constants `c₁, c₂ > 0` depending
only on `Λ, K, d` such that for every finite-index subgroup `U ≤ Z_Λˣ` and every `T > 0` with
`c₁ * U.index ≤ log T`, there exists `u ∈ U` with `1 < u ≤ T` and
`‖u^{1/d} σ_k(u) - 1‖ ≤ c₂ * (U.index / log T)^{1/(d - 1)}` for all `1 ≤ k ≤ d`. -/
theorem exists_balanced_unit_subgroup {d : ℕ} (hd : 2 ≤ d) {K : IntermediateField ℚ ℝ}
    [NumberField K] (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ (U : Subgroup (multiplierRing Λ)ˣ) [U.FiniteIndex]
      {T : ℝ}, 0 < T → c₁ * (U.index : ℝ) ≤ Real.log T →
      ∃ u ∈ U, (1 : ℝ) < (u : K) ∧ (u : K) ≤ T ∧
        ∀ k : Fin d,
          ‖((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) - 1‖ ≤
            c₂ * ((U.index : ℝ) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  let V : ℝ := ZLattice.covolume (gammaLattice hd0 hdim Λ)
  have hV_pos : 0 < V := ZLattice.covolume_pos (gammaLattice hd0 hdim Λ) volume
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let c₁ : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ)) ^ (d - 1) * V
  let c₂ : ℝ := 6 * (d : ℝ) * ((2 : ℝ) ^ d * V) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  refine ⟨c₁, by positivity, c₂, by positivity, fun U _ T hT hTlog ↦ ?_⟩
  have hidx_pos : (0 : ℝ) < (U.index : ℝ) := by exact_mod_cast Subgroup.index_pos (H := U)
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (mul_pos (by positivity) hidx_pos) hTlog
  let ε : ℝ := (1 / 2 : ℝ) * (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^
    ((1 : ℝ) / ((d : ℝ) - 1))
  have hε_pos : 0 < ε := by positivity
  have hε_bound : ε ≤ 1 / (4 * (d : ℝ)) := by
    have hdiv_le : ((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T ≤
        (1 / (2 * (d : ℝ))) ^ (d - 1) := by
      rw [div_le_iff₀ hlogT_pos, one_div, inv_pow]
      have h2d : ((2 * (d : ℝ)) ^ (d - 1)) ≠ 0 := by positivity
      calc (2 : ℝ) ^ d * (U.index : ℝ) * V
          = c₁ * (U.index : ℝ) * ((2 * (d : ℝ)) ^ (d - 1))⁻¹ := by
            simp only [c₁]; field_simp [h2d]
        _ ≤ Real.log T * ((2 * (d : ℝ)) ^ (d - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hTlog (by positivity)
        _ = ((2 * (d : ℝ)) ^ (d - 1))⁻¹ * Real.log T := mul_comm _ _
    have hpow_le : (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
        1 / (2 * (d : ℝ)) := by
      calc (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1))
          ≤ ((1 / (2 * (d : ℝ))) ^ (d - 1)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = 1 / (2 * (d : ℝ)) := by
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast,
              mul_one_div_cancel hd1_pos.ne', Real.rpow_one]
    calc ε = (1 / 2 : ℝ) * (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^
          ((1 : ℝ) / ((d : ℝ) - 1)) := rfl
      _ ≤ (1 / 2 : ℝ) * (1 / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 1 / (4 * (d : ℝ)) := by ring
  have hε_lt_two_pi : ε < 2 * Real.pi := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1 : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    linarith
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd0
  have : Nontrivial (Fin d → ℝ) := inferInstance
  let ΓU := gammaSublattice hd0 hdim U
  have : Countable ΓU.toAddSubgroup := inferInstanceAs (Countable ΓU)
  have : DiscreteTopology ΓU.toAddSubgroup := inferInstanceAs (DiscreteTopology ΓU)
  let bU := Module.Free.chooseBasis ℤ ΓU
  let F := ZSpan.fundamentalDomain (bU.ofZLatticeBasis ℝ ΓU)
  have hfund : IsAddFundamentalDomain ΓU.toAddSubgroup F volume :=
    ZLattice.isAddFundamentalDomain bU volume
  have hvolF : volume F = ENNReal.ofReal (ZLattice.covolume ΓU) := by
    have hcov := ZLattice.covolume_eq_measure_fundamentalDomain ΓU volume hfund
    have hfin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
    rw [measureReal_def] at hcov
    rw [hcov, ENNReal.ofReal_toReal hfin]
  have hbox_vol : volume F * 2 ^ finrank ℝ (Fin d → ℝ) ≤
      volume (minkowskiBox d ((1 / 2 : ℝ) * Real.log T) ε) := by
    rw [hvolF, finrank_fintype_fun_eq_card, Fintype.card_fin,
      volume_minkowskiBox hd0 (by positivity) hε_pos.le]
    have h2pow : (2 : ENNReal) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by positivity)]
    rw [h2pow, ← ENNReal.ofReal_mul (ZLattice.covolume_pos ΓU volume).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2ε : (2 * ε) ^ (d - 1) = ((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T := by
      rw [show 2 * ε =
        (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) by
          simp only [ε]; ring]
      exact pow_one_div_sub_one (by positivity) hd
    rw [show 2 * ((1 / 2 : ℝ) * Real.log T) * (2 * ε) ^ (d - 1) =
        (2 : ℝ) ^ d * (U.index : ℝ) * V by
      rw [h2ε, show 2 * ((1 / 2 : ℝ) * Real.log T) = Real.log T by ring]
      exact mul_div_cancel₀ _ hlogT_pos.ne']
    calc ZLattice.covolume ΓU * (2 : ℝ) ^ d
        ≤ ((U.index : ℝ) * V) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (covolume_gammaSublattice_le hd0 hdim U) (by positivity)
      _ = (2 : ℝ) ^ d * (U.index : ℝ) * V := by ring
  obtain ⟨x, hx_nz, hx_box⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund
      (fun _ hy ↦ minkowskiBox_neg_mem hy) (convex_minkowskiBox d _ _)
      (isCompact_minkowskiBox d _ _) hbox_vol
  let y : Fin d → ℝ := if x.1 (gammaIndexEquiv hd0 hdim (Sum.inl ())) < 0 then -x.1 else x.1
  have hy_mem : y ∈ ΓU := by dsimp [y]; split_ifs; exacts [ΓU.neg_mem x.2, x.2]
  have hy_nz : y ≠ 0 := by
    dsimp [y]; split_ifs
    · exact fun h ↦ hx_nz (Subtype.ext (neg_eq_zero.mp h))
    · exact Subtype.coe_ne_coe.mpr hx_nz
  have hy_box : y ∈ minkowskiBox d ((1 / 2 : ℝ) * Real.log T) ε := by
    dsimp [y]; split_ifs; exacts [minkowskiBox_neg_mem hx_box, hx_box]
  have hy0_nonneg : 0 ≤ y (gammaIndexEquiv hd0 hdim (Sum.inl ())) := by
    dsimp [y]; split_ifs with hlt
    · simpa using hlt.le
    · exact not_lt.mp hlt
  obtain ⟨v, hv, hv0, hv_lam, hvθ⟩ := (mem_gammaSublattice hd0 hdim).mp hy_mem
  have hv_log_pos : 0 < Real.log ((v : K) : ℝ) := by
    refine lt_of_le_of_ne (hv0 ▸ hy0_nonneg) (fun h0 ↦ ?_)
    have hvpos : (0 : ℝ) < ((v : K) : ℝ) := mem_posMultiplierUnits.mp hv.1
    have hv1 : ((v : K) : ℝ) = 1 :=
      ((Real.log_eq_zero.mp h0.symm).resolve_left hvpos.ne').resolve_right (fun hm ↦ by linarith)
    have hv_eq_one : v = 1 :=
      multiplierRing_unit_coe_injective Λ
        (Subtype.ext (by simpa [multiplierRing_unit_coe_one] using hv1))
    subst hv_eq_one
    apply hy_nz; ext i
    obtain ⟨s, rfl⟩ := (gammaIndexEquiv hd0 hdim).surjective i
    rcases s with ⟨⟩ | (k | j)
    · rw [hv0]; simp
    · rw [hv_lam k]; simp
    · have hne0 : (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j))).val ≠ 0 := by
        rw [gammaIndexEquiv_inr_inr_val]
        have := one_le_rank_places hd0 hdim
        omega
      have hbox_j := hy_box (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)))
      simp only [hne0, ↓reduceIte] at hbox_j
      exact angle_eq_zero_of_exp_eq_one (hbox_j.trans_lt hε_lt_two_pi)
        (by simpa [multiplierRing_unit_coe_one] using hvθ j)
  have hv_gt_one : (1 : ℝ) < ((v : K) : ℝ) :=
    (Real.log_pos_iff (mem_posMultiplierUnits.mp hv.1).le).mp hv_log_pos
  have hv_log_le : Real.log ((v : K) : ℝ) ≤ (1 / 2 : ℝ) * Real.log T := by
    have h0_box := hy_box (gammaIndexEquiv hd0 hdim (Sum.inl ()))
    rw [gammaIndexEquiv_inl] at h0_box
    simp only [↓reduceIte] at h0_box
    rw [← gammaIndexEquiv_inl hd0 hdim (), hv0, abs_of_pos hv_log_pos] at h0_box
    exact h0_box
  let u : (multiplierRing Λ)ˣ := v ^ 2
  have hu_coe : ((u : K) : ℝ) = ((v : K) : ℝ) ^ 2 := by
    have hu2 : (u : K) = (v : K) ^ (2 : ℤ) := by simp [u]
    rw [hu2, zpow_two, IntermediateField.coe_mul, sq]
  have hu_gt_one : (1 : ℝ) < ((u : K) : ℝ) := by rw [hu_coe]; nlinarith [hv_gt_one]
  have hu_pos : (0 : ℝ) < ((u : K) : ℝ) := zero_lt_one.trans hu_gt_one
  have hu_le_T : ((u : K) : ℝ) ≤ T := by
    rw [← Real.log_le_log_iff hu_pos hT, hu_coe, Real.log_pow, Nat.cast_ofNat]; linarith
  have hlam_v : ∀ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
      |lambdaCoord hdim v m| ≤ (d : ℝ) * ε :=
    abs_lambdaCoord_le_of_forall hd0 hdim v hε_pos.le (fun m ↦ by
      have hne0 : (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inl m))).val ≠ 0 := by simp
      have hm := hy_box (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inl m)))
      simp only [hne0, ↓reduceIte, hv_lam m] at hm
      exact hm)
  have hlam_u : ∀ m : Fin ((nrRealPlaces K - 1) + nrComplexPlaces K),
      |lambdaCoord hdim u m| ≤ 2 * (d : ℝ) * ε := fun m ↦ by
    have hu_zpow : u = v ^ (2 : ℤ) := rfl
    rw [hu_zpow, lambdaCoord_zpow, Int.cast_ofNat, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [hlam_v m]
  refine ⟨u, U.pow_mem hv.2 2, hu_gt_one, hu_le_T, fun k ↦ ?_⟩
  have h4dε : 4 * (d : ℝ) * ε ≤ 1 := by
    calc 4 * (d : ℝ) * ε ≤ 4 * (d : ℝ) * (1 / (4 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hε_bound (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have h12dε : 12 * (d : ℝ) * ε =
      c₂ * ((U.index : ℝ) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    have hsplit_rpow : (((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T) ^
          ((1 : ℝ) / ((d : ℝ) - 1)) =
        ((2 : ℝ) ^ d * V) ^ ((1 : ℝ) / ((d : ℝ) - 1)) *
          ((U.index : ℝ) / Real.log T) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
      rw [show ((2 : ℝ) ^ d * (U.index : ℝ) * V) / Real.log T =
          ((2 : ℝ) ^ d * V) * ((U.index : ℝ) / Real.log T) by ring]
      exact Real.mul_rpow (by positivity) (by positivity)
    simp only [ε, c₂]; rw [hsplit_rpow]; ring
  obtain ⟨s, rfl⟩ := (sigmaTailEquiv hdim).surjective k
  rcases s with m | (j | j)
  · rw [sigmaTailEquiv_inl]
    exact norm_rpow_mul_realIdx_sub_one_le hdim m hε_pos hu_pos
      (hlam_u (Fin.castAdd (nrComplexPlaces K) m)) h4dε h12dε
  · rw [sigmaTailEquiv_inr_inl]
    have hne0 : (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j))).val ≠ 0 := by
      rw [gammaIndexEquiv_inr_inr_val]
      have := one_le_rank_places hd0 hdim
      omega
    have hbox_j := hy_box (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)))
    simp only [hne0, ↓reduceIte] at hbox_j
    exact norm_rpow_mul_complexPos_sub_one_le hd0 hdim hu_pos hbox_j (hvθ j)
      (hlam_u (Fin.natAdd (nrRealPlaces K - 1) j)) h4dε h12dε
  · rw [sigmaTailEquiv_inr_inr, sigmaConj_conj, ComplexEmbedding.conjugate_coe_eq]
    have hconj : ‖((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
          starRingEnd ℂ (sigmaConj hdim (complexPosIdx hdim j) (u : K)) - 1‖ =
        ‖((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) *
          sigmaConj hdim (complexPosIdx hdim j) (u : K) - 1‖ := by
      rw [← Complex.norm_conj]; congr 1; simp
    rw [hconj]
    have hne0 : (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j))).val ≠ 0 := by
      rw [gammaIndexEquiv_inr_inr_val]
      have := one_le_rank_places hd0 hdim
      omega
    have hbox_j := hy_box (gammaIndexEquiv hd0 hdim (Sum.inr (Sum.inr j)))
    simp only [hne0, ↓reduceIte] at hbox_j
    exact norm_rpow_mul_complexPos_sub_one_le hd0 hdim hu_pos hbox_j (hvθ j)
      (hlam_u (Fin.natAdd (nrRealPlaces K - 1) j)) h4dε h12dε

/-- **Lemma (`lem.Balance`)**: for `d ≥ 2`, there exist `T₁ ≥ 2` and `C > 0` depending only on `Λ`
such that for every `T ≥ T₁`, there is a unit `u ∈ Z_Λˣ` with `1 < u ≤ T` and
`‖u^{1/d} σ_k(u) - 1‖ ≤ C (log T)^{-1/(d - 1)}` for all `1 ≤ k ≤ d`. -/
theorem exists_balanced_unit {d : ℕ} (hd : 2 ≤ d) {K : IntermediateField ℚ ℝ} [NumberField K]
    (hdim : Module.finrank ℚ K = d + 1) (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    ∃ T₁ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∀ T ≥ T₁,
      ∃ u : (multiplierRing Λ)ˣ, (1 : ℝ) < (u : K) ∧ (u : K) ≤ T ∧
        ∀ k : Fin d,
          ‖((((u : K) : ℝ) ^ ((1 : ℝ) / d) : ℝ) : ℂ) * sigmaConj hdim k (u : K) - 1‖ ≤
            C * (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hsub⟩ := exists_balanced_unit_subgroup hd hdim Λ
  refine ⟨max 2 (Real.exp c₁), le_max_left _ _, c₂, hc₂, fun T hT ↦ ?_⟩
  have hT2 : (2 : ℝ) ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hTexp : Real.exp c₁ ≤ T := (le_max_right _ _).trans hT
  have hTlog : c₁ * ((⊤ : Subgroup (multiplierRing Λ)ˣ).index : ℝ) ≤ Real.log T := by
    rw [Subgroup.index_top, Nat.cast_one, mul_one]
    exact (Real.le_log_iff_exp_le hTpos).mpr hTexp
  obtain ⟨u, -, hu1, huT, hu_est⟩ := hsub (⊤ : Subgroup (multiplierRing Λ)ˣ) hTpos hTlog
  refine ⟨u, hu1, huT, fun k ↦ ?_⟩
  have hk := hu_est k
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hc₁ (by
    rw [Subgroup.index_top, Nat.cast_one, mul_one] at hTlog
    exact hTlog)
  have hrpow : (((⊤ : Subgroup (multiplierRing Λ)ˣ).index : ℝ) / Real.log T) ^
        ((1 : ℝ) / ((d : ℝ) - 1)) =
      (Real.log T) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
    rw [Subgroup.index_top, Nat.cast_one, one_div, Real.inv_rpow hlogT_pos.le,
      ← Real.rpow_neg hlogT_pos.le, neg_div]
  rwa [hrpow] at hk

end MinkowskiBox

end Papers.arxiv_2609_29469
