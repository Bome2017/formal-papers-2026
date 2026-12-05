module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinghuai Wang, "On the Two-Weight Problem
   for One-Sided Maximal Operators in Higher Dimensions", arXiv:2609.08975,
   https://arxiv.org/abs/2609.08975. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08975/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Continuous
public import PaperLib.Analysis.HarmonicAnalysis.OneSidedMaximal.Cylindrical
public import Papers.arxiv_2609_08975.ContinuousBlock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_08975.FiniteHardy
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Global Three-Dimensional Counterexample, Higher-Dimensional Extension, and Main Theorem

Formalization of the global three-dimensional two-weight counterexample `(w_3, v_3)` on
`EuclideanSpace ℝ (Fin 3)` (`\eqref{eq:continuous-separation}`), the cylindrical tensor extension
to arbitrary dimension `d ≥ 3`, and the main theorem from Sections 1 and 4 of `arXiv:2609.08975`
(`One-side-FF.tex`, lines 184–197 and 1219–1473).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_08975

section GlobalCounterexample3D

/-- Dyadic block scale sequence `N_k = 2 ^ (k + 3)` for the global 3D construction. -/
def contSeqN (k : ℕ) : ℕ := 2 ^ (k + 3)

/-- Definitional unfolding of `contSeqN`. -/
theorem contSeqN_def (k : ℕ) : contSeqN k = 2 ^ (k + 3) := by rfl

/-- Lower bound `8 ≤ contSeqN k` for all `k`. -/
theorem eight_le_contSeqN (k : ℕ) : 8 ≤ contSeqN k := by
  rw [contSeqN_def, pow_add]
  exact Nat.le_mul_of_pos_left 8 (Nat.pow_pos (by decide))

/-- Positivity `1 ≤ contSeqN k` for all `k`. -/
theorem one_le_contSeqN (k : ℕ) : 1 ≤ contSeqN k :=
  le_trans (by decide) (eight_le_contSeqN k)

/-- Normalization factor `α_k = min(1, (8 * (10 / ρ_{N_k}) ^ 2)⁻¹)` ensuring
`α_k * \widetilde W_{N_k} ≤ 1`. -/
noncomputable def contBlockAlpha (k : ℕ) : ℝ :=
  min 1 ((8 * (10 / blockScale (contSeqN k)) ^ 2)⁻¹)

/-- Definitional unfolding of `contBlockAlpha`. -/
theorem contBlockAlpha_def (k : ℕ) :
    contBlockAlpha k = min 1 ((8 * (10 / blockScale (contSeqN k)) ^ 2)⁻¹) := by rfl

/-- Strict positivity of `contBlockAlpha k`. -/
theorem contBlockAlpha_pos (k : ℕ) : 0 < contBlockAlpha k := by
  have hρ := blockScale_pos (one_le_contSeqN k)
  rw [contBlockAlpha_def]
  exact lt_min zero_lt_one (by positivity)

/-- Upper bound `contBlockAlpha k ≤ 1`. -/
theorem contBlockAlpha_le_one (k : ℕ) : contBlockAlpha k ≤ 1 := min_le_left _ _

/-- Conjugate normalization factor `β_k = α_k ^ (-1 / (p - 1))`. -/
noncomputable def contBlockBeta (p : ℝ) (k : ℕ) : ℝ :=
  (contBlockAlpha k) ^ (-(1 / (p - 1)))

/-- Definitional unfolding of `contBlockBeta`. -/
theorem contBlockBeta_def (p : ℝ) (k : ℕ) :
    contBlockBeta p k = (contBlockAlpha k) ^ (-(1 / (p - 1))) := by rfl

/-- Strict positivity of `contBlockBeta p k`. -/
theorem contBlockBeta_pos (p : ℝ) (k : ℕ) : 0 < contBlockBeta p k :=
  Real.rpow_pos_of_pos (contBlockAlpha_pos k) _

/-- Horizontal translation center `c_k = (R * k, -R * k, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def contCenter (R : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![R * (k : ℝ), -(R * (k : ℝ)), 0]

/-- Definitional unfolding of `contCenter`. -/
theorem contCenter_def (R : ℝ) (k : ℕ) :
    contCenter R k = WithLp.toLp 2 ![R * (k : ℝ), -(R * (k : ℝ)), 0] := by rfl

@[simp, grind =] theorem contCenter_apply_zero (R : ℝ) (k : ℕ) :
    contCenter R k 0 = R * (k : ℝ) := by rfl

@[simp, grind =] theorem contCenter_apply_one (R : ℝ) (k : ℕ) :
    contCenter R k 1 = -(R * (k : ℝ)) := by rfl

@[simp, grind =] theorem contCenter_apply_two (R : ℝ) (k : ℕ) :
    contCenter R k 2 = 0 := by rfl

/-- Translated and normalized lower block `ω_3^k(x) = α_k \widetilde W_{N_k}(x - c_k)`. -/
noncomputable def contTransOmega (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  contBlockAlpha k * blockWeightW (contSeqN k) (x - contCenter R k)

/-- Definitional unfolding of `contTransOmega`. -/
theorem contTransOmega_def (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    contTransOmega R k x = contBlockAlpha k * blockWeightW (contSeqN k) (x - contCenter R k) := by
  rfl

/-- Translated and normalized upper block `τ_3^k(x) = β_k \widetilde Σ_{N_k}(x - c_k)`. -/
noncomputable def contTransTau (p R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  contBlockBeta p k * blockWeightSigma p (contSeqN k) (x - contCenter R k)

/-- Definitional unfolding of `contTransTau`. -/
theorem contTransTau_def (p R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    contTransTau p R k x =
      contBlockBeta p k * blockWeightSigma p (contSeqN k) (x - contCenter R k) := by rfl

/-- Borel measurability of `contTransOmega R k`. -/
@[fun_prop] theorem measurable_contTransOmega (R : ℝ) (k : ℕ) :
    Measurable (contTransOmega R k) :=
  ((measurable_blockWeightW (contSeqN k)).comp (measurable_id.sub measurable_const)).const_mul _

/-- Borel measurability of `contTransTau p R k`. -/
@[fun_prop] theorem measurable_contTransTau (p R : ℝ) (k : ℕ) :
    Measurable (contTransTau p R k) :=
  ((measurable_blockWeightSigma p (contSeqN k)).comp
    (measurable_id.sub measurable_const)).const_mul _

/-- Nonnegativity of `contTransOmega R k x`. -/
theorem contTransOmega_nonneg (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ contTransOmega R k x :=
  mul_nonneg (contBlockAlpha_pos k).le (blockWeightW_nonneg (contSeqN k) _)

/-- Uniform upper bound `contTransOmega R k x ≤ 1`. -/
theorem contTransOmega_le_one (R : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    contTransOmega R k x ≤ 1 := by
  have hρ := blockScale_pos (one_le_contSeqN k)
  have hM_pos : 0 < 8 * (10 / blockScale (contSeqN k)) ^ 2 := by positivity
  rw [contTransOmega_def]
  calc contBlockAlpha k * blockWeightW (contSeqN k) (x - contCenter R k)
      ≤ ((8 * (10 / blockScale (contSeqN k)) ^ 2)⁻¹) *
          (8 * (10 / blockScale (contSeqN k)) ^ 2) :=
        mul_le_mul (min_le_right _ _) (blockWeightW_le (contSeqN k) _)
          (blockWeightW_nonneg (contSeqN k) _) (by positivity)
    _ = 1 := inv_mul_cancel₀ hM_pos.ne'

/-- Nonnegativity of `contTransTau p R k x` for `1 < p`. -/
theorem contTransTau_nonneg {p : ℝ} (hp : 1 < p) (R : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ contTransTau p R k x :=
  mul_nonneg (contBlockBeta_pos p k).le (blockWeightSigma_nonneg hp (contSeqN k) _)

private lemma contTransOmega_pos_coords {R : ℝ} {k : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < contTransOmega R k x) :
    R * (k : ℝ) ≤ x 0 ∧ x 0 ≤ R * (k : ℝ) + 1 / 8 ∧
      -(R * (k : ℝ)) ≤ x 1 ∧ x 1 ≤ -(R * (k : ℝ)) + 1 / 8 := by
  have hW_ne : blockWeightW (contSeqN k) (x - contCenter R k) ≠ 0 := fun h0 ↦ by
    rw [contTransOmega_def, h0, mul_zero] at hx; exact lt_irrefl 0 hx
  have hsupp := support_blockWeightW_subset (contSeqN k) (Function.mem_support.2 hW_ne)
  rw [blockSupportNeg_def] at hsupp
  simp only [Set.mem_ofPred_eq, PiLp.sub_apply, contCenter_apply_zero, contCenter_apply_one,
    Set.mem_Icc] at hsupp
  exact ⟨by linarith [hsupp.1.1], by linarith [hsupp.1.2],
    by linarith [hsupp.2.1.1], by linarith [hsupp.2.1.2]⟩

private lemma contTransTau_pos_coords {p R : ℝ} (_hp : 1 < p) {k : ℕ}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : 0 < contTransTau p R k y) :
    R * (k : ℝ) ≤ y 0 ∧ y 0 ≤ R * (k : ℝ) + 1 / 8 ∧
      -(R * (k : ℝ)) ≤ y 1 ∧ y 1 ≤ -(R * (k : ℝ)) + 1 / 8 := by
  have hS_ne : blockWeightSigma p (contSeqN k) (y - contCenter R k) ≠ 0 := fun h0 ↦ by
    rw [contTransTau_def, h0, mul_zero] at hy; exact lt_irrefl 0 hy
  have hsupp := support_blockWeightSigma_subset p (contSeqN k) (Function.mem_support.2 hS_ne)
  rw [blockSupportPos_def] at hsupp
  simp only [Set.mem_ofPred_eq, PiLp.sub_apply, contCenter_apply_zero, contCenter_apply_one,
    Set.mem_Icc] at hsupp
  exact ⟨by linarith [hsupp.1.1], by linarith [hsupp.1.2],
    by linarith [hsupp.2.1.1], by linarith [hsupp.2.1.2]⟩

/-- Continuous block separation (`\eqref{eq:continuous-separation}`): for `1 < p` and `1 / 8 < R`,
if `x ∈ supp ω_3^i`, `y ∈ supp τ_3^j`, and `x ⪯ y` coordinatewise, then `i = j`. -/
theorem continuous_block_separation {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R) {i j : ℕ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : 0 < contTransOmega R i x)
    (hy : 0 < contTransTau p R j y) (hxy : ∀ m : Fin 3, x m ≤ y m) : i = j := by
  have hx' := contTransOmega_pos_coords hx
  have hy' := contTransTau_pos_coords hp hy
  have hx0 := hxy 0
  have hx1 := hxy 1
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_cast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    nlinarith [hx'.2.2.1, hy'.2.2.2]
  · rfl
  · have hji_cast : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    nlinarith [hx'.1, hy'.2.1]

private lemma contTransOmega_unique_index {R : ℝ} (hR : 1 / 8 < R) {i j : ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} (hi : 0 < contTransOmega R i x)
    (hj : 0 < contTransOmega R j x) : i = j := by
  have hi' := contTransOmega_pos_coords hi
  have hj' := contTransOmega_pos_coords hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    nlinarith [hi'.2.1, hj'.1]
  · rfl
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    nlinarith [hj'.2.1, hi'.1]

private lemma contTransTau_unique_index {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R) {i j : ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} (hi : 0 < contTransTau p R i x)
    (hj : 0 < contTransTau p R j x) : i = j := by
  have hi' := contTransTau_pos_coords hp hi
  have hj' := contTransTau_pos_coords hp hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    nlinarith [hi'.2.1, hj'.1]
  · rfl
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    nlinarith [hj'.2.1, hi'.1]

/-- Global 3D lower weight `w_3(x) = ∑_{k=0}^∞ ω_3^k(x)`. -/
noncomputable def contGlobalW3 (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' k : ℕ, contTransOmega R k x

/-- Definitional unfolding of `contGlobalW3`. -/
theorem contGlobalW3_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    contGlobalW3 R x = ∑' k : ℕ, contTransOmega R k x := by rfl

/-- Global 3D dual weight `σ_3(x) = 1 + ∑_{k=0}^∞ τ_3^k(x)`. -/
noncomputable def contGlobalSigma3 (p R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + ∑' k : ℕ, contTransTau p R k x

/-- Definitional unfolding of `contGlobalSigma3`. -/
theorem contGlobalSigma3_def (p R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    contGlobalSigma3 p R x = 1 + ∑' k : ℕ, contTransTau p R k x := by rfl

/-- Global 3D upper weight `v_3(x) = σ_3(x) ^ (1 - p)`. -/
noncomputable def contGlobalV3 (p R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (contGlobalSigma3 p R x) ^ (1 - p)

/-- Definitional unfolding of `contGlobalV3`. -/
theorem contGlobalV3_def (p R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    contGlobalV3 p R x = (contGlobalSigma3 p R x) ^ (1 - p) := by rfl

private lemma summable_contTransOmega {R : ℝ} (hR : 1 / 8 < R)
    (x : EuclideanSpace ℝ (Fin 3)) : Summable (fun k ↦ contTransOmega R k x) := by
  by_cases hex : ∃ k, 0 < contTransOmega R k x
  · obtain ⟨k₀, hk₀⟩ := hex
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    by_contra hne
    exact hk (contTransOmega_unique_index hR
      (lt_of_le_of_ne (contTransOmega_nonneg R k x) (Ne.symm hne)) hk₀)
  · push Not at hex
    refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦
      le_antisymm (hex k) (contTransOmega_nonneg R k x)

private lemma summable_contTransTau {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R)
    (x : EuclideanSpace ℝ (Fin 3)) : Summable (fun k ↦ contTransTau p R k x) := by
  by_cases hex : ∃ k, 0 < contTransTau p R k x
  · obtain ⟨k₀, hk₀⟩ := hex
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    by_contra hne
    exact hk (contTransTau_unique_index hp hR
      (lt_of_le_of_ne (contTransTau_nonneg hp R k x) (Ne.symm hne)) hk₀)
  · push Not at hex
    refine summable_of_ne_finset_zero (s := ∅) fun k _ ↦
      le_antisymm (hex k) (contTransTau_nonneg hp R k x)

/-- Nonnegativity `0 ≤ contGlobalW3 R x`. -/
theorem contGlobalW3_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ contGlobalW3 R x :=
  tsum_nonneg fun k ↦ contTransOmega_nonneg R k x

/-- Single-block dominance `contTransOmega R k x ≤ contGlobalW3 R x` for `1 / 8 < R`. -/
theorem contTransOmega_le_contGlobalW3 {R : ℝ} (hR : 1 / 8 < R) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : contTransOmega R k x ≤ contGlobalW3 R x :=
  (summable_contTransOmega hR x).le_tsum k (fun m _ ↦ contTransOmega_nonneg R m x)

/-- Uniform upper bound `contGlobalW3 R x ≤ 1` for `1 / 8 < R`. -/
theorem contGlobalW3_le_one {R : ℝ} (hR : 1 / 8 < R) (x : EuclideanSpace ℝ (Fin 3)) :
    contGlobalW3 R x ≤ 1 := by
  by_cases hex : ∃ k, 0 < contTransOmega R k x
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [contGlobalW3_def, tsum_eq_single k₀]
    · exact contTransOmega_le_one R k₀ x
    · intro k hk; by_contra hne
      exact hk (contTransOmega_unique_index hR
        (lt_of_le_of_ne (contTransOmega_nonneg R k x) (Ne.symm hne)) hk₀)
  · push Not at hex
    rw [contGlobalW3_def,
      tsum_eq_single 0 fun k _ ↦ le_antisymm (hex k) (contTransOmega_nonneg R k x)]
    linarith [hex 0]

/-- Lower bound `1 ≤ contGlobalSigma3 p R x` for `1 < p`. -/
theorem one_le_contGlobalSigma3 {p : ℝ} (hp : 1 < p) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ contGlobalSigma3 p R x := by
  rw [contGlobalSigma3_def]
  have hnn : 0 ≤ ∑' k : ℕ, contTransTau p R k x :=
    tsum_nonneg fun k ↦ contTransTau_nonneg hp R k x
  linarith

/-- Single-block dominance `contTransTau p R k x ≤ contGlobalSigma3 p R x` for `1 < p`,
`1 / 8 < R`. -/
theorem contTransTau_le_contGlobalSigma3 {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) : contTransTau p R k x ≤ contGlobalSigma3 p R x := by
  rw [contGlobalSigma3_def]
  linarith [(summable_contTransTau hp hR x).le_tsum k (fun m _ ↦ contTransTau_nonneg hp R m x)]

/-- Strict positivity `0 < contGlobalV3 p R x` for `1 < p`. -/
theorem contGlobalV3_pos {p : ℝ} (hp : 1 < p) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < contGlobalV3 p R x :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_contGlobalSigma3 hp R x)) _

/-- Uniform upper bound `contGlobalV3 p R x ≤ 1` for `1 < p`. -/
theorem contGlobalV3_le_one {p : ℝ} (hp : 1 < p) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    contGlobalV3 p R x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_contGlobalSigma3 hp R x) (by linarith)

/-- Borel measurability of `contGlobalW3 R`. -/
@[fun_prop] theorem measurable_contGlobalW3 (R : ℝ) : Measurable (contGlobalW3 R) :=
  Measurable.tsum fun k ↦ measurable_contTransOmega R k

/-- Borel measurability of `contGlobalSigma3 p R`. -/
@[fun_prop] theorem measurable_contGlobalSigma3 (p R : ℝ) : Measurable (contGlobalSigma3 p R) :=
  measurable_const.add (Measurable.tsum fun k ↦ measurable_contTransTau p R k)

/-- Borel measurability of `contGlobalV3 p R`. -/
@[fun_prop] theorem measurable_contGlobalV3 (p R : ℝ) : Measurable (contGlobalV3 p R) :=
  (measurable_contGlobalSigma3 p R).pow_const _

/-- Local integrability of `contGlobalW3 R` on `EuclideanSpace ℝ (Fin 3)` for `1 / 8 < R`. -/
theorem locallyIntegrable_contGlobalW3 {R : ℝ} (hR : 1 / 8 < R) :
    LocallyIntegrable (contGlobalW3 R) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  exact (integrableOn_const (hs := hK.measure_lt_top.ne) (C := (1 : ℝ))).mono'
    (measurable_contGlobalW3 R).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (contGlobalW3_nonneg R x)]; exact contGlobalW3_le_one hR x)

/-- Local integrability of `contGlobalV3 p R` on `EuclideanSpace ℝ (Fin 3)` for `1 < p`. -/
theorem locallyIntegrable_contGlobalV3 {p : ℝ} (hp : 1 < p) (R : ℝ) :
    LocallyIntegrable (contGlobalV3 p R) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  exact (integrableOn_const (hs := hK.measure_lt_top.ne) (C := (1 : ℝ))).mono'
    (measurable_contGlobalV3 p R).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (contGlobalV3_pos hp R x).le]; exact contGlobalV3_le_one hp R x)

private lemma exists_mem_pos_of_setLIntegral_pos' {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : 0 < ∫⁻ x in S, ENNReal.ofReal (f x) ∂volume) : ∃ x ∈ S, 0 < f x := by
  by_contra hnot; push Not at hnot
  have hzero : ∫⁻ x in S, ENNReal.ofReal (f x) ∂volume = 0 := by
    rw [setLIntegral_congr_fun hS (fun x hx ↦ ENNReal.ofReal_of_nonpos (hnot x hx)),
      lintegral_zero]
  exact absurd hzero hf.ne'

private lemma setLIntegral_trans_cubeNeg (R : ℝ) (k : ℕ) (a : EuclideanSpace ℝ (Fin 3))
    (h : ℝ) :
    ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contTransOmega R k x) ∂volume =
      ∫⁻ z in oneSidedCubeNeg (a - contCenter R k) h,
        ENNReal.ofReal (contBlockAlpha k * blockWeightW (contSeqN k) z) ∂volume := by
  let c := contCenter R k
  have hmp : MeasurePreserving (· + c) volume volume := measurePreserving_add_right volume c
  have hpre : (· + c) ⁻¹' oneSidedCubeNeg a h = oneSidedCubeNeg (a - c) h := by
    ext z; simp only [mem_preimage, mem_oneSidedCubeNeg, PiLp.add_apply, PiLp.sub_apply, mem_Icc]
    exact forall_congr' fun j ↦ ⟨fun hj ↦ ⟨by linarith [hj.1], by linarith [hj.2]⟩,
      fun hj ↦ ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
  rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight c).measurableEmbedding
    (fun x ↦ ENNReal.ofReal (contTransOmega R k x)) _, hpre]
  exact setLIntegral_congr_fun (measurableSet_oneSidedCubeNeg (a - c) h) fun z _ ↦ by
    dsimp [c]; simp only [contTransOmega_def, add_sub_cancel_right]

private lemma setLIntegral_trans_cubePos (p R : ℝ) (k : ℕ) (a : EuclideanSpace ℝ (Fin 3))
    (h : ℝ) :
    ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contTransTau p R k y) ∂volume =
      ∫⁻ z in oneSidedCubePos (a - contCenter R k) h,
        ENNReal.ofReal (contBlockBeta p k * blockWeightSigma p (contSeqN k) z) ∂volume := by
  let c := contCenter R k
  have hmp : MeasurePreserving (· + c) volume volume := measurePreserving_add_right volume c
  have hpre : (· + c) ⁻¹' oneSidedCubePos a h = oneSidedCubePos (a - c) h := by
    ext z; simp only [mem_preimage, mem_oneSidedCubePos, PiLp.add_apply, PiLp.sub_apply, mem_Icc]
    exact forall_congr' fun j ↦ ⟨fun hj ↦ ⟨by linarith [hj.1], by linarith [hj.2]⟩,
      fun hj ↦ ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
  rw [← hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight c).measurableEmbedding
    (fun y ↦ ENNReal.ofReal (contTransTau p R k y)) _, hpre]
  exact setLIntegral_congr_fun (measurableSet_oneSidedCubePos (a - c) h) fun z _ ↦ by
    dsimp [c]; simp only [contTransTau_def, add_sub_cancel_right]

private lemma ennreal_rpow_add_le_two_rpow_mul {a b : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have hmax : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow hmax hr
    _ = 2 ^ r * max a b ^ r := ENNReal.mul_rpow_of_nonneg 2 (max a b) hr
    _ ≤ 2 ^ r * (a ^ r + b ^ r) := by
        gcongr
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_self
        · rw [max_eq_left hba]; exact le_self_add

private lemma contGlobal3_cube_Ap {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R)
    (a : EuclideanSpace ℝ (Fin 3)) {h : ℝ} (hh : 0 < h) :
    (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contGlobalW3 R x) ∂volume) *
      (∫⁻ y in oneSidedCubePos a h,
        oneSidedDualWeight p (ENNReal.ofReal ∘ contGlobalV3 p R) y ∂volume) ^ (p - 1) ≤
      ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hdual_eq : (fun y ↦ oneSidedDualWeight p (ENNReal.ofReal ∘ contGlobalV3 p R) y) =
      fun y ↦ ENNReal.ofReal (contGlobalSigma3 p R y) := by
    ext y; simp only [oneSidedDualWeight_def, Function.comp_apply, contGlobalV3_def]
    have hsig_pos := lt_of_lt_of_le zero_lt_one (one_le_contGlobalSigma3 hp R y)
    have hexp : (1 - p) * -(1 / (p - 1)) = 1 := by
      have hp1_ne : p - 1 ≠ 0 := hp1.ne'; field_simp; ring
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsig_pos _),
      ← Real.rpow_mul hsig_pos.le, hexp, Real.rpow_one]
  rw [hdual_eq]
  have hW_le_vol : ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contGlobalW3 R x) ∂volume ≤
      ENNReal.ofReal h ^ 3 :=
    (setLIntegral_mono' (measurableSet_oneSidedCubeNeg a h) fun x _ ↦
      ENNReal.ofReal_le_ofReal (contGlobalW3_le_one hR x)).trans_eq
      (by rw [ENNReal.ofReal_one, setLIntegral_one, volume_oneSidedCubeNeg a hh.le])
  have hr3_pow : ENNReal.ofReal h ^ 3 * (ENNReal.ofReal h ^ 3) ^ (p - 1) =
      ENNReal.ofReal h ^ (3 * p) := by
    have hr0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh).ne'
    rw [← ENNReal.rpow_natCast (ENNReal.ofReal h) 3, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ hr0 ENNReal.ofReal_ne_top]
    congr 1; norm_num; ring
  have hconst_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) hp0.le) (Real.one_le_rpow (by norm_num) (by positivity)))
  by_cases hneg : ∃ i : ℕ, 0 < ∫⁻ x in oneSidedCubeNeg a h,
      ENNReal.ofReal (contTransOmega R i x) ∂volume
  · by_cases hpos : ∃ j : ℕ, 0 < ∫⁻ y in oneSidedCubePos a h,
        ENNReal.ofReal (contTransTau p R j y) ∂volume
    · obtain ⟨i₀, hi₀⟩ := hneg; obtain ⟨j₀, hj₀⟩ := hpos
      obtain ⟨x₀, hx₀Q, hx₀⟩ :=
        exists_mem_pos_of_setLIntegral_pos' (measurableSet_oneSidedCubeNeg a h) hi₀
      obtain ⟨y₀, hy₀Q, hy₀⟩ :=
        exists_mem_pos_of_setLIntegral_pos' (measurableSet_oneSidedCubePos a h) hj₀
      have hij := continuous_block_separation hp hR hx₀ hy₀
        (mem_oneSidedCubeNeg_and_pos_coord_le hx₀Q hy₀Q)
      subst hij
      have hW_eq : ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contGlobalW3 R x) ∂volume =
          ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contTransOmega R i₀ x) ∂volume :=
        setLIntegral_congr_fun (measurableSet_oneSidedCubeNeg a h) fun x hx ↦ by
          congr 1; rw [contGlobalW3_def]; refine tsum_eq_single i₀ fun m hm ↦ ?_; by_contra hne
          exact hm (continuous_block_separation hp hR
            (lt_of_le_of_ne (contTransOmega_nonneg R m x) (Ne.symm hne)) hy₀
            (mem_oneSidedCubeNeg_and_pos_coord_le hx hy₀Q))
      have hS_eq : ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contGlobalSigma3 p R y) ∂volume =
          ENNReal.ofReal h ^ 3 +
            ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contTransTau p R i₀ y) ∂volume := by
        have hcongr : ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contGlobalSigma3 p R y) ∂volume =
            ∫⁻ y in oneSidedCubePos a h, (1 + ENNReal.ofReal (contTransTau p R i₀ y)) ∂volume :=
          setLIntegral_congr_fun (measurableSet_oneSidedCubePos a h) fun y hy ↦ by
            have hsum : contGlobalSigma3 p R y = 1 + contTransTau p R i₀ y := by
              rw [contGlobalSigma3_def]; congr 1
              refine tsum_eq_single i₀ fun m hm ↦ ?_; by_contra hne
              exact hm (continuous_block_separation hp hR hx₀
                (lt_of_le_of_ne (contTransTau_nonneg hp R m y) (Ne.symm hne))
                (mem_oneSidedCubeNeg_and_pos_coord_le hx₀Q hy)).symm
            rw [hsum, ENNReal.ofReal_add zero_le_one (contTransTau_nonneg hp R i₀ y),
              ENNReal.ofReal_one]
        rw [hcongr, lintegral_add_left' measurable_const.aemeasurable, setLIntegral_one,
          volume_oneSidedCubePos a hh.le]
      let Wb := ∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contTransOmega R i₀ x) ∂volume
      let Tb := ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contTransTau p R i₀ y) ∂volume
      have hAp_block : Wb * Tb ^ (p - 1) ≤
          ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
        dsimp [Wb, Tb]
        rw [setLIntegral_trans_cubeNeg R i₀ a h, setLIntegral_trans_cubePos p R i₀ a h]
        exact block_scaling_ap_bound hp (contBlockAlpha_pos i₀)
          (contSeqN i₀) (a - contCenter R i₀) hh
      have hterm1 : Wb * (ENNReal.ofReal h ^ 3) ^ (p - 1) ≤
          ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
        calc Wb * (ENNReal.ofReal h ^ 3) ^ (p - 1)
            ≤ ENNReal.ofReal h ^ 3 * (ENNReal.ofReal h ^ 3) ^ (p - 1) := by
              gcongr; dsimp [Wb]; rw [← hW_eq]; exact hW_le_vol
          _ = 1 * ENNReal.ofReal h ^ (3 * p) := by rw [hr3_pow, one_mul]
          _ ≤ ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
              gcongr; rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) (by positivity))
      have h2p : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ p) := by
        rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos,
          ← ENNReal.ofReal_mul two_pos.le]
        congr 1
        calc (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) := by
              rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (p - 1)) := (Real.rpow_add two_pos _ _).symm
          _ = (2 : ℝ) ^ p := by ring_nf
      rw [hW_eq, hS_eq]
      calc Wb * (ENNReal.ofReal h ^ 3 + Tb) ^ (p - 1)
          ≤ Wb * (2 ^ (p - 1) * ((ENNReal.ofReal h ^ 3) ^ (p - 1) + Tb ^ (p - 1))) := by
            gcongr; exact ennreal_rpow_add_le_two_rpow_mul hp1.le
        _ = 2 ^ (p - 1) * (Wb * (ENNReal.ofReal h ^ 3) ^ (p - 1) + Wb * Tb ^ (p - 1)) := by ring
        _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) +
              ENNReal.ofReal (2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p)) := by gcongr
        _ = (2 * (2 : ℝ≥0∞) ^ (p - 1)) * ENNReal.ofReal (2 ^ (3 * p)) *
              ENNReal.ofReal h ^ (3 * p) := by ring
        _ = ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by
            rw [h2p, ← ENNReal.ofReal_mul (by positivity)]
    · push Not at hpos
      have hS_eq : ∫⁻ y in oneSidedCubePos a h, ENNReal.ofReal (contGlobalSigma3 p R y) ∂volume =
          ENNReal.ofReal h ^ 3 := by
        have hzero_ae : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict (oneSidedCubePos a h)),
            ENNReal.ofReal (contTransTau p R k y) = 0 := fun k ↦
          (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (measurable_contTransTau p R k))).1 (le_antisymm (hpos k) zero_le)
        have hcongr : (fun y ↦ ENNReal.ofReal (contGlobalSigma3 p R y)) =ᵐ[
            volume.restrict (oneSidedCubePos a h)] fun _ ↦ 1 := by
          filter_upwards [ae_all_iff.2 hzero_ae] with y hy
          have hzero_real : ∀ k, contTransTau p R k y = 0 := fun k ↦
            le_antisymm (ENNReal.ofReal_eq_zero.1 (hy k)) (contTransTau_nonneg hp R k y)
          rw [contGlobalSigma3_def,
            tsum_eq_single 0 fun k _ ↦ hzero_real k, hzero_real 0, add_zero, ENNReal.ofReal_one]
        rw [lintegral_congr_ae hcongr, setLIntegral_one, volume_oneSidedCubePos a hh.le]
      rw [hS_eq]
      calc (∫⁻ x in oneSidedCubeNeg a h, ENNReal.ofReal (contGlobalW3 R x) ∂volume) *
              (ENNReal.ofReal h ^ 3) ^ (p - 1)
          ≤ ENNReal.ofReal h ^ 3 * (ENNReal.ofReal h ^ 3) ^ (p - 1) := by gcongr
        _ = 1 * ENNReal.ofReal h ^ (3 * p) := by rw [hr3_pow, one_mul]
        _ ≤ ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)) * ENNReal.ofReal h ^ (3 * p) := by gcongr
  · push Not at hneg
    have hzero_ae : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict (oneSidedCubeNeg a h)),
        ENNReal.ofReal (contTransOmega R k x) = 0 := fun k ↦
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (measurable_contTransOmega R k))).1 (le_antisymm (hneg k) zero_le)
    have hcongr : (fun x ↦ ENNReal.ofReal (contGlobalW3 R x)) =ᵐ[
        volume.restrict (oneSidedCubeNeg a h)] fun _ ↦ 0 := by
      filter_upwards [ae_all_iff.2 hzero_ae] with x hx
      have hzero_real : ∀ k, contTransOmega R k x = 0 := fun k ↦
        le_antisymm (ENNReal.ofReal_eq_zero.1 (hx k)) (contTransOmega_nonneg R k x)
      rw [contGlobalW3_def,
        tsum_eq_single 0 fun k _ ↦ hzero_real k, hzero_real 0, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hcongr, lintegral_zero, zero_mul]
    exact zero_le

/-- Finite two-weight Muckenhoupt characteristic `A_{p,3}^+(w_3, v_3) < ∞` for the global 3D
weight pair `(contGlobalW3 R, contGlobalV3 p R)` when `1 < p` and `1 / 8 < R`. -/
theorem contGlobal3_muckenhouptConst_lt_top {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R) :
    oneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ contGlobalW3 R)
      (ENNReal.ofReal ∘ contGlobalV3 p R) < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine lt_of_le_of_lt ((oneSidedMuckenhouptConst_le_iff 3 p _ _
    (ENNReal.ofReal (2 ^ p * 2 ^ (3 * p)))).2 ?_) ENNReal.ofReal_lt_top
  intro a h hh
  have hden_eq : ENNReal.ofReal h ^ (((3 : ℕ) : ℝ) * p) = ENNReal.ofReal h ^ (3 * p) := by
    rw [Nat.cast_ofNat]
  rw [hden_eq]
  refine ENNReal.div_le_of_le_mul ?_
  exact contGlobal3_cube_Ap hp hR a hh

/-- Unboundedness of the weak-type `(p, p)` operator norm `‖M_3^+‖_{L^p(v_3) → L^{p,∞}(w_3)} = ∞`
for the global 3D weight pair `(contGlobalW3 R, contGlobalV3 p R)` when `1 < p` and `1 / 8 < R`. -/
theorem contGlobal3_weakOpNorm_eq_top {p R : ℝ} (hp : 1 < p) (hR : 1 / 8 < R) :
    oneSidedMaximalWeakOpNorm 3 p (ENNReal.ofReal ∘ contGlobalW3 R)
      (ENNReal.ofReal ∘ contGlobalV3 p R) = ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqtop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  obtain ⟨c, hc, hbad⟩ := exists_continuous_block_scaled_bad_testFun hp
  rw [oneSidedMaximalWeakOpNorm_eq_top_iff]
  intro C
  have hlog2_ge : (1 / 3 : ℝ) ≤ Real.log 2 := by
    have h8 := one_le_log_of_eight_le (by norm_num : 8 ≤ 8)
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat] at h8
    linarith
  let M := ((C : ℝ) + 1) / c; have hM_pos : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * M ^ hardyConj p)
  let N := contSeqN k; have hN8 : 8 ≤ N := eight_le_contSeqN k
  have hlog_ge : M ^ hardyConj p < Real.log N := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ (k + 3) := by dsimp [N, contSeqN]; push_cast; rfl
    have hk3 : 3 * M ^ hardyConj p < ((k + 3 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 3)
      linarith
    rw [hN_eq, Real.log_pow]
    calc M ^ hardyConj p < ((k + 3 : ℕ) : ℝ) * (1 / 3 : ℝ) := by linarith
      _ ≤ ((k + 3 : ℕ) : ℝ) * Real.log 2 := by gcongr
  have hC_lt : (C : ℝ) < c * (Real.log N) ^ (1 / hardyConj p) := by
    have h1 : M < (Real.log N) ^ (1 / hardyConj p) := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM_pos.le _) hlog_ge (one_div_pos.2 hp')
      rwa [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp'.ne', Real.rpow_one] at hpow
    calc (C : ℝ) < (C : ℝ) + 1 := by linarith
      _ = c * M := by dsimp [M]; field_simp
      _ < c * (Real.log N) ^ (1 / hardyConj p) := mul_lt_mul_of_pos_left h1 hc
  let α := contBlockAlpha k; have hα : 0 < α := contBlockAlpha_pos k
  let β := α ^ (-(1 / (p - 1)))
  obtain ⟨F₀, _, _, _, _, hF₀_v⟩ := hbad N hN8 hα
  let ck := contCenter R k
  let fk : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ F₀ (x - ck)
  let vShift : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (contGlobalV3 p R (z + ck))
  have hvShift_meas : Measurable vShift :=
    ENNReal.measurable_ofReal.comp
      ((measurable_contGlobalV3 p R).comp (measurable_id.add measurable_const))
  have hvShift_pos : ∀ z, 0 < blockWeightSigma p N z → 0 < vShift z := fun z _ ↦
    ENNReal.ofReal_pos.2 (contGlobalV3_pos hp R _)
  have hvShift_le : ∀ z, 0 < blockWeightSigma p N z →
      vShift z ≤ ENNReal.ofReal ((β * blockWeightSigma p N z) ^ (1 - p)) := fun z hz ↦ by
    dsimp [vShift]
    refine ENNReal.ofReal_le_ofReal ?_
    have htau_eq : contTransTau p R k (z + ck) = β * blockWeightSigma p N z := by
      simp [contTransTau_def, ck, N, β, α, contBlockBeta_def]
    rw [contGlobalV3_def, ← htau_eq]
    exact Real.rpow_le_rpow_of_nonpos (htau_eq.symm ▸ mul_pos (Real.rpow_pos_of_pos hα _) hz)
      (contTransTau_le_contGlobalSigma3 hp hR k _) (by linarith)
  obtain ⟨hmem₀, hpos₀, hineq₀⟩ := hF₀_v vShift hvShift_meas hvShift_pos hvShift_le
  have hmp_sub : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ck)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R))
      (volume.withDensity vShift) := by
    let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
      MeasurableEquiv.addRight (-ck)
    have hmp0 : MeasurePreserving Φ volume volume := measurePreserving_add_right volume (-ck)
    have hsub_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ck) = Φ :=
      funext fun x ↦ sub_eq_add_neg x ck
    rw [hsub_eq]
    refine ⟨hmp0.measurable, ?_⟩
    rw [Φ.map_withDensity volume (ENNReal.ofReal ∘ contGlobalV3 p R), hmp0.map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Φ, vShift]
  have hfk_eLp : eLpNorm fk (ENNReal.ofReal p)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R)) =
      eLpNorm F₀ (ENNReal.ofReal p) (volume.withDensity vShift) :=
    eLpNorm_comp_measurePreserving hmem₀.aestronglyMeasurable hmp_sub
  have hfk_mem : MemLp fk (ENNReal.ofReal p)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R)) :=
    memLp_iff.2 (hfk_eLp ▸ hmem₀.eLpNorm_lt_top)
  have hfk_pos : 0 < eLpNorm fk (ENNReal.ofReal p)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R)) := hfk_eLp ▸ hpos₀
  have hM_fk : ∀ x, oneSidedMaximal 3 fk x = oneSidedMaximal 3 F₀ (x - ck) := fun x ↦ by
    have h1 : fk = fun y ↦ F₀ (y + (-ck)) := funext fun y ↦ by simp [fk, sub_eq_add_neg]
    rw [h1, oneSidedMaximal_comp_add_right, ← sub_eq_add_neg]
  let wShift : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (contGlobalW3 R (z + ck))
  have hmp_sub_w : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ck)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalW3 R))
      (volume.withDensity wShift) := by
    let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
      MeasurableEquiv.addRight (-ck)
    have hmp0 : MeasurePreserving Φ volume volume := measurePreserving_add_right volume (-ck)
    have hsub_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ck) = Φ :=
      funext fun x ↦ sub_eq_add_neg x ck
    rw [hsub_eq]
    refine ⟨hmp0.measurable, ?_⟩
    rw [Φ.map_withDensity volume (ENNReal.ofReal ∘ contGlobalW3 R), hmp0.map_eq]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Φ, wShift]
  have hqinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  have hLor_eq : eLorentzNorm (oneSidedMaximal 3 fk) (ENNReal.ofReal p) ∞
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalW3 R)) =
      eLorentzNorm (oneSidedMaximal 3 F₀) (ENNReal.ofReal p) ∞ (volume.withDensity wShift) := by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop,
      eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop, hqinv]
    refine iSup_congr fun t ↦ iSup_congr fun _ ↦
      congrArg (fun m ↦ ENNReal.ofReal t * m ^ (1 / p)) ?_
    have hpre : {x | ENNReal.ofReal t < ‖oneSidedMaximal 3 fk x‖ₑ} =
        (fun x ↦ x - ck) ⁻¹' {z | ENNReal.ofReal t < ‖oneSidedMaximal 3 F₀ z‖ₑ} := by
      ext x; simp [hM_fk]
    rw [hpre, ← hmp_sub_w.measure_preimage
      (measurableSet_lt measurable_const (measurable_oneSidedMaximal F₀).eNorm).nullMeasurableSet]
  have hLor_ge : eLorentzNorm (oneSidedMaximal 3 F₀) (ENNReal.ofReal p) ∞
      (volume.withDensity fun z ↦ ENNReal.ofReal (α * blockWeightW N z)) ≤
      eLorentzNorm (oneSidedMaximal 3 F₀) (ENNReal.ofReal p) ∞ (volume.withDensity wShift) := by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop,
      eLorentzNorm_top_right_eq_iSup_meas_lt _ hq0 hqtop, hqinv]
    refine iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht ?_
    refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hp0).le) _
    rw [withDensity_apply _ (measurableSet_lt measurable_const
        (measurable_oneSidedMaximal F₀).eNorm),
      withDensity_apply _ (measurableSet_lt measurable_const
        (measurable_oneSidedMaximal F₀).eNorm)]
    refine setLIntegral_mono' (measurableSet_lt measurable_const
      (measurable_oneSidedMaximal F₀).eNorm) fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hω_eq : contTransOmega R k (z + ck) = α * blockWeightW N z := by
      simp [contTransOmega_def, ck, N, α]
    rw [← hω_eq]
    exact contTransOmega_le_contGlobalW3 hR k (z + ck)
  let Rval := c * (Real.log N) ^ (1 / hardyConj p)
  have hlog_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_le hN8)
  have hRval_pos : 0 < Rval := by dsimp [Rval]; positivity
  have hfk_val_pos : 0 < (eLpNorm fk (ENNReal.ofReal p)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R))).toReal :=
    ENNReal.toReal_pos hfk_pos.ne' hfk_mem.eLpNorm_lt_top.ne
  have hC_strict : (C : ℝ≥0∞) * eLpNorm fk (ENNReal.ofReal p)
      (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R)) <
      ENNReal.ofReal Rval * eLpNorm fk (ENNReal.ofReal p)
        (volume.withDensity (ENNReal.ofReal ∘ contGlobalV3 p R)) := by
    rw [← ENNReal.ofReal_toReal hfk_mem.eLpNorm_lt_top.ne, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_mul hRval_pos.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos hRval_pos hfk_val_pos)]
    exact mul_lt_mul_of_pos_right hC_lt hfk_val_pos
  refine ⟨fk, hfk_mem, hfk_pos.ne', hC_strict.trans_le ?_⟩
  rw [hfk_eLp, hLor_eq]
  exact hineq₀.trans hLor_ge

end GlobalCounterexample3D

section HigherDimensionalExtension

/-- Higher-dimensional tensor extension: given weights
`w_3, v_3` on `ℝ^3` with `A_{p,3}^+(w_3, v_3) < ∞` and `‖M_3^+‖_{L^p(v_3) → L^{p,∞}(w_3)} = ∞`,
their cylindrical tensor lifts `w_d(x', x'') = w_3(x')`, `v_d(x', x'') = v_3(x')` to `ℝ^d` (`d ≥ 3`)
satisfy `A_{p,d}^+(w_d, v_d) = A_{p,3}^+(w_3, v_3)` and `‖M_d^+‖_{L^p(v_d) → L^{p,∞}(w_d)} = ∞`. -/
theorem proposition_higher_dimensional_extension {p : ℝ} (hp : 1 < p) {d : ℕ} (hd : 3 ≤ d)
    {w₃ v₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hw₃_meas : Measurable w₃) (hv₃_meas : Measurable v₃)
    (hw₃_nn : ∀ x, 0 ≤ w₃ x) (hv₃_pos : ∀ x, 0 < v₃ x)
    (hw₃_loc : LocallyIntegrable w₃ volume) (hv₃_loc : LocallyIntegrable v₃ volume)
    (hAp : oneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w₃) (ENNReal.ofReal ∘ v₃) < ∞)
    (hOp : oneSidedMaximalWeakOpNorm 3 p (ENNReal.ofReal ∘ w₃) (ENNReal.ofReal ∘ v₃) = ∞) :
    let wd := cylindricalLift hd w₃
    let vd := cylindricalLift hd v₃
    (∀ x, 0 ≤ wd x) ∧ LocallyIntegrable wd volume ∧
      (∀ x, 0 < vd x) ∧ LocallyIntegrable vd volume ∧
      oneSidedMuckenhouptConst d p (ENNReal.ofReal ∘ wd) (ENNReal.ofReal ∘ vd) =
        oneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w₃) (ENNReal.ofReal ∘ v₃) ∧
      oneSidedMuckenhouptConst d p (ENNReal.ofReal ∘ wd) (ENNReal.ofReal ∘ vd) < ∞ ∧
      oneSidedMaximalWeakOpNorm d p (ENNReal.ofReal ∘ wd) (ENNReal.ofReal ∘ vd) = ∞ := by
  intro wd vd
  have hw_comp : ENNReal.ofReal ∘ wd = cylindricalLift hd (ENNReal.ofReal ∘ w₃) :=
    funext fun x ↦ by dsimp [wd]; rw [cylindricalLift_apply, cylindricalLift_apply]; rfl
  have hv_comp : ENNReal.ofReal ∘ vd = cylindricalLift hd (ENNReal.ofReal ∘ v₃) :=
    funext fun x ↦ by dsimp [vd]; rw [cylindricalLift_apply, cylindricalLift_apply]; rfl
  have hAp_eq : oneSidedMuckenhouptConst d p (ENNReal.ofReal ∘ wd) (ENNReal.ofReal ∘ vd) =
      oneSidedMuckenhouptConst 3 p (ENNReal.ofReal ∘ w₃) (ENNReal.ofReal ∘ v₃) := by
    rw [hw_comp, hv_comp]
    exact oneSidedMuckenhouptConst_cylindrical (by decide) hd hp
      (ENNReal.measurable_ofReal.comp hw₃_meas) (ENNReal.measurable_ofReal.comp hv₃_meas)
  have hOp_eq : oneSidedMaximalWeakOpNorm d p (ENNReal.ofReal ∘ wd) (ENNReal.ofReal ∘ vd) = ∞ := by
    rw [hw_comp, hv_comp]
    exact oneSidedMaximalWeakOpNorm_cylindrical_eq_top (by decide) hd hp
      (ENNReal.measurable_ofReal.comp hw₃_meas) (ENNReal.measurable_ofReal.comp hv₃_meas) hOp
  exact ⟨fun x ↦ by dsimp [wd]; rw [cylindricalLift_apply]; exact hw₃_nn _,
    locallyIntegrable_cylindricalLift hd hw₃_loc,
    fun x ↦ by dsimp [vd]; rw [cylindricalLift_apply]; exact hv₃_pos _,
    locallyIntegrable_cylindricalLift hd hv₃_loc, hAp_eq, hAp_eq ▸ hAp, hOp_eq⟩

/-- Main theorem: for every `1 < p < ∞` and every dimension `d ≥ 3`, there
exist a nonnegative locally integrable weight `w` and a positive locally integrable weight `v` on
`ℝ^d` (`EuclideanSpace ℝ (Fin d)`) such that `A_{p,d}^+(w, v) < ∞` and
`‖M_d^+‖_{L^p(v) → L^{p,∞}(w)} = ∞`. -/
theorem theorem_main {p : ℝ} (hp : 1 < p) {d : ℕ} (hd : 3 ≤ d) :
    ∃ (w v : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ x, 0 ≤ w x) ∧ LocallyIntegrable w volume ∧
      (∀ x, 0 < v x) ∧ LocallyIntegrable v volume ∧
      oneSidedMuckenhouptConst d p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) < ∞ ∧
      oneSidedMaximalWeakOpNorm d p (ENNReal.ofReal ∘ w) (ENNReal.ofReal ∘ v) = ∞ := by
  have hR : (1 / 8 : ℝ) < 1 := by norm_num
  obtain ⟨hw_nn, hw_loc, hv_pos, hv_loc, _, hAp, hOp⟩ :=
    proposition_higher_dimensional_extension hp hd
      (measurable_contGlobalW3 1) (measurable_contGlobalV3 p 1)
      (contGlobalW3_nonneg 1) (contGlobalV3_pos hp 1)
      (locallyIntegrable_contGlobalW3 hR) (locallyIntegrable_contGlobalV3 hp 1)
      (contGlobal3_muckenhouptConst_lt_top hp hR) (contGlobal3_weakOpNorm_eq_top hp hR)
  exact ⟨cylindricalLift hd (contGlobalW3 1), cylindricalLift hd (contGlobalV3 p 1),
    hw_nn, hw_loc, hv_pos, hv_loc, hAp, hOp⟩

end HigherDimensionalExtension

end Papers.arxiv_2609_08975
