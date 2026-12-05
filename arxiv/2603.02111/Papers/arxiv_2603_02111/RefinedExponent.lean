module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02111.PlanarReduction
public import Papers.arxiv_2603_02111.RefinedL2Bound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Exponents for the Rank-1 Refined-Direction Horizontal Kakeya Operator

This module formalizes Section 9 and Theorem `thm:exact-rd` (`\eqref{eq:Ard-formula}`) of Pham,
Pinamonti, Tran, and Xue (`arXiv:2603.02111`) over `SymplecticHeisenberg F 1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Endpoint estimates `(1, ∞)`, `(∞, ∞)`, and `(1, 1)` for any linearization `refinedLineOp L`
  (`lem_rd_endpoints`), using injectivity of `projLineOfRefinedDir`.
* Diagonal $\ell^u \to \ell^u$ bounds (`lem_rd_diagonal`) with explicit field-independent
  constant `refinedDiagConst u` and exponent `planarTau u`.
* Mixed-norm upper bounds (`lem_rd_upper_u_le_2_a`/`b`/`c`, `lem_rd_upper_u_ge_2_a`/`b`)
  across all `1 ≤ u, v ≤ ∞`, yielding `refinedKakeyaExp_le_max` and the attained estimate
  `refinedKakeyaExp_attained` with explicit constant `refinedExplicitConst u v`.
* Four extremal test functions (`lem_rd_lb_pointmass`, `lem_rd_lb_single_line`,
  `lem_rd_lb_blocking`, `lem_rd_lb_constant`), the universal lower bound
  `cor_rd_universal_lower`, and the exact formula `thm_exact_rd`.

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Theorem 1.7 (Eq. (9)) and Section 9 (Lemmas
  9.1–9.8).
-/

public section

namespace Papers.arxiv_2603_02111

open MeasureTheory
open scoped ENNReal Papers.arxiv_2603_02111

universe u_f

/-! ### 1. Basic Endpoint Bounds and Diagonal Interpolation -/

section EndpointsAndDiagonal

private lemma inv_toReal_nonneg (u : ℝ≥0∞) : 0 ≤ (u⁻¹).toReal := ENNReal.toReal_nonneg

private lemma inv_toReal_le_one {u : ℝ≥0∞} (hu : 1 ≤ u) : (u⁻¹).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.mpr hu)

private lemma ofReal_toReal_inv {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ENNReal.ofReal (u⁻¹).toReal = u⁻¹ :=
  ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne')

private lemma toReal_inv_two : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
  rw [ENNReal.toReal_inv]; norm_num

private lemma two_inv_eq_ofReal_half : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [← toReal_inv_two, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)]

private lemma toReal_inv_le_half {u : ℝ≥0∞} (hu : 2 ≤ u) : (u⁻¹).toReal ≤ 1 / 2 :=
  toReal_inv_two ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr two_ne_zero)
    (ENNReal.inv_strictAnti.antitone hu)

private lemma half_le_toReal_inv {u : ℝ≥0∞} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    1 / 2 ≤ (u⁻¹).toReal :=
  toReal_inv_two ▸ ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu1).ne')
    (ENNReal.inv_strictAnti.antitone hu2)

private lemma half_lt_toReal_inv {u : ℝ≥0∞} (hu1 : 1 ≤ u) (hu2 : u < 2) :
    1 / 2 < (u⁻¹).toReal :=
  toReal_inv_two ▸ (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu1).ne')).2 (ENNReal.inv_strictAnti hu2)

private lemma toReal_inv_antitone {u v : ℝ≥0∞} (hv : 1 ≤ v) (hvu : v ≤ u) :
    (u⁻¹).toReal ≤ (v⁻¹).toReal :=
  ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv).ne')
    (ENNReal.inv_strictAnti.antitone hvu)

private lemma card_add_one_le_two_mul_card {F : Type*} [Field F] [Fintype F] :
    (Fintype.card F : ℝ) + 1 ≤ 2 * (Fintype.card F : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  linarith

private lemma card_refinedDir_rpow_le {F : Type*} [Field F] [Fintype F] {α : ℝ}
    (hα : 0 ≤ α) :
    (Fintype.card (RefinedDirection F 1) : ℝ) ^ α ≤
      2 ^ α * (Fintype.card F : ℝ) ^ (2 * α) := by
  have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hle : (Fintype.card (RefinedDirection F 1) : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ 2 := by
    rw [card_refinedDirection_one]; push_cast; nlinarith
  calc (Fintype.card (RefinedDirection F 1) : ℝ) ^ α
      ≤ (2 * (Fintype.card F : ℝ) ^ 2) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle hα
    _ = 2 ^ α * (Fintype.card F : ℝ) ^ (2 * α) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        push_cast; rfl

private lemma card_refinedDir_rpow_ge {F : Type*} [Field F] [Fintype F] {α : ℝ}
    (hα : 0 ≤ α) :
    (Fintype.card F : ℝ) ^ (2 * α) ≤
      (Fintype.card (RefinedDirection F 1) : ℝ) ^ α := by
  have hle : (Fintype.card F : ℝ) ^ (2 : ℝ) ≤ (Fintype.card (RefinedDirection F 1) : ℝ) := by
    rw [card_refinedDirection_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; linarith
  rw [show 2 * α = (2 : ℝ) * α by rfl, Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) hle hα

private lemma refinedHorizKakeyaMaximal_lin_eq {F : Type*} [Field F] [Fintype F]
    {u v : ℝ≥0∞} (f : SymplecticHeisenberg F 1 → ℂ) :
    ∃ L : RefinedDirection F 1 → HorizLine F 1,
      (∀ ω, refinedDir (L ω) = ω) ∧
      finiteLpNorm v (refinedHorizKakeyaMaximal f) =
        finiteLpNorm v (refinedLineOp L (fun z ↦ (‖f z‖ : ℂ))) ∧
      finiteLpNorm u (fun z ↦ (‖f z‖ : ℂ)) = finiteLpNorm u f := by
  classical
  let L : RefinedDirection F 1 → HorizLine F 1 := fun ω ↦
    (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose
  have hL : ∀ ω, refinedDir (L ω) = ω := fun ω ↦
    (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose_spec.1
  have hmax : ∀ ω, refinedHorizKakeyaMaximal f ω = ∑ z ∈ (L ω).1, ‖f z‖ := fun ω ↦
    (exists_horizLine_eq_refinedHorizKakeyaMaximal f ω).choose_spec.2
  let g : SymplecticHeisenberg F 1 → ℂ := fun z ↦ (‖f z‖ : ℂ)
  have hpt : ∀ ω : RefinedDirection F 1,
      ‖refinedHorizKakeyaMaximal f ω‖ = ‖refinedLineOp L g ω‖ := fun ω ↦ by
    rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω), hmax ω, refinedLineOp_apply,
      show ∑ z ∈ (L ω).1, g z = ((∑ z ∈ (L ω).1, ‖f z‖ : ℝ) : ℂ) by simp [g],
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  refine ⟨L, hL, le_antisymm (finiteLpNorm_mono_of_le fun ω ↦ (hpt ω).le)
    (finiteLpNorm_mono_of_le fun ω ↦ (hpt ω).symm.le), ?_⟩
  exact le_antisymm (finiteLpNorm_mono_of_le fun z ↦ by simp [Complex.norm_real])
    (finiteLpNorm_mono_of_le fun z ↦ by simp [Complex.norm_real])

private lemma projLineOfRefinedDir_eq_vecAffine_of_mem {F : Type*} [Field F] [Fintype F]
    {z : Fin 2 → F} {ω : RefinedDirection F 1} (hz : z ∈ projLineOfRefinedDir ω) :
    projLineOfRefinedDir ω =
      FiniteFieldIncidence.vecAffineLineOfDir z (horizDirOneEquiv (horizDirOfRefined ω)) := by
  classical
  let d₀ := (refinedDirEquivProd ω).1
  let c := (refinedDirEquivProd ω).2
  have hω : ω = mkRefinedDir d₀.rep.1 d₀.rep.2 c d₀.rep_ne_zero := by
    rw [← refinedDirEquivProd_symm_apply, refinedDirEquivProd.symm_apply_apply]
  have hz_eq : d₀.rep.2 0 * z 0 - d₀.rep.1 0 * z 1 = c := by
    rw [hω, mem_projLineOfRefinedDir_mkRefinedDir_iff] at hz; exact hz
  have hd_eq : horizDirOneEquiv (horizDirOfRefined ω) =
      Projectivization.mk F ![d₀.rep.1 0, d₀.rep.2 0]
        (fun h ↦ d₀.rep_ne_zero (Prod.ext
          (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 0)
          (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 1))) := by
    rw [horizDirOfRefined_def]
    conv_lhs => rw [← Projectivization.mk_rep (refinedDirEquivProd ω).1]
    exact horizDirOneEquiv_mk _ _
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    rw [hd_eq, FiniteFieldIncidence.vecAffineLineOfDir_mk,
      FiniteFieldIncidence.mem_vecAffineLine_iff] at hw
    obtain ⟨s, rfl⟩ := hw
    rw [hω, mem_projLineOfRefinedDir_mkRefinedDir_iff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show d₀.rep.2 0 * (z 0 + s * d₀.rep.1 0) - d₀.rep.1 0 * (z 1 + s * d₀.rep.2 0) =
      d₀.rep.2 0 * z 0 - d₀.rep.1 0 * z 1 by ring, hz_eq]
  · rw [FiniteFieldIncidence.card_vecAffineLineOfDir, card_projLineOfRefinedDir]

private lemma card_filter_mem_horizLine_le {F : Type*} [Field F] [Fintype F]
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    (p : SymplecticHeisenberg F 1) [DecidablePred (fun ω : RefinedDirection F 1 ↦ p ∈ (L ω).1)] :
    (Finset.univ.filter (fun ω : RefinedDirection F 1 ↦ p ∈ (L ω).1)).card ≤
      Fintype.card F + 1 := by
  classical
  let z : Fin 2 → F := refinedProjXY p
  let S : Finset (RefinedDirection F 1) := Finset.univ.filter (fun ω ↦ p ∈ (L ω).1)
  let T : Finset (Finset (Fin 2 → F)) :=
    (Finset.univ : Finset (Projectivization F (Fin 2 → F))).image
      (fun d ↦ FiniteFieldIncidence.vecAffineLineOfDir z d)
  have hsub : S.image (projLineOfRefinedDir (F := F)) ⊆ T := by
    intro ℓ hℓ
    obtain ⟨ω, hωS, rfl⟩ := Finset.mem_image.mp hℓ
    have hpL : p ∈ (L ω).1 := (Finset.mem_filter.mp hωS).2
    have hz : z ∈ projLineOfRefinedDir ω := by
      simpa [z, hL ω] using mem_projLineOfRefinedDir_of_mem hpL
    refine Finset.mem_image.mpr ⟨horizDirOneEquiv (horizDirOfRefined ω), Finset.mem_univ _, ?_⟩
    exact (projLineOfRefinedDir_eq_vecAffine_of_mem hz).symm
  calc S.card
      = (S.image (projLineOfRefinedDir (F := F))).card :=
        (Finset.card_image_of_injective S projLineOfRefinedDir_injective).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Projectivization F (Fin 2 → F))).card := Finset.card_image_le
    _ = Fintype.card F + 1 := by rw [Finset.card_univ, card_projFin2]

/-- Basic endpoint estimates for any linearization `refinedLineOp L` (`\label{lem:rd-endpoints}`):
`(1, ∞)` (`\eqref{eq:rd-endpoint-1infty}`), `(∞, ∞)` (`\eqref{eq:rd-endpoint-inftyinfty}`), and
`(1, 1)` (`\eqref{eq:rd-endpoint-11}`). -/
theorem lem_rd_endpoints {F : Type*} [Field F] [Fintype F]
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm ∞ (refinedLineOp L f) ≤ finiteLpNorm 1 f ∧
      finiteLpNorm ∞ (refinedLineOp L f) ≤ (Fintype.card F : ℝ) * finiteLpNorm ∞ f ∧
      finiteLpNorm 1 (refinedLineOp L f) ≤ ((Fintype.card F : ℝ) + 1) * finiteLpNorm 1 f := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg 1 f) _).mpr fun ω ↦ ?_
    rw [refinedLineOp_apply, finiteLpNorm_one]
    exact (norm_sum_le _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
  · refine (finiteLpNorm_top_le_iff
      (mul_nonneg (Nat.cast_nonneg _) (finiteLpNorm_nonneg ∞ f)) _).mpr fun ω ↦ ?_
    rw [refinedLineOp_apply]
    calc ‖∑ p ∈ (L ω).1, f p‖
        ≤ ∑ p ∈ (L ω).1, ‖f p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (L ω).1, finiteLpNorm ∞ f :=
          Finset.sum_le_sum fun p _ ↦ norm_apply_le_finiteLpNorm_top f p
      _ = (Fintype.card F : ℝ) * finiteLpNorm ∞ f := by
          rw [Finset.sum_const, card_horizLine_val, nsmul_eq_mul]
  · rw [finiteLpNorm_one, finiteLpNorm_one]
    calc ∑ ω : RefinedDirection F 1, ‖refinedLineOp L f ω‖
        ≤ ∑ ω : RefinedDirection F 1, ∑ p ∈ (L ω).1, ‖f p‖ :=
          Finset.sum_le_sum fun ω _ ↦ by rw [refinedLineOp_apply]; exact norm_sum_le _ _
      _ = ∑ ω : RefinedDirection F 1, ∑ p : SymplecticHeisenberg F 1,
            if p ∈ (L ω).1 then ‖f p‖ else 0 :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ p : SymplecticHeisenberg F 1, ∑ ω : RefinedDirection F 1,
            if p ∈ (L ω).1 then ‖f p‖ else 0 := Finset.sum_comm
      _ = ∑ p : SymplecticHeisenberg F 1,
            ((Finset.univ.filter (fun ω : RefinedDirection F 1 ↦ p ∈ (L ω).1)).card : ℝ) *
              ‖f p‖ :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p : SymplecticHeisenberg F 1, ((Fintype.card F : ℝ) + 1) * ‖f p‖ :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_mem_horizLine_le L hL p) (norm_nonneg _)
      _ = ((Fintype.card F : ℝ) + 1) * ∑ p : SymplecticHeisenberg F 1, ‖f p‖ :=
          (Finset.mul_sum _ _ _).symm

private lemma refinedLineOp_one_r {F : Type*} [Field F] [Fintype F]
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm r (refinedLineOp L f) ≤
      (2 * (Fintype.card F : ℝ)) ^ (r⁻¹).toReal * finiteLpNorm 1 f := by
  let q : ℝ := Fintype.card F
  have hq1 : q + 1 ≤ 2 * q := card_add_one_le_two_mul_card
  let x : ℝ := (r⁻¹).toReal
  have hx0 : 0 ≤ x := inv_toReal_nonneg r
  have hx1 : x ≤ 1 := inv_toReal_le_one hr
  let θ : ℝ := 1 - x
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hx1
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  have hp : (1 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (1 : ℝ≥0∞)⁻¹ := by
    rw [inv_one, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) hθ0]; simp
  have hr_eq : r⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, inv_one, mul_one,
      show 1 - θ = x by dsimp only [θ]; ring, ofReal_toReal_inv hr]
  have h11 : ∀ g, finiteLpNorm 1 (refinedLineOp L g) ≤ (2 * q) * finiteLpNorm 1 g := fun g ↦
    (lem_rd_endpoints L hL g).2.2.trans (mul_le_mul_of_nonneg_right hq1 (finiteLpNorm_nonneg 1 g))
  have h1inf : ∀ g, finiteLpNorm ∞ (refinedLineOp L g) ≤ 1 * finiteLpNorm 1 g := fun g ↦
    (lem_rd_endpoints L hL g).1.trans_eq (one_mul _).symm
  have hinterp := interpolation_inequality (refinedLineOp L) le_rfl le_top ⟨hθ0, hθ1⟩
    hp hr_eq (by positivity) zero_le_one h11 h1inf f
  refine hinterp.trans_eq ?_
  rw [Real.one_rpow, mul_one, show 1 - θ = x by dsimp only [θ]; ring]

/-- Explicit field-independent constant `C_u` in `Lemma \label{lem:rd-diagonal}`. -/
noncomputable def refinedDiagConst (u : ℝ≥0∞) : ℝ :=
  if u ≤ 2 then 2 ^ (1 - 2 * (1 - (u⁻¹).toReal)) * 5 ^ (2 * (1 - (u⁻¹).toReal))
  else 5 ^ (2 * (u⁻¹).toReal)

/-- Definitional formula for `refinedDiagConst`. -/
theorem refinedDiagConst_def (u : ℝ≥0∞) :
    refinedDiagConst u =
      if u ≤ 2 then 2 ^ (1 - 2 * (1 - (u⁻¹).toReal)) * 5 ^ (2 * (1 - (u⁻¹).toReal))
      else 5 ^ (2 * (u⁻¹).toReal) := by
  rw [refinedDiagConst]

/-- Value of `refinedDiagConst u` for `u ≤ 2`. -/
theorem refinedDiagConst_of_le_two {u : ℝ≥0∞} (hu : u ≤ 2) :
    refinedDiagConst u = 2 ^ (1 - 2 * (1 - (u⁻¹).toReal)) * 5 ^ (2 * (1 - (u⁻¹).toReal)) := by
  rw [refinedDiagConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

/-- Value of `refinedDiagConst u` for `2 ≤ u`. -/
theorem refinedDiagConst_of_two_le {u : ℝ≥0∞} (hu : 2 ≤ u) :
    refinedDiagConst u = 5 ^ (2 * (u⁻¹).toReal) := by
  rw [refinedDiagConst_def]; split_ifs with h
  · obtain rfl : u = 2 := le_antisymm h hu; rw [toReal_inv_two]; norm_num
  · rfl

/-- Positivity of `refinedDiagConst u` for all `u : ℝ≥0∞`. -/
theorem refinedDiagConst_pos (u : ℝ≥0∞) : 0 < refinedDiagConst u := by
  rw [refinedDiagConst_def]; split_ifs <;> positivity

private lemma interp_one_to_two_mem {u : ℝ≥0∞} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    0 ≤ θ ∧ θ ≤ 1 ∧
      u⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
  intro θ
  have hx_half : 1 / 2 ≤ (u⁻¹).toReal := half_le_toReal_inv hu1 hu2
  have hx_one : (u⁻¹).toReal ≤ 1 := inv_toReal_le_one hu1
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  refine ⟨hθ0, hθ1, ?_⟩
  rw [inv_one, mul_one, two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul hθ0,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (by positivity),
    show (1 - θ) + θ * (1 / 2) = (u⁻¹).toReal by dsimp only [θ]; ring,
    ofReal_toReal_inv hu1]

private lemma refinedLineOp_diag_bound {F : Type*} [Field F] [Fintype F]
    (L : RefinedDirection F 1 → HorizLine F 1) (hL : ∀ ω, refinedDir (L ω) = ω)
    {u : ℝ≥0∞} (hu : 1 ≤ u) (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm u (refinedLineOp L f) ≤
      refinedDiagConst u * (Fintype.card F : ℝ) ^ planarTau u * finiteLpNorm u f := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h11 : ∀ g, finiteLpNorm 1 (refinedLineOp L g) ≤ (2 * q) * finiteLpNorm 1 g := fun g ↦
    (lem_rd_endpoints L hL g).2.2.trans
      (mul_le_mul_of_nonneg_right card_add_one_le_two_mul_card (finiteLpNorm_nonneg 1 g))
  have h22 : ∀ g, finiteLpNorm 2 (refinedLineOp L g) ≤
      (5 * q ^ (1 / 2 : ℝ)) * finiteLpNorm 2 g := refinedLineOp_l2_bound L hL
  have hinf : ∀ g, finiteLpNorm ∞ (refinedLineOp L g) ≤ q * finiteLpNorm ∞ g := fun g ↦
    (lem_rd_endpoints L hL g).2.1
  rcases le_total u 2 with hu2 | h2u
  · let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, hθ1, hp⟩ := interp_one_to_two_mem hu hu2
    refine (interpolation_inequality (refinedLineOp L) le_rfl one_le_two ⟨hθ0, hθ1⟩
      hp hp (by positivity) (by positivity) h11 h22 f).trans_eq ?_
    have hexp : (1 - θ) + (1 / 2 : ℝ) * θ = planarTau u := by
      rw [planarTau_of_le_two hu2]; dsimp only [θ]; ring
    rw [refinedDiagConst_of_le_two hu2, Real.mul_rpow (by norm_num) hq_pos.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
    calc 2 ^ (1 - θ) * q ^ (1 - θ) * (5 ^ θ * q ^ ((1 / 2 : ℝ) * θ)) * finiteLpNorm u f
        = (2 ^ (1 - θ) * 5 ^ θ) * (q ^ (1 - θ) * q ^ ((1 / 2 : ℝ) * θ)) *
            finiteLpNorm u f := by ring
      _ = (2 ^ (1 - θ) * 5 ^ θ) * q ^ planarTau u * finiteLpNorm u f := by
            rw [← Real.rpow_add hq_pos, hexp]
  · let x : ℝ := (u⁻¹).toReal
    have hx0 : 0 ≤ x := inv_toReal_nonneg u
    have hx_half : x ≤ 1 / 2 := toReal_inv_le_half h2u
    let θ : ℝ := 1 - 2 * x
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
    have hp : u⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, add_zero, two_inv_eq_ofReal_half,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1),
        show (1 - θ) * (1 / 2) = x by dsimp only [θ]; ring,
        ofReal_toReal_inv (one_le_two.trans h2u)]
    refine (interpolation_inequality (refinedLineOp L) one_le_two le_top ⟨hθ0, hθ1⟩
      hp hp (by positivity) hq_pos.le h22 hinf f).trans_eq ?_
    have hexp : (1 / 2 : ℝ) * (1 - θ) + θ = planarTau u := by
      rw [planarTau_of_two_le h2u]; dsimp only [θ, x]; ring
    rw [refinedDiagConst_of_two_le h2u,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
    calc 5 ^ (1 - θ) * q ^ ((1 / 2 : ℝ) * (1 - θ)) * q ^ θ * finiteLpNorm u f
        = 5 ^ (1 - θ) * (q ^ ((1 / 2 : ℝ) * (1 - θ)) * q ^ θ) * finiteLpNorm u f := by ring
      _ = 5 ^ (2 * x) * q ^ planarTau u * finiteLpNorm u f := by
            rw [← Real.rpow_add hq_pos, hexp, show 1 - θ = 2 * x by dsimp only [θ]; ring]

/-- Diagonal $\ell^u \to \ell^u$ bound for `refinedHorizKakeyaMaximal`
(`\label{lem:rd-diagonal}`, `\eqref{eq:rd-diagonal}`). -/
theorem lem_rd_diagonal {F : Type*} [Field F] [Fintype F] {u : ℝ≥0∞} (hu : 1 ≤ u)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm u (refinedHorizKakeyaMaximal F_fun) ≤
      refinedDiagConst u * (Fintype.card F : ℝ) ^ planarTau u * finiteLpNorm u F_fun := by
  obtain ⟨L, hL, hM, hnorm⟩ := refinedHorizKakeyaMaximal_lin_eq (u := u) (v := u) F_fun
  rw [hM, ← hnorm]; exact refinedLineOp_diag_bound L hL hu _

end EndpointsAndDiagonal

/-! ### 2. Mixed-Norm Upper Bounds (`lem:rd-upper-u-le-2`, `lem:rd-upper-u-ge-2`) -/

section MixedUpperBounds

/-- Upper bound in `Lemma \label{lem:rd-upper-u-le-2}`(a) (`1 ≤ v ≤ u ≤ 2`). -/
theorem lem_rd_upper_u_le_2_a {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hv : 1 ≤ v) (hvu : v ≤ u) (hu2 : u ≤ 2) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      refinedDiagConst u * 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) *
        (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal - (u⁻¹).toReal) * finiteLpNorm u F_fun := by
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu1 : 1 ≤ u := hv.trans hvu
  have hcard := card_refinedDir_rpow_le (F := F) (sub_nonneg.mpr (toReal_inv_antitone hv hvu))
  have hdiag : finiteLpNorm u (refinedHorizKakeyaMaximal F_fun) ≤
      refinedDiagConst u * (Fintype.card F : ℝ) ^ (u⁻¹).toReal * finiteLpNorm u F_fun :=
    planarTau_of_le_two hu2 ▸ lem_rd_diagonal hu1 F_fun
  refine (finiteLpNorm_le_card_rpow_mul hv hvu _).trans
    ((mul_le_mul hcard hdiag (finiteLpNorm_nonneg u _) (by positivity)).trans_eq ?_)
  rw [show 2 * (v⁻¹).toReal - (u⁻¹).toReal =
      2 * ((v⁻¹).toReal - (u⁻¹).toReal) + (u⁻¹).toReal by ring, Real.rpow_add hq_pos]
  ring

/-- Upper bound in `Lemma \label{lem:rd-upper-u-le-2}`(b)
(`1 ≤ u ≤ 2`, `u ≤ v`, `1 - 1/u ≤ 1/v`). -/
theorem lem_rd_upper_u_le_2_b {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (huv : u ≤ v)
    (hslope : 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      2 ^ ((v⁻¹).toReal - 1 + (u⁻¹).toReal) * 5 ^ (2 * (1 - (u⁻¹).toReal)) *
        (Fintype.card F : ℝ) ^ (v⁻¹).toReal * finiteLpNorm u F_fun := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hv1 : 1 ≤ v := hu1.trans huv
  rcases eq_or_lt_of_le hu2 with rfl | hu_lt2
  · have hvu_inv : (v⁻¹).toReal ≤ 1 / 2 := toReal_inv_le_half huv
    have huv_inv : 1 / 2 ≤ (v⁻¹).toReal := by
      rwa [toReal_inv_two, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hslope
    have hv_eq2 : v = 2 := ENNReal.inv_strictAnti.injective (by
      rw [← ofReal_toReal_inv hv1, le_antisymm hvu_inv huv_inv, ← toReal_inv_two,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr two_ne_zero)])
    subst hv_eq2
    refine (thm_sr_l2_bound F_fun).trans_eq ?_
    rw [toReal_inv_two]; norm_num
  · obtain ⟨L, hL, hM, hnorm⟩ := refinedHorizKakeyaMaximal_lin_eq (u := u) (v := v) F_fun
    rw [hM, ← hnorm]
    let x : ℝ := (u⁻¹).toReal; let y : ℝ := (v⁻¹).toReal
    have hx_gt : 1 / 2 < x := half_lt_toReal_inv hu1 hu_lt2
    have hx_le : x ≤ 1 := inv_toReal_le_one hu1
    have hy_le : y ≤ x := toReal_inv_antitone hu1 huv
    let θ : ℝ := 2 * (1 - x)
    obtain ⟨hθ0, _, hu_eq⟩ := interp_one_to_two_mem hu1 hu2
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
    let inv_r : ℝ := (y - θ / 2) / (1 - θ)
    have hinv_r0 : 0 ≤ inv_r := div_nonneg (by dsimp only [θ, x, y]; linarith [hslope]) h1θ_pos.le
    have hinv_r1 : inv_r ≤ 1 := by rw [div_le_one h1θ_pos]; dsimp only [θ]; linarith [hy_le]
    let r : ℝ≥0∞ := (ENNReal.ofReal inv_r)⁻¹
    have hr1 : 1 ≤ r := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinv_r1)
    have hr_inv : (r⁻¹).toReal = inv_r := by
      dsimp only [r]; rw [inv_inv, ENNReal.toReal_ofReal hinv_r0]
    have hv_eq : v⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have hlin : (1 - θ) * inv_r + θ * (1 / 2) = y := by dsimp only [inv_r]; field_simp; ring
      rw [show r⁻¹ = ENNReal.ofReal inv_r by dsimp only [r]; rw [inv_inv],
        two_inv_eq_ofReal_half, ← ENNReal.ofReal_mul h1θ_pos.le, ← ENNReal.ofReal_mul hθ0,
        ← ENNReal.ofReal_add (mul_nonneg h1θ_pos.le hinv_r0) (mul_nonneg hθ0 (by positivity)),
        hlin, ofReal_toReal_inv hv1]
    have h1r : ∀ g, finiteLpNorm r (refinedLineOp L g) ≤ (2 * q) ^ inv_r * finiteLpNorm 1 g :=
      fun g ↦ (refinedLineOp_one_r L hL hr1 g).trans_eq (by rw [hr_inv])
    have hinterp := interpolation_inequality (refinedLineOp L) hr1 one_le_two ⟨hθ0, hθ1.le⟩
      hu_eq hv_eq (by positivity) (by positivity) h1r (refinedLineOp_l2_bound L hL)
      (fun z ↦ (‖F_fun z‖ : ℂ))
    refine hinterp.trans_eq ?_
    have hpow2 : inv_r * (1 - θ) = y - 1 + x := by
      dsimp only [inv_r]; rw [div_mul_cancel₀ _ h1θ_pos.ne']; dsimp only [θ]; ring
    have hexpq : (y - 1 + x) + (1 / 2 : ℝ) * θ = y := by dsimp only [θ]; ring
    rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hq_pos.le,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, hpow2]
    let Nf := finiteLpNorm u (fun z ↦ (‖F_fun z‖ : ℂ))
    calc 2 ^ (y - 1 + x) * q ^ (y - 1 + x) * (5 ^ θ * q ^ ((1 / 2 : ℝ) * θ)) * Nf
        = 2 ^ (y - 1 + x) * 5 ^ θ * (q ^ (y - 1 + x) * q ^ ((1 / 2 : ℝ) * θ)) * Nf := by ring
      _ = 2 ^ (y - 1 + x) * 5 ^ θ * q ^ y * Nf := by rw [← Real.rpow_add hq_pos, hexpq]

/-- Upper bound in `Lemma \label{lem:rd-upper-u-le-2}`(c)
(`1 ≤ u ≤ 2`, `1/v ≤ 1 - 1/u`). -/
theorem lem_rd_upper_u_le_2_c {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (hslope : (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal)
    (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      5 ^ (2 * (1 - (u⁻¹).toReal)) * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) *
        finiteLpNorm u F_fun := by
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne v 0 with rfl | hv0
  · let _ : MeasurableSpace (RefinedDirection F 1) := ⊤
    rw [finiteLpNorm_def, eLpNorm_exponent_zero .of_discrete, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hq_pos.le _))
      (finiteLpNorm_nonneg u F_fun)
  · have hv1 : 1 ≤ v := by
      by_contra hlt
      have h1_lt : 1 < v⁻¹ := ENNReal.one_lt_inv.mpr (lt_of_not_ge hlt)
      have hto : 1 < (v⁻¹).toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
          (ENNReal.inv_ne_top.mpr hv0)).2 h1_lt
      linarith [inv_toReal_nonneg u]
    let v₀ : ℝ≥0∞ := (ENNReal.ofReal (1 - (u⁻¹).toReal))⁻¹
    have hv₀_1 : 1 ≤ v₀ := ENNReal.one_le_inv.mpr
      (ENNReal.ofReal_le_one.mpr (by linarith [inv_toReal_nonneg u]))
    have hv₀_le : v₀ ≤ v := by
      rw [← ENNReal.inv_le_inv, ← ofReal_toReal_inv hv1,
        show v₀⁻¹ = ENNReal.ofReal (1 - (u⁻¹).toReal) by dsimp only [v₀]; rw [inv_inv]]
      exact ENNReal.ofReal_le_ofReal hslope
    obtain ⟨L, hL, hM, hnorm⟩ := refinedHorizKakeyaMaximal_lin_eq (u := u) (v := v₀) F_fun
    have hmono := finiteLpNorm_le_of_le hv₀_1 hv₀_le (refinedHorizKakeyaMaximal F_fun)
    rw [hM] at hmono
    let θ : ℝ := 2 * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, hθ1, hu_eq⟩ := interp_one_to_two_mem hu1 hu2
    have hv₀_eq : v₀⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ +
        ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, zero_add, two_inv_eq_ofReal_half,
        ← ENNReal.ofReal_mul hθ0, show θ * (1 / 2) = 1 - (u⁻¹).toReal by dsimp only [θ]; ring]
      dsimp only [v₀]; rw [inv_inv]
    have h1inf : ∀ g, finiteLpNorm ∞ (refinedLineOp L g) ≤ 1 * finiteLpNorm 1 g := fun g ↦
      (lem_rd_endpoints L hL g).1.trans_eq (one_mul _).symm
    have hinterp := interpolation_inequality (refinedLineOp L) le_top one_le_two ⟨hθ0, hθ1⟩
      hu_eq hv₀_eq zero_le_one (by positivity) h1inf (refinedLineOp_l2_bound L hL)
      (fun z ↦ (‖F_fun z‖ : ℂ))
    refine hmono.trans (hinterp.trans_eq ?_)
    rw [hnorm, Real.one_rpow, one_mul,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, show (1 / 2 : ℝ) * θ = 1 - (u⁻¹).toReal by
        dsimp only [θ]; ring]

/-- Upper bound in `Lemma \label{lem:rd-upper-u-ge-2}`(a) (`2 ≤ u ≤ v ≤ ∞`). -/
theorem lem_rd_upper_u_ge_2_a {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu2 : 2 ≤ u) (huv : u ≤ v) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      5 ^ (2 * (u⁻¹).toReal) * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) *
        finiteLpNorm u F_fun := by
  have hu1 : 1 ≤ u := one_le_two.trans hu2
  have hdiag := lem_rd_diagonal hu1 F_fun
  rw [refinedDiagConst_of_two_le hu2, planarTau_of_two_le hu2] at hdiag
  exact (finiteLpNorm_le_of_le hu1 huv (refinedHorizKakeyaMaximal F_fun)).trans hdiag

/-- Upper bound in `Lemma \label{lem:rd-upper-u-ge-2}`(b) (`2 ≤ u`, `1 ≤ v ≤ u`). -/
theorem lem_rd_upper_u_ge_2_b {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu2 : 2 ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * 5 ^ (2 * (u⁻¹).toReal) *
        (Fintype.card F : ℝ) ^ (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal) *
        finiteLpNorm u F_fun := by
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu1 : 1 ≤ u := one_le_two.trans hu2
  have hcard := card_refinedDir_rpow_le (F := F) (sub_nonneg.mpr (toReal_inv_antitone hv1 hvu))
  have hdiag : finiteLpNorm u (refinedHorizKakeyaMaximal F_fun) ≤
      5 ^ (2 * (u⁻¹).toReal) * (Fintype.card F : ℝ) ^ (1 - (u⁻¹).toReal) *
        finiteLpNorm u F_fun := by
    have h := lem_rd_diagonal hu1 F_fun
    rwa [refinedDiagConst_of_two_le hu2, planarTau_of_two_le hu2] at h
  refine (finiteLpNorm_le_card_rpow_mul hv1 hvu _).trans
    ((mul_le_mul hcard hdiag (finiteLpNorm_nonneg u _) (by positivity)).trans_eq ?_)
  rw [show 1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal =
      2 * ((v⁻¹).toReal - (u⁻¹).toReal) + (1 - (u⁻¹).toReal) by ring, Real.rpow_add hq_pos]
  ring

/-- Explicit field-independent constant `C(u, v)` attaining `A_1^{rd}(u, v)` for all
`1 ≤ u, v ≤ ∞`. -/
noncomputable def refinedExplicitConst (u v : ℝ≥0∞) : ℝ :=
  if u ≤ 2 then
    if v ≤ u then refinedDiagConst u * 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal)
    else if 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal then
      2 ^ ((v⁻¹).toReal - 1 + (u⁻¹).toReal) * 5 ^ (2 * (1 - (u⁻¹).toReal))
    else 5 ^ (2 * (1 - (u⁻¹).toReal))
  else
    if v ≤ u then 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * 5 ^ (2 * (u⁻¹).toReal)
    else 5 ^ (2 * (u⁻¹).toReal)

/-- Definitional formula for `refinedExplicitConst`. -/
theorem refinedExplicitConst_def (u v : ℝ≥0∞) :
    refinedExplicitConst u v =
      if u ≤ 2 then
        if v ≤ u then refinedDiagConst u * 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal)
        else if 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal then
          2 ^ ((v⁻¹).toReal - 1 + (u⁻¹).toReal) * 5 ^ (2 * (1 - (u⁻¹).toReal))
        else 5 ^ (2 * (1 - (u⁻¹).toReal))
      else
        if v ≤ u then 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * 5 ^ (2 * (u⁻¹).toReal)
        else 5 ^ (2 * (u⁻¹).toReal) := by
  rw [refinedExplicitConst]

/-- Positivity of `refinedExplicitConst u v` for all `u, v : ℝ≥0∞`. -/
theorem refinedExplicitConst_pos (u v : ℝ≥0∞) : 0 < refinedExplicitConst u v := by
  rw [refinedExplicitConst_def]
  have _ := refinedDiagConst_pos u
  split_ifs <;> positivity

private lemma refined_upper_at_max {F : Type*} [Field F] [Fintype F] {u v : ℝ≥0∞}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (F_fun : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
      refinedExplicitConst u v * (Fintype.card F : ℝ) ^
        max ((v⁻¹).toReal)
          (max (1 - (u⁻¹).toReal)
            (max (2 * (v⁻¹).toReal - (u⁻¹).toReal)
              (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal))) *
        finiteLpNorm u F_fun := by
  let M : ℝ := max ((v⁻¹).toReal)
    (max (1 - (u⁻¹).toReal)
      (max (2 * (v⁻¹).toReal - (u⁻¹).toReal) (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal)))
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have lift_exp : ∀ {C α : ℝ}, 0 ≤ C → α ≤ M →
      finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
        C * (Fintype.card F : ℝ) ^ α * finiteLpNorm u F_fun →
      finiteLpNorm v (refinedHorizKakeyaMaximal F_fun) ≤
        C * (Fintype.card F : ℝ) ^ M * finiteLpNorm u F_fun :=
    fun hC hαM hb ↦ hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hαM) hC)
      (finiteLpNorm_nonneg u F_fun))
  rw [refinedExplicitConst_def]
  by_cases hu2 : u ≤ 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu2 h]
    by_cases hvu : v ≤ u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvu h]
      exact lift_exp (by have := refinedDiagConst_pos u; positivity)
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
        (lem_rd_upper_u_le_2_a hv hvu hu2 F_fun)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu]
      by_cases hslope : 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hslope h]
        exact lift_exp (by positivity) (le_max_left _ _)
          (lem_rd_upper_u_le_2_b hu hu2 (le_of_not_ge hvu) hslope F_fun)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hslope]
        exact lift_exp (by positivity) (le_max_of_le_right (le_max_left _ _))
          (lem_rd_upper_u_le_2_c hu hu2 (le_of_not_ge hslope) F_fun)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu2]
    by_cases hvu : v ≤ u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvu h]
      exact lift_exp (by positivity)
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
        (lem_rd_upper_u_ge_2_b (le_of_not_ge hu2) hv hvu F_fun)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu]
      exact lift_exp (by positivity) (le_max_of_le_right (le_max_left _ _))
        (lem_rd_upper_u_ge_2_a (le_of_not_ge hu2) (le_of_not_ge hvu) F_fun)

/-- Upper bound for the exact exponent `A_1^{rd}(u, v)` from `lem:rd-upper-u-le-2` and
`lem:rd-upper-u-ge-2`. -/
theorem refinedKakeyaExp_le_max {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    refinedKakeyaExp.{u_f} u v ≤
      max ((v⁻¹).toReal)
        (max (1 - (u⁻¹).toReal)
          (max (2 * (v⁻¹).toReal - (u⁻¹).toReal)
            (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal))) :=
  refinedKakeyaExp_le_of_estimate (le_max_of_le_left (inv_toReal_nonneg v))
    (refinedExplicitConst_pos u v) fun _ _ _ f ↦ refined_upper_at_max hu hv f

end MixedUpperBounds

/-! ### 3. Extremal Lower Bounds (`lem:rd-lb-*`, `cor:rd-universal-lower`) and `thm:exact-rd` -/

section LowerBoundsAndMainTheorem

private noncomputable def defaultHorizDir (F : Type*) [Field F] : HorizDir F 1 :=
  Projectivization.mk F (fun _ ↦ (1 : F), fun _ ↦ 0)
    (fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0))

private lemma finiteLpNorm_const_refinedDir {F : Type*} [Field F] [Fintype F]
    {v : ℝ≥0∞} (hv : 1 ≤ v) {c : ℝ} (hc : 0 ≤ c) :
    finiteLpNorm v (fun _ : RefinedDirection F 1 ↦ c) =
      c * (Fintype.card (RefinedDirection F 1) : ℝ) ^ (v⁻¹).toReal := by
  classical
  let ω₀ : RefinedDirection F 1 := refinedDirEquivProd.symm (defaultHorizDir F, 0)
  have hsmul : (fun _ : RefinedDirection F 1 ↦ c) =
      c • fun ω ↦ if ω ∈ (Finset.univ : Finset (RefinedDirection F 1)) then 1 else 0 := by
    ext ω; simp
  rw [hsmul, finiteLpNorm_smul, Real.norm_of_nonneg hc,
    finiteLpNorm_indicator_finset hv Finset.univ (Or.inl ⟨ω₀, Finset.mem_univ _⟩),
    Finset.card_univ]

/-- Point-mass lower bound `A_1^{rd}(u, v) ≥ 1 / v` (`\label{lem:rd-lb-pointmass}`). -/
theorem lem_rd_lb_pointmass {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (v⁻¹).toReal ≤ refinedKakeyaExp.{u_f} u v := by
  refine le_refinedKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p = 1 then 1 else 0
  have hfu : finiteLpNorm u f = 1 := by
    have hcongr : f = fun p ↦ if p ∈ ({1} : Finset (SymplecticHeisenberg F 1)) then 1 else 0 := by
      ext p; simp [f]
    rw [hcongr,
      finiteLpNorm_indicator_finset_complex hu {1} (Or.inl (Finset.singleton_nonempty 1))]
    simp
  let S : Finset (RefinedDirection F 1) :=
    Finset.univ.image (fun d : HorizDir F 1 ↦ refinedDirEquivProd.symm (d, 0))
  have hS_ne : S.Nonempty :=
    ⟨refinedDirEquivProd.symm (defaultHorizDir F, 0),
      Finset.mem_image.mpr ⟨defaultHorizDir F, Finset.mem_univ _, rfl⟩⟩
  have hS_card : S.card = Fintype.card F + 1 := by
    rw [Finset.card_image_of_injective _ (fun d₁ d₂ hd ↦
        (Prod.mk.inj (refinedDirEquivProd.symm.injective hd)).1),
      Finset.card_univ, card_horizDir_one]
  have hM : ∀ ω ∈ S, 1 ≤ refinedHorizKakeyaMaximal f ω := fun ω hω ↦ by
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hω
    let L : HorizLine F 1 := ⟨horizLineOfDir 1 d, isHorizLine_horizLineOfDir 1 d⟩
    have hL : refinedDir L = refinedDirEquivProd.symm (d, 0) := by
      rw [refinedDir_horizLineOfDir,
        show tSlopeOfRep (1 : SymplecticHeisenberg F 1) d.rep = 0 by simp [tSlopeOfRep_def],
        ← refinedDirEquivProd_symm_apply]
    exact (show (1 : ℝ) = ‖f 1‖ by simp [f]).trans_le
      ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_horizLineOfDir_self 1 d)).trans
        (sum_horizLine_le_refinedHorizKakeyaMaximal hL f))
  have hMv : (Fintype.card F : ℝ) ^ (v⁻¹).toReal ≤
      finiteLpNorm v (refinedHorizKakeyaMaximal f) := by
    have hind : finiteLpNorm v (fun ω : RefinedDirection F 1 ↦ if ω ∈ S then (1 : ℝ) else 0) =
        (S.card : ℝ) ^ (v⁻¹).toReal := finiteLpNorm_indicator_finset hv S (Or.inl hS_ne)
    have hmono : finiteLpNorm v (fun ω : RefinedDirection F 1 ↦ if ω ∈ S then (1 : ℝ) else 0) ≤
        finiteLpNorm v (refinedHorizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun ω ↦ by
      rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω)]
      split_ifs with hω
      · simpa using hM ω hω
      · simp
    have hle : (Fintype.card F : ℝ) ^ (v⁻¹).toReal ≤ (S.card : ℝ) ^ (v⁻¹).toReal :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by rw [hS_card]; exact_mod_cast Nat.le_succ (Fintype.card F)) (inv_toReal_nonneg v)
    exact hle.trans (hind ▸ hmono)
  exact ⟨f, by rw [hfu]; exact zero_lt_one, by simpa [hfu] using hMv⟩

/-- Single-line lower bound `A_1^{rd}(u, v) ≥ 1 - 1 / u` (`\label{lem:rd-lb-single-line}`). -/
theorem lem_rd_lb_single_line {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 - (u⁻¹).toReal ≤ refinedKakeyaExp.{u_f} u v := by
  refine le_refinedKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let L₀ : HorizLine F 1 :=
    ⟨horizLineOfDir 1 (defaultHorizDir F), isHorizLine_horizLineOfDir 1 (defaultHorizDir F)⟩
  let ω₀ : RefinedDirection F 1 := refinedDir L₀
  let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ L₀.1 then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ (u⁻¹).toReal := by
    rw [finiteLpNorm_indicator_finset_complex hu L₀.1 (Or.inl (horizLine_nonempty L₀)),
      card_horizLine_val]
  have hMω₀ : (Fintype.card F : ℝ) ≤ refinedHorizKakeyaMaximal f ω₀ := calc
    (Fintype.card F : ℝ) = ∑ _p ∈ L₀.1, (1 : ℝ) := by
        rw [Finset.sum_const, card_horizLine_val, nsmul_eq_mul, mul_one]
    _ = ∑ p ∈ L₀.1, ‖f p‖ := Finset.sum_congr rfl fun p hp ↦ by simp [f, hp]
    _ ≤ refinedHorizKakeyaMaximal f ω₀ := sum_horizLine_le_refinedHorizKakeyaMaximal rfl f
  have hMv : (Fintype.card F : ℝ) ≤ finiteLpNorm v (refinedHorizKakeyaMaximal f) := by
    have htop : refinedHorizKakeyaMaximal f ω₀ ≤
        finiteLpNorm ∞ (refinedHorizKakeyaMaximal f) := by
      simpa [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω₀)] using
        norm_apply_le_finiteLpNorm_top (refinedHorizKakeyaMaximal f) ω₀
    exact (hMω₀.trans htop).trans (finiteLpNorm_le_of_le hv le_top _)
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]; exact hMv

private noncomputable def blockingAxesSet (F : Type*) [Field F] [Fintype F] :
    Finset (SymplecticHeisenberg F 1) := by
  classical
  exact (Finset.univ.image (fun x : F ↦ SymplecticHeisenberg.mk1 x 0 0)) ∪
    (Finset.univ.image (fun y : F ↦ SymplecticHeisenberg.mk1 0 y 0))

private lemma mem_blockingAxesSet_iff {F : Type*} [Field F] [Fintype F]
    (p : SymplecticHeisenberg F 1) :
    p ∈ blockingAxesSet F ↔ p.t = 0 ∧ (p.x 0 = 0 ∨ p.y 0 = 0) := by
  classical
  rw [blockingAxesSet, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact ⟨rfl, Or.inr rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
  · rintro ⟨ht, hx | hy⟩
    · refine Or.inr ⟨p.y 0, Finset.mem_univ _, ?_⟩
      ext i <;> [exact Fin.eq_zero i ▸ hx.symm; exact Fin.eq_zero i ▸ rfl; exact ht.symm]
    · refine Or.inl ⟨p.x 0, Finset.mem_univ _, ?_⟩
      ext i <;> [exact Fin.eq_zero i ▸ rfl; exact Fin.eq_zero i ▸ hy.symm; exact ht.symm]

private lemma card_blockingAxesSet {F : Type*} [Field F] [Fintype F] :
    (blockingAxesSet F).card = 2 * Fintype.card F - 1 := by
  classical
  let Lx := Finset.univ.image (fun x : F ↦ SymplecticHeisenberg.mk1 x 0 0)
  let Ly := Finset.univ.image (fun y : F ↦ SymplecticHeisenberg.mk1 0 y 0)
  have hLx : Lx.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ by
        simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.x 0) h), Finset.card_univ]
  have hLy : Ly.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by
        simpa using congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.y 0) h), Finset.card_univ]
  have hinter : Lx ∩ Ly = {SymplecticHeisenberg.mk1 0 0 0} := by
    ext p; simp only [Lx, Ly, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hx0 : x = 0 := by
        simpa using (congrArg (fun z : SymplecticHeisenberg F 1 ↦ z.x 0) hy).symm
      subst hx0; rfl
    · rintro rfl; exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have hsum := Finset.card_union_add_card_inter Lx Ly
  rw [show Lx ∪ Ly = blockingAxesSet F by rw [blockingAxesSet], hinter, Finset.card_singleton,
    hLx, hLy] at hsum
  omega

/-- Blocking-set lower bound `A_1^{rd}(u, v) ≥ 2 / v - 1 / u` (`\label{lem:rd-lb-blocking}`)
using the axis blocking set `E = {(x, y, 0) | x = 0 ∨ y = 0}` of cardinality `2q - 1`. -/
theorem lem_rd_lb_blocking {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    2 * (v⁻¹).toReal - (u⁻¹).toReal ≤ refinedKakeyaExp.{u_f} u v := by
  refine le_refinedKakeyaExp_of_lower hu hv (by norm_num : (0 : ℝ) < 1 / 2) fun F _ _ ↦ ?_
  classical
  let E := blockingAxesSet F
  let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ E then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_ne : E.Nonempty := ⟨1, (mem_blockingAxesSet_iff 1).mpr ⟨rfl, Or.inl rfl⟩⟩
  have hfu : finiteLpNorm u f = (E.card : ℝ) ^ (u⁻¹).toReal :=
    finiteLpNorm_indicator_finset_complex hu E (Or.inl hE_ne)
  have hfu_le : finiteLpNorm u f ≤ 2 * (Fintype.card F : ℝ) ^ (u⁻¹).toReal := by
    have hE_le : (E.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) := by
      exact_mod_cast (card_blockingAxesSet (F := F) ▸ Nat.sub_le (2 * Fintype.card F) 1)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hE_le (inv_toReal_nonneg u)
    rw [Real.mul_rpow (by norm_num) hq_pos.le] at hpow
    have h2 : (2 : ℝ) ^ (u⁻¹).toReal ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (inv_toReal_le_one hu)).trans_eq
        (Real.rpow_one 2)
    rw [hfu]; exact hpow.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hq_pos.le _))
  have hM : ∀ ω : RefinedDirection F 1, 1 ≤ refinedHorizKakeyaMaximal f ω := fun ω ↦ by
    cases hω : refinedDirOneEquiv ω with
    | inl p =>
      rcases p with ⟨m, γ⟩
      let pt := SymplecticHeisenberg.mk1 0 (-γ) 0
      have hv_ne : ((fun _ : Fin 1 ↦ (1 : F)), (fun _ : Fin 1 ↦ m)) ≠ 0 :=
        fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)
      let d : HorizDir F 1 := Projectivization.mk F _ hv_ne
      let L : HorizLine F 1 := ⟨horizLineOfDir pt d, isHorizLine_horizLineOfDir pt d⟩
      have hL : refinedDir L = ω := by
        rw [refinedDir_eq_mkRefinedDir_of_mem (mem_horizLineOfDir_self pt d) hv_ne
            (horizDir_mk _ _),
          show tSlopeOfRep pt (fun _ ↦ (1 : F), fun _ ↦ m) = γ by
            simp [tSlopeOfRep_def, pt, dotProduct],
          ← refinedDirOneEquiv_symm_inl, ← hω, Equiv.symm_apply_apply]
      have hptE : pt ∈ E := (mem_blockingAxesSet_iff pt).mpr ⟨rfl, Or.inl rfl⟩
      have h1 : (1 : ℝ) = ‖f pt‖ := by
        dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hptE h), norm_one]
      exact h1.trans_le ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (mem_horizLineOfDir_self pt d)).trans (sum_horizLine_le_refinedHorizKakeyaMaximal hL f))
    | inr γ =>
      let pt := SymplecticHeisenberg.mk1 γ 0 0
      have hv_ne : ((fun _ : Fin 1 ↦ (0 : F)), (fun _ : Fin 1 ↦ (1 : F))) ≠ 0 :=
        fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0)
      let d : HorizDir F 1 := Projectivization.mk F _ hv_ne
      let L : HorizLine F 1 := ⟨horizLineOfDir pt d, isHorizLine_horizLineOfDir pt d⟩
      have hL : refinedDir L = ω := by
        rw [refinedDir_eq_mkRefinedDir_of_mem (mem_horizLineOfDir_self pt d) hv_ne
            (horizDir_mk _ _),
          show tSlopeOfRep pt (fun _ ↦ (0 : F), fun _ ↦ (1 : F)) = γ by
            simp [tSlopeOfRep_def, pt, dotProduct],
          ← refinedDirOneEquiv_symm_inr, ← hω, Equiv.symm_apply_apply]
      have hptE : pt ∈ E := (mem_blockingAxesSet_iff pt).mpr ⟨rfl, Or.inr rfl⟩
      have h1 : (1 : ℝ) = ‖f pt‖ := by
        dsimp only [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hptE h), norm_one]
      exact h1.trans_le ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (mem_horizLineOfDir_self pt d)).trans (sum_horizLine_le_refinedHorizKakeyaMaximal hL f))
  have hMv : (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal) ≤
      finiteLpNorm v (refinedHorizKakeyaMaximal f) := by
    have hmono : finiteLpNorm v (fun _ : RefinedDirection F 1 ↦ (1 : ℝ)) ≤
        finiteLpNorm v (refinedHorizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun ω ↦ by
      rw [Real.norm_of_nonneg zero_le_one,
        Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω)]
      exact hM ω
    rw [finiteLpNorm_const_refinedDir hv zero_le_one, one_mul] at hmono
    exact (card_refinedDir_rpow_ge (F := F) (inv_toReal_nonneg v)).trans hmono
  refine ⟨f, by rw [hfu]; exact Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  calc (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal - (u⁻¹).toReal) * finiteLpNorm u f
      ≤ (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal - (u⁻¹).toReal) *
          (2 * (Fintype.card F : ℝ) ^ (u⁻¹).toReal) := mul_le_mul_of_nonneg_left hfu_le (by
        positivity)
    _ = (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal - (u⁻¹).toReal) *
          (Fintype.card F : ℝ) ^ (u⁻¹).toReal := by ring
    _ = (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal) := by
        rw [← Real.rpow_add hq_pos, sub_add_cancel]
    _ ≤ finiteLpNorm v (refinedHorizKakeyaMaximal f) := hMv

/-- Constant-function lower bound `A_1^{rd}(u, v) ≥ 1 + 2 / v - 3 / u`
(`\label{lem:rd-lb-constant}`) via `F ≡ 1`. -/
theorem lem_rd_lb_constant {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal ≤ refinedKakeyaExp.{u_f} u v := by
  refine le_refinedKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let f : SymplecticHeisenberg F 1 → ℂ := fun _ ↦ 1
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ (3 * (u⁻¹).toReal) := by
    have hcongr : f = fun p ↦ if p ∈ (Finset.univ : Finset (SymplecticHeisenberg F 1))
        then 1 else 0 := by ext p; simp [f]
    rw [hcongr, finiteLpNorm_indicator_finset_complex hu Finset.univ
        (Or.inl ⟨1, Finset.mem_univ _⟩), Finset.card_univ, SymplecticHeisenberg.card_eq,
      Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    norm_num
  have hM : ∀ ω : RefinedDirection F 1, (Fintype.card F : ℝ) ≤ refinedHorizKakeyaMaximal f ω :=
    fun ω ↦ by
      obtain ⟨L, hL⟩ := exists_horizLine_refinedDir ω
      calc (Fintype.card F : ℝ) = ∑ _p ∈ L.1, (1 : ℝ) := by
            rw [Finset.sum_const, card_horizLine_val, nsmul_eq_mul, mul_one]
        _ = ∑ p ∈ L.1, ‖f p‖ := Finset.sum_congr rfl fun _ _ ↦ by simp [f]
        _ ≤ refinedHorizKakeyaMaximal f ω := sum_horizLine_le_refinedHorizKakeyaMaximal hL f
  have hMv : (Fintype.card F : ℝ) ^ (1 + 2 * (v⁻¹).toReal) ≤
      finiteLpNorm v (refinedHorizKakeyaMaximal f) := by
    have hmono : finiteLpNorm v (fun _ : RefinedDirection F 1 ↦ (Fintype.card F : ℝ)) ≤
        finiteLpNorm v (refinedHorizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun ω ↦ by
      rw [Real.norm_of_nonneg hq_pos.le,
        Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω)]
      exact hM ω
    rw [finiteLpNorm_const_refinedDir hv hq_pos.le] at hmono
    calc (Fintype.card F : ℝ) ^ (1 + 2 * (v⁻¹).toReal)
        = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (2 * (v⁻¹).toReal) := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]
      _ ≤ (Fintype.card F : ℝ) * (Fintype.card (RefinedDirection F 1) : ℝ) ^ (v⁻¹).toReal :=
          mul_le_mul_of_nonneg_left (card_refinedDir_rpow_ge (inv_toReal_nonneg v)) hq_pos.le
      _ ≤ finiteLpNorm v (refinedHorizKakeyaMaximal f) := hmono
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos, show 1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal +
    3 * (u⁻¹).toReal = 1 + 2 * (v⁻¹).toReal by ring]
  exact hMv

/-- Universal lower bound on `A_1^{rd}(u, v)` (`\label{cor:rd-universal-lower}`). -/
theorem cor_rd_universal_lower {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    max ((v⁻¹).toReal)
      (max (1 - (u⁻¹).toReal)
        (max (2 * (v⁻¹).toReal - (u⁻¹).toReal)
          (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal))) ≤
      refinedKakeyaExp.{u_f} u v :=
  max_le (lem_rd_lb_pointmass hu hv)
    (max_le (lem_rd_lb_single_line hu hv)
      (max_le (lem_rd_lb_blocking hu hv) (lem_rd_lb_constant hu hv)))

/-- **Theorem `thm:exact-rd` (`\eqref{eq:Ard-formula}`)**: exact refined-direction rank-1
Heisenberg Kakeya maximal exponent `A_1^{rd}(u, v)` for all `1 ≤ u, v ≤ ∞`. -/
theorem thm_exact_rd {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    refinedKakeyaExp.{u_f} u v =
      max ((v⁻¹).toReal)
        (max (1 - (u⁻¹).toReal)
          (max (2 * (v⁻¹).toReal - (u⁻¹).toReal)
            (1 + 2 * (v⁻¹).toReal - 3 * (u⁻¹).toReal))) :=
  le_antisymm (refinedKakeyaExp_le_max hu hv) (cor_rd_universal_lower hu hv)

/-- Attained exact exponent inequality for `refinedHorizKakeyaMaximal` with explicit constant
`refinedExplicitConst u v` for all `1 ≤ u, v ≤ ∞`. -/
theorem refinedKakeyaExp_attained {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {F : Type u_f} [Field F] [Fintype F] (f : SymplecticHeisenberg F 1 → ℂ) :
    finiteLpNorm v (refinedHorizKakeyaMaximal f) ≤
      refinedExplicitConst u v * (Fintype.card F : ℝ) ^ refinedKakeyaExp.{u_f} u v *
        finiteLpNorm u f := by
  rw [thm_exact_rd.{u_f} hu hv]
  exact refined_upper_at_max hu hv f

end LowerBoundsAndMainTheorem

end Papers.arxiv_2603_02111
