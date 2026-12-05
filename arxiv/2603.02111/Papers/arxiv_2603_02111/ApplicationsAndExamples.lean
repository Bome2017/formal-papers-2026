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

public import Papers.arxiv_2603_02111.RefinedExponent

import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Applications, Separating Examples, and Affine Kakeya Outlook

This module formalizes Sections 10 and 11 of Pham, Pinamonti, Tran, and Xue (`arXiv:2603.02111`)
over `SymplecticHeisenberg F 1`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Section 10**: `thm_Nm_refined_unexponentiated` (`1 ≤ u, v ≤ ∞`),
  `thm_Nm_refined` (`1 ≤ u < ∞`), `thm_Nm_22` (`\eqref{eq:Nm-22}`),
  `fullRefinedHeisenbergKakeya_card_ge`, and `thm_co_1mar`.
* **Section 11.1**: `heisToFin3`, `ex_affine_not_refined`, `ex_refined_not_affine`, and
  `ex_rd_l3_sharp_witness` / `ex_rd_l3_sharp`.
* **Section 11.2**: `omega1Set`, `omega2Set`, `omega1Set_card_le`, `proj3OfRefinedDir`,
  `nonHorizParam`, `nonHorizParam_eq_zero_iff`, `basepoint_avoidance_of_mem_omega2Set`,
  `straightenMap`, `straightenMap_line_isHorizLine`, `muSlice`, and slice lower bounds.

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Theorems 1.8 (Eqs. (10)–(11)) and 1.9,
  Sections 10–11.2.
-/

public section

namespace Papers.arxiv_2603_02111

open MeasureTheory
open scoped ENNReal Papers.arxiv_2603_02111

universe u_f

/-! ### 1. Combinatorial Applications (Section 10) -/

section CombinatorialApplications

private lemma card_inter_eq_sum_indicator {F : Type*}
    [DecidableEq (SymplecticHeisenberg F 1)] (E L : Finset (SymplecticHeisenberg F 1)) :
    ((E ∩ L).card : ℝ) = ∑ p ∈ L, ‖if p ∈ E then (1 : ℂ) else 0‖ := by
  rw [show (∑ p ∈ L, ‖if p ∈ E then (1 : ℂ) else 0‖) = ∑ p ∈ L, if p ∈ E then (1 : ℝ) else 0
    from Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

private lemma nonempty_of_omega_hyp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {Ω : Finset (RefinedDirection F 1)} {E : Finset (SymplecticHeisenberg F 1)} {m : ℕ}
    (hm : 1 ≤ m) (hΩ : Ω.Nonempty)
    (hcover : ∀ ω ∈ Ω, ∃ L : HorizLine F 1, refinedDir L = ω ∧ m ≤ (E ∩ L.1).card) :
    E.Nonempty := by
  obtain ⟨ω, hω⟩ := hΩ; obtain ⟨L, -, hcard⟩ := hcover ω hω
  exact (Finset.card_pos.mp (lt_of_lt_of_le hm hcard)).imp fun _ hp ↦ (Finset.mem_inter.mp hp).1

private lemma maximal_ge_of_omega_cover {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {v : ℝ≥0∞} (hv : 1 ≤ v) {Ω : Finset (RefinedDirection F 1)}
    {E : Finset (SymplecticHeisenberg F 1)} {m : ℕ} (hΩ : Ω.Nonempty)
    (hcover : ∀ ω ∈ Ω, ∃ L : HorizLine F 1, refinedDir L = ω ∧ m ≤ (E ∩ L.1).card) :
    (m : ℝ) * (Ω.card : ℝ) ^ (v⁻¹).toReal ≤
      finiteLpNorm v (refinedHorizKakeyaMaximal fun p ↦ if p ∈ E then (1 : ℂ) else 0) := by
  classical
  let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ E then 1 else 0
  have hM_ge : ∀ ω ∈ Ω, (m : ℝ) ≤ refinedHorizKakeyaMaximal f ω := fun ω hω ↦ by
    obtain ⟨L, hL, hmL⟩ := hcover ω hω
    exact ((Nat.cast_le.mpr hmL).trans_eq (card_inter_eq_sum_indicator E L.1)).trans
      (sum_horizLine_le_refinedHorizKakeyaMaximal hL f)
  have hind : finiteLpNorm v (fun ω : RefinedDirection F 1 ↦ if ω ∈ Ω then (m : ℝ) else 0) =
      (m : ℝ) * (Ω.card : ℝ) ^ (v⁻¹).toReal := by
    rw [show (fun ω : RefinedDirection F 1 ↦ if ω ∈ Ω then (m : ℝ) else 0) =
        (m : ℝ) • fun ω ↦ if ω ∈ Ω then (1 : ℝ) else 0 from funext fun ω ↦ by
          by_cases hω : ω ∈ Ω <;> simp [hω],
      finiteLpNorm_smul, Real.norm_natCast, finiteLpNorm_indicator_finset hv Ω (Or.inl hΩ)]
  rw [← hind]; refine finiteLpNorm_mono_of_le fun ω ↦ ?_
  rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f ω)]
  by_cases hω : ω ∈ Ω
  · simpa [hω] using hM_ge ω hω
  · simp [hω, refinedHorizKakeyaMaximal_nonneg]

/-- Unexponentiated incidence lower bound (`Section 10`) valid for all `1 ≤ u, v ≤ ∞`
(with `Ω.Nonempty ∨ v ≠ ∞` so `|Ω|^{1/v}` matches `‖1_Ω‖_v`). -/
theorem thm_Nm_refined_unexponentiated {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {F : Type u_f} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
    (m : ℕ) (hm1 : 1 ≤ m) (_hmq : m ≤ Fintype.card F) (hΩv : Ω.Nonempty ∨ v ≠ ∞)
    (hcover : ∀ ω ∈ Ω, ∃ L : HorizLine F 1, refinedDir L = ω ∧ m ≤ (E ∩ L.1).card) :
    (m : ℝ) * (Ω.card : ℝ) ^ (v⁻¹).toReal ≤
      refinedExplicitConst u v * (Fintype.card F : ℝ) ^ refinedKakeyaExp.{u_f} u v *
        (E.card : ℝ) ^ (u⁻¹).toReal := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · have hv_pos : 0 < (v⁻¹).toReal := ENNReal.toReal_inv v ▸ inv_pos.mpr
      (ENNReal.toReal_pos (zero_lt_one.trans_le hv).ne' (hΩv.resolve_left (by simp)))
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow hv_pos.ne', mul_zero]
    have hC := refinedExplicitConst_pos u v; positivity
  · have hE_ne : E.Nonempty := nonempty_of_omega_hyp hm1 hΩ_ne hcover
    let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ E then 1 else 0
    have hup := refinedKakeyaExp_attained.{u_f} hu hv f
    rw [finiteLpNorm_indicator_finset_complex hu E (Or.inl hE_ne)] at hup
    exact (maximal_ge_of_omega_cover hv hΩ_ne hcover).trans hup

/-- **Theorem `thm:Nm-refined` (`\eqref{eq:Nm-uv-lower}`)**: quantitative incidence lower bound
`|E| ≥ c * m^u * |Ω|^{u/v} * q^{-u A_1^{rd}(u, v)}` for all `1 ≤ u < ∞` and `1 ≤ v ≤ ∞`. -/
theorem thm_Nm_refined {u v : ℝ≥0∞} (hu : 1 ≤ u) (hu_top : u ≠ ∞) (hv : 1 ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type u_f} [Field F] [Fintype F] [DecidableEq F]
      (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
      (m : ℕ), 1 ≤ m → m ≤ Fintype.card F → (Ω.Nonempty ∨ v ≠ ∞) →
      (∀ ω ∈ Ω, ∃ L : HorizLine F 1, refinedDir L = ω ∧ m ≤ (E ∩ L.1).card) →
      c * (m : ℝ) ^ u.toReal * (Ω.card : ℝ) ^ (u.toReal * (v⁻¹).toReal) *
        (Fintype.card F : ℝ) ^ (-(u.toReal * refinedKakeyaExp.{u_f} u v)) ≤
        (E.card : ℝ) := by
  let C := refinedExplicitConst u v; have hC : 0 < C := refinedExplicitConst_pos u v
  refine ⟨C ^ (-u.toReal), Real.rpow_pos_of_pos hC _, fun {F} _ _ _ Ω E m hm1 hmq hΩv hc ↦ ?_⟩
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pos : 0 < u.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hu).ne' hu_top
  have hrpow := Real.rpow_le_rpow (by positivity)
    (thm_Nm_refined_unexponentiated.{u_f} hu hv Ω E m hm1 hmq hΩv hc) hu_pos.le
  rw [Real.mul_rpow (Nat.cast_nonneg m) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg Ω.card), mul_comm ((v⁻¹).toReal) u.toReal,
    Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le,
    ← Real.rpow_mul (Nat.cast_nonneg E.card),
    show (u⁻¹).toReal * u.toReal = 1 by rw [ENNReal.toReal_inv, inv_mul_cancel₀ hu_pos.ne'],
    Real.rpow_one] at hrpow
  let q := (Fintype.card F : ℝ); let α := refinedKakeyaExp.{u_f} u v
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hC.le (-u.toReal)))
    (Real.rpow_nonneg hq_pos.le (-(u.toReal * α)))
  have hid : (C ^ (-u.toReal) * C ^ u.toReal) * (q ^ (α * u.toReal) * q ^ (-(u.toReal * α))) *
      (E.card : ℝ) = (E.card : ℝ) := by
    rw [← Real.rpow_add hC, neg_add_cancel, Real.rpow_zero, ← Real.rpow_add hq_pos,
      mul_comm α u.toReal, add_neg_cancel, Real.rpow_zero, one_mul, one_mul]
  linarith

/-- Explicit `(u, v) = (2, 2)` combinatorial lower bound (`\eqref{eq:Nm-22}`):
`|E| ≥ (1 / 25) * m^2 * |Ω| / q`. -/
theorem thm_Nm_22 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
    (m : ℕ) (hm1 : 1 ≤ m) (_hmq : m ≤ Fintype.card F)
    (hcover : ∀ ω ∈ Ω, ∃ L : HorizLine F 1, refinedDir L = ω ∧ m ≤ (E ∩ L.1).card) :
    (1 / 25 : ℝ) * ((m : ℝ) ^ 2 * (Ω.card : ℝ) / (Fintype.card F : ℝ)) ≤ (E.card : ℝ) := by
  classical
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp
  · have hE_ne : E.Nonempty := nonempty_of_omega_hyp hm1 hΩ_ne hcover
    let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ E then 1 else 0
    have hlhs_sq := pow_le_pow_left₀ (by positivity)
      (maximal_ge_of_omega_cover one_le_two hΩ_ne hcover) 2
    rw [mul_pow, ← Real.rpow_natCast ((Ω.card : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℝ≥0∞)⁻¹).toReal * ((2 : ℕ) : ℝ) = 1 by rw [ENNReal.toReal_inv]; norm_num,
      Real.rpow_one] at hlhs_sq
    have hup_sq := pow_le_pow_left₀ (finiteLpNorm_nonneg 2 _) (thm_sr_l2_bound f) 2
    rw [finiteLpNorm_indicator_finset_complex one_le_two E (Or.inl hE_ne),
      show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by rw [ENNReal.toReal_inv]; norm_num,
      mul_pow, mul_pow, ← Real.rpow_natCast ((Fintype.card F : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_natCast ((E.card : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg E.card)] at hup_sq
    norm_num at hup_sq
    linarith [div_le_div_of_nonneg_right (hlhs_sq.trans hup_sq) hq_pos.le,
      show 25 * (Fintype.card F : ℝ) * (E.card : ℝ) / (Fintype.card F : ℝ) =
        25 * (E.card : ℝ) by field_simp [hq_pos.ne']]

/-- Any full-direction horizontal Heisenberg Kakeya set `E` in `SymplecticHeisenberg F 1`
has cardinality at least `(1 / 25) * |F|^3`. -/
theorem fullRefinedHeisenbergKakeya_card_ge {F : Type*} [Field F] [Fintype F]
    (E : Set (SymplecticHeisenberg F 1)) [Fintype E]
    (hE : IsFullRefinedHeisenbergKakeya E) :
    (1 / 25 : ℝ) * (Fintype.card F : ℝ) ^ 3 ≤ (Fintype.card E : ℝ) := by
  classical
  rw [isFullRefinedHeisenbergKakeya_def] at hE
  let Efin : Finset (SymplecticHeisenberg F 1) := E.toFinset
  have hcover : ∀ ω ∈ (Finset.univ : Finset (RefinedDirection F 1)),
      ∃ L : HorizLine F 1, refinedDir L = ω ∧ Fintype.card F ≤ (Efin ∩ L.1).card := fun ω _ ↦ by
    obtain ⟨L, hL, hLE⟩ := hE ω
    exact ⟨L, hL, by
      rw [Finset.inter_eq_right.mpr fun p hp ↦ Set.mem_toFinset.mpr (hLE hp), card_horizLine_val]⟩
  have h22 := thm_Nm_22 Finset.univ Efin (Fintype.card F) Fintype.card_pos le_rfl hcover
  rw [Finset.card_univ, card_refinedDirection_one, Set.toFinset_card] at h22
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge : (Fintype.card F : ℝ) ^ 3 ≤ (Fintype.card F : ℝ) ^ 2 *
      ((Fintype.card F ^ 2 + Fintype.card F : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [le_div_iff₀ hq_pos]; push_cast; nlinarith [sq_nonneg (Fintype.card F : ℝ)]
  exact (mul_le_mul_of_nonneg_left hcard_ge (by norm_num)).trans h22

private lemma refinedKakeyaExp_dual_s {s : ℝ} (hs : 2 ≤ s) :
    let u : ℝ≥0∞ := ENNReal.ofReal (s / (s - 1)); let v : ℝ≥0∞ := ENNReal.ofReal s
    1 ≤ u ∧ 1 ≤ v ∧ v ≠ ∞ ∧ u ≠ ∞ ∧ (u⁻¹).toReal = 1 - 1 / s ∧
      refinedKakeyaExp.{u_f} u v = 1 / s ∧ refinedExplicitConst u v = 5 ^ (2 / s) := by
  intro u v
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hs1 : 0 < s - 1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) hs)
  have hu1 : 1 ≤ u := ENNReal.one_le_ofReal.mpr ((one_le_div hs1).mpr (by linarith))
  have hu2 : u ≤ 2 := (ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ hs1).mpr (by linarith) : s / (s - 1) ≤ 2)).trans_eq (by norm_num)
  have hv1 : 1 ≤ v := ENNReal.one_le_ofReal.mpr (by linarith)
  have hu_inv : (u⁻¹).toReal = 1 - 1 / s := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]; field_simp
  have hv_inv : (v⁻¹).toReal = 1 / s := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hs0.le, one_div]
  have hslope : 1 - (u⁻¹).toReal ≤ (v⁻¹).toReal := by rw [hu_inv, hv_inv]; linarith
  have hexp : refinedKakeyaExp.{u_f} u v = 1 / s := by
    rw [thm_exact_rd.{u_f} hu1 hv1, hu_inv, hv_inv]
    have h2s : 2 * (1 / s) ≤ 1 := by rw [← div_eq_mul_one_div, div_le_one hs0]; exact hs
    exact le_antisymm (max_le le_rfl (max_le (by linarith) (max_le (by linarith) (by linarith))))
      (le_max_left _ _)
  have hconst : refinedExplicitConst u v = 5 ^ (2 / s) := by
    rw [refinedExplicitConst_def, ite_eq_left_iff.mpr fun h ↦ absurd hu2 h]
    rcases hs.eq_or_lt with rfl | hs_gt2
    · have hvu : v ≤ u := by dsimp only [u, v]; norm_num
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hvu h, hu_inv, hv_inv,
        refinedDiagConst_of_le_two hu2, hu_inv]; norm_num
    · have huv_lt : s / (s - 1) < s := (div_lt_iff₀ hs1).mpr (by nlinarith)
      have hvu : ¬ v ≤ u := fun hle ↦ by
        have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvu,
        ite_eq_left_iff.mpr fun h ↦ absurd hslope h, hu_inv, hv_inv,
        show 1 / s - 1 + (1 - 1 / s) = 0 by ring, Real.rpow_zero, one_mul,
        show 2 * (1 - (1 - 1 / s)) = 2 / s by ring]
  exact ⟨hu1, hv1, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, hu_inv, hexp, hconst⟩

/-- **Theorem `co-1mar`**: higher-moment estimate
`∑ ω, M_E(ω)^s ≤ 25^s * q * |E|^(s - 1)` for all `2 ≤ s < ∞`. -/
theorem thm_co_1mar {s : ℝ} (hs : 2 ≤ s) {F : Type u_f} [Field F] [Fintype F] [DecidableEq F]
    (E : Finset (SymplecticHeisenberg F 1)) :
    ∑ ω : RefinedDirection F 1,
        (refinedHorizKakeyaMaximal (fun p ↦ if p ∈ E then (1 : ℂ) else 0) ω) ^ s ≤
      25 ^ s * (Fintype.card F : ℝ) * (E.card : ℝ) ^ (s - 1) := by
  let u : ℝ≥0∞ := ENNReal.ofReal (s / (s - 1)); let v : ℝ≥0∞ := ENNReal.ofReal s
  obtain ⟨hu1, hv1, hv_top, hu_top, hu_inv, hexp, hconst⟩ := refinedKakeyaExp_dual_s.{u_f} hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hv0 : v ≠ 0 := (zero_lt_one.trans_le hv1).ne'
  have hv_toReal : v.toReal = s := ENNReal.toReal_ofReal hs0.le
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f : SymplecticHeisenberg F 1 → ℂ := fun p ↦ if p ∈ E then 1 else 0
  have hatt := refinedKakeyaExp_attained.{u_f} hu1 hv1 f
  rw [finiteLpNorm_indicator_finset_complex hu1 E (Or.inr hu_top), hexp, hconst] at hatt
  have hrpow := Real.rpow_le_rpow (finiteLpNorm_nonneg v _) hatt hs0.le
  rw [← hv_toReal, finiteLpNorm_rpow_eq_sum hv0 hv_top, hv_toReal] at hrpow
  simp_rw [Real.norm_of_nonneg (refinedHorizKakeyaMaximal_nonneg f _)] at hrpow
  refine hrpow.trans ?_
  rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hq_pos.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg E.card) _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul (Nat.cast_nonneg E.card),
    div_mul_cancel₀ _ hs0.ne', one_div_mul_cancel hs0.ne', Real.rpow_one, hu_inv,
    show (1 - 1 / s) * s = s - 1 by field_simp, show (5 : ℝ) ^ (2 : ℝ) = 25 by norm_num]
  have h25 : (25 : ℝ) ≤ (25 : ℝ) ^ s := (Real.rpow_one 25).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h25 hq_pos.le)
    (Real.rpow_nonneg (Nat.cast_nonneg E.card) _)

end CombinatorialApplications

/-! ### 2. Separating Examples and $\ell^3$ Sharpness (Section 11.1) -/

section DistinguishingExamples

/-- Coordinate equivalence identifying `SymplecticHeisenberg F 1` with `Fin 3 → F` via
`p ↦ ![p.x 0, p.y 0, p.t]`. -/
def heisToFin3 {F : Type*} : SymplecticHeisenberg F 1 ≃ (Fin 3 → F) where
  toFun p := ![p.x 0, p.y 0, p.t]
  invFun v := SymplecticHeisenberg.mk1 (v 0) (v 1) (v 2)
  left_inv p := by ext i <;> first | simp [Fin.eq_zero i] | rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Definitional formula for `heisToFin3`. -/
theorem heisToFin3_def {F : Type*} :
    (heisToFin3 : SymplecticHeisenberg F 1 → (Fin 3 → F)) = fun p ↦ ![p.x 0, p.y 0, p.t] := by
  ext p i; rw [heisToFin3]; rfl

@[simp] theorem heisToFin3_apply {F : Type*} (p : SymplecticHeisenberg F 1) :
    heisToFin3 p = ![p.x 0, p.y 0, p.t] := by rw [heisToFin3]; rfl

@[simp] theorem heisToFin3_symm_apply {F : Type*} (v : Fin 3 → F) :
    heisToFin3.symm v = SymplecticHeisenberg.mk1 (v 0) (v 1) (v 2) := by rw [heisToFin3]; rfl

/-- **Example `ex:affine-not-refined`**: removing a single vertical fiber `S_{ω₀}` yields a
set `E = S_{ω₀}ᶜ` whose image in `Fin 3 → F` is affine Kakeya, yet `E` fails to be a full
refined-direction horizontal Heisenberg Kakeya set at direction `ω₀`. -/
theorem ex_affine_not_refined {F : Type*} [Field F] [Fintype F]
    (ω₀ : RefinedDirection F 1) :
    let S : Set (SymplecticHeisenberg F 1) := match refinedDirOneEquiv ω₀ with
      | Sum.inl (_, γ₀) => { p | p.x 0 = 0 ∧ p.y 0 = -γ₀ }
      | Sum.inr γ₀ => { p | p.x 0 = γ₀ ∧ p.y 0 = 0 }
    let E : Set (SymplecticHeisenberg F 1) := Sᶜ
    ¬ IsFullRefinedHeisenbergKakeya E ∧ IsAffineKakeya (heisToFin3 '' E) := by
  classical
  intro S E
  let pt : F → SymplecticHeisenberg F 1 := match refinedDirOneEquiv ω₀ with
    | Sum.inl (_, γ₀) => fun t ↦ SymplecticHeisenberg.mk1 0 (-γ₀) t
    | Sum.inr γ₀ => fun t ↦ SymplecticHeisenberg.mk1 γ₀ 0 t
  refine ⟨?_, ?_⟩
  · intro hfull; rw [isFullRefinedHeisenbergKakeya_def] at hfull
    obtain ⟨L, hLω, hLE⟩ := hfull ω₀
    have hmem_of : ∀ τ, pt τ ∈ L.1 → False := fun τ hptL ↦ hLE hptL <| by
      cases hω₀ : refinedDirOneEquiv ω₀ <;> simp [S, pt, hω₀]
    cases hω₀ : refinedDirOneEquiv ω₀ with
    | inl _ =>
      obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_nonvertical_param
        (hLω.trans ((Equiv.eq_symm_apply _).mpr hω₀))
      exact hmem_of τ <| hτ ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [pt, hω₀]⟩
    | inr _ =>
      obtain ⟨τ, hτ, -⟩ := horizLinesWithRefinedDir_vertical_param
        (hLω.trans ((Equiv.eq_symm_apply _).mpr hω₀))
      exact hmem_of τ <| hτ ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [pt, hω₀]⟩
  · rw [isAffineKakeya_iff_forall_ne_zero]; intro v hv; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    let Y := { y : Fin 3 → F // y i₀ = 0 }
    let eY : Y ≃ ({ j : Fin 3 // j ≠ i₀ } → F) :=
      { toFun := fun y j ↦ y.1 j.1
        invFun := fun w ↦ ⟨fun j ↦ if h : j = i₀ then 0 else w ⟨j, h⟩, by simp⟩
        left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
          by_cases hj : j = i₀ <;> simp [hj, y.2]
        right_inv := fun w ↦ funext fun j ↦ by simp [j.2] }
    have hlt_card : Fintype.card F < Fintype.card Y := by
      have hcard_j : Fintype.card { j : Fin 3 // j ≠ i₀ } = 2 := by fin_cases i₀ <;> decide
      have h1 : 1 < Fintype.card F := Fintype.one_lt_card
      rw [Fintype.card_congr eY, Fintype.card_fun, hcard_j, sq]; nlinarith
    have hmemS : ∀ p ∈ S, p = pt p.t := fun p hp ↦ by
      cases hω₀ : refinedDirOneEquiv ω₀ <;>
      · simp only [S, hω₀, Set.mem_ofPred_eq] at hp; simp only [pt, hω₀]
        ext i <;> [exact Fin.eq_zero i ▸ hp.1; exact Fin.eq_zero i ▸ hp.2; rfl]
    let φ : F → Y := fun t ↦
      ⟨heisToFin3 (pt t) - ((heisToFin3 (pt t) i₀) / v i₀) • v, by
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi₀]⟩
    have hsdiff : (Finset.univ \ Finset.univ.image φ).Nonempty := Finset.sdiff_nonempty.mpr
      fun hsub ↦ by
        have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
        rw [Finset.card_univ] at this; omega
    obtain ⟨y, hy⟩ := hsdiff; refine ⟨y.1, fun z hz ↦ ?_⟩
    obtain ⟨s, rfl⟩ := mem_affineLineSet_iff.mp hz
    refine ⟨heisToFin3.symm (y.1 + s • v), ?_, heisToFin3.apply_symm_apply _⟩
    intro hpS
    have hcoord : y.1 + s • v = heisToFin3 (pt (heisToFin3.symm (y.1 + s • v)).t) := by
      rw [← hmemS _ hpS, heisToFin3.apply_symm_apply]
    have hs_eq : s = heisToFin3 (pt (heisToFin3.symm (y.1 + s • v)).t) i₀ / v i₀ :=
      eq_div_of_mul_eq hi₀ <| by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y.2, zero_add] using
          congrFun hcoord i₀
    exact (Finset.mem_sdiff.mp hy).2 <| (Subtype.ext (by
      dsimp only [φ]; rw [← hs_eq, ← hcoord, add_sub_cancel_right]) :
      y = φ (heisToFin3.symm (y.1 + s • v)).t) ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)

private lemma two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2; have hns : (2 : ℕ) • (1 : F) = 0 := by simpa [nsmul_eq_mul] using h2
  rcases (Nat.dvd_prime Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hns) with h1 | h2ord
  · exact one_ne_zero (by rw [← one_nsmul (1 : F), ← h1, addOrderOf_nsmul_eq_zero])
  · exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (h2ord ▸ addOrderOf_dvd_card))) hodd

private lemma two_mul_card_squares_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    2 * (Finset.univ.image (fun u : F ↦ u ^ 2)).card = Fintype.card F + 1 := by
  let Sq : Finset F := Finset.univ.image (fun u : F ↦ u ^ 2)
  have h0 : (0 : F) ∈ Sq := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun u : F ↦ u ^ 2) (s := (Finset.univ : Finset F)) (t := Sq)
    fun u _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u)
  rw [Finset.card_univ, ← Finset.add_sum_erase Sq _ h0,
    show (Finset.univ.filter (fun u : F ↦ u ^ 2 = 0)).card = 1 by
      rw [show Finset.univ.filter (fun u : F ↦ u ^ 2 = 0) = {0} by ext u; simp,
        Finset.card_singleton]] at hpart
  have hfib_nz : ∀ z ∈ Sq.erase 0, (Finset.univ.filter (fun u : F ↦ u ^ 2 = z)).card = 2 := by
    intro z hz; obtain ⟨hz0, hzSq⟩ := Finset.mem_erase.mp hz
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hzSq
    have hu0 : u ≠ 0 := fun h ↦ hz0 (by simp [h])
    have hne : u ≠ -u := fun h ↦ h2 ((mul_eq_zero.mp (by linear_combination h)).resolve_right hu0)
    rw [show Finset.univ.filter (fun v : F ↦ v ^ 2 = u ^ 2) = {u, -u} by
        ext v; simp [sq_eq_sq_iff_eq_or_eq_neg], Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfib_nz, Finset.sum_const, smul_eq_mul, mul_comm] at hpart
  have hsq := (Finset.card_erase_add_one h0).symm
  dsimp only [Sq] at hpart hsq; omega

/-- **Example `ex:refined-not-affine`**: for any finite field `F` of odd cardinality `> 3`,
the union of explicit horizontal lines `L_{[1:m:γ]}` and `L_{[0:1:γ]}` is a full
refined-direction horizontal Heisenberg Kakeya set, yet its image in `Fin 3 → F` contains no
vertical affine line and hence is not affine Kakeya. -/
theorem ex_refined_not_affine {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (h3 : 3 < Fintype.card F) :
    let L : RefinedDirection F 1 → Set (SymplecticHeisenberg F 1) := fun ω ↦
      match refinedDirOneEquiv ω with
      | Sum.inl (m, γ) =>
        { p | ∃ x : F, p = SymplecticHeisenberg.mk1 x (m * x - γ) (m ^ 2 + γ * x) }
      | Sum.inr γ =>
        { p | ∃ y : F, p = SymplecticHeisenberg.mk1 γ y (γ * y) }
    let E : Set (SymplecticHeisenberg F 1) := ⋃ ω, L ω
    IsFullRefinedHeisenbergKakeya E ∧ ¬ IsAffineKakeya (heisToFin3 '' E) := by
  classical
  intro L E; refine ⟨?_, ?_⟩
  · rw [isFullRefinedHeisenbergKakeya_def]; intro ω
    cases hω : refinedDirOneEquiv ω with
    | inl p =>
      rcases p with ⟨m, γ⟩; let pt := SymplecticHeisenberg.mk1 0 (-γ) (m ^ 2)
      let v : (Fin 1 → F) × (Fin 1 → F) := (fun _ ↦ 1, fun _ ↦ m)
      have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.fst h) 0)
      refine ⟨⟨horizLine pt v, horizLineOfDir_mk pt v hv ▸ isHorizLine_horizLineOfDir _ _⟩,
        by rw [refinedDir_horizLine pt _ _ hv,
          show tSlopeOfRep pt v = γ by simp [tSlopeOfRep_def, pt, v, dotProduct],
          ← refinedDirOneEquiv_symm_inl, ← hω, Equiv.symm_apply_apply], fun q hq ↦ ?_⟩
      obtain ⟨x, rfl⟩ := mem_horizLine_iff.mp (Finset.mem_coe.mp hq)
      refine Set.mem_iUnion.mpr ⟨ω, ?_⟩; simp only [L, hω, Set.mem_ofPred_eq]
      exact ⟨x, SymplecticHeisenberg.ext (by ext i; simp [pt, v, Fin.eq_zero i])
        (by ext i; rw [Fin.eq_zero i]; simp [pt, v]; ring) (by simp [pt, v, dotProduct])⟩
    | inr γ =>
      let pt := SymplecticHeisenberg.mk1 γ 0 0
      let v : (Fin 1 → F) × (Fin 1 → F) := (fun _ ↦ 0, fun _ ↦ 1)
      have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd h) 0)
      refine ⟨⟨horizLine pt v, horizLineOfDir_mk pt v hv ▸ isHorizLine_horizLineOfDir _ _⟩,
        by rw [refinedDir_horizLine pt _ _ hv,
          show tSlopeOfRep pt v = γ by simp [tSlopeOfRep_def, pt, v, dotProduct],
          ← refinedDirOneEquiv_symm_inr, ← hω, Equiv.symm_apply_apply], fun q hq ↦ ?_⟩
      obtain ⟨y, rfl⟩ := mem_horizLine_iff.mp (Finset.mem_coe.mp hq)
      refine Set.mem_iUnion.mpr ⟨ω, ?_⟩; simp only [L, hω, Set.mem_ofPred_eq]
      exact ⟨y, SymplecticHeisenberg.ext (by ext i; simp [pt, v, Fin.eq_zero i])
        (by ext i; simp [pt, v, Fin.eq_zero i]) (by simp [pt, v, dotProduct])⟩
  · intro haff; rw [isAffineKakeya_iff_forall_ne_zero] at haff
    let v : Fin 3 → F := ![0, 0, 1]
    obtain ⟨y, hy⟩ := haff v (fun h ↦ one_ne_zero (congrFun h 2))
    let x₀ := y 0; let y₀ := y 1
    let T : Finset F := Finset.univ.filter (fun t : F ↦ SymplecticHeisenberg.mk1 x₀ y₀ t ∈ E)
    have hT_card : T.card = Fintype.card F := by
      have hTall : ∀ t : F, t ∈ T := fun t ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, by
        have hz : ![x₀, y₀, t] ∈ affineLineSet y v :=
          mem_affineLineSet_iff.mpr ⟨t - y 2, funext fun i ↦ by fin_cases i <;> simp [v] <;> rfl⟩
        obtain ⟨p, hpE, hp_eq⟩ := hy hz
        rwa [show SymplecticHeisenberg.mk1 x₀ y₀ t = p by
          rw [← heisToFin3.symm_apply_apply p, hp_eq]; rfl]⟩
      rw [Finset.eq_univ_iff_forall.mpr hTall, Finset.card_univ]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
    let Sq : Finset F := Finset.univ.image (fun u : F ↦ u ^ 2)
    let shift : F → F := fun s ↦ s - x₀ * y₀ - (x₀ ^ 2 / 2) ^ 2
    have hT_sub : T ⊆ insert (x₀ * y₀) (Sq.image shift) := by
      intro t ht; obtain ⟨ω, hωE⟩ := Set.mem_iUnion.mp (Finset.mem_filter.mp ht).2
      cases hω : refinedDirOneEquiv ω with
      | inl q =>
        rcases q with ⟨m, γ⟩; simp only [L, hω, Set.mem_ofPred_eq] at hωE; obtain ⟨x, hx⟩ := hωE
        have hx0 : x = x₀ := by simpa using (congrArg (·.x 0) hx).symm
        have hy0 : y₀ = m * x₀ - γ := by simpa [hx0] using congrArg (·.y 0) hx
        have ht0 : t = m ^ 2 + γ * x₀ := by simpa [hx0] using congrArg (·.t) hx
        rw [show t = shift ((m + x₀ ^ 2 / 2) ^ 2) by
          rw [ht0, show γ = m * x₀ - y₀ by rw [hy0]; ring]
          dsimp only [shift]; field_simp [h2]; ring]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      | inr γ =>
        simp only [L, hω, Set.mem_ofPred_eq] at hωE; obtain ⟨yy, hyy⟩ := hωE
        have hγ0 : γ = x₀ := by simpa using (congrArg (·.x 0) hyy).symm
        have hyy0 : yy = y₀ := by simpa using (congrArg (·.y 0) hyy).symm
        rw [show t = x₀ * y₀ by simpa [hγ0, hyy0] using congrArg (·.t) hyy]
        exact Finset.mem_insert_self _ _
    have hcard_le := (Finset.card_le_card hT_sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
    have h2sq : 2 * Sq.card = Fintype.card F + 1 := two_mul_card_squares_eq h2
    omega

/-- Witness computation for **Example `ex:rd-l3-sharp`**: on `F_fun ≡ 1`,
`‖F_fun‖_{ℓ^3} = q` and `‖M^{rd} F_fun‖_{ℓ^3} = q * |D_1|^{1/3} ≥ q^{5/3}`. -/
theorem ex_rd_l3_sharp_witness {F : Type*} [Field F] [Fintype F] :
    let F_fun : SymplecticHeisenberg F 1 → ℂ := fun _ ↦ 1
    finiteLpNorm 3 F_fun = (Fintype.card F : ℝ) ∧
      finiteLpNorm 3 (refinedHorizKakeyaMaximal F_fun) =
        (Fintype.card F : ℝ) * (Fintype.card (RefinedDirection F 1) : ℝ) ^ (1 / 3 : ℝ) ∧
      (Fintype.card F : ℝ) ^ (5 / 3 : ℝ) ≤
        finiteLpNorm 3 (refinedHorizKakeyaMaximal F_fun) := by
  classical
  intro F_fun; have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h3_inv : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by rw [ENNReal.toReal_inv]; norm_num
  have hF : finiteLpNorm 3 F_fun = (Fintype.card F : ℝ) := by
    rw [show F_fun = fun p ↦ if p ∈ (Finset.univ : Finset (SymplecticHeisenberg F 1))
          then (1 : ℂ) else 0 by ext; simp [F_fun],
      finiteLpNorm_indicator_finset_complex (by norm_num) Finset.univ
        (Or.inl ⟨1, Finset.mem_univ _⟩), Finset.card_univ, SymplecticHeisenberg.card_one,
      Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, h3_inv]; norm_num
  have hM_val : ∀ ω : RefinedDirection F 1,
      refinedHorizKakeyaMaximal F_fun ω = (Fintype.card F : ℝ) := fun ω ↦ by
    obtain ⟨L, hL⟩ := exists_horizLine_refinedDir ω
    exact le_antisymm ((refinedHorizKakeyaMaximal_le_iff _ _).mpr fun _ _ ↦ by
      simp [F_fun, card_horizLine_val]) ((by simp [F_fun, card_horizLine_val] :
      (Fintype.card F : ℝ) = ∑ p ∈ L.1, ‖F_fun p‖).trans_le
      (sum_horizLine_le_refinedHorizKakeyaMaximal hL F_fun))
  have hM : finiteLpNorm 3 (refinedHorizKakeyaMaximal F_fun) =
      (Fintype.card F : ℝ) * (Fintype.card (RefinedDirection F 1) : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show refinedHorizKakeyaMaximal F_fun = (Fintype.card F : ℝ) •
          fun ω : RefinedDirection F 1 ↦
            if ω ∈ (Finset.univ : Finset (RefinedDirection F 1)) then (1 : ℝ) else 0 by
          ext ω; simp [hM_val ω],
      finiteLpNorm_smul, Real.norm_natCast, finiteLpNorm_indicator_finset (by norm_num)
        Finset.univ (Or.inl ⟨refinedDirOneEquiv.symm (Sum.inr 0), Finset.mem_univ _⟩),
      Finset.card_univ, h3_inv]
  have hge : (Fintype.card F : ℝ) ^ (5 / 3 : ℝ) ≤
      finiteLpNorm 3 (refinedHorizKakeyaMaximal F_fun) := by
    rw [hM]
    have hdir : (Fintype.card F : ℝ) ^ (2 : ℝ) ≤ (Fintype.card (RefinedDirection F 1) : ℝ) := by
      rw [card_refinedDirection_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast; linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hdir (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul hq_pos.le] at hrpow
    rw [show (5 / 3 : ℝ) = 1 + 2 * (1 / 3) by norm_num, Real.rpow_add hq_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hrpow hq_pos.le
  exact ⟨hF, hM, hge⟩

/-- **Example `ex:rd-l3-sharp`**: any uniform `ℓ^3 → ℓ^3` estimate
`‖M^{rd} f‖_3 ≤ C * q^α * ‖f‖_3` forces `2 / 3 ≤ α`. -/
theorem ex_rd_l3_sharp {α C : ℝ} (hC : 0 < C)
    (hbound : ∀ (F : Type u_f) [Field F] [Fintype F] (f : SymplecticHeisenberg F 1 → ℂ),
      finiteLpNorm 3 (refinedHorizKakeyaMaximal f) ≤
        C * (Fintype.card F : ℝ) ^ α * finiteLpNorm 3 f) :
    2 / 3 ≤ α := by
  by_contra hlt; let δ : ℝ := 2 / 3 - α; have hδ : 0 < δ := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes (max (Nat.ceil (C ^ (1 / δ)) + 1) 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hC_lt_p : C < (p : ℝ) ^ δ := by
    have hlt_N : C ^ (1 / δ) < (p : ℝ) := (Nat.le_ceil _).trans_lt <| by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)).trans_le hpN
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt_N hδ
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hrpow
  let instField : Field (ULift.{u_f} (ZMod p)) := ULift.field
  let instF : Fintype (ULift.{u_f} (ZMod p)) := Fintype.ofFinite _
  have hcardF : Fintype.card (ULift.{u_f} (ZMod p)) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card p]
  let F_fun : SymplecticHeisenberg (ULift.{u_f} (ZMod p)) 1 → ℂ := fun _ ↦ 1
  obtain ⟨hF, -, hge⟩ := @ex_rd_l3_sharp_witness (ULift.{u_f} (ZMod p)) instField instF
  have hle : (p : ℝ) ^ (5 / 3 : ℝ) ≤ C * (p : ℝ) ^ α * (p : ℝ) := by
    have h1 := hge.trans (@hbound (ULift.{u_f} (ZMod p)) instField instF F_fun)
    rwa [hF, hcardF] at h1
  exact not_lt_of_ge hle <| calc
    C * (p : ℝ) ^ α * (p : ℝ) < (p : ℝ) ^ δ * (p : ℝ) ^ α * (p : ℝ) := by gcongr
    _ = (p : ℝ) ^ (δ + α) * (p : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hp_pos, Real.rpow_one]
    _ = (p : ℝ) ^ (5 / 3 : ℝ) := by rw [← Real.rpow_add hp_pos]; congr 1; simp [δ]; norm_num

end DistinguishingExamples

/-! ### 3. Affine Kakeya Outlook: `Ω₁ ⊔ Ω₂`, `μ(ℓ)`, and Chart Straightening (Section 11.2) -/

section AffineKakeyaOutlook

private lemma vec3_zero {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 0 = x := rfl
private lemma vec3_one {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 1 = y := rfl
private lemma vec3_two {α : Type*} (x y z : α) : (![x, y, z] : Fin 3 → α) 2 = z := rfl
private lemma vec3_eq {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun i ↦ by fin_cases i <;> assumption

/-- Subset `Ω₁ ⊆ D_1` of refined directions realized by a horizontal line inside `E`
(`Section 11.2`). -/
noncomputable def omega1Set {F : Type*} [Field F] [Fintype F]
    (E : Finset (SymplecticHeisenberg F 1)) : Finset (RefinedDirection F 1) := by
  classical exact Finset.univ.filter fun ω ↦ ∃ L : HorizLine F 1, refinedDir L = ω ∧ L.1 ⊆ E

/-- Complementary subset `Ω₂ := D_1 \ Ω₁` (`Section 11.2`). -/
noncomputable def omega2Set {F : Type*} [Field F] [Fintype F]
    (E : Finset (SymplecticHeisenberg F 1)) : Finset (RefinedDirection F 1) := by
  classical exact Finset.univ \ omega1Set E

@[simp] theorem mem_omega1Set_iff {F : Type*} [Field F] [Fintype F]
    {E : Finset (SymplecticHeisenberg F 1)} {ω : RefinedDirection F 1} :
    ω ∈ omega1Set E ↔ ∃ L : HorizLine F 1, refinedDir L = ω ∧ L.1 ⊆ E := by
  classical rw [omega1Set, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- Definitional formula for `omega1Set`. -/
theorem omega1Set_def {F : Type*} [Field F] [Fintype F]
    (E : Finset (SymplecticHeisenberg F 1))
    [DecidablePred fun ω : RefinedDirection F 1 ↦
      ∃ L : HorizLine F 1, refinedDir L = ω ∧ L.1 ⊆ E] :
    omega1Set E = Finset.univ.filter fun ω ↦ ∃ L : HorizLine F 1, refinedDir L = ω ∧ L.1 ⊆ E := by
  ext ω; simp [mem_omega1Set_iff]

@[simp] theorem mem_omega2Set_iff {F : Type*} [Field F] [Fintype F]
    {E : Finset (SymplecticHeisenberg F 1)} {ω : RefinedDirection F 1} :
    ω ∈ omega2Set E ↔ ω ∉ omega1Set E := by
  classical rw [omega2Set, Finset.mem_sdiff]; exact and_iff_right (Finset.mem_univ _)

/-- Definitional formula for `omega2Set`. -/
theorem omega2Set_def {F : Type*} [Field F] [Fintype F]
    [DecidableEq (RefinedDirection F 1)] (E : Finset (SymplecticHeisenberg F 1)) :
    omega2Set E = Finset.univ \ omega1Set E := by ext ω; simp [mem_omega2Set_iff]

theorem disjoint_omega1Set_omega2Set {F : Type*} [Field F] [Fintype F]
    (E : Finset (SymplecticHeisenberg F 1)) : Disjoint (omega1Set E) (omega2Set E) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_omega2Set_iff.mp h2) h1

theorem omega1Set_union_omega2Set {F : Type*} [Field F] [Fintype F]
    [DecidableEq (RefinedDirection F 1)] (E : Finset (SymplecticHeisenberg F 1)) :
    omega1Set E ∪ omega2Set E = Finset.univ := by
  ext ω; simp only [Finset.mem_union, Finset.mem_univ, mem_omega2Set_iff, iff_true]; exact em _

/-- Lower bound `|E| ≥ (1 / 25) * q * |Ω₁|` (`Section 11.2`). -/
theorem omega1Set_card_le {F : Type*} [Field F] [Fintype F]
    (E : Finset (SymplecticHeisenberg F 1)) :
    (1 / 25 : ℝ) * (Fintype.card F : ℝ) * ((omega1Set E).card : ℝ) ≤ (E.card : ℝ) := by
  classical
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcover : ∀ ω ∈ omega1Set E, ∃ L : HorizLine F 1,
      refinedDir L = ω ∧ Fintype.card F ≤ (E ∩ L.1).card := fun ω hω ↦ by
    obtain ⟨L, hL, hLE⟩ := mem_omega1Set_iff.mp hω
    exact ⟨L, hL, by rw [Finset.inter_eq_right.mpr hLE, card_horizLine_val]⟩
  refine le_trans (le_of_eq (by field_simp [hq_pos.ne']))
    (thm_Nm_22 (omega1Set E) E (Fintype.card F) Fintype.card_pos le_rfl hcover)

private def tripleFin1EquivFin3 (F : Type*) [Semiring F] :
    ((Fin 1 → F) × (Fin 1 → F) × F) ≃ₗ[F] (Fin 3 → F) where
  toFun v := ![v.1 0, v.2.1 0, v.2.2]
  invFun w := (fun _ ↦ w 0, fun _ ↦ w 1, w 2)
  left_inv v := Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ rfl)
    (Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ rfl) rfl)
  right_inv w := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

/-- Canonical embedding of `RefinedDirection F 1` into `Projectivization F (Fin 3 → F)`. -/
def proj3OfRefinedDir {F : Type*} [Field F] (ω : RefinedDirection F 1) :
    Projectivization F (Fin 3 → F) :=
  Projectivization.map (tripleFin1EquivFin3 F).toLinearMap (tripleFin1EquivFin3 F).injective ω.1

theorem proj3OfRefinedDir_injective {F : Type*} [Field F] :
    Function.Injective (proj3OfRefinedDir (F := F)) := fun _ _ h ↦
  Subtype.ext (Projectivization.map_injective (tripleFin1EquivFin3 F).toLinearMap
    (tripleFin1EquivFin3 F).injective h)

theorem proj3OfRefinedDir_mk {F : Type*} [Field F] (a b : Fin 1 → F) (c : F)
    (hab : (a, b) ≠ 0) (hv : ![a 0, b 0, c] ≠ 0) :
    proj3OfRefinedDir (mkRefinedDir a b c hab) = Projectivization.mk F ![a 0, b 0, c] hv := by
  rw [proj3OfRefinedDir, mkRefinedDir_val _ _ _ _ (fun h ↦ hab
    (congrArg (fun x : (Fin 1 → F) × (Fin 1 → F) × F ↦ (x.1, x.2.1)) h)),
    Projectivization.map_mk]; rfl

theorem proj3OfRefinedDir_inl {F : Type*} [Field F] (m γ : F) (hv : ![1, m, γ] ≠ 0) :
    proj3OfRefinedDir (refinedDirOneEquiv.symm (Sum.inl (m, γ))) =
      Projectivization.mk F ![1, m, γ] hv := by
  rw [refinedDirOneEquiv_symm_inl]; exact proj3OfRefinedDir_mk _ _ _ _ hv

theorem proj3OfRefinedDir_inr {F : Type*} [Field F] (γ : F) (hv : ![0, 1, γ] ≠ 0) :
    proj3OfRefinedDir (refinedDirOneEquiv.symm (Sum.inr γ)) =
      Projectivization.mk F ![0, 1, γ] hv := by
  rw [refinedDirOneEquiv_symm_inr]; exact proj3OfRefinedDir_mk _ _ _ _ hv

/-- Non-horizontality parameter `μ(ℓ)` (`Section 11.2`) of the affine line through `p₀` with
non-vertical direction `ω : RefinedDirection F 1`. -/
noncomputable def nonHorizParam {F : Type*} [Field F] (p₀ : Fin 3 → F)
    (ω : RefinedDirection F 1) : F :=
  match refinedDirOneEquiv ω with
  | Sum.inl (m, γ) => γ - (m * p₀ 0 - p₀ 1)
  | Sum.inr γ => γ - p₀ 0

theorem nonHorizParam_def {F : Type*} [Field F] (p₀ : Fin 3 → F) (ω : RefinedDirection F 1) :
    nonHorizParam p₀ ω = match refinedDirOneEquiv ω with
      | Sum.inl (m, γ) => γ - (m * p₀ 0 - p₀ 1)
      | Sum.inr γ => γ - p₀ 0 := by rw [nonHorizParam]

theorem nonHorizParam_inl {F : Type*} [Field F] (p₀ : Fin 3 → F) (m γ : F) :
    nonHorizParam p₀ (refinedDirOneEquiv.symm (Sum.inl (m, γ))) = γ - (m * p₀ 0 - p₀ 1) := by
  rw [nonHorizParam_def, Equiv.apply_symm_apply]

theorem nonHorizParam_inr {F : Type*} [Field F] (p₀ : Fin 3 → F) (γ : F) :
    nonHorizParam p₀ (refinedDirOneEquiv.symm (Sum.inr γ)) = γ - p₀ 0 := by
  rw [nonHorizParam_def, Equiv.apply_symm_apply]

/-- Homogeneous-coordinate formula for `nonHorizParam` when `a 0 ≠ 0`
(making scaling invariance in `(a, b, c)` manifest). -/
theorem nonHorizParam_mkRefinedDir_of_ne_zero {F : Type*} [Field F] (p₀ : Fin 3 → F)
    {a b : Fin 1 → F} (c : F) (hab : (a, b) ≠ 0) (ha : a 0 ≠ 0) :
    nonHorizParam p₀ (mkRefinedDir a b c hab) = (c - (b 0 * p₀ 0 - a 0 * p₀ 1)) / a 0 := by
  rw [nonHorizParam_def, refinedDirOneEquiv_mkRefinedDir_of_ne_zero c hab ha]; field_simp [ha]

/-- Homogeneous-coordinate formula for `nonHorizParam` when `a 0 = 0`. -/
theorem nonHorizParam_mkRefinedDir_of_zero {F : Type*} [Field F] (p₀ : Fin 3 → F)
    {a b : Fin 1 → F} (c : F) (hab : (a, b) ≠ 0) (ha : a 0 = 0) :
    nonHorizParam p₀ (mkRefinedDir a b c hab) = (c - b 0 * p₀ 0) / b 0 := by
  have hb : b 0 ≠ 0 := fun hb0 ↦ hab (Prod.ext (funext fun i ↦ Fin.eq_zero i ▸ ha)
    (funext fun i ↦ Fin.eq_zero i ▸ hb0))
  rw [nonHorizParam_def, refinedDirOneEquiv_mkRefinedDir_of_zero c hab ha]; field_simp [hb]

private lemma nonHorizParam_mkRefinedDir_eq_zero_iff {F : Type*} [Field F] (p₀ : Fin 3 → F)
    {a b : Fin 1 → F} (c : F) (hab : (a, b) ≠ 0) :
    nonHorizParam p₀ (mkRefinedDir a b c hab) = 0 ↔ c = b 0 * p₀ 0 - a 0 * p₀ 1 := by
  by_cases ha : a 0 = 0
  · have hb : b 0 ≠ 0 := fun hb0 ↦ hab <| Prod.ext
      (funext fun i ↦ Fin.eq_zero i ▸ ha) (funext fun i ↦ Fin.eq_zero i ▸ hb0)
    rw [nonHorizParam_mkRefinedDir_of_zero p₀ c hab ha, div_eq_zero_iff, or_iff_left hb, ha,
      zero_mul, sub_zero, sub_eq_zero]
  · rw [nonHorizParam_mkRefinedDir_of_ne_zero p₀ c hab ha, div_eq_zero_iff, or_iff_left ha,
      sub_eq_zero]

/-- Basepoint independence of `nonHorizParam` along the affine line `ℓ`. -/
theorem nonHorizParam_eq_of_mem_vecAffineLineOfDir {F : Type*} [Field F] [Fintype F]
    {p₀ p₁ : Fin 3 → F} {ω : RefinedDirection F 1}
    (hp₁ : p₁ ∈ FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)) :
    nonHorizParam p₁ ω = nonHorizParam p₀ ω := by
  cases hω : refinedDirOneEquiv ω with
  | inl q =>
    rcases q with ⟨m, γ⟩; have hω' := (Equiv.eq_symm_apply _).mpr hω
    rw [hω', proj3OfRefinedDir_inl m γ (fun h ↦ one_ne_zero (congrFun h 0)),
      FiniteFieldIncidence.vecAffineLineOfDir_mk, FiniteFieldIncidence.mem_vecAffineLine_iff]
      at hp₁
    obtain ⟨s, rfl⟩ := hp₁; rw [hω', nonHorizParam_inl, nonHorizParam_inl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one]; ring
  | inr γ =>
    have hω' := (Equiv.eq_symm_apply _).mpr hω
    rw [hω', proj3OfRefinedDir_inr γ (fun h ↦ one_ne_zero (congrFun h 1)),
      FiniteFieldIncidence.vecAffineLineOfDir_mk, FiniteFieldIncidence.mem_vecAffineLine_iff]
      at hp₁
    obtain ⟨s, rfl⟩ := hp₁; rw [hω', nonHorizParam_inr, nonHorizParam_inr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, mul_zero, add_zero]

/-- Full line well-definedness of `nonHorizParam`: equal affine lines have equal refined
direction and equal `nonHorizParam`. -/
theorem nonHorizParam_eq_of_vecAffineLineOfDir_eq {F : Type*} [Field F] [Fintype F]
    {p₀ p₁ : Fin 3 → F} {ω₀ ω₁ : RefinedDirection F 1}
    (h : FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω₀) =
      FiniteFieldIncidence.vecAffineLineOfDir p₁ (proj3OfRefinedDir ω₁)) :
    ω₀ = ω₁ ∧ nonHorizParam p₀ ω₀ = nonHorizParam p₁ ω₁ := by
  have hmem : ∀ s : F, ∃ t : F,
      p₁ + t • (proj3OfRefinedDir ω₁).rep = p₀ + s • (proj3OfRefinedDir ω₀).rep := fun s ↦ by
    have hs : p₀ + s • (proj3OfRefinedDir ω₀).rep ∈
        FiniteFieldIncidence.vecAffineLineOfDir p₁ (proj3OfRefinedDir ω₁) := by
      rw [← h, FiniteFieldIncidence.vecAffineLineOfDir_def]
      exact FiniteFieldIncidence.mem_vecAffineLine_iff.mpr ⟨s, rfl⟩
    rwa [FiniteFieldIncidence.vecAffineLineOfDir_def, FiniteFieldIncidence.mem_vecAffineLine_iff]
      at hs
  obtain ⟨s₀, hs₀⟩ := hmem 0; obtain ⟨s₁, hs₁⟩ := hmem 1
  have hrep : (proj3OfRefinedDir ω₀).rep = (s₁ - s₀) • (proj3OfRefinedDir ω₁).rep := by
    have hd := congrArg₂ (· - ·) hs₁ hs₀
    rw [zero_smul, add_zero, one_smul, add_sub_cancel_left] at hd
    rw [← hd, sub_smul]; abel
  obtain rfl : ω₀ = ω₁ := proj3OfRefinedDir_injective <| by
    rw [← Projectivization.mk_rep (proj3OfRefinedDir ω₀),
      ← Projectivization.mk_rep (proj3OfRefinedDir ω₁), Projectivization.mk_eq_mk_iff']
    exact ⟨s₁ - s₀, hrep.symm⟩
  exact ⟨rfl, nonHorizParam_eq_of_mem_vecAffineLineOfDir <| by
    rw [← h, FiniteFieldIncidence.vecAffineLineOfDir_def]
    exact FiniteFieldIncidence.mem_vecAffineLine_iff.mpr ⟨0, by simp⟩⟩

private lemma isHorizLine_of_nonHorizParam_eq_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {p₀ : Fin 3 → F} {ω : RefinedDirection F 1} (hμ : nonHorizParam p₀ ω = 0) :
    let S := (FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)).image
      heisToFin3.symm
    ∃ hS : IsHorizLine S, refinedDir ⟨S, hS⟩ = ω := by
  induction ω using refinedDir_ind with | h a b c hab =>
  intro S
  have hc : c = b 0 * p₀ 0 - a 0 * p₀ 1 := (nonHorizParam_mkRefinedDir_eq_zero_iff p₀ c hab).mp hμ
  have hv3 : (![a 0, b 0, c] : Fin 3 → F) ≠ 0 := fun h ↦ hab (Prod.ext
    (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 0) (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 1))
  have hstep : ∀ s : F,
      heisToFin3.symm (p₀ + s • ![a 0, b 0, c]) = heisToFin3.symm p₀ * ⟨s • a, s • b, 0⟩ :=
    fun s ↦ SymplecticHeisenberg.ext
      (funext fun i ↦ by rw [Fin.eq_zero i]; rfl) (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
      (by simp only [heisToFin3_symm_apply, SymplecticHeisenberg.mul_t,
        SymplecticHeisenberg.mk1_t, SymplecticHeisenberg.mk1_x, SymplecticHeisenberg.mk1_y,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two, dotProduct,
        Fin.sum_univ_one, Fin.isValue, add_zero, hc]; ring)
  have hSeq : S = horizLine (heisToFin3.symm p₀) (a, b) := by
    dsimp only [S]
    rw [proj3OfRefinedDir_mk a b c hab hv3, FiniteFieldIncidence.vecAffineLineOfDir_mk]
    ext z; rw [Finset.mem_image, mem_horizLine_iff]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ let ⟨s, hs⟩ := FiniteFieldIncidence.mem_vecAffineLine_iff.mp hw
        ⟨s, hwz.symm.trans (hs ▸ hstep s)⟩,
      fun ⟨s, hzs⟩ ↦ ⟨p₀ + s • ![a 0, b 0, c],
        FiniteFieldIncidence.mem_vecAffineLine_iff.mpr ⟨s, rfl⟩, (hstep s).trans hzs.symm⟩⟩
  have hS : IsHorizLine S :=
    hSeq ▸ horizLineOfDir_mk (heisToFin3.symm p₀) (a, b) hab ▸ isHorizLine_horizLineOfDir _ _
  refine ⟨hS, ?_⟩
  rw [refinedDir_eq_mkRefinedDir_of_mem (hSeq ▸ mem_horizLine_self _ _) hab (by
      rw [show (⟨S, hS⟩ : HorizLine F 1) = ⟨horizLineOfDir (heisToFin3.symm p₀)
        (Projectivization.mk F (a, b) hab), isHorizLine_horizLineOfDir _ _⟩ from
        Subtype.ext (hSeq.trans (horizLineOfDir_mk _ _ _).symm), horizDir_mk]),
    show tSlopeOfRep (heisToFin3.symm p₀) (a, b) = c by
      simp only [tSlopeOfRep_def, heisToFin3_symm_apply, SymplecticHeisenberg.mk1_x,
        SymplecticHeisenberg.mk1_y, dotProduct, Fin.sum_univ_one, Fin.isValue, hc]; ring]

/-- Characterization of horizontality (`Section 11.2`): `μ(ℓ) = 0` iff `ℓ` corresponds to a
horizontal line in `SymplecticHeisenberg F 1`. -/
theorem nonHorizParam_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p₀ : Fin 3 → F) (ω : RefinedDirection F 1) :
    nonHorizParam p₀ ω = 0 ↔
      IsHorizLine ((FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)).image
        heisToFin3.symm) := by
  refine ⟨fun hμ ↦ (isHorizLine_of_nonHorizParam_eq_zero hμ).1, fun hH ↦ ?_⟩
  induction ω using refinedDir_ind with | h a b c hab =>
  let L : HorizLine F 1 := ⟨_, hH⟩
  have hp₀ : heisToFin3.symm p₀ ∈ L.1 := Finset.mem_image.mpr ⟨p₀, by
    rw [FiniteFieldIncidence.vecAffineLineOfDir_def, FiniteFieldIncidence.mem_vecAffineLine_iff]
    exact ⟨0, by simp⟩, rfl⟩
  have hv3 : (![a 0, b 0, c] : Fin 3 → F) ≠ 0 := fun h ↦ hab (Prod.ext
    (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 0) (funext fun i ↦ Fin.eq_zero i ▸ congrFun h 1))
  have hp₁ : heisToFin3.symm (p₀ + ![a 0, b 0, c]) ∈ L.1 := Finset.mem_image.mpr
    ⟨p₀ + ![a 0, b 0, c], by
      rw [proj3OfRefinedDir_mk a b c hab hv3, FiniteFieldIncidence.vecAffineLineOfDir_mk,
        FiniteFieldIncidence.mem_vecAffineLine_iff]; exact ⟨1, by simp⟩, rfl⟩
  rw [eq_horizLineOfDir_of_mem hp₀, mem_horizLineOfDir_iff] at hp₁; obtain ⟨s, hs⟩ := hp₁
  have hx := congrArg (·.x 0) hs; have hy := congrArg (·.y 0) hs; have ht := congrArg (·.t) hs
  simp only [SymplecticHeisenberg.mul_x, SymplecticHeisenberg.mul_y, SymplecticHeisenberg.mul_t,
    heisToFin3_symm_apply, SymplecticHeisenberg.mk1_x, SymplecticHeisenberg.mk1_y,
    SymplecticHeisenberg.mk1_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one,
    vec3_two, dotProduct, Fin.sum_univ_one, Fin.isValue, add_zero, add_right_inj] at hx hy ht
  exact (nonHorizParam_mkRefinedDir_eq_zero_iff p₀ c hab).mpr (by rw [ht, ← hx, ← hy]; ring)

/-- Basepoint-avoidance constraint on `Ω₂` (`Section 11.2`). -/
theorem basepoint_avoidance_of_mem_omega2Set {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Finset (SymplecticHeisenberg F 1)} {p₀ : Fin 3 → F} {ω : RefinedDirection F 1}
    (hω : ω ∈ omega2Set E)
    (hsub : FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω) ⊆
      E.image heisToFin3) :
    nonHorizParam p₀ ω ≠ 0 := by
  intro hμ; obtain ⟨hS, hdir⟩ := isHorizLine_of_nonHorizParam_eq_zero hμ
  have hLE : ((FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)).image
      heisToFin3.symm) ⊆ E := fun q hq ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨q', hq'E, hq'w⟩ := Finset.mem_image.mp (hsub hw)
    rwa [← hq'w, heisToFin3.symm_apply_apply]
  exact (mem_omega2Set_iff.mp hω) (mem_omega1Set_iff.mpr ⟨⟨_, hS⟩, hdir, hLE⟩)

/-- Chart-1 straightening bijection `(x, y, t) ↦ (x, y, t - k * x)` (`Section 11.2`). -/
def straightenNonvertMap {F : Type*} [Ring F] (k : F) : (Fin 3 → F) ≃ (Fin 3 → F) where
  toFun p := ![p 0, p 1, p 2 - k * p 0]
  invFun p := ![p 0, p 1, p 2 + k * p 0]
  left_inv p := funext fun i ↦ by fin_cases i <;> simp
  right_inv p := funext fun i ↦ by fin_cases i <;> simp

@[simp] theorem straightenNonvertMap_apply {F : Type*} [Ring F] (k : F) (p : Fin 3 → F) :
    straightenNonvertMap k p = ![p 0, p 1, p 2 - k * p 0] := by rw [straightenNonvertMap]; rfl

@[simp] theorem straightenNonvertMap_symm_apply {F : Type*} [Ring F] (k : F) (p : Fin 3 → F) :
    (straightenNonvertMap k).symm p = ![p 0, p 1, p 2 + k * p 0] := by
  rw [straightenNonvertMap]; rfl

/-- Chart-2 straightening bijection `(x, y, t) ↦ (x, y, t - k * y)` (`Section 11.2`). -/
def straightenVertMap {F : Type*} [Ring F] (k : F) : (Fin 3 → F) ≃ (Fin 3 → F) where
  toFun p := ![p 0, p 1, p 2 - k * p 1]
  invFun p := ![p 0, p 1, p 2 + k * p 1]
  left_inv p := funext fun i ↦ by fin_cases i <;> simp
  right_inv p := funext fun i ↦ by fin_cases i <;> simp

@[simp] theorem straightenVertMap_apply {F : Type*} [Ring F] (k : F) (p : Fin 3 → F) :
    straightenVertMap k p = ![p 0, p 1, p 2 - k * p 1] := by rw [straightenVertMap]; rfl

@[simp] theorem straightenVertMap_symm_apply {F : Type*} [Ring F] (k : F) (p : Fin 3 → F) :
    (straightenVertMap k).symm p = ![p 0, p 1, p 2 + k * p 1] := by
  rw [straightenVertMap]; rfl

/-- Unified chart-dependent straightening bijection (`Section 11.2`). -/
noncomputable def straightenMap {F : Type*} [Field F] (ω : RefinedDirection F 1) (k : F) :
    (Fin 3 → F) ≃ (Fin 3 → F) := by
  classical exact match refinedDirOneEquiv ω with
    | Sum.inl _ => straightenNonvertMap k | Sum.inr _ => straightenVertMap k

theorem straightenMap_def {F : Type*} [Field F] (ω : RefinedDirection F 1) (k : F) :
    straightenMap ω k = match refinedDirOneEquiv ω with
      | Sum.inl _ => straightenNonvertMap k | Sum.inr _ => straightenVertMap k := by
  classical cases h : refinedDirOneEquiv ω <;> simp [straightenMap, h]

private noncomputable def shiftRefinedDir {F : Type*} [Field F] (k : F)
    (ω : RefinedDirection F 1) : RefinedDirection F 1 :=
  match refinedDirOneEquiv ω with
  | Sum.inl (m, γ) => refinedDirOneEquiv.symm (Sum.inl (m, γ - k))
  | Sum.inr γ => refinedDirOneEquiv.symm (Sum.inr (γ - k))

private lemma shiftRefinedDir_injective {F : Type*} [Field F] (k : F) :
    Function.Injective (shiftRefinedDir (F := F) k) := fun ω₁ ω₂ h ↦ by
  apply refinedDirOneEquiv.injective
  cases h₁ : refinedDirOneEquiv ω₁ <;> cases h₂ : refinedDirOneEquiv ω₂ <;>
    simp only [shiftRefinedDir, h₁, h₂] at h
  · have hp := Prod.mk.inj (Sum.inl.inj (refinedDirOneEquiv.symm.injective h))
    exact congrArg Sum.inl (Prod.ext hp.1 (sub_left_inj.mp hp.2))
  · exact absurd (refinedDirOneEquiv.symm.injective h) (by simp)
  · exact absurd (refinedDirOneEquiv.symm.injective h) (by simp)
  · rw [sub_left_inj.mp (Sum.inr.inj (refinedDirOneEquiv.symm.injective h))]

private lemma image_vecAffineLine_of_step {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (f : (Fin 3 → F) → (Fin 3 → F)) {p₀ q₀ v w : Fin 3 → F}
    (hf : ∀ s : F, f (p₀ + s • v) = q₀ + s • w) :
    (FiniteFieldIncidence.vecAffineLine p₀ v).image f =
      FiniteFieldIncidence.vecAffineLine q₀ w := by
  ext z; simp only [Finset.mem_image, FiniteFieldIncidence.mem_vecAffineLine_iff]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, hxz⟩ ↦ ⟨s, (hf s).symm.trans hxz⟩,
    fun ⟨s, hsz⟩ ↦ ⟨p₀ + s • v, ⟨s, rfl⟩, (hf s).trans hsz⟩⟩

/-- Slice horizontalization (`Section 11.2`): straightening any affine line `ℓ` with
`nonHorizParam p₀ ω = k` produces a horizontal line in `SymplecticHeisenberg F 1` with
refined direction shifted by `-k`. -/
theorem straightenMap_line_isHorizLine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p₀ : Fin 3 → F} {ω : RefinedDirection F 1} {k : F} (hμ : nonHorizParam p₀ ω = k) :
    let S := (FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)).image
      (fun p ↦ heisToFin3.symm (straightenMap ω k p))
    ∃ hS : IsHorizLine S,
      (∀ m γ, refinedDirOneEquiv ω = Sum.inl (m, γ) →
        refinedDir ⟨S, hS⟩ = refinedDirOneEquiv.symm (Sum.inl (m, γ - k))) ∧
      (∀ γ, refinedDirOneEquiv ω = Sum.inr γ →
        refinedDir ⟨S, hS⟩ = refinedDirOneEquiv.symm (Sum.inr (γ - k))) := by
  intro S; let ω' := shiftRefinedDir k ω; let q₀ := straightenMap ω k p₀
  have hpair : (FiniteFieldIncidence.vecAffineLineOfDir p₀ (proj3OfRefinedDir ω)).image
      (straightenMap ω k) = FiniteFieldIncidence.vecAffineLineOfDir q₀ (proj3OfRefinedDir ω') ∧
      nonHorizParam q₀ ω' = 0 := by
    cases hω : refinedDirOneEquiv ω with
    | inl pq =>
      rcases pq with ⟨m, γ⟩
      have hω' : ω' = refinedDirOneEquiv.symm (Sum.inl (m, γ - k)) := by
        simp [ω', shiftRefinedDir, hω]
      have hq₀ : q₀ = straightenNonvertMap k p₀ := by dsimp [q₀]; rw [straightenMap_def, hω]
      have hμ_val : γ - (m * p₀ 0 - p₀ 1) = k := by rwa [nonHorizParam_def, hω] at hμ
      refine ⟨?_, ?_⟩
      · rw [straightenMap_def, hω, hq₀, (Equiv.eq_symm_apply _).mpr hω,
          proj3OfRefinedDir_inl m γ (fun h ↦ one_ne_zero (congrFun h 0)), hω',
          proj3OfRefinedDir_inl m (γ - k) (fun h ↦ one_ne_zero (congrFun h 0)),
          FiniteFieldIncidence.vecAffineLineOfDir_mk, FiniteFieldIncidence.vecAffineLineOfDir_mk]
        exact image_vecAffineLine_of_step _ fun s ↦ by
          apply vec3_eq <;> simp only [straightenNonvertMap_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, vec3_zero, vec3_one, vec3_two]; ring
      · rw [hω', nonHorizParam_inl, hq₀]
        simp only [straightenNonvertMap_apply, vec3_zero, vec3_one]; linear_combination hμ_val
    | inr γ =>
      have hω' : ω' = refinedDirOneEquiv.symm (Sum.inr (γ - k)) := by
        simp [ω', shiftRefinedDir, hω]
      have hq₀ : q₀ = straightenVertMap k p₀ := by dsimp [q₀]; rw [straightenMap_def, hω]
      have hμ_val : γ - p₀ 0 = k := by rwa [nonHorizParam_def, hω] at hμ
      refine ⟨?_, ?_⟩
      · rw [straightenMap_def, hω, hq₀, (Equiv.eq_symm_apply _).mpr hω,
          proj3OfRefinedDir_inr γ (fun h ↦ one_ne_zero (congrFun h 1)), hω',
          proj3OfRefinedDir_inr (γ - k) (fun h ↦ one_ne_zero (congrFun h 1)),
          FiniteFieldIncidence.vecAffineLineOfDir_mk, FiniteFieldIncidence.vecAffineLineOfDir_mk]
        exact image_vecAffineLine_of_step _ fun s ↦ by
          apply vec3_eq <;> simp only [straightenVertMap_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, vec3_zero, vec3_one, vec3_two]; ring
      · rw [hω', nonHorizParam_inr, hq₀]
        simp only [straightenVertMap_apply, vec3_zero]; linear_combination hμ_val
  have hSeq : S = (FiniteFieldIncidence.vecAffineLineOfDir q₀ (proj3OfRefinedDir ω')).image
      heisToFin3.symm := by dsimp only [S]; rw [← hpair.1, Finset.image_image]; rfl
  obtain ⟨hS', hdir'⟩ := isHorizLine_of_nonHorizParam_eq_zero hpair.2
  refine ⟨hSeq ▸ hS', fun m γ hω ↦ ?_, fun γ hω ↦ ?_⟩ <;>
  · rw [show (⟨S, hSeq ▸ hS'⟩ : HorizLine F 1) = ⟨_, hS'⟩ from Subtype.ext hSeq, hdir']
    simp [ω', shiftRefinedDir, hω]

/-- `k`-slice `Λ_k := { ω ∈ Ω | μ(ℓ_ω) = k }` (`Section 11.2`). -/
noncomputable def muSlice {F : Type*} [Field F]
    (Ω : Finset (RefinedDirection F 1)) (p₀ : RefinedDirection F 1 → (Fin 3 → F))
    (k : F) : Finset (RefinedDirection F 1) := by
  classical exact Ω.filter (fun ω ↦ nonHorizParam (p₀ ω) ω = k)

@[simp] theorem mem_muSlice_iff {F : Type*} [Field F]
    {Ω : Finset (RefinedDirection F 1)} {p₀ : RefinedDirection F 1 → (Fin 3 → F)}
    {k : F} {ω : RefinedDirection F 1} :
    ω ∈ muSlice Ω p₀ k ↔ ω ∈ Ω ∧ nonHorizParam (p₀ ω) ω = k := by
  classical rw [muSlice, Finset.mem_filter]

/-- Partition `Ω₂ = ⨆_{k ≠ 0} Λ_k` (`Section 11.2`). -/
theorem omega2Set_eq_biUnion_muSlice {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq (RefinedDirection F 1)]
    (E : Finset (SymplecticHeisenberg F 1)) (p₀ : RefinedDirection F 1 → (Fin 3 → F))
    (hlines : ∀ ω ∈ omega2Set E,
      FiniteFieldIncidence.vecAffineLineOfDir (p₀ ω) (proj3OfRefinedDir ω) ⊆
        E.image heisToFin3) :
    omega2Set E =
      (Finset.univ.filter (· ≠ (0 : F))).biUnion (muSlice (omega2Set E) p₀) := by
  ext ω; rw [Finset.mem_biUnion]
  refine ⟨fun hω ↦ ⟨nonHorizParam (p₀ ω) ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    basepoint_avoidance_of_mem_omega2Set hω (hlines ω hω)⟩, mem_muSlice_iff.mpr ⟨hω, rfl⟩⟩,
    fun ⟨_, _, hmem⟩ ↦ (mem_muSlice_iff.mp hmem).1⟩

/-- Chart-1 slice cardinality lower bound `|E| ≥ (1 / 25) * q * |Λ_{k,1}|` (`Section 11.2`). -/
theorem muSlice_nonvert_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
    (p₀ : RefinedDirection F 1 → (Fin 3 → F)) (k : F)
    (hlines : ∀ ω ∈ Ω,
      FiniteFieldIncidence.vecAffineLineOfDir (p₀ ω) (proj3OfRefinedDir ω) ⊆
        E.image heisToFin3) :
    (1 / 25 : ℝ) * (Fintype.card F : ℝ) *
        (((muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isLeft)).card : ℝ) ≤
      (E.card : ℝ) := by
  classical
  let Λ₁ := (muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isLeft)
  let Φ : SymplecticHeisenberg F 1 ≃ SymplecticHeisenberg F 1 :=
    heisToFin3.trans ((straightenNonvertMap k).trans heisToFin3.symm)
  let E₁ : Finset (SymplecticHeisenberg F 1) := E.image Φ
  have hsub : Λ₁.image (shiftRefinedDir k) ⊆ omega1Set E₁ := fun ω' hω' ↦ by
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hω'
    simp only [Finset.mem_filter, mem_muSlice_iff, Λ₁] at hω
    cases hω_eq : refinedDirOneEquiv ω
    · rename_i pq; rcases pq with ⟨m, γ⟩
      obtain ⟨hS, hdir1, -⟩ := straightenMap_line_isHorizLine hω.1.2
      refine mem_omega1Set_iff.mpr ⟨⟨_, hS⟩,
        by rw [hdir1 m γ hω_eq]; simp [shiftRefinedDir, hω_eq], fun q hq ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨e, heE, hew⟩ := Finset.mem_image.mp (hlines ω hω.1.1 hw)
      refine Finset.mem_image.mpr ⟨e, heE, ?_⟩
      dsimp only [Φ, Equiv.trans_apply]; rw [hew, straightenMap_def, hω_eq]
    · simp [hω_eq] at hω
  have hω₁ := omega1Set_card_le E₁
  rw [Finset.card_image_of_injective E Φ.injective] at hω₁
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)).trans hω₁
  rw [← Finset.card_image_of_injective Λ₁ (shiftRefinedDir_injective k)]
  exact Finset.card_le_card hsub

/-- Chart-2 slice cardinality lower bound `|E| ≥ q * |Λ_{k,2}|` (`Section 11.2`). -/
theorem muSlice_vert_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
    (p₀ : RefinedDirection F 1 → (Fin 3 → F)) (k : F)
    (hlines : ∀ ω ∈ Ω,
      FiniteFieldIncidence.vecAffineLineOfDir (p₀ ω) (proj3OfRefinedDir ω) ⊆
        E.image heisToFin3) :
    (Fintype.card F : ℝ) *
        (((muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isRight)).card : ℝ) ≤
      (E.card : ℝ) := by
  let Λ₂ := (muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isRight)
  let γOf : RefinedDirection F 1 → F := fun ω ↦
    match refinedDirOneEquiv ω with | Sum.inr γ => γ | Sum.inl _ => 0
  let φ : RefinedDirection F 1 × F → SymplecticHeisenberg F 1 := fun wy ↦
    heisToFin3.symm (p₀ wy.1 + (wy.2 - p₀ wy.1 1) • ![0, 1, γOf wy.1])
  have hmaps : ∀ wy ∈ Λ₂ ×ˢ (Finset.univ : Finset F), φ wy ∈ E := fun ⟨ω, y⟩ hwy ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, mem_muSlice_iff, Λ₂] at hwy
    cases hω_eq : refinedDirOneEquiv ω
    · simp [hω_eq] at hwy
    · rename_i γ
      have hv : (![0, 1, γ] : Fin 3 → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      have hmem : p₀ ω + (y - p₀ ω 1) • ![0, 1, γ] ∈
          FiniteFieldIncidence.vecAffineLineOfDir (p₀ ω) (proj3OfRefinedDir ω) := by
        rw [show proj3OfRefinedDir ω = Projectivization.mk F ![0, 1, γ] hv by
            rw [(Equiv.eq_symm_apply _).mpr hω_eq, proj3OfRefinedDir_inr γ hv],
          FiniteFieldIncidence.vecAffineLineOfDir_mk, FiniteFieldIncidence.mem_vecAffineLine_iff]
        exact ⟨y - p₀ ω 1, rfl⟩
      obtain ⟨e, heE, heeq⟩ := Finset.mem_image.mp (hlines ω hwy.1.1.1 hmem)
      dsimp only [φ, γOf]; rw [hω_eq]; rwa [← heeq, heisToFin3.symm_apply_apply]
  have hx_eq : ∀ {ω y γ}, nonHorizParam (p₀ ω) ω = k → refinedDirOneEquiv ω = Sum.inr γ →
      (φ (ω, y)).x 0 = γ - k := fun {ω y γ} hμ h_eq ↦ by
    have hμ' : γ - p₀ ω 0 = k := by rwa [nonHorizParam_def, h_eq] at hμ
    simp only [φ, heisToFin3_symm_apply, SymplecticHeisenberg.mk1_x, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, vec3_zero, mul_zero, add_zero]; linear_combination -hμ'
  have hy_eq : ∀ ω y, (φ (ω, y)).y 0 = y := fun ω y ↦ by
    simp only [φ, heisToFin3_symm_apply, SymplecticHeisenberg.mk1_y, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, vec3_one, mul_one]; ring
  have hinj : Set.InjOn φ (Λ₂ ×ˢ (Finset.univ : Finset F) : Finset (RefinedDirection F 1 × F)) :=
    fun ⟨ω₁, y₁⟩ h1 ⟨ω₂, y₂⟩ h2 heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, mem_muSlice_iff,
      Λ₂] at h1 h2
    cases h1_eq : refinedDirOneEquiv ω₁
    · simp [h1_eq] at h1
    · cases h2_eq : refinedDirOneEquiv ω₂
      · simp [h2_eq] at h2
      · rename_i γ₁ γ₂
        have hγ : γ₁ = γ₂ := sub_left_inj.mp ((hx_eq h1.1.1.2 h1_eq).symm.trans
          ((congrArg (·.x 0) heq).trans (hx_eq h2.1.1.2 h2_eq)))
        exact Prod.ext (refinedDirOneEquiv.injective (by rw [h1_eq, h2_eq, hγ]))
          ((hy_eq ω₁ y₁).symm.trans ((congrArg (·.y 0) heq).trans (hy_eq ω₂ y₂)))
  exact_mod_cast (mul_comm (Fintype.card F) Λ₂.card ▸ (by
    rw [← Finset.card_univ (α := F), ← Finset.card_product]
    exact Finset.card_le_card_of_injOn φ hmaps hinj : Λ₂.card * Fintype.card F ≤ E.card))

/-- Full `k`-slice cardinality lower bound `|E| ≥ (1 / 26) * q * |Λ_k|` (`Section 11.2`). -/
theorem muSlice_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (Ω : Finset (RefinedDirection F 1)) (E : Finset (SymplecticHeisenberg F 1))
    (p₀ : RefinedDirection F 1 → (Fin 3 → F)) (k : F)
    (hlines : ∀ ω ∈ Ω,
      FiniteFieldIncidence.vecAffineLineOfDir (p₀ ω) (proj3OfRefinedDir ω) ⊆
        E.image heisToFin3) :
    (1 / 26 : ℝ) * (Fintype.card F : ℝ) * ((muSlice Ω p₀ k).card : ℝ) ≤ (E.card : ℝ) := by
  classical
  let Λ₁ := (muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isLeft)
  let Λ₂ := (muSlice Ω p₀ k).filter (fun ω ↦ (refinedDirOneEquiv ω).isRight)
  have hsplit : (muSlice Ω p₀ k).card = Λ₁.card + Λ₂.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun ω _ h1 h2 ↦ by
      cases hω : refinedDirOneEquiv ω <;> simp [hω] at h1 h2)]
    congr 1; ext ω; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by cases refinedDirOneEquiv ω <;> simp [h], fun h ↦ h.elim And.left And.left⟩
  have h1 := muSlice_nonvert_card_le Ω E p₀ k hlines
  have h2 := muSlice_vert_card_le Ω E p₀ k hlines
  rw [hsplit, Nat.cast_add, mul_add]; linarith

end AffineKakeyaOutlook

end Papers.arxiv_2603_02111
