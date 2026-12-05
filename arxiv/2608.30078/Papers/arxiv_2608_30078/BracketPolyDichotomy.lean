module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30078.BracketPolyEquid

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bracket Polynomial Major-Arc Dichotomy and G₃/Γ₃ Equidistribution

Major-arc reductions from non-equidistribution on $G_2/\Gamma_2$ (Section 7.2) and total
equidistribution on $G_3/\Gamma_3$ for small denominators (Section 7.3) from Khalid Younis,
*Sets whose differences avoid a bracket quadratic* (`arXiv:2608.30078`).

## Main declarations

* Section 7.2 major-arc reductions (`main.tex:767-792, 855-880`):
  `major_arcs_of_not_totalequidG2_sq_not_rat`,
  `major_arcs_of_not_totalequidG2_sq_rat_noncollinear`,
  `major_arcs_of_not_totalequidG2_sq_rat_collinear`.
* Section 7.3 (`main.tex:833`): `totalequidG3_poly_of_small_q`.
-/

public section

open Filter Polynomial
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_30078

/-! ### Private Utilities for Major-Arc and Abelian Dichotomy Estimates -/

private lemma exists_nat_rpow_gt {C α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → C < (X : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 1) ^ (1 / α))
  refine ⟨max N 1, le_max_right _ _, fun X hX ↦ lt_of_le_of_lt (le_max_left C 1) ?_⟩
  have hr := Real.rpow_lt_rpow (by positivity)
    (lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hX : (N : ℝ) ≤ X)) hα
  rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hr

private lemma mul_rpow_lt_of_rpow_gt {C c α : ℝ} {X : ℕ}
    (hX : 1 ≤ X) (hc : 0 < c) (hgt : C / c < (X : ℝ) ^ (-α)) : C * (X : ℝ) ^ α < c := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [div_lt_iff₀ hc, Real.rpow_neg hXpos.le] at hgt
  have h1 := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hXpos α)
  rwa [mul_comm _ c, mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hXpos α).ne', mul_one] at h1

private lemma rpow_mul_rpow_lt {X : ℕ} (hX1 : 1 ≤ X) {A B c a b : ℝ} (hc : 0 < c)
    (hgt : A * B / c < (X : ℝ) ^ (-(a + b))) : (A * (X : ℝ) ^ a) * (B * (X : ℝ) ^ b) < c := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [show (A * (X : ℝ) ^ a) * (B * (X : ℝ) ^ b) = (A * B) * (X : ℝ) ^ (a + b) by
    rw [Real.rpow_add hXpos]; ring]
  exact mul_rpow_lt_of_rpow_gt hX1 hc hgt

private lemma rpow_div_delta_eq {X : ℕ} (hX : 1 ≤ X) {A κ μ' : ℝ} (E : ℕ) :
    (A / (X : ℝ) ^ (-κ / μ')) ^ E = A ^ E * (X : ℝ) ^ ((E : ℝ) * κ / μ') := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [neg_div, Real.rpow_neg hXpos.le, div_inv_eq_mul, mul_pow,
    ← Real.rpow_natCast ((X : ℝ) ^ (κ / μ')) E, ← Real.rpow_mul hXpos.le]; congr 2; ring

private lemma rpow_div_delta_rpow {X : ℕ} (hX1 : 1 ≤ X) {A κ μ' p : ℝ} (E : ℕ) (hA : 0 ≤ A) :
    ((A / (X : ℝ) ^ (-κ / μ')) ^ E) ^ p = (A ^ (E : ℝ)) ^ p * (X : ℝ) ^ ((E : ℝ) * κ / μ' * p) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [rpow_div_delta_eq hX1 E, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast A E, ← Real.rpow_mul hXpos.le]

private lemma rpow_delta_pos_le_one {X : ℕ} (hX1 : 1 ≤ X) (κ μ' : ℝ) (hκ : 0 < κ) (hμ' : 0 < μ') :
    0 < (X : ℝ) ^ (-κ / μ') ∧ (X : ℝ) ^ (-κ / μ') ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < X)) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX1)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hμ'.le)⟩

private lemma t'_le_div_X {X i : ℕ} {B x : ℝ} (hX1 : 1 ≤ X) (hi : 1 ≤ i) (hB : 0 ≤ B)
    (hx : x ≤ B / (X : ℝ) ^ i) : x ≤ B / (X : ℝ) :=
  hx.trans (div_le_div_of_nonneg_left hB (by exact_mod_cast (by omega : 0 < X))
    (by simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hX1 : (1 : ℝ) ≤ X) hi))

private lemma norm_le_div_X_of_mul {X i : ℕ} {B x : ℝ} (hX1 : 1 ≤ X) (hi : 1 ≤ i) (hB : 0 ≤ B)
    (h : (X : ℝ) ^ i * x ≤ B) : x ≤ B / (X : ℝ) :=
  t'_le_div_X hX1 hi hB ((le_div_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < X)) i)).mpr
    (by linarith only [h]))

private lemma rpow_mul_lt_half {X : ℕ} (hX1 : 1 ≤ X) {C e : ℝ}
    (hgt : 2 * C < (X : ℝ) ^ (1 - e)) : C * (X : ℝ) ^ e / (X : ℝ) < 1 / 2 := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hXpos e)
  rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one] at h1
  rw [div_lt_div_iff₀ hXpos zero_lt_two]; linarith

private lemma abs_sub_mul_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (hd : |d| ≤ D) : |a * b - c * d| ≤ A * B + C * D := by
  have h1 := abs_sub (a * b) (c * d); rw [abs_mul, abs_mul] at h1
  linarith [mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha),
    mul_le_mul hc hd (abs_nonneg _) (le_trans (abs_nonneg _) hc)]

private lemma int_eq_zero_of_addCircle_norm_le {β c M K_bd B_bd : ℝ} {k : ℤ}
    (hM : 1 ≤ M) (hB_nn : 0 ≤ B_bd)
    (hc : ∀ m : ℤ, m ≠ 0 → c / |(m : ℝ)| ^ (M - 1) ≤ ‖(((m : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖)
    (hk : |(k : ℝ)| ≤ K_bd) (hnorm : ‖(((k : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤ B_bd)
    (hlt : K_bd ^ (M - 1) * B_bd < c) : k = 0 := by
  by_contra hk0
  have h1 := ((div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk0)) (M - 1))
    ).mp ((hc k hk0).trans hnorm)).trans_eq (mul_comm _ _)
  have h2 := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hk (by linarith : 0 ≤ M - 1)) hB_nn
  linarith

private lemma norm_addCircle_add_int (x : ℝ) (m : ℤ) :
    ‖((x + (m : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ = ‖(x : AddCircle (1 : ℝ))‖ := by
  congr 1; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]; exact ⟨m, by simp⟩

private lemma exists_int_realFwdDiff' {f : ℤ → ℝ} (hf : ∀ n : ℤ, ∃ m : ℤ, f n = (m : ℝ)) :
    ∀ (i : ℕ) (n : ℤ), ∃ m : ℤ, QuotientGroup.realFwdDiff i f n = (m : ℝ)
  | 0, n => hf n
  | i + 1, n => by
    obtain ⟨m₁, hm₁⟩ := exists_int_realFwdDiff' hf i (n + 1)
    obtain ⟨m₂, hm₂⟩ := exists_int_realFwdDiff' hf i n
    exact ⟨m₁ - m₂, by rw [QuotientGroup.realFwdDiff_succ, hm₁, hm₂, Int.cast_sub]⟩

private lemma exists_top_binomCoeff_int_sign {Q : Polynomial ℚ} {U : ℕ}
    (hU : U = Q.natDegree) (hU1 : 1 ≤ U) (hQint : IsIntValuedPoly Q) :
    let qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
    qU ≠ 0 ∧ 1 ≤ |qU| ∧ ∃ (qU_Z sgn_q : ℤ), qU = (qU_Z : ℝ) ∧ qU_Z ≠ 0 ∧
      1 ≤ qU_Z.natAbs ∧ qU = (sgn_q : ℝ) * (qU_Z.natAbs : ℝ) ∧
      (sgn_q : ℝ) * (sgn_q : ℝ) = 1 ∧ (sgn_q : ℝ) ≠ 0 := by
  dsimp only; set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU; omega
  have hqU_ne : qU ≠ 0 := by
    have hdeg : (Q.map (algebraMap ℚ ℝ)).natDegree = U :=
      (Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) Q).trans hU.symm
    dsimp only [qU]; rw [← hdeg, binomCoeff_natDegree_eq]
    exact mul_ne_zero (by positivity)
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hQ_ne))
  obtain ⟨qU_Z, hqU_Z⟩ : ∃ m : ℤ, qU = (m : ℝ) := by
    rw [show qU = QuotientGroup.realFwdDiff U _ 0 from binomCoeff_def _ _]
    exact exists_int_realFwdDiff'
      (fun n ↦ ⟨intValPoly Q hQint n, (intValPoly_cast_real hQint n).symm⟩) U 0
  have hqUZ_ne : qU_Z ≠ 0 := fun h0 ↦ hqU_ne (by rw [hqU_Z, h0]; simp)
  let sgn_q : ℤ := if 0 ≤ qU_Z then 1 else -1
  have hqU_sgn : qU = (sgn_q : ℝ) * (qU_Z.natAbs : ℝ) := by
    rw [hqU_Z]; dsimp only [sgn_q]; split_ifs with h0
    · rw [Int.cast_one, one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0), Int.cast_neg, neg_neg]
  have hsgn_sq : (sgn_q : ℝ) * (sgn_q : ℝ) = 1 := by dsimp only [sgn_q]; split_ifs <;> norm_num
  refine ⟨hqU_ne, ?_, qU_Z, sgn_q, hqU_Z, hqUZ_ne, Int.natAbs_pos.mpr hqUZ_ne, hqU_sgn, hsgn_sq,
    fun h0 ↦ by rw [h0, mul_zero] at hsgn_sq; norm_num at hsgn_sq⟩
  rw [hqU_Z, ← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hqUZ_ne

private lemma theta_eq_of_top_binom {θ qU β tU' : ℝ} {k₁ qU_abs : ℕ} {aU k₂ sgn_q : ℤ}
    (hk₁ : 1 ≤ k₁) (hqU_abs : 1 ≤ qU_abs) (hqU_ne : qU ≠ 0)
    (hqU_sgn : qU = (sgn_q : ℝ) * (qU_abs : ℝ)) (hsgn_sq : (sgn_q : ℝ) * (sgn_q : ℝ) = 1)
    (hsgn_ne : (sgn_q : ℝ) ≠ 0)
    (hθ : qU * θ = ((aU : ℝ) - (k₂ : ℝ) * (β * qU)) / (k₁ : ℝ) + tU') :
    θ = (((sgn_q * aU : ℤ) : ℝ) + ((-(k₂ * (qU_abs : ℤ)) : ℤ) : ℝ) * β) /
        ((k₁ * qU_abs : ℕ) : ℝ) + tU' / qU := by
  have hk₁R : (k₁ : ℝ) ≠ 0 := by positivity
  have hqR : (qU_abs : ℝ) ≠ 0 := by positivity
  have h1 : θ = ((aU : ℝ) - (k₂ : ℝ) * (β * qU)) / ((k₁ : ℝ) * qU) + tU' / qU := by
    have h0 := eq_div_of_mul_eq hqU_ne (mul_comm θ qU ▸ hθ); rw [h0]; ring
  rw [h1, hqU_sgn]; push_cast; congr 1; field_simp [hk₁R, hqR, hsgn_ne]
  linear_combination -(aU : ℝ) * hsgn_sq

private lemma int_eq_zero_of_div_norm_le_rpow {β c μ' κ₁ κ₂ C_B : ℝ}
    {E₁ E₂ i₀ : ℕ} (Xval : ℕ) (hX1 : 1 ≤ Xval) (hμ'1 : 1 ≤ μ') (hc0 : 0 < c)
    (hc : ∀ m : ℤ, m ≠ 0 → c / |(m : ℝ)| ^ (μ' + 1 - 1) ≤ ‖(((m : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖)
    (hi₀1 : 1 ≤ i₀) (qval : ℕ) (hq1 : 1 ≤ qval)
    (hq_bd : (qval : ℝ) ≤ C_B * (3 / (Xval : ℝ) ^ (-κ₁ / μ')) ^ E₁)
    {kval : ℤ} (hk_bd : |(kval : ℝ)| ≤ (2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂)
    (hsm : (Xval : ℝ) ^ i₀ *
      ‖(((kval : ℝ) * β / (qval : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂)
    (hX_gt : C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * ((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' / c <
      (Xval : ℝ) ^ (1 - ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - (E₂ : ℝ) * κ₂)) : kval = 0 := by
  have hXpos : (0 : ℝ) < Xval := by exact_mod_cast (by omega : 0 < Xval)
  have hnorm : ‖(((kval : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
      (qval : ℝ) * ((2 / (Xval : ℝ) ^ (-κ₂ / μ')) ^ E₂ / Xval) :=
    ((div_le_iff₀ (by positivity : (0 : ℝ) < qval)).mp ((norm_addCircle_div_ge hq1 _).trans
      (norm_le_div_X_of_mul hX1 hi₀1 (by positivity) hsm))).trans_eq (mul_comm _ _)
  refine int_eq_zero_of_addCircle_norm_le (by linarith) (by positivity) hc hk_bd hnorm ?_
  rw [add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq_bd (by positivity)) (by positivity)).trans_lt ?_
  rw [rpow_div_delta_rpow hX1 E₂ zero_le_two, rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂,
    show (E₂ : ℝ) * κ₂ / μ' * μ' = (E₂ : ℝ) * κ₂ by field_simp [(by linarith : μ' ≠ 0)],
    show ((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂) *
      (C_B * ((3 : ℝ) ^ E₁ * (Xval : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) *
        ((2 : ℝ) ^ E₂ * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (Xval : ℝ))) =
      (((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' * (Xval : ℝ) ^ ((E₂ : ℝ) * κ₂)) *
        ((C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
          (Xval : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1)) by
        rw [Real.rpow_sub hXpos, Real.rpow_one, add_div, Real.rpow_add hXpos]; ring]
  exact rpow_mul_rpow_lt hX1 hc0 (by convert hX_gt using 2 <;> ring)

private lemma rpow_drop_tstar_le {X E₁ E₂ : ℕ} (hX1 : 1 ≤ X) {κ₁ κ₂ μ' C_B C_mul : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hμ' : 0 < μ') (hCB : 0 ≤ C_B) :
    let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
    (C_B * (3 / δ₁) ^ E₁) * ((2 / δ₂) ^ E₂ / (X : ℝ) +
      (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / (X : ℝ)))) ≤
      (C_B * (3 : ℝ) ^ E₁ * ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂)) *
        (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1) := by
  dsimp only; have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 : (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ) ≤
      (2 : ℝ) ^ E₂ * ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / X) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by exact_mod_cast hX1)
        (by positivity))) hXpos.le) (by positivity)
  rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂]
  refine (mul_le_mul_of_nonneg_left (by linarith only [h1,
    show (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') *
      (C_mul * (C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) / (X : ℝ))) =
    (C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
      ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ)) by ring] :
    _ ≤ ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
      ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') / (X : ℝ)))
    (by positivity)).trans_eq ?_
  rw [show (2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1 =
      (E₁ : ℝ) * κ₁ / μ' + ((E₁ : ℝ) * κ₁ / μ' + (E₂ : ℝ) * κ₂ / μ') - 1 by ring,
    Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_add hXpos, Real.rpow_add hXpos]; ring

private lemma poly_eq_C_mul_of_binomCoeff {A B : Polynomial ℝ} {D : ℕ} {c : ℝ}
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 = 0) (hA_deg : A.natDegree ≤ D) (hB_deg : B.natDegree ≤ D)
    (hbi : ∀ i ∈ Finset.Icc 1 D, binomCoeff A i = c * binomCoeff B i) : A = Polynomial.C c * B := by
  rw [poly_eq_sum_binomCoeff A D hA_deg, poly_eq_sum_binomCoeff B D hB_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; simp [hA0, hB0]
  · rw [hbi i (Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩),
      Polynomial.C_mul, mul_assoc]

private lemma exists_ratPoly_binom_den (P : Polynomial ℚ) (D : ℕ) :
    ∃ (M : ℕ) (z : ℕ → ℤ), 1 ≤ M ∧
      ∀ i ∈ Finset.Icc 1 D, (M : ℝ) * binomCoeff (P.map (algebraMap ℚ ℝ)) i = (z i : ℝ) := by
  choose r hr using fun i ↦ binomCoeff_ratPoly (Q := P) i
  let M : ℕ := ∏ i ∈ Finset.Icc 1 D, (r i).den
  have hmem (i : ℕ) : ∃ z : ℤ, i ∈ Finset.Icc 1 D → (M : ℚ) * r i = (z : ℚ) := by
    by_cases hi : i ∈ Finset.Icc 1 D
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (r j).den) hi
      exact ⟨(k : ℤ) * (r i).num, fun _ ↦ by
        dsimp only [M]; rw [hk, Nat.cast_mul, mul_comm ((r i).den : ℚ), mul_assoc,
          Rat.den_mul_eq_num]; push_cast; ring⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose z hz using hmem
  exact ⟨M, z, Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (r i).pos.ne'),
    fun i hi ↦ by rw [hr i]; exact_mod_cast hz i hi⟩

private theorem abelian_dichotomy {s d X : ℕ} {δ : ℝ} {deg : Fin d → ℕ} {g : ℤ → Fin d → ℝ}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hd2 : (d : ℝ) ≤ 2)
    (hdeg : ∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) (hmono : Monotone deg)
    (hg : QuotientGroup.IsCoordPolySeq deg (zeroStructConst d) g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX1 : 1 ≤ X) :
    let E := Classical.choose (QuotientGroup.coord_malcev_total_dichotomy s d hs hd)
    QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst d) δ X g ∨
      ∃ k : Fin d → ℤ, k ≠ 0 ∧ (∀ r : Fin d, |(k r : ℝ)| ≤ (2 / δ) ^ E) ∧
        AddCircle.smoothnessNorm s X
          (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ (2 / δ) ^ E := by
  have h := (Classical.choose_spec (QuotientGroup.coord_malcev_total_dichotomy s d hs hd)).2
    deg hdeg hmono (max 2 (d : ℝ)) δ X (zeroStructConst d) g
    (isCoordMalcev_zeroStructConst hs hd deg hdeg hmono) (isCoordLattice_zeroStructConst d)
    hg hδ0 hδ1 hX1
  rw [max_eq_left hd2] at h
  exact h.imp_right fun ⟨k, hk_ne, _, hk_bd, hk_sm⟩ ↦ ⟨k, hk_ne, hk_bd, hk_sm⟩

/-! ### Section 4.2: Shared `G₂/Γ₂` Obstruction Analysis & Major-Arc Reductions -/

private lemma exists_g2_obstruction_k4_ne
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ C_B : ℝ}
    (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hPdeg : P.natDegree ≤ U)
    (hR0 : R.eval 0 = 0) (hR_not_rat : NotRatPoly R) (hμ'1 : 1 ≤ μ')
    (hμ' : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂)
    (hκ_lt : (bracketExp1 U V : ℝ) * κ₁ + 2 * (bracketExp2 U V : ℝ) * κ₂ < 1) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ (k₁ : ℕ) (k₂ : ℤ) (T : Polynomial ℝ),
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
      1 ≤ k₁ → (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V → T.natDegree ≤ max U V →
      ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
        (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U) (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
      ∃ k₃ k₄ : ℤ, k₄ ≠ 0 ∧
        |(k₃ : ℝ)| ≤ (2 / δ₂) ^ bracketExp2 U V ∧ |(k₄ : ℝ)| ≤ (2 / δ₂) ^ bracketExp2 U V ∧
        ∀ i ∈ Finset.Icc 1 (2 * max U V),
          (X : ℝ) ^ i * ‖(((k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
            (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U /
                ((k₁ : ℝ) * binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) *
                binomCoeff (P.map (algebraMap ℚ ℝ)) i - binomCoeff (T * R) i +
              ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i) : ℝ) :
            AddCircle (1 : ℝ))‖ ≤ (2 / δ₂) ^ bracketExp2 U V := by
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V; set E₂ : ℕ := bracketExp2 U V
  obtain ⟨i₀, hi₀1, hi₀V, hi₀_irr, hi₀_exp, _⟩ :=
    exists_max_irrational_binomCoeff_with_exponent hR0 hR_not_rat hμ'
  obtain ⟨c, hc0, hc⟩ := exists_addCircle_norm_ge_of_irrationalityExponent_le hi₀_irr hi₀_exp
    (by linarith : μ' < μ' + 1)
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_nat_rpow_gt
    (C := C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂ * ((2 : ℝ) ^ (E₂ : ℝ)) ^ μ' / c)
    (α := 1 - ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - (E₂ : ℝ) * κ₂)
    (by linarith [div_le_self (by positivity : (0 : ℝ) ≤ (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) hμ'1])
  refine ⟨X₀, hX₀1, fun X hX k₁ k₂ T ↦ ?_⟩; dsimp only; intro hk₁1 hk₁_bd hT_deg hnotEq
  set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ'); have hX1 : 1 ≤ X := le_trans hX₀1 hX
  obtain ⟨hδ₂0, hδ₂1⟩ := rpow_delta_pos_le_one hX1 κ₂ μ' hκ₂0 (by linarith)
  let rU : ℝ := binomCoeff R U; let qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  have hs : 2 * max 1 (max U V) = 2 * D := by dsimp only [D]; omega
  obtain ⟨k, hk_ne, hk_bd, hk_sm⟩ := (abelian_dichotomy (s := 2 * max 1 (max U V)) (d := 2)
    (by omega) (by omega) (by norm_num) (fun r ↦ by fin_cases r <;> simp <;> omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega)
    (isCoordPolySeq_g2TildeSeq hPdeg hT_deg hV.symm.le (k₁ : ℤ) k₂ rU qU) hδ₂0 hδ₂1 hX1
    ).resolve_left hnotEq
  rw [← bracketExp2_def U V] at hk_bd hk_sm
  rw [hs] at hk_sm
  let H₂ : Polynomial ℝ := Polynomial.C ((k 0 : ℝ) / (k₁ : ℝ)) * R + Polynomial.C (k 1 : ℝ) *
    (Polynomial.C (-(k₂ : ℝ) * rU / ((k₁ : ℝ) * qU)) * (P.map (algebraMap ℚ ℝ)) - T * R +
      Polynomial.C ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * R ^ 2)
  have hH₂_b (i : ℕ) : binomCoeff H₂ i = (k 0 : ℝ) / (k₁ : ℝ) * binomCoeff R i +
      (k 1 : ℝ) * ((-(k₂ : ℝ) * rU / ((k₁ : ℝ) * qU)) * binomCoeff (P.map (algebraMap ℚ ℝ)) i -
        binomCoeff (T * R) i + ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i) := by
    dsimp only [H₂]; rw [binomCoeff_add, binomCoeff_C_mul, binomCoeff_C_mul, binomCoeff_add,
      binomCoeff_sub, binomCoeff_C_mul, binomCoeff_C_mul]
  rw [show (fun n : ℤ ↦ ((∑ r : Fin 2, (k r : ℝ) *
        g2TildeSeq (k₁ : ℤ) k₂ P R T rU qU n r : ℝ) : AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((H₂.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) from funext fun n ↦ congrArg _ (by
        rw [Fin.sum_univ_two, g2TildeSeq_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, H₂,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C]; ring)] at hk_sm
  have hH₂_sm := (smoothnessNorm_poly_le_iff (by positivity)).mp hk_sm
  have hk1_ne : k 1 ≠ 0 := fun hk1 ↦ by
    have hbd := hH₂_sm i₀ (Finset.mem_Icc.mpr ⟨hi₀1, by have := le_max_right U V; omega⟩)
    rw [hH₂_b i₀, hk1, Int.cast_zero, zero_mul, add_zero, div_mul_eq_mul_div] at hbd
    have hk0 := int_eq_zero_of_div_norm_le_rpow X hX1 hμ'1 hc0 hc hi₀1 k₁ hk₁1 hk₁_bd (hk_bd 0)
      hbd (hX₀ X hX)
    exact hk_ne (funext fun r ↦ by fin_cases r <;> simp [hk0, hk1])
  exact ⟨k 0, k 1, hk1_ne, hk_bd 0, hk_bd 1, fun i hi ↦ hH₂_b i ▸ hH₂_sm i hi⟩

private lemma major_arcs_of_k2_eq_zero
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ C_B : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hR0 : R.eval 0 = 0) (hQint : IsIntValuedPoly Q) (hμ'1 : 1 ≤ μ')
    (hκ₁0 : 0 < κ₁) (hκ₂0 : 0 < κ₂)
    (hκ_lt : 2 * (bracketExp1 U V : ℝ) * κ₁ + (bracketExp2 U V : ℝ) * κ₂ < 1) (hCB : 1 ≤ C_B) :
    ∃ C_q C_t : ℝ, 0 < C_q ∧ 0 < C_t ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (T : Polynomial ℝ) (k₃ k₄ : ℤ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        k₂ = 0 → 1 ≤ k₁ → (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        (∀ i ∈ Finset.Icc 1 (max U V), |t' i| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        T.eval 0 = 0 → T.natDegree ≤ max U V →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) →
        k₄ ≠ 0 → |(k₄ : ℝ)| ≤ (2 / δ₂) ^ bracketExp2 U V →
        (∀ i ∈ Finset.Icc 1 (2 * max U V),
          (X : ℝ) ^ i * ‖(((k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
            (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U /
                ((k₁ : ℝ) * binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) *
                binomCoeff (P.map (algebraMap ℚ ℝ)) i - binomCoeff (T * R) i +
              ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i) : ℝ) :
            AddCircle (1 : ℝ))‖ ≤ (2 / δ₂) ^ bracketExp2 U V) →
        ∃ (a₀ : ℤ) (q₀ : ℕ) (t₀ : ℝ), 1 ≤ q₀ ∧ (q₀ : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
          |t₀| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
          θ = (a₀ : ℝ) / (q₀ : ℝ) + t₀ := by
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V; set E₂ : ℕ := bracketExp2 U V
  set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  obtain ⟨hqU_ne, hqU_ge1, qU_Z, sgn_q, _, _, hqU_abs1, hqU_sgn, hsgn_sq, hsgn_ne⟩ :=
    exists_top_binomCoeff_int_sign hU hU1 hQint
  set qU_abs : ℕ := qU_Z.natAbs
  obtain ⟨C_mul, hC_mul_pos, hC_mul⟩ := binomCoeff_mul_le D V R hR0 hV.symm.le
  obtain ⟨C_down, hC_down_pos, hC_down⟩ :=
    exists_binomCoeff_bound_of_mul_bound (U := U) hV1 hR0 hV.symm
  have h1e : 0 ≤ (E₁ : ℝ) * κ₁ := by positivity
  have h2e : 0 ≤ (E₂ : ℝ) * κ₂ := by positivity
  obtain ⟨X₁, hX₁1, hX₁⟩ := exists_nat_rpow_gt (C := C_B ^ 2 * (3 : ℝ) ^ (2 * E₁))
    (α := 1 - 2 * (E₁ : ℝ) * κ₁ / μ')
    (by linarith [div_le_self (by linarith : 0 ≤ 2 * (E₁ : ℝ) * κ₁) hμ'1])
  obtain ⟨X₂, _, hX₂⟩ := exists_nat_rpow_gt (C := 2 * (C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂))
    (α := 1 - ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')
    (by linarith [div_le_self (by linarith : 0 ≤ (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) hμ'1])
  refine ⟨C_B * (qU_abs : ℝ), C_down, by positivity, hC_down_pos, max X₁ X₂,
    le_trans hX₁1 (le_max_left _ _), fun X hX θ k₁ k₂ a t' T k₃ k₄ ↦ ?_⟩; dsimp only
  intro hk₂0 hk₁1 hk₁_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hk₄_ne hk₄_bd hsm; subst hk₂0
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  have hX1 : 1 ≤ X := le_trans hX₁1 (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
  have ht'_zero_gt (i : ℕ) (hi : i ∈ Finset.Icc 1 D) (hiU : U < i) : t' i = 0 := by
    have hti := hθ_binom i hi
    rw [binomCoeff_ratPoly_eq_zero_of_gt (by omega : Q.natDegree < i), zero_mul,
      Int.cast_zero, zero_mul, sub_zero] at hti
    have h1 : |(a i : ℝ)| ≤ (C_B * (3 / δ₁) ^ E₁) ^ 2 / (X : ℝ) := by
      rw [show (a i : ℝ) = -(k₁ : ℝ) * t' i by field_simp [hk₁pos.ne'] at hti; linarith,
        abs_mul, abs_neg, abs_of_pos hk₁pos]
      exact (mul_le_mul hk₁_bd
        (t'_le_div_X hX1 (Finset.mem_Icc.mp hi).1 (by positivity) (ht'_bd i hi))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : (C_B * (3 / δ₁) ^ E₁) ^ 2 / (X : ℝ) < 1 := by
      rw [mul_pow, rpow_div_delta_eq hX1 E₁, mul_pow, ← pow_mul, mul_comm E₁ 2,
        ← Real.rpow_natCast ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) 2, ← Real.rpow_mul hXpos.le,
        show (E₁ : ℝ) * κ₁ / μ' * (2 : ℕ) = 2 * (E₁ : ℝ) * κ₁ / μ' by push_cast; ring,
        show C_B ^ 2 * ((3 : ℝ) ^ (2 * E₁) * (X : ℝ) ^ (2 * (E₁ : ℝ) * κ₁ / μ')) / (X : ℝ) =
          (C_B ^ 2 * (3 : ℝ) ^ (2 * E₁)) * (X : ℝ) ^ (2 * (E₁ : ℝ) * κ₁ / μ' - 1) by
            rw [Real.rpow_sub hXpos, Real.rpow_one]; ring]
      exact mul_rpow_lt_of_rpow_gt hX1 zero_lt_one
        (by convert hX₁ X (le_trans (le_max_left _ _) hX) using 2 <;> ring)
    have hai0 : a i = 0 := by
      by_contra hne; have : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hai0, Int.cast_zero, zero_div, zero_add] at hti; linarith
  have hT_degU : T.natDegree ≤ U := by
    have hpoly : T = ∑ j ∈ Finset.Icc 1 U,
        Polynomial.C (binomCoeff T j) * QuotientGroup.choosePoly j := by
      conv_lhs => rw [poly_eq_sum_binomCoeff T D hT_deg]
      rw [show Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), binomCoeff_zero, hT0, map_zero, zero_mul, zero_add]
      symm; refine Finset.sum_subset (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        le_trans (Finset.mem_Icc.mp hj).2 (le_max_left U V)⟩) fun j hj hnot ↦ ?_
      rw [hT_binom j hj, ht'_zero_gt j hj (by simp only [Finset.mem_Icc] at hj hnot; omega),
        map_zero, zero_mul]
    rw [hpoly]; exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((QuotientGroup.natDegree_choosePoly_le j).trans (Finset.mem_Icc.mp hj).2))
  have hTR_small (m : ℕ) : |k₄ * binomCoeff (T * R) m| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hk₄_bd (hC_mul T _ (by positivity) hT0 hT_deg (fun i hi ↦ hT_binom i hi ▸
      t'_le_div_X hX1 (Finset.mem_Icc.mp hi).1 (by positivity) (ht'_bd i hi)) m)
      (abs_nonneg _) (by positivity)).trans (le_of_lt ?_)
    rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂,
      show (2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ') *
          (C_mul * (C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) / (X : ℝ))) =
        (C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) *
          (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') / (X : ℝ) by
        rw [add_div, Real.rpow_add hXpos]; ring]
    exact rpow_mul_lt_half hX1 (hX₂ X (le_trans (le_max_right _ _) hX))
  have hmul_bd (m : ℕ) (hm : m ∈ Finset.Icc (V + 1) (U + V)) :
      |binomCoeff (T * R) m| ≤ (2 / δ₂) ^ E₂ / (X : ℝ) ^ m := by
    rcases Finset.mem_Icc.mp hm with ⟨hmV, hmUV⟩
    have h1 := hsm m (Finset.mem_Icc.mpr ⟨by omega,
      by have := le_max_left U V; have := le_max_right U V; omega⟩)
    rw [binomCoeff_eq_zero_of_gt_natDegree (by omega : R.natDegree < m), mul_zero, zero_add,
      Int.cast_zero, neg_zero, zero_mul, zero_div, zero_mul, zero_sub, zero_div, zero_mul,
      add_zero, mul_neg, QuotientAddGroup.mk_neg, norm_neg,
      norm_addCircle_eq_abs_of_le_half (hTR_small m), abs_mul] at h1
    have hle1 : (X : ℝ) ^ m * |binomCoeff (T * R) m| ≤ (2 / δ₂) ^ E₂ :=
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
        (by exact_mod_cast Int.one_le_abs hk₄_ne : (1 : ℝ) ≤ |(k₄ : ℝ)|)) (by positivity)).trans h1
    exact (le_div_iff₀ (pow_pos hXpos m)).mpr (by linarith)
  have htU_bd := hC_down T ((2 / δ₂) ^ E₂) (X : ℝ) (by positivity) (by exact_mod_cast hX1)
    hT0 hT_degU hmul_bd U (Finset.mem_Icc.mpr ⟨hU1, le_rfl⟩)
  rw [hT_binom U (Finset.mem_Icc.mpr ⟨hU1, le_max_left U V⟩), show V + U = U + V by omega] at htU_bd
  refine ⟨sgn_q * a U, k₁ * qU_abs, t' U / qU, Nat.mul_pos hk₁1 hqU_abs1,
    by rw [Nat.cast_mul]
       exact (mul_le_mul_of_nonneg_right hk₁_bd (by positivity)).trans_eq (by ring),
    by rw [abs_div]; exact ((div_le_self (abs_nonneg _) hqU_ge1).trans htU_bd).trans_eq (by ring),
    by simpa using theta_eq_of_top_binom hk₁1 hqU_abs1 hqU_ne hqU_sgn hsgn_sq hsgn_ne (k₂ := 0)
        (β := 0) (by simpa [qU] using hθ_binom U (Finset.mem_Icc.mpr ⟨hU1, le_max_left U V⟩))⟩

/-- **Section 7.2 major-arc reduction, Case I** (`R² ∉ ℚ[n]`, `main.tex:767-792`): failure of total
$\delta_2$-equidistribution of `g2TildeSeq` forces `k₂ = 0` and major-arc localization
`θ = a₀ / q₀ + t₀` with `q₀ ≪ δ₁^{-E₁}` and `|t₀| ≪ δ₂^{-E₂} X^{-(U + V)}`. -/
theorem major_arcs_of_not_totalequidG2_sq_not_rat
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ C_B : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (_hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hR_not_rat : NotRatPoly R) (hR2_not_rat : NotRatPoly (R ^ 2))
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hμ'R2 : ∀ k : ℕ, TauCeti.irrationalityExponent ((R ^ 2).coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) (hCB : 1 ≤ C_B) :
    ∃ C_q C_t : ℝ, 0 < C_q ∧ 0 < C_t ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (T : Polynomial ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        1 ≤ k₁ → (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        |(k₂ : ℝ)| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        (∀ i ∈ Finset.Icc 1 (max U V),
          |t' i| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 (max U V),
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        T.eval 0 = 0 → T.natDegree ≤ max U V →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) →
        ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
          (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U)
            (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
        k₂ = 0 ∧ ∃ (a₀ : ℤ) (q₀ : ℕ) (t₀ : ℝ),
          1 ≤ q₀ ∧ (q₀ : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
          |t₀| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
          θ = (a₀ : ℝ) / (q₀ : ℝ) + t₀ := by
  rcases (isBracketKappa_iff U V κ₁ κ₂ κ₃).mp hκ with ⟨hκ₁0, hκ₂0, _, _, _, _, hκ46, _, _⟩
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V; set E₂ : ℕ := bracketExp2 U V
  have h1e : 0 ≤ (E₁ : ℝ) * κ₁ := by positivity
  have h2e : 0 ≤ (E₂ : ℝ) * κ₂ := by positivity
  obtain ⟨X_ob, hX_ob1, hX_ob⟩ := exists_g2_obstruction_k4_ne (Q := Q) (C_B := C_B) hV hU1 hV1
    hPdeg hR0 hR_not_rat hμ'1 hμ'R hκ₁0 hκ₂0 (by linarith)
  obtain ⟨C_q, C_t, hCq, hCt, X_ma, _, hX_ma⟩ := major_arcs_of_k2_eq_zero (P := P) hU hV hU1 hV1
    hR0 hQint hμ'1 hκ₁0 hκ₂0 (by linarith) hCB
  obtain ⟨k_hi, hk_hi_gt, _, hk_hi_irr⟩ :=
    exists_irrational_sq_binomCoeff_gt_deg hR_not_rat hR2_not_rat hR0 (by omega)
  obtain ⟨k₀, hk₀_gt, hk₀_le, hk₀_irr, hk₀_exp, _⟩ :=
    exists_max_irrational_binomCoeff_gt_with_exponent ⟨k_hi, hk_hi_gt, hk_hi_irr⟩ hμ'R2
  obtain ⟨c, hc0, hc⟩ := exists_addCircle_norm_ge_of_irrationalityExponent_le hk₀_irr hk₀_exp
    (by linarith : μ' < μ' + 1)
  obtain ⟨C_mul, hC_mul_pos, hC_mul⟩ := binomCoeff_mul_le D V R hR0 hV.symm.le
  set K_fac : ℝ := (C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) ^ μ'
  set B_fac : ℝ := 2 * C_B * (3 : ℝ) ^ E₁ *
    ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂)
  obtain ⟨X_k2, _, hX_k2⟩ := exists_nat_rpow_gt (C := K_fac * B_fac / c)
    (α := 1 - (2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂))
    (by linarith [div_le_self (by positivity : (0 : ℝ) ≤ 2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) hμ'1])
  refine ⟨C_q, C_t, hCq, hCt, max X_ob (max X_ma X_k2),
    le_trans hX_ob1 (le_max_left _ _), fun X hX θ k₁ k₂ a t' T ↦ ?_⟩
  dsimp only; intro hk₁1 hk₁_bd hk₂_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hnotEq
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  have hX1 : 1 ≤ X := le_trans hX_ob1 (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨k₃, k₄, hk₄_ne, _, hk₄_bd, hsm⟩ := hX_ob X (le_trans (le_max_left _ _) hX)
    k₁ k₂ T hk₁1 hk₁_bd hT_deg hnotEq
  have hk₂_zero : k₂ = 0 := by
    have h1 := hsm k₀ (Finset.mem_Icc.mpr ⟨by omega,
      by have := Polynomial.natDegree_pow_le (p := R) (n := 2); have := le_max_right U V; omega⟩)
    have hPi : binomCoeff R U * binomCoeff (P.map (algebraMap ℚ ℝ)) k₀ = 0 := by
      by_cases hUV : U ≤ V
      · rw [binomCoeff_ratPoly_eq_zero_of_gt (by omega), mul_zero]
      · rw [binomCoeff_eq_zero_of_gt_natDegree (P := R) (by omega), zero_mul]
    rw [binomCoeff_eq_zero_of_gt_natDegree (by omega : R.natDegree < k₀), mul_zero, zero_add,
      show (-(k₂ : ℝ) * binomCoeff R U / ((k₁ : ℝ) * binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) *
          binomCoeff (P.map (algebraMap ℚ ℝ)) k₀ =
        (-(k₂ : ℝ) / ((k₁ : ℝ) * binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) *
          (binomCoeff R U * binomCoeff (P.map (algebraMap ℚ ℝ)) k₀) by ring,
      hPi, mul_zero, zero_sub] at h1
    have hTR_bd := hC_mul T _ (by positivity) hT0 hT_deg (fun i hi ↦ hT_binom i hi ▸
      t'_le_div_X hX1 (Finset.mem_Icc.mp hi).1 (by positivity) (ht'_bd i hi)) k₀
    have hnorm2 : ‖((((k₂ * k₄ : ℤ) : ℝ) * binomCoeff (R ^ 2) k₀ / ((2 * k₁ : ℕ) : ℝ) : ℝ) :
        AddCircle (1 : ℝ))‖ ≤ (2 / δ₂) ^ E₂ / X + |(k₄ : ℝ)| * |binomCoeff (T * R) k₀| := by
      rw [show ((k₂ * k₄ : ℤ) : ℝ) * binomCoeff (R ^ 2) k₀ / ((2 * k₁ : ℕ) : ℝ) =
        (k₄ : ℝ) * (-binomCoeff (T * R) k₀ + ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) k₀) +
        (k₄ : ℝ) * binomCoeff (T * R) k₀ by push_cast; ring]
      exact (norm_addCircle_add_le _ _).trans (add_le_add
        (norm_le_div_X_of_mul hX1 (by omega) (by positivity) h1)
        ((norm_addCircle_le_abs _).trans_eq (abs_mul _ _)))
    have hnorm3 : ‖((((k₂ * k₄ : ℤ) : ℝ) * binomCoeff (R ^ 2) k₀ : ℝ) : AddCircle (1 : ℝ))‖ ≤
        2 * ((k₁ : ℝ) *
          ((2 / δ₂) ^ E₂ / X + (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / X)))) := by
      have hsub := (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * k₁ : ℕ) : ℝ))).mp
        ((norm_addCircle_div_ge (q := 2 * k₁) (by omega) _).trans hnorm2)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hsub
      refine hsub.trans ?_
      rw [mul_comm _ (2 * (k₁ : ℝ)), mul_assoc 2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul hk₄_bd hTR_bd (abs_nonneg _) (by positivity)) _)
        (by positivity)) zero_le_two
    have hlt : ((C_B * (3 / δ₁) ^ E₁) * ((2 / δ₂) ^ E₂)) ^ ((μ' + 1) - 1) *
        (2 * ((k₁ : ℝ) * ((2 / δ₂) ^ E₂ / X +
          (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / X))))) < c := by
      rw [add_sub_cancel_right]
      have hstep : 2 * ((k₁ : ℝ) * ((2 / δ₂) ^ E₂ / X +
            (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / X)))) ≤
          B_fac * (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1) :=
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk₁_bd (by positivity))
          zero_le_two).trans (mul_le_mul_of_nonneg_left (rpow_drop_tstar_le (E₁ := E₁) (E₂ := E₂)
          (κ₁ := κ₁) (κ₂ := κ₂) (μ' := μ') (C_B := C_B) (C_mul := C_mul) hX1 hκ₁0.le (by linarith)
          (by positivity)) zero_le_two)).trans_eq (by dsimp only [B_fac]; ring)
      refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_lt ?_
      rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂,
        show C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) *
            ((2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ')) =
          (C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂) * (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') by
          rw [add_div, Real.rpow_add hXpos]; ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le,
        show ((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' * μ' = (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂ by
          field_simp [(by linarith : μ' ≠ 0)]]
      exact rpow_mul_rpow_lt hX1 hc0 (by
        convert hX_k2 X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX) using 2
        ring)
    exact (mul_eq_zero.mp (int_eq_zero_of_addCircle_norm_le (by linarith) (by positivity) hc
      (by rw [Int.cast_mul, abs_mul]; exact mul_le_mul hk₂_bd hk₄_bd (abs_nonneg _) (by positivity))
      hnorm3 hlt)).resolve_right hk₄_ne
  exact ⟨hk₂_zero, hX_ma X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
    θ k₁ k₂ a t' T k₃ k₄ hk₂_zero hk₁1 hk₁_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hk₄_ne hk₄_bd hsm⟩

/-- **Section 7.2 major-arc reduction, Case II** (`R² ∈ ℚ[n]`, non-collinear, `main.tex:855-870`):
if `P, Q, R` are not all scalar multiples of one another, failure of total
$\delta_2$-equidistribution of `g2TildeSeq` forces `k₂ = 0` and major-arc localization
`θ = a₀ / q₀ + t₀`. -/
theorem major_arcs_of_not_totalequidG2_sq_rat_noncollinear
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₂ κ₃ C_B : ℝ}
    (hU : U = Q.natDegree) (hV : V = R.natDegree) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hPdeg : P.natDegree ≤ U) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) (hR0 : R.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hR_not_rat : NotRatPoly R) (hR2_rat : IsRatPoly (R ^ 2))
    (hnoncol : ¬ ((∃ β : ℝ, R = Polynomial.C β * Q.map (algebraMap ℚ ℝ)) ∧
      (∃ β' : ℝ, P.map (algebraMap ℚ ℝ) = Polynomial.C β' * R)))
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U V κ₁ κ₂ κ₃) (hCB : 1 ≤ C_B) :
    ∃ C_q C_t : ℝ, 0 < C_q ∧ 0 < C_t ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (T : Polynomial ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        1 ≤ k₁ → (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        |(k₂ : ℝ)| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
        (∀ i ∈ Finset.Icc 1 (max U V),
          |t' i| ≤ C_B * (3 / δ₁) ^ bracketExp1 U V / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 (max U V),
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        T.eval 0 = 0 → T.natDegree ≤ max U V →
        (∀ i ∈ Finset.Icc 1 (max U V), binomCoeff T i = t' i) →
        ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
          (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U)
            (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
        k₂ = 0 ∧ ∃ (a₀ : ℤ) (q₀ : ℕ) (t₀ : ℝ),
          1 ≤ q₀ ∧ (q₀ : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U V ∧
          |t₀| ≤ C_t * (2 / δ₂) ^ bracketExp2 U V / (X : ℝ) ^ (U + V) ∧
          θ = (a₀ : ℝ) / (q₀ : ℝ) + t₀ := by
  rcases (isBracketKappa_iff U V κ₁ κ₂ κ₃).mp hκ with ⟨hκ₁0, hκ₂0, _, _, _, _, hκ46, _, _⟩
  set D : ℕ := max U V; set E₁ : ℕ := bracketExp1 U V; set E₂ : ℕ := bracketExp2 U V
  let PR := P.map (algebraMap ℚ ℝ); let QR := Q.map (algebraMap ℚ ℝ)
  have h1e : 0 ≤ (E₁ : ℝ) * κ₁ := by positivity
  have h2e : 0 ≤ (E₂ : ℝ) * κ₂ := by positivity
  obtain ⟨β, R₀, hβ_irr, hβ2_rat, hR_eq⟩ :=
    exists_quadIrrat_mul_ratPoly_of_sq_rat hR_not_rat hR2_rat hR0 (by omega)
  obtain ⟨cβ, hcβ0, hcβ⟩ := exists_addCircle_norm_ge_of_irrationalityExponent_le hβ_irr
    (by simpa using irrationalityExponent_le_two_of_sq_rat hβ2_rat) (by norm_num : (2 : ℝ) < 3)
  obtain ⟨R2Q, hR2Q⟩ := (isRatPoly_iff _).mp hR2_rat
  obtain ⟨D_r2, z_r2, hD_r2_1, hz_r2⟩ := exists_ratPoly_binom_den R2Q (2 * D)
  obtain ⟨D_s, z_s, hD_s1, hz_s⟩ := exists_ratPoly_binom_den R₀ D
  obtain ⟨D_p, z_p, hD_p1, hz_p⟩ := exists_ratPoly_binom_den P D
  obtain ⟨D_q, z_q, hD_q1, hz_q⟩ := exists_ratPoly_binom_den Q D
  set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  obtain ⟨hqU_ne, _, qU_Z, _, hqU_Z, _, _, _, _, _⟩ := exists_top_binomCoeff_int_sign hU hU1 hQint
  have hDs0 : (D_s : ℝ) ≠ 0 := by positivity
  have hDp0 : (D_p : ℝ) ≠ 0 := by positivity
  have hDq0 : (D_q : ℝ) ≠ 0 := by positivity
  have hDr20 : (D_r2 : ℝ) ≠ 0 := by positivity
  have hRi_div (i : ℕ) (hi : i ∈ Finset.Icc 1 D) :
      binomCoeff R i = (z_s i : ℝ) * β / (D_s : ℝ) := by
    rw [eq_div_iff hDs0, hR_eq, binomCoeff_C_mul, mul_comm (β * _), ← mul_assoc, mul_comm (D_s : ℝ),
      mul_assoc, hz_s i hi, mul_comm]
  obtain ⟨X_ob, hX_ob1, hX_ob⟩ := exists_g2_obstruction_k4_ne (Q := Q) (C_B := C_B) hV hU1 hV1
    hPdeg hR0 hR_not_rat hμ'1 hμ'R hκ₁0 hκ₂0 (by linarith)
  obtain ⟨C_q, C_t, hCq, hCt, X_ma, _, hX_ma⟩ := major_arcs_of_k2_eq_zero (P := P) hU hV hU1 hV1
    hR0 hQint hμ'1 hκ₁0 hκ₂0 (by linarith) hCB
  obtain ⟨C_mul, hC_mul_pos, hC_mul⟩ := binomCoeff_mul_le D V R hR0 hV.symm.le
  set M_z : ℝ := 1 + ∑ i ∈ Finset.Icc 1 D, (|(z_q i : ℝ)| + |(z_s i : ℝ)| + |(z_p i : ℝ)|)
  have hMz : 1 ≤ M_z := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hM_le {j} (hj : j ∈ Finset.Icc 1 D) :
      |(z_q j : ℝ)| ≤ M_z ∧ |(z_s j : ℝ)| ≤ M_z ∧ |(z_p j : ℝ)| ≤ M_z := by
    have := Finset.single_le_sum (f := fun l ↦ |(z_q l : ℝ)| + |(z_s l : ℝ)| + |(z_p l : ℝ)|)
      (fun _ _ ↦ by positivity) hj
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg (z_q j : ℝ), abs_nonneg (z_s j : ℝ), abs_nonneg (z_p j : ℝ)]
  set K_col1 : ℝ := 2 * M_z ^ 2 * C_B * (3 : ℝ) ^ E₁
  set B_col1 : ℝ := 2 * (D_s : ℝ) * M_z * C_B ^ 2 * (3 : ℝ) ^ (2 * E₁)
  obtain ⟨X_c1, _, hX_c1⟩ := exists_nat_rpow_gt (C := K_col1 ^ 2 * B_col1 / cβ)
    (α := 1 - 4 * (E₁ : ℝ) * κ₁ / μ')
    (by linarith [div_le_self (by linarith : 0 ≤ 4 * (E₁ : ℝ) * κ₁) hμ'1])
  set K_col2 : ℝ := 2 * (D_r2 : ℝ) * (D_p : ℝ) * (|qU| + 1) * (M_z + M_z ^ 2) *
    C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂
  set B_col2 : ℝ := 2 * (D_r2 : ℝ) * (D_p : ℝ) * (D_s : ℝ) * (|qU| + 1) * C_B * (3 : ℝ) ^ E₁ *
    ((2 : ℝ) ^ E₂ + C_mul * C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₂)
  obtain ⟨X_c2, _, hX_c2⟩ := exists_nat_rpow_gt (C := K_col2 ^ 2 * B_col2 / cβ)
    (α := 1 - (4 * (E₁ : ℝ) * κ₁ + 3 * (E₂ : ℝ) * κ₂) / μ')
    (by linarith [div_le_self (by linarith : 0 ≤ 4 * (E₁ : ℝ) * κ₁ + 3 * (E₂ : ℝ) * κ₂) hμ'1])
  refine ⟨C_q, C_t, hCq, hCt, max X_ob (max X_ma (max X_c1 X_c2)),
    le_trans hX_ob1 (le_max_left _ _), fun X hX θ k₁ k₂ a t' T ↦ ?_⟩
  dsimp only; intro hk₁1 hk₁_bd hk₂_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hnotEq
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  have hX1 : 1 ≤ X := le_trans hX_ob1 (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
  obtain ⟨k₃, k₄, hk₄_ne, hk₃_bd, hk₄_bd, hsm⟩ := hX_ob X (le_trans (le_max_left _ _) hX)
    k₁ k₂ T hk₁1 hk₁_bd hT_deg hnotEq
  have hk₂_zero : k₂ = 0 := by
    by_contra hk₂_ne
    have hU_mem : U ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hU1, le_max_left U V⟩
    have hR_col_i (i : ℕ) (hi : i ∈ Finset.Icc 1 D) : z_q i * z_s U = z_q U * z_s i := by
      let m : ℤ := k₂ * (z_q i * z_s U - z_q U * z_s i)
      have hm_bd : |(m : ℝ)| ≤ K_col1 * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ') := by
        dsimp only [m]; push_cast; rw [abs_mul]
        refine (mul_le_mul hk₂_bd ((abs_sub_mul_le (hM_le hi).1 (hM_le hU_mem).2.1
          (hM_le hU_mem).1 (hM_le hi).2.1).trans_eq (by ring : M_z * M_z + M_z * M_z = 2 * M_z ^ 2))
          (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [rpow_div_delta_eq hX1 E₁]; dsimp only [K_col1]; ring
      have hm_norm : ‖(((m : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
          B_col1 * (X : ℝ) ^ (2 * (E₁ : ℝ) * κ₁ / μ' - 1) := by
        have hsub : (m : ℝ) * β = (D_s : ℝ) * (k₁ : ℝ) * ((z_q i : ℝ) * t' U - (z_q U : ℝ) * t' i) +
            (((D_s : ℤ) * (z_q i * a U - z_q U * a i) : ℤ) : ℝ) := by
          have h0 : (z_q U : ℝ) * ((D_q : ℝ) * binomCoeff QR i * θ) -
              (z_q i : ℝ) * ((D_q : ℝ) * qU * θ) = 0 := by
            rw [hz_q i hi, show (D_q : ℝ) * qU = (z_q U : ℝ) from hz_q U hU_mem]; ring
          rw [mul_assoc (D_q : ℝ), hθ_binom i hi, mul_assoc (D_q : ℝ), hθ_binom U hU_mem] at h0
          have h2 : (z_q U : ℝ) * (((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) -
              (z_q i : ℝ) * (((a U : ℝ) - (k₂ : ℝ) * binomCoeff R U) / (k₁ : ℝ) + t' U) = 0 :=
            mul_left_cancel₀ hDq0 (by linear_combination h0)
          rw [hRi_div i hi, hRi_div U hU_mem] at h2
          dsimp only [m]; push_cast; field_simp [hk₁pos.ne', hDs0] at h2; linear_combination h2
        rw [hsub, norm_addCircle_add_int]; refine (norm_addCircle_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D_s), abs_of_pos hk₁pos]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hk₁_bd (by positivity))
          ((abs_sub_mul_le (hM_le hi).1 (t'_le_div_X hX1 hU1 (by positivity) (ht'_bd U hU_mem))
            (hM_le hU_mem).1
            (t'_le_div_X hX1 (Finset.mem_Icc.mp hi).1 (by positivity) (ht'_bd i hi))
            ).trans_eq (by ring : _ = 2 * M_z * (C_B * (3 / δ₁) ^ E₁ / (X : ℝ))))
          (abs_nonneg _) (by positivity)).trans_eq ?_
        dsimp only [B_col1]
        rw [rpow_div_delta_eq hX1 E₁, show 2 * (E₁ : ℝ) * κ₁ / μ' - 1 =
            (E₁ : ℝ) * κ₁ / μ' + (E₁ : ℝ) * κ₁ / μ' - 1 by ring,
          Real.rpow_sub hXpos, Real.rpow_one, Real.rpow_add hXpos, mul_comm 2 E₁, pow_mul]; ring
      have hm_lt : (K_col1 * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) ^ ((3 : ℝ) - 1) *
          (B_col1 * (X : ℝ) ^ (2 * (E₁ : ℝ) * κ₁ / μ' - 1)) < cβ := by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
          ← Real.rpow_natCast ((X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) 2, ← Real.rpow_mul hXpos.le]
        exact rpow_mul_rpow_lt hX1 hcβ0 (by
          convert hX_c1 X (le_trans (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))) hX) using 2; push_cast; ring)
      have hsub0 : z_q i * z_s U - z_q U * z_s i = 0 :=
        (mul_eq_zero.mp (int_eq_zero_of_addCircle_norm_le (by norm_num) (by positivity) hcβ
          hm_bd hm_norm hm_lt)).resolve_left hk₂_ne
      omega
    have hR_col : R = Polynomial.C (binomCoeff R U / qU) * QR := by
      refine poly_eq_C_mul_of_binomCoeff hR0
        (by dsimp only [QR]; rw [Polynomial.eval_zero_map, hQ0, map_zero])
        (hV.symm.le.trans (le_max_right U V))
        ((Polynomial.natDegree_map_le.trans hU.symm.le).trans (le_max_left U V)) fun i hi ↦ ?_
      have h1 : (z_q i : ℝ) * (z_s U : ℝ) = (z_q U : ℝ) * (z_s i : ℝ) := by
        exact_mod_cast hR_col_i i hi
      have hqi : binomCoeff QR i = (z_q i : ℝ) / (D_q : ℝ) := by
        rw [eq_div_iff hDq0, mul_comm]; exact hz_q i hi
      have hqU_div : binomCoeff QR U = (z_q U : ℝ) / (D_q : ℝ) := by
        rw [eq_div_iff hDq0, mul_comm]; exact hz_q U hU_mem
      rw [hRi_div i hi, hRi_div U hU_mem, hqi, div_mul_eq_mul_div, eq_div_iff hqU_ne, hqU_div]
      field_simp [hDs0, hDq0]; linear_combination -β * h1
    have hrU_ne : binomCoeff R U ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div, map_zero, zero_mul] at hR_col
      exact (notRatPoly_iff _).mp hR_not_rat ((isRatPoly_iff _).mpr ⟨0, by simp [hR_col]⟩)
    have hP_col_i (i : ℕ) (hi : i ∈ Finset.Icc 1 D) :
        (k₃ : ℝ) * (D_p : ℝ) * qU * (z_s i : ℝ) =
          (k₄ : ℝ) * (k₂ : ℝ) * (z_s U : ℝ) * (z_p i : ℝ) := by
      let m₂ : ℤ := 2 * (D_r2 : ℤ) * (k₃ * (D_p : ℤ) * qU_Z * z_s i - k₄ * k₂ * z_s U * z_p i)
      have hB1_ge1 : (1 : ℝ) ≤ C_B * (3 / δ₁) ^ E₁ := by
        rw [rpow_div_delta_eq hX1 E₁]
        exact one_le_mul_of_one_le_of_one_le hCB (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (Real.one_le_rpow (by exact_mod_cast hX1) (by positivity)))
      have hm₂_bd : |(m₂ : ℝ)| ≤ K_col2 * (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') := by
        have hterm1 : |(k₃ : ℝ) * (D_p : ℝ) * (qU_Z : ℝ) * (z_s i : ℝ)| ≤
            (D_p : ℝ) * (|qU| + 1) * M_z * (C_B * (3 / δ₁) ^ E₁) * ((2 / δ₂) ^ E₂) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D_p), ← hqU_Z]
          exact ((mul_le_mul (mul_le_mul (mul_le_mul hk₃_bd le_rfl (by positivity) (by positivity))
            (by linarith : |qU| ≤ |qU| + 1) (abs_nonneg _) (by positivity))
            (hM_le hi).2.1 (abs_nonneg _) (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) hB1_ge1)).trans_eq (by ring)
        have hterm2 : |(k₄ : ℝ) * (k₂ : ℝ) * (z_s U : ℝ) * (z_p i : ℝ)| ≤
            (D_p : ℝ) * (|qU| + 1) * M_z ^ 2 * (C_B * (3 / δ₁) ^ E₁) * ((2 / δ₂) ^ E₂) := by
          rw [abs_mul, abs_mul, abs_mul]
          have hDp_ge1 : (1 : ℝ) ≤ (D_p : ℝ) := by exact_mod_cast hD_p1
          have hqU1_ge1 : (1 : ℝ) ≤ |qU| + 1 := by linarith [abs_nonneg qU]
          exact ((mul_le_mul (mul_le_mul (mul_le_mul hk₄_bd hk₂_bd (abs_nonneg _) (by positivity))
            (hM_le hU_mem).2.1 (abs_nonneg _) (by positivity)) (hM_le hi).2.2 (abs_nonneg _)
            (by positivity)).trans (le_mul_of_one_le_right (by positivity)
              (one_le_mul_of_one_le_of_one_le hDp_ge1 hqU1_ge1))).trans_eq (by ring)
        dsimp only [m₂]; push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * D_r2)]
        have hsub_le :
            |(k₃ : ℝ) * (D_p : ℝ) * (qU_Z : ℝ) * (z_s i : ℝ) -
              (k₄ : ℝ) * (k₂ : ℝ) * (z_s U : ℝ) * (z_p i : ℝ)| ≤
              (D_p : ℝ) * (|qU| + 1) * (M_z + M_z ^ 2) * (C_B * (3 / δ₁) ^ E₁) *
                (2 / δ₂) ^ E₂ := by
          exact ((abs_sub _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
        refine (mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq ?_
        rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂, add_div, Real.rpow_add hXpos]
        dsimp only [K_col2]; ring
      have hm₂_norm : ‖(((m₂ : ℝ) * β : ℝ) : AddCircle (1 : ℝ))‖ ≤
          B_col2 * (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1) := by
        have hnorm_drop : ‖(((k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
            (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U / ((k₁ : ℝ) * qU)) * binomCoeff PR i +
              ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i) : ℝ) : AddCircle (1 : ℝ))‖ ≤
            (2 / δ₂) ^ E₂ / X + (2 / δ₂) ^ E₂ * (C_mul * (C_B * (3 / δ₁) ^ E₁ / X)) := by
          rw [show (k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
              (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U / ((k₁ : ℝ) * qU)) * binomCoeff PR i +
                ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i) =
            ((k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
              (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U / ((k₁ : ℝ) * qU)) * binomCoeff PR i -
                binomCoeff (T * R) i + ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i)) +
              (k₄ : ℝ) * binomCoeff (T * R) i by ring]
          exact (norm_addCircle_add_le _ _).trans (add_le_add
            (norm_le_div_X_of_mul hX1 (Finset.mem_Icc.mp hi).1 (by positivity)
              (hsm i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
                by have := (Finset.mem_Icc.mp hi).2; omega⟩)))
            ((norm_addCircle_le_abs _).trans (by
              rw [abs_mul]; exact mul_le_mul hk₄_bd (hC_mul T _ (by positivity) hT0 hT_deg
                (fun j hj ↦ hT_binom j hj ▸
                  t'_le_div_X hX1 (Finset.mem_Icc.mp hj).1 (by positivity) (ht'_bd j hj)) i)
                (abs_nonneg _) (by positivity))))
        let M_int : ℤ := 2 * (D_r2 : ℤ) * (D_p : ℤ) * (D_s : ℤ) * (k₁ : ℤ) * qU_Z
        have hM_abs : |(M_int : ℝ)| ≤
            (2 * (D_r2 : ℝ) * (D_p : ℝ) * (D_s : ℝ) * (|qU| + 1)) * (C_B * (3 / δ₁) ^ E₁) := by
          dsimp only [M_int]; push_cast
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, ← hqU_Z,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ D_r2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ D_p),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ D_s), abs_of_pos hk₁pos]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hk₁_bd (by positivity))
            (by linarith : |qU| ≤ |qU| + 1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hmul_eq : (M_int : ℝ) * ((k₃ : ℝ) / (k₁ : ℝ) * binomCoeff R i +
            (k₄ : ℝ) * ((-(k₂ : ℝ) * binomCoeff R U / ((k₁ : ℝ) * qU)) * binomCoeff PR i +
              ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) i)) =
            (m₂ : ℝ) * β + ((k₄ * k₂ * (D_p : ℤ) * (D_s : ℤ) * qU_Z * z_r2 i : ℤ) : ℝ) := by
          have hpi : binomCoeff PR i = (z_p i : ℝ) / (D_p : ℝ) := by
            rw [eq_div_iff hDp0, mul_comm]; exact hz_p i hi
          have hr2i : binomCoeff (R ^ 2) i = (z_r2 i : ℝ) / (D_r2 : ℝ) := by
            rw [eq_div_iff hDr20, mul_comm, ← hR2Q]
            exact hz_r2 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
              by have := (Finset.mem_Icc.mp hi).2; omega⟩)
          rw [hRi_div i hi, hRi_div U hU_mem, hpi, hr2i]
          dsimp only [M_int, m₂, qU]; push_cast; rw [← hqU_Z]
          field_simp [hk₁pos.ne', hqU_ne, hDs0, hDp0, hDr20]; ring
        rw [← norm_addCircle_add_int ((m₂ : ℝ) * β)
          (k₄ * k₂ * (D_p : ℤ) * (D_s : ℤ) * qU_Z * z_r2 i), ← hmul_eq]
        have hscale := (norm_addCircle_int_mul_le M_int _).trans
          (mul_le_mul hM_abs hnorm_drop (norm_nonneg _) (by positivity))
        rw [mul_assoc] at hscale
        exact hscale.trans ((mul_le_mul_of_nonneg_left (rpow_drop_tstar_le (E₁ := E₁) (E₂ := E₂)
          (κ₁ := κ₁) (κ₂ := κ₂) (μ' := μ') (C_B := C_B) (C_mul := C_mul) hX1 hκ₁0.le (by linarith)
          (by positivity)) (by positivity)).trans_eq (by dsimp only [B_col2]; ring))
      have hm₂_lt : (K_col2 * (X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')) ^ ((3 : ℝ) - 1) *
          (B_col2 * (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' - 1)) < cβ := by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow,
          ← Real.rpow_natCast ((X : ℝ) ^ (((E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')) 2,
          ← Real.rpow_mul hXpos.le]
        exact rpow_mul_rpow_lt hX1 hcβ0 (by
          convert hX_c2 X (le_trans (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))) hX) using 2; push_cast; ring)
      have hcast : (k₃ : ℝ) * (D_p : ℝ) * (qU_Z : ℝ) * (z_s i : ℝ) -
          (k₄ : ℝ) * (k₂ : ℝ) * (z_s U : ℝ) * (z_p i : ℝ) = 0 := by
        exact_mod_cast (mul_eq_zero.mp (int_eq_zero_of_addCircle_norm_le (by norm_num)
          (by positivity) hcβ hm₂_bd hm₂_norm hm₂_lt)).resolve_left (by omega)
      rw [← hqU_Z] at hcast; linarith
    have hP_col :
        PR = Polynomial.C ((k₃ : ℝ) * qU / ((k₄ : ℝ) * (k₂ : ℝ) * binomCoeff R U)) * R := by
      have hden_ne : (k₄ : ℝ) * (k₂ : ℝ) * binomCoeff R U ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk₄_ne) (Int.cast_ne_zero.mpr hk₂_ne)) hrU_ne
      refine poly_eq_C_mul_of_binomCoeff
        (by dsimp only [PR]; rw [Polynomial.eval_zero_map, hP0, map_zero]) hR0
        ((Polynomial.natDegree_map_le.trans hPdeg).trans (le_max_left U V))
        (hV.symm.le.trans (le_max_right U V)) fun i hi ↦ ?_
      have hpi : binomCoeff PR i = (z_p i : ℝ) / (D_p : ℝ) := by
        rw [eq_div_iff hDp0, mul_comm]; exact hz_p i hi
      rw [div_mul_eq_mul_div, eq_div_iff hden_ne, hpi, hRi_div i hi, hRi_div U hU_mem]
      field_simp [hDp0, hDs0]; linear_combination -β * (hP_col_i i hi)
    exact hnoncol ⟨⟨binomCoeff R U / qU, hR_col⟩,
      ⟨(k₃ : ℝ) * qU / ((k₄ : ℝ) * (k₂ : ℝ) * binomCoeff R U), hP_col⟩⟩
  exact ⟨hk₂_zero, hX_ma X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
    θ k₁ k₂ a t' T k₃ k₄ hk₂_zero hk₁1 hk₁_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hk₄_ne hk₄_bd hsm⟩

/-- **Section 7.2 major-arc reduction, Case III** (`R = β Q`, `β² ∈ ℚ`, collinear,
`main.tex:873-880`): failure of total $\delta_2$-equidistribution of `g2TildeSeq` yields major-arc
localization `θ = (a₀ + b₀ β) / q₀ + t₀` with `q₀, |b₀| ≪ δ₁^{-E₁}` and
`|t₀| ≪ δ₂^{-E₂} X^{-2 U}`. -/
theorem major_arcs_of_not_totalequidG2_sq_rat_collinear
    {P Q : Polynomial ℚ} {R : Polynomial ℝ} {U : ℕ} {β μ' κ₁ κ₂ κ₃ C_B : ℝ}
    (hU : U = Q.natDegree) (hU1 : 1 ≤ U) (hPdeg : P.natDegree ≤ U) (hQ0 : Q.eval 0 = 0)
    (hQint : IsIntValuedPoly Q) (hβ_irr : Irrational β) (hβ2_rat : ∃ r : ℚ, β ^ 2 = r)
    (hR_eq : R = Polynomial.C β * Q.map (algebraMap ℚ ℝ))
    (hμ'1 : 1 ≤ μ')
    (hμ'R : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ : IsBracketKappa U U κ₁ κ₂ κ₃) (hCB : 1 ≤ C_B) :
    ∃ C_q C_t : ℝ, 0 < C_q ∧ 0 < C_t ∧ ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ (θ : ℝ) (k₁ : ℕ) (k₂ : ℤ) (a : ℕ → ℤ) (t' : ℕ → ℝ) (T : Polynomial ℝ),
        let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
        let δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
        1 ≤ k₁ → (k₁ : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U U →
        |(k₂ : ℝ)| ≤ C_B * (3 / δ₁) ^ bracketExp1 U U →
        (∀ i ∈ Finset.Icc 1 U, |t' i| ≤ C_B * (3 / δ₁) ^ bracketExp1 U U / (X : ℝ) ^ i) →
        (∀ i ∈ Finset.Icc 1 U,
          binomCoeff (Q.map (algebraMap ℚ ℝ)) i * θ =
            ((a i : ℝ) - (k₂ : ℝ) * binomCoeff R i) / (k₁ : ℝ) + t' i) →
        T.eval 0 = 0 → T.natDegree ≤ U →
        (∀ i ∈ Finset.Icc 1 U, binomCoeff T i = t' i) →
        ¬ QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 2) δ₂ X
          (g2TildeSeq (k₁ : ℤ) k₂ P R T (binomCoeff R U)
            (binomCoeff (Q.map (algebraMap ℚ ℝ)) U)) →
        ∃ (a₀ b₀ : ℤ) (q₀ : ℕ) (t₀ : ℝ),
          1 ≤ q₀ ∧ (q₀ : ℝ) ≤ C_q * (3 / δ₁) ^ bracketExp1 U U ∧
          |(b₀ : ℝ)| ≤ C_q * (3 / δ₁) ^ bracketExp1 U U ∧
          |t₀| ≤ C_t * (2 / δ₂) ^ bracketExp2 U U / (X : ℝ) ^ (2 * U) ∧
          θ = ((a₀ : ℝ) + (b₀ : ℝ) * β) / (q₀ : ℝ) + t₀ := by
  rcases (isBracketKappa_iff U U κ₁ κ₂ κ₃).mp hκ with ⟨hκ₁0, hκ₂0, _, _, _, _, hκ46, _, _⟩
  set E₁ : ℕ := bracketExp1 U U; set E₂ : ℕ := bracketExp2 U U
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hU; omega
  have hR_deg : U = R.natDegree := by
    rw [hR_eq, Polynomial.natDegree_C_mul hβ_irr.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) Q, hU]
  have hR0 : R.eval 0 = 0 := by
    rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero_map, hQ0, map_zero,
      mul_zero]
  have hR_not_rat : NotRatPoly R := (notRatPoly_iff_exists_irrational_coeff _).mpr ⟨U, by
    rw [hR_eq, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_ratCast]
    have hqU_c : Q.coeff U ≠ 0 := by rw [hU]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    rintro ⟨r, hr⟩
    exact hβ_irr ⟨r / Q.coeff U, by push_cast; rw [hr]; field_simp [Rat.cast_ne_zero.mpr hqU_c]⟩⟩
  obtain ⟨rβ, hrβ⟩ := hβ2_rat
  have hR2_eq : R ^ 2 = (Polynomial.C rβ * Q ^ 2).map (algebraMap ℚ ℝ) := by
    rw [hR_eq, mul_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, eq_ratCast,
      ← hrβ, ← Polynomial.C_pow]
  obtain ⟨D_r2, z_r2, hD_r2_1, hz_r2⟩ := exists_ratPoly_binom_den (Polynomial.C rβ * Q ^ 2) (2 * U)
  set qU : ℝ := binomCoeff (Q.map (algebraMap ℚ ℝ)) U
  obtain ⟨hqU_ne, hqU_ge1, qU_Z, sgn_q, _, _, hqU_abs1, hqU_sgn, hsgn_sq, hsgn_ne⟩ :=
    exists_top_binomCoeff_int_sign hU hU1 hQint
  set qU_abs : ℕ := qU_Z.natAbs
  have h1e : 0 ≤ (E₁ : ℝ) * κ₁ := by positivity
  have h2e : 0 ≤ (E₂ : ℝ) * κ₂ := by positivity
  obtain ⟨X_ob, hX_ob1, hX_ob⟩ := exists_g2_obstruction_k4_ne (Q := Q) (C_B := C_B) hR_deg hU1 hU1
    hPdeg hR0 hR_not_rat hμ'1 hμ'R hκ₁0 hκ₂0 (by linarith)
  obtain ⟨C_mul, hC_mul_pos, hC_mul⟩ := binomCoeff_mul_le U U R hR0 hR_deg.symm.le
  obtain ⟨C_down, hC_down_pos, hC_down⟩ :=
    exists_binomCoeff_bound_of_mul_bound (U := U) hU1 hR0 hR_deg.symm
  obtain ⟨X_sm, _, hX_sm⟩ := exists_nat_rpow_gt
    (C := 2 * (2 * (D_r2 : ℝ) * C_mul * C_B ^ 2 * (3 : ℝ) ^ (2 * E₁) * (2 : ℝ) ^ E₂))
    (α := 1 - (2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ')
    (by linarith [div_le_self (by positivity : (0 : ℝ) ≤ 2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) hμ'1])
  refine ⟨C_B * (qU_abs : ℝ), C_down * (2 * (D_r2 : ℝ)), by positivity, by positivity,
    max X_ob X_sm, le_trans hX_ob1 (le_max_left _ _), fun X hX θ k₁ k₂ a t' T ↦ ?_⟩
  dsimp only; intro hk₁1 hk₁_bd hk₂_bd ht'_bd hθ_binom hT0 hT_deg hT_binom hnotEq
  set δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ'); set δ₂ : ℝ := (X : ℝ) ^ (-κ₂ / μ')
  have hX1 : 1 ≤ X := le_trans hX_ob1 (le_trans (le_max_left _ _) hX)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
  obtain ⟨k₃, k₄, hk₄_ne, _, hk₄_bd, hsm⟩ := hX_ob X (le_trans (le_max_left _ _) hX)
    k₁ k₂ T hk₁1 hk₁_bd (by simpa [max_self] using hT_deg) hnotEq
  have hmul_bd (m : ℕ) (hm : m ∈ Finset.Icc (U + 1) (U + U)) :
      |binomCoeff (T * R) m| ≤ (2 * (D_r2 : ℝ) * (2 / δ₂) ^ E₂) / (X : ℝ) ^ m := by
    rcases Finset.mem_Icc.mp hm with ⟨hmU, hm2U⟩
    have hsm_m := hsm m (Finset.mem_Icc.mpr ⟨by omega, by rw [max_self]; omega⟩)
    rw [binomCoeff_eq_zero_of_gt_natDegree (by omega : R.natDegree < m),
      binomCoeff_ratPoly_eq_zero_of_gt (by omega : P.natDegree < m),
      mul_zero, zero_add, mul_zero, zero_sub] at hsm_m
    let M : ℤ := 2 * (D_r2 : ℤ) * (k₁ : ℤ)
    have hM_nn : 0 ≤ (M : ℝ) := by dsimp only [M]; positivity
    have hDr20 : (D_r2 : ℝ) ≠ 0 := by positivity
    have hM_mul : (M : ℝ) * ((k₄ : ℝ) * (-binomCoeff (T * R) m +
          ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) m)) =
        -((M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m) + ((k₄ * k₂ * z_r2 m : ℤ) : ℝ) := by
      have hr2m : binomCoeff (R ^ 2) m = (z_r2 m : ℝ) / (D_r2 : ℝ) := by
        rw [eq_div_iff hDr20, mul_comm, hR2_eq]
        exact hz_r2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hr2m]
      dsimp only [M]; push_cast; field_simp [hk₁pos.ne', hDr20]
    have hnorm_scaled : ‖(((M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m : ℝ) : AddCircle (1 : ℝ))‖ ≤
        (M : ℝ) * ((2 / δ₂) ^ E₂ / (X : ℝ) ^ m) := by
      have hdrop : ‖(((M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m : ℝ) : AddCircle (1 : ℝ))‖ =
          ‖(((M : ℝ) * ((k₄ : ℝ) * (-binomCoeff (T * R) m +
            ((k₂ : ℝ) / (2 * (k₁ : ℝ))) * binomCoeff (R ^ 2) m)) : ℝ) : AddCircle (1 : ℝ))‖ := by
        symm; rw [hM_mul,
          show -((M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m) + ((k₄ * k₂ * z_r2 m : ℤ) : ℝ) =
            -((M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m + ((-(k₄ * k₂ * z_r2 m) : ℤ) : ℝ)) by
              push_cast; ring, QuotientAddGroup.mk_neg, norm_neg, norm_addCircle_add_int]
      rw [hdrop]; refine (norm_addCircle_int_mul_le M _).trans ?_; rw [abs_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (pow_pos hXpos m)).mpr (by linarith only [hsm_m])) hM_nn
    have hTR_small : |(M : ℝ) * (k₄ : ℝ) * binomCoeff (T * R) m| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hM_nn]
      have hM_bd : (M : ℝ) ≤ 2 * (D_r2 : ℝ) * (C_B * (3 / δ₁) ^ E₁) := by
        dsimp only [M]; push_cast; exact mul_le_mul_of_nonneg_left hk₁_bd (by positivity)
      refine (mul_le_mul (mul_le_mul hM_bd hk₄_bd (abs_nonneg _) (by positivity))
        (hC_mul T _ (by positivity) hT0 hT_deg (fun i hi ↦ hT_binom i hi ▸
          t'_le_div_X hX1 (Finset.mem_Icc.mp hi).1 (by positivity) (ht'_bd i hi)) m)
        (abs_nonneg _) (by positivity)).trans (le_of_lt ?_)
      rw [rpow_div_delta_eq hX1 E₁, rpow_div_delta_eq hX1 E₂,
        show (2 * (D_r2 : ℝ) * (C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')))) *
            ((2 : ℝ) ^ E₂ * (X : ℝ) ^ ((E₂ : ℝ) * κ₂ / μ')) *
            (C_mul * (C_B * ((3 : ℝ) ^ E₁ * (X : ℝ) ^ ((E₁ : ℝ) * κ₁ / μ')) / (X : ℝ))) =
          (2 * (D_r2 : ℝ) * C_mul * C_B ^ 2 * (3 : ℝ) ^ (2 * E₁) * (2 : ℝ) ^ E₂) *
            (X : ℝ) ^ ((2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ') / (X : ℝ) by
          rw [show (2 * (E₁ : ℝ) * κ₁ + (E₂ : ℝ) * κ₂) / μ' =
              (E₁ : ℝ) * κ₁ / μ' + (E₁ : ℝ) * κ₁ / μ' + (E₂ : ℝ) * κ₂ / μ' by ring,
            Real.rpow_add hXpos, Real.rpow_add hXpos, mul_comm 2 E₁, pow_mul]; ring]
      exact rpow_mul_lt_half hX1 (hX_sm X (le_trans (le_max_right _ _) hX))
    rw [norm_addCircle_eq_abs_of_le_half hTR_small, abs_mul, abs_mul,
      abs_of_nonneg hM_nn] at hnorm_scaled
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
    have hdiv : |(k₄ : ℝ)| * |binomCoeff (T * R) m| ≤ (2 / δ₂) ^ E₂ / (X : ℝ) ^ m :=
      le_of_mul_le_mul_left (a := (M : ℝ))
        (by linarith only [hnorm_scaled,
          show (M : ℝ) * (|(k₄ : ℝ)| * |binomCoeff (T * R) m|) =
            (M : ℝ) * |(k₄ : ℝ)| * |binomCoeff (T * R) m| by ring]) hM_pos
    exact ((le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hk₄_ne)).trans
      hdiv).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (by have : (1 : ℝ) ≤ D_r2 := (by exact_mod_cast hD_r2_1); linarith)) (by positivity))
  have htU_bd := hC_down T (2 * (D_r2 : ℝ) * (2 / δ₂) ^ E₂) (X : ℝ) (by positivity)
    (by exact_mod_cast hX1) hT0 hT_deg hmul_bd U (Finset.mem_Icc.mpr ⟨hU1, le_rfl⟩)
  rw [hT_binom U (Finset.mem_Icc.mpr ⟨hU1, le_rfl⟩), show U + U = 2 * U by omega] at htU_bd
  refine ⟨sgn_q * a U, -(k₂ * (qU_abs : ℤ)), k₁ * qU_abs, t' U / qU, Nat.mul_pos hk₁1 hqU_abs1,
    by rw [Nat.cast_mul]
       exact (mul_le_mul_of_nonneg_right hk₁_bd (by positivity)).trans_eq (by ring),
    by rw [Int.cast_neg, abs_neg, Int.cast_mul, abs_mul, Int.cast_natCast,
         abs_of_nonneg (by positivity : (0 : ℝ) ≤ qU_abs)]
       exact (mul_le_mul_of_nonneg_right hk₂_bd (by positivity)).trans_eq (by ring),
    by rw [abs_div]; exact ((div_le_self (abs_nonneg _) hqU_ge1).trans htU_bd).trans_eq (by ring),
    theta_eq_of_top_binom hk₁1 hqU_abs1 hqU_ne hqU_sgn hsgn_sq hsgn_ne
      (by rw [← (by rw [hR_eq, binomCoeff_C_mul] : binomCoeff R U = β * qU)]
          simpa [qU] using hθ_binom U (Finset.mem_Icc.mpr ⟨hU1, le_rfl⟩))⟩

/-! ### Section 5: Section 7.3 — Total Equidistribution on `G₃/Γ₃` -/

/-- **Section 7.3 $G_3/\Gamma_3$ total equidistribution** (`main.tex:833`): for any non-rational
non-Liouville polynomial `R` with `R(0) = 0` and any small denominator `1 ≤ q ≤ C_B (3 / δ₁)^{E₁}`,
the $1$-dimensional sequence `g3TildeSeq q R` is totally $\delta_3$-equidistributed on
$G_3/\Gamma_3$. -/
theorem totalequidG3_poly_of_small_q
    {R : Polynomial ℝ} {U V : ℕ} {μ' κ₁ κ₃ C_B : ℝ}
    (hV : V = R.natDegree) (hV1 : 1 ≤ V) (hR0 : R.eval 0 = 0) (hR_not_rat : NotRatPoly R)
    (hμ'1 : 1 ≤ μ')
    (hμ' : ∀ k : ℕ, TauCeti.irrationalityExponent (R.coeff k) ≤ ENNReal.ofReal μ')
    (hκ₁0 : 0 < κ₁) (hκ₃0 : 0 < κ₃)
    (hκ_lt : (bracketExp1 U V : ℝ) * κ₁ + 2 * (bracketExp3 V : ℝ) * κ₃ < 1) (_hCB : 1 ≤ C_B) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ q : ℕ,
      let δ₁ : ℝ := (X : ℝ) ^ (-κ₁ / μ')
      let δ₃ : ℝ := (X : ℝ) ^ (-κ₃ / μ')
      1 ≤ q → (q : ℝ) ≤ C_B * (3 / δ₁) ^ bracketExp1 U V →
      QuotientGroup.IsCoordTotallyEquidistributed (zeroStructConst 1) δ₃ X
        (g3TildeSeq (q : ℤ) R) := by
  set E₁ : ℕ := bracketExp1 U V; set E₃ : ℕ := bracketExp3 V
  obtain ⟨i₀, hi₀1, hi₀V, hi₀_irr, hi₀_exp, _⟩ :=
    exists_max_irrational_binomCoeff_with_exponent hR0 hR_not_rat hμ'
  obtain ⟨c, hc0, hc⟩ := exists_addCircle_norm_ge_of_irrationalityExponent_le hi₀_irr hi₀_exp
    (by linarith : μ' < μ' + 1)
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_nat_rpow_gt
    (C := C_B * (3 : ℝ) ^ E₁ * (2 : ℝ) ^ E₃ * ((2 : ℝ) ^ (E₃ : ℝ)) ^ μ' / c)
    (α := 1 - ((E₁ : ℝ) * κ₁ + (E₃ : ℝ) * κ₃) / μ' - (E₃ : ℝ) * κ₃)
    (by linarith [div_le_self (by positivity : (0 : ℝ) ≤ (E₁ : ℝ) * κ₁ + (E₃ : ℝ) * κ₃) hμ'1])
  refine ⟨X₀, hX₀1, fun X hX q ↦ ?_⟩; dsimp only; intro hq1 hq_bd
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  obtain ⟨hδ₃0, hδ₃1⟩ := rpow_delta_pos_le_one hX1 κ₃ μ' hκ₃0 (by linarith)
  refine (abelian_dichotomy (s := max 1 V) (d := 1) (by omega) le_rfl (by norm_num)
    (fun r ↦ by fin_cases r; simp [hV1]) (fun i j _ ↦ by fin_cases i; fin_cases j; simp)
    (isCoordPolySeq_g3TildeSeq hV.symm.le (q : ℤ)) hδ₃0 hδ₃1 hX1).resolve_right ?_
  rintro ⟨k, hk_ne, hk_bd, hk_sm⟩
  rw [← bracketExp3_def V] at hk_bd hk_sm
  rw [max_eq_right hV1] at hk_sm
  let H₃ : Polynomial ℝ := Polynomial.C ((k 0 : ℝ) / (q : ℝ)) * R
  rw [show (fun n : ℤ ↦ ((∑ r : Fin 1, (k r : ℝ) * g3TildeSeq (q : ℤ) R n r : ℝ) :
        AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((H₃.eval (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) from funext fun n ↦ congrArg _ (by
        rw [Fin.sum_univ_one, g3TildeSeq_def]
        simp only [Matrix.cons_val_zero, Int.cast_natCast, H₃, Polynomial.eval_mul,
          Polynomial.eval_C]; ring)] at hk_sm
  have hsm := (smoothnessNorm_poly_le_iff (by positivity)).mp hk_sm i₀
    (Finset.mem_Icc.mpr ⟨hi₀1, by omega⟩)
  rw [show binomCoeff H₃ i₀ = (k 0 : ℝ) * binomCoeff R i₀ / (q : ℝ) by
    dsimp only [H₃]; rw [binomCoeff_C_mul]; ring] at hsm
  exact hk_ne (funext fun r ↦ by
    fin_cases r; exact int_eq_zero_of_div_norm_le_rpow (E₁ := E₁) (E₂ := E₃) X hX1 hμ'1 hc0 hc
      hi₀1 q hq1 hq_bd (hk_bd 0) hsm (hX₀ X hX))

end Papers.arxiv_2608_30078
