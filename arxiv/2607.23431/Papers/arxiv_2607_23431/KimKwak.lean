module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.Multilinear

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Monoid

/-!
# Kim–Kwak Multilinear Estimate, BBM Nonlinearity, and Space-Time Product Estimates

Multilinear smoothing estimates on the unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ for the
damped Benjamin–Bona–Mahony equation and its generalized power nonlinearity, proved under standard
Lean axioms across the sharp regularity range $\ell \ge (p - 2)/(2p)$ ($p \ge 2$).

## Main declarations

* `bbmMultilin`, `bbmDerivProd`, `bbmMultilin_coeff`, `bbmDerivProd_coeff`,
  `invHelmholtzSubTwo_bbmDerivProd`, `norm_bbmMultilin_eq_norm_bbmDerivProd`,
  `norm_invHelmholtz_deriv_eq_norm_deriv`, `bbmMultilin_eq_invHelmholtzDeriv_hPerFinProd`,
  `bbmMultilin_inclusion`, `bbmMultilin_isReal`, `bbmMultilin_symm`, `bbmMultilin_update_add`,
  `bbmMultilin_update_smul`, `bbmMultilin_update_sub`.
* `lemma_kimKwak_multilinear`, `kimKwakConst`, `kimKwakConst_pos`, `norm_bbmMultilin_le`.
* `bbmMultilin_sub_eq_sum`, `bbmMultilin_sub_le`, `continuous_bbmMultilin`,
  `continuousOn_bbmMultilin`.
* `bbmNonlin`, `bbmBilin`, `bbmNonlin_two_eq`, `bbmNonlin_two_eq_invHelmholtzSubTwo`,
  `bbmNonlin_two_add`, `bbmNonlin_sub_eq_sum`, `bbmNonlin_isReal`, `bbmBilin_isReal`,
  `bbmBilin_comm`, `norm_bbmNonlin_le`, `norm_bbmNonlin_sub_le`, `continuousOn_bbmNonlin`.
* `lemma_multi2_spacetime`, `lemma_multi2_spacetime_deriv`, `lemma2_1_bilinear`,
  `yNorm_bbmMultilin_le`, `yNorm_bbmBilin_le`, `yNorm_bbmNonlin_le`, `yNorm_bbmNonlin_sub_le`,
  `yNorm_hPerMul_le`, `yNorm_hPerMulRight_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal

/-! ### Section 1: Generalized Hölder, $p$-series, and Kim–Kwak energy estimate -/

section KimKwakCore

/-- The sharp Kim–Kwak threshold $(p - 2)/(2p)$ equals $1/2 - 1/p$. -/
theorem kimKwakExp_eq_half_sub_inv {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) - 2) / (2 * (p : ℝ)) = 1 / 2 - 1 / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- The sharp Kim–Kwak threshold $(p - 2)/(2p)$ is nonnegative for every integer $p \ge 2$. -/
theorem kimKwakExp_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ ((p : ℝ) - 2) / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by positivity)

/-- Every regularity index above the Kim–Kwak threshold is nonnegative. -/
theorem nonneg_of_kimKwak_exp {p : ℕ} (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) : 0 ≤ ℓ :=
  (kimKwakExp_nonneg hp).trans hℓ

/-- Specialization of the Kim–Kwak exponent condition to $p = 2$. -/
theorem kimKwakExp_two_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ((2 : ℕ) - 2 : ℝ) / (2 * (2 : ℕ)) ≤ ℓ := by
  norm_num; exact hℓ

private theorem isRealValued_of_isReal {ℓ : ℝ} {u : HPerZero ℓ} (hu : u.IsReal) :
    u.1.IsRealValued :=
  (PeriodicSobolev.isRealValued_iff u.1).2 ((HPerZero.isReal_iff u).1 hu)

private def finProdL2 {p : ℕ} {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (fs : Fin p → HPer ℓ) :
    UnitAddCircle → ℂ :=
  fun x ↦ ∏ j : Fin p, (hPerToL2 hℓ0 (fs j) : UnitAddCircle → ℂ) x

private theorem memLp_and_eLpNorm_finset_prod {ι : Type*} {μ : Measure UnitAddCircle}
    {q : ℝ} (hq : 0 < q) (g : ι → UnitAddCircle → ℂ) (s : Finset ι) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, MemLp (g i) (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ ∏ i ∈ s, g i x) (ENNReal.ofReal (q / s.card)) μ ∧
      eLpNorm (fun x ↦ ∏ i ∈ s, g i x) (ENNReal.ofReal (q / s.card)) μ ≤
        ∏ i ∈ s, eLpNorm (g i) (ENNReal.ofReal q) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.card_singleton, Nat.cast_one, div_one, Finset.prod_singleton]
    exact ⟨hg a (Finset.mem_singleton_self a), le_rfl⟩
  | cons a t ha ht ih =>
    have hga := hg a (Finset.mem_cons_self a t)
    obtain ⟨hFt_mem, hFt_le⟩ := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    have hm_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.2 ht.card_pos
    have hHT : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (t.card : ℝ)))
        (ENNReal.ofReal (q / ((Finset.cons a t ha).card : ℝ))) := ⟨by
      rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_inv_of_pos hq,
        ← ENNReal.ofReal_inv_of_pos (div_pos hq hm_pos),
        ← ENNReal.ofReal_inv_of_pos (div_pos hq (by linarith)),
        ← ENNReal.ofReal_add (inv_nonneg.2 hq.le) (inv_nonneg.2 (div_pos hq hm_pos).le)]
      congr 1; field_simp; ring⟩
    have hfun : (fun x ↦ ∏ i ∈ Finset.cons a t ha, g i x) = g a * (fun x ↦ ∏ i ∈ t, g i x) := by
      funext x; simp [Finset.prod_cons]
    refine ⟨by rw [hfun]; exact hga.mul hFt_mem (hpqr := hHT), ?_⟩
    rw [hfun, Finset.prod_cons]
    exact (eLpNorm_smul_le_mul_eLpNorm hga.aestronglyMeasurable hFt_mem.aestronglyMeasurable
      (hpqr := hHT)).trans (mul_le_mul_right hFt_le _)

private theorem finProdL2_memLp_and_bound {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : 1 ≤ r)
    {ℓ : ℝ} (hℓ : 1 / 2 - 1 / ((p : ℝ) * r) ≤ ℓ) (hℓ0 : 0 ≤ ℓ) :
    ∃ C > 0, ∀ fs : Fin p → HPer ℓ,
      MemLp (finProdL2 hℓ0 fs) (ENNReal.ofReal r) (AddCircle.haarAddCircle (T := 1)) ∧
      (eLpNorm (finProdL2 hℓ0 fs) (ENNReal.ofReal r)
          (AddCircle.haarAddCircle (T := 1))).toReal ≤ C * ∏ j : Fin p, ‖fs j‖ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ (p : ℝ) * r := by nlinarith
  have hq_pos : 0 < (p : ℝ) * r := by linarith
  obtain ⟨C₀, hC₀pos, hEmb⟩ := hPer_memLp_and_eLpNorm_le hq2
  refine ⟨C₀ ^ p, by positivity, fun fs ↦ ?_⟩
  have hfac (j : Fin p) :
      MemLp (hPerToL2 hℓ0 (fs j) : UnitAddCircle → ℂ)
        (ENNReal.ofReal ((p : ℝ) * r)) (AddCircle.haarAddCircle (T := 1)) ∧
      (eLpNorm (hPerToL2 hℓ0 (fs j) : UnitAddCircle → ℂ)
        (ENNReal.ofReal ((p : ℝ) * r)) (AddCircle.haarAddCircle (T := 1))).toReal ≤
        C₀ * ‖fs j‖ := by
    have h := hEmb (PeriodicSobolev.inclusion hℓ (fs j))
    rw [hPerToL2_inclusion (sub_inv_nonneg_of_two_le hq2) hℓ (fs j)] at h
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
      (PeriodicSobolev.norm_inclusion_le hℓ (fs j)) hC₀pos.le)⟩
  have hraw := memLp_and_eLpNorm_finset_prod hq_pos
    (fun j ↦ (hPerToL2 hℓ0 (fs j) : UnitAddCircle → ℂ)) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ (hfac j).1
  have hdiv : (p : ℝ) * r / ((Finset.univ : Finset (Fin p)).card : ℝ) = r := by
    rw [Finset.card_univ, Fintype.card_fin]; field_simp
  rw [hdiv] at hraw
  refine ⟨hraw.1, ?_⟩
  have htoReal := ENNReal.toReal_mono
    (ENNReal.prod_ne_top fun j _ ↦ (hfac j).1.eLpNorm_ne_top) hraw.2
  rw [ENNReal.toReal_prod] at htoReal
  calc _ ≤ ∏ j : Fin p, (eLpNorm (hPerToL2 hℓ0 (fs j) : UnitAddCircle → ℂ)
          (ENNReal.ofReal ((p : ℝ) * r)) (AddCircle.haarAddCircle (T := 1))).toReal := htoReal
    _ ≤ ∏ j : Fin p, (C₀ * ‖fs j‖) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ (hfac j).2
    _ = C₀ ^ p * ∏ j : Fin p, ‖fs j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem finProdL2_integrable {p : ℕ} (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) :
    Integrable (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) (AddCircle.haarAddCircle (T := 1)) := by
  have hℓ' : 1 / 2 - 1 / ((p : ℝ) * 1) ≤ ℓ := by
    rw [mul_one, ← kimKwakExp_eq_half_sub_inv hp]; exact hℓ
  obtain ⟨_, _, hbd⟩ := finProdL2_memLp_and_bound hp le_rfl hℓ' (nonneg_of_kimKwak_exp hp hℓ)
  have hmem := (hbd fs).1
  rw [ENNReal.ofReal_one] at hmem
  exact hmem.integrable le_rfl

private theorem summable_besselWeight_rpow {ℓ : ℝ} (hℓ : ℓ < 1 / 2) :
    Summable (fun k : ℤ ↦ besselWeight k ^ (ℓ - 1)) := by
  have hnat : Summable (fun n : ℕ ↦ besselWeight (n : ℤ) ^ (ℓ - 1)) := by
    rw [← summable_nat_add_iff 1]
    have hdom : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 * (1 - ℓ)))⁻¹) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by linarith))
    refine hdom.of_nonneg_of_le (fun _ ↦ besselWeight_rpow_nonneg _ _) fun n ↦ ?_
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hle : m ^ 2 ≤ besselWeight ((n + 1 : ℕ) : ℤ) := by
      rw [besselWeight_apply, Int.cast_natCast]
      have h2 := pow_le_pow_left₀ hm_pos.le (by nlinarith : m ≤ 2 * Real.pi * m) 2
      linarith
    refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hm_pos) hle (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast m 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le,
      show (2 : ℝ) * (ℓ - 1) = -(2 * (1 - ℓ)) by ring, Real.rpow_neg hm_pos.le]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa only [besselWeight_neg] using hnat⟩

private theorem norm_fourierCoeff_le_eLpNorm_one {F : UnitAddCircle → ℂ}
    (hF : AEStronglyMeasurable F (AddCircle.haarAddCircle (T := 1))) (k : ℤ) :
    ‖fourierCoeff F k‖ ≤ (eLpNorm F 1 (AddCircle.haarAddCircle (T := 1))).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hF, ← integral_norm_eq_lintegral_eNorm hF, fourierCoeff]
  exact (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [fourier_apply])

private theorem mult_symbol_energy_le (ℓ : ℝ) (k : ℤ) (z : ℂ) :
    besselWeight k ^ ℓ *
        ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * z‖ ^ 2 ≤
      besselWeight k ^ (ℓ - 1) * ‖z‖ ^ 2 := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hbw.le, mul_pow, div_pow, sq_abs]
  have hratio : (2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ≤ 1 := by
    rw [div_le_one hbw, besselWeight_apply]; linarith
  have hsplit : besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 1) * besselWeight k := by
    rw [← Real.rpow_add_one hbw.ne', sub_add_cancel]
  have h1 : besselWeight k ^ ℓ * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ^ 2) =
      besselWeight k ^ (ℓ - 1) * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) := by
    rw [hsplit]; field_simp
  rw [← mul_assoc, h1]
  have hnn : 0 ≤ besselWeight k ^ (ℓ - 1) * ‖z‖ ^ 2 :=
    mul_nonneg (besselWeight_rpow_nonneg k (ℓ - 1)) (sq_nonneg _)
  calc besselWeight k ^ (ℓ - 1) * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) * ‖z‖ ^ 2
      = ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) *
          (besselWeight k ^ (ℓ - 1) * ‖z‖ ^ 2) := by ring
    _ ≤ 1 * (besselWeight k ^ (ℓ - 1) * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hratio hnn
    _ = besselWeight k ^ (ℓ - 1) * ‖z‖ ^ 2 := one_mul _

private theorem hPerToL2_finset_sum_single {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (S : Finset ℤ) (w : ℤ → ℂ) :
    (hPerToL2 hℓ (∑ k ∈ S, PeriodicSobolev.single (L := bbmScale) (s := ℓ) k (w k)) :
      UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun x : UnitAddCircle ↦ ∑ k ∈ S, w k * (fourier (T := 1) k x : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]; exact Lp.coeFn_zero ℂ 2 _
  | @insert k T hk ih =>
    simp only [Finset.sum_insert hk, map_add, hPerToL2_single]
    filter_upwards [Lp.coeFn_add (w k • fourierLp (T := 1) 2 k)
        (hPerToL2 hℓ (∑ m ∈ T, PeriodicSobolev.single (L := bbmScale) (s := ℓ) m (w m))),
      Lp.coeFn_smul (w k) (fourierLp (T := 1) 2 k),
      coeFn_fourierLp (T := 1) (p := 2) k, ih] with x hadd hsmul hfk hT
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
    rw [hadd, hsmul, hfk, hT]

private theorem norm_sq_finset_sum_single {ℓ : ℝ} (S : Finset ℤ) (w : ℤ → ℂ) :
    ‖∑ k ∈ S, PeriodicSobolev.single (L := bbmScale) (s := ℓ) k (w k)‖ ^ 2 =
      ∑ k ∈ S, besselWeight k ^ ℓ * ‖w k‖ ^ 2 := by
  classical
  have hcoeff (m : ℤ) :
      (∑ k ∈ S, PeriodicSobolev.single (L := bbmScale) (s := ℓ) k (w k)).coeff m =
        if m ∈ S then w m else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
      rw [Finset.sum_insert hk, PeriodicSobolev.coeff_add, Pi.add_apply,
        PeriodicSobolev.coeff_single, ih]
      by_cases hmk : m = k
      · subst hmk; simp [hk]
      · simp [hmk]
  rw [(hPer_hasSum_norm_sq_bessel _).tsum_eq.symm]
  have hEq : (fun m : ℤ ↦ besselWeight m ^ ℓ *
      ‖(∑ k ∈ S, PeriodicSobolev.single (L := bbmScale) (s := ℓ) k (w k)).coeff m‖ ^ 2) =
      fun m : ℤ ↦ if m ∈ S then besselWeight m ^ ℓ * ‖w m‖ ^ 2 else 0 := by
    funext m; rw [hcoeff]; split_ifs <;> simp
  rw [hEq, tsum_eq_sum (s := S) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ (hm h).elim)]
  exact Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ (h hm).elim

private theorem kimKwak_energy_bound_half (p : ℕ) (hp : 2 ≤ p) :
    ∃ C > 0, ∀ fs : Fin p → HPer (1 / 2 : ℝ),
      Summable (fun k : ℤ ↦ besselWeight k ^ (-(1 / 2 : ℝ)) *
        ‖fourierCoeff (finProdL2 (by norm_num) fs) k‖ ^ 2) ∧
      ∑' k : ℤ, besselWeight k ^ (-(1 / 2 : ℝ)) *
        ‖fourierCoeff (finProdL2 (by norm_num) fs) k‖ ^ 2 ≤
        (C * ∏ j : Fin p, ‖fs j‖) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hℓ_r : 1 / 2 - 1 / ((p : ℝ) * (4 / 3 : ℝ)) ≤ (1 / 2 : ℝ) := by
    have : 0 < 1 / ((p : ℝ) * (4 / 3 : ℝ)) := by positivity
    linarith
  obtain ⟨C₁, hC₁pos, hF_emb⟩ :=
    finProdL2_memLp_and_bound hp (by norm_num : (1 : ℝ) ≤ 4 / 3) hℓ_r (by norm_num)
  obtain ⟨C₂, hC₂pos, h4_emb⟩ := hPer_memLp_and_eLpNorm_le (by norm_num : (2 : ℝ) ≤ 4)
  refine ⟨C₁ * C₂, by positivity, fun fs ↦ ?_⟩
  let F := finProdL2 (by norm_num : (0 : ℝ) ≤ 1 / 2) fs
  obtain ⟨hF_mem, hF_bd⟩ := hF_emb fs
  have hF_int : Integrable F (AddCircle.haarAddCircle (T := 1)) :=
    hF_mem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hfin (S : Finset ℤ) :
      ∑ k ∈ S, besselWeight k ^ (-(1 / 2 : ℝ)) * ‖fourierCoeff F k‖ ^ 2 ≤
        (C₁ * C₂ * ∏ j : Fin p, ‖fs j‖) ^ 2 := by
    set A : ℝ := ∑ k ∈ S, besselWeight k ^ (-(1 / 2 : ℝ)) * ‖fourierCoeff F k‖ ^ 2
    have hA_nn : 0 ≤ A :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (besselWeight_rpow_nonneg k _) (sq_nonneg _)
    let w : ℤ → ℂ := fun k ↦ ((besselWeight k ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fourierCoeff F k
    let hS : HPer (1 / 2 : ℝ) :=
      ∑ k ∈ S, PeriodicSobolev.single (L := bbmScale) (s := 1 / 2) k (w k)
    have hhS_norm : ‖hS‖ = Real.sqrt A := by
      have hsq : ‖hS‖ ^ 2 = A := by
        rw [norm_sq_finset_sum_single]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselWeight_rpow_nonneg k _),
          mul_pow, ← Real.rpow_natCast (besselWeight k ^ (-(1 / 2 : ℝ))) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (besselWeight_nonneg k), ← mul_assoc,
          ← Real.rpow_add (besselWeight_pos k)]
        ring_nf
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have h4 := h4_emb (PeriodicSobolev.inclusion (by norm_num : 1 / 2 - 1 / (4 : ℝ) ≤ 1 / 2) hS)
    rw [hPerToL2_inclusion (by norm_num) (by norm_num) hS] at h4
    have hh4_bd :
        (eLpNorm (hPerToL2 (by norm_num : (0 : ℝ) ≤ 1 / 2) hS : UnitAddCircle → ℂ)
          (ENNReal.ofReal 4) (AddCircle.haarAddCircle (T := 1))).toReal ≤ C₂ * Real.sqrt A := by
      refine h4.2.trans ?_
      rw [← hhS_norm]
      exact mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_inclusion_le _ hS) hC₂pos.le
    let H : UnitAddCircle → ℂ := fun x ↦
      star ((hPerToL2 (by norm_num : (0 : ℝ) ≤ 1 / 2) hS : UnitAddCircle → ℂ) x)
    have hH_mem : MemLp H (ENNReal.ofReal 4) (AddCircle.haarAddCircle (T := 1)) :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' h4.1
    have hH_eLp : eLpNorm H (ENNReal.ofReal 4) (AddCircle.haarAddCircle (T := 1)) =
        eLpNorm (hPerToL2 (by norm_num : (0 : ℝ) ≤ 1 / 2) hS : UnitAddCircle → ℂ)
          (ENNReal.ofReal 4) (AddCircle.haarAddCircle (T := 1)) := by
      rw [← eLpNorm_norm H hH_mem.aestronglyMeasurable, ← eLpNorm_norm _ h4.1.aestronglyMeasurable]
      congr 1; funext x; exact norm_star _
    have hpair : ∫ x : UnitAddCircle, F x * H x ∂(AddCircle.haarAddCircle (T := 1)) = (A : ℂ) := by
      have hae : (fun x : UnitAddCircle ↦ F x * H x) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          fun x : UnitAddCircle ↦
            ∑ k ∈ S, star (w k) * ((fourier (T := 1) (-k) x : ℂ) * F x) := by
        filter_upwards [hPerToL2_finset_sum_single (by norm_num : (0 : ℝ) ≤ 1 / 2) S w] with x hx
        dsimp only [H]
        rw [hx, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul', Complex.star_def, fourier_neg]; ring
      rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum]
      · simp_rw [integral_const_mul]
        have hterm (k : ℤ) :
            star (w k) * ∫ x : UnitAddCircle, (fourier (T := 1) (-k) x : ℂ) * F x
              ∂(AddCircle.haarAddCircle (T := 1)) =
              ((besselWeight k ^ (-(1 / 2 : ℝ)) * ‖fourierCoeff F k‖ ^ 2 : ℝ) : ℂ) := by
          change star (w k) * fourierCoeff F k = _
          dsimp only [w]
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
            Complex.conj_mul', Complex.ofReal_mul, ← Complex.ofReal_pow]
        simp_rw [hterm, ← Complex.ofReal_sum]
        rfl
      · intro k _
        have hcont : Continuous fun x : UnitAddCircle ↦ (fourier (T := 1) (-k) x : ℂ) := by
          fun_prop
        exact (hF_int.mono (hcont.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by simp [fourier_apply])).const_mul (star (w k))
    have hHT : ENNReal.HolderTriple (ENNReal.ofReal (4 / 3 : ℝ)) (ENNReal.ofReal 4) 1 := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (4 / 3 : ℝ)⁻¹ + (4 : ℝ)⁻¹ = 1 by norm_num, ENNReal.ofReal_one, inv_one]⟩
    have hFH_mem : MemLp (F * H) 1 (AddCircle.haarAddCircle (T := 1)) :=
      hF_mem.mul hH_mem (hpqr := hHT)
    have hA_le_mul : A ≤ (C₁ * C₂ * ∏ j : Fin p, ‖fs j‖) * Real.sqrt A := by
      have h1 : A ≤ (eLpNorm (F * H) 1 (AddCircle.haarAddCircle (T := 1))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hFH_mem.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hFH_mem.aestronglyMeasurable]
        calc A = ‖(A : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hA_nn]
          _ = ‖∫ x : UnitAddCircle, F x * H x ∂(AddCircle.haarAddCircle (T := 1))‖ := by rw [hpair]
          _ ≤ ∫ x : UnitAddCircle, ‖(F * H) x‖ ∂(AddCircle.haarAddCircle (T := 1)) :=
              norm_integral_le_integral_norm _
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hF_mem.eLpNorm_ne_top hH_mem.eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm hF_mem.aestronglyMeasurable hH_mem.aestronglyMeasurable
          (hpqr := hHT))
      rw [ENNReal.toReal_mul, hH_eLp] at h2
      have hprod_nn : 0 ≤ ∏ j : Fin p, ‖fs j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      calc A ≤ (eLpNorm (F * H) 1 (AddCircle.haarAddCircle (T := 1))).toReal := h1
        _ ≤ _ := h2
        _ ≤ (C₁ * ∏ j : Fin p, ‖fs j‖) * (C₂ * Real.sqrt A) :=
            mul_le_mul hF_bd hh4_bd ENNReal.toReal_nonneg (by positivity)
        _ = (C₁ * C₂ * ∏ j : Fin p, ‖fs j‖) * Real.sqrt A := by ring
    set M : ℝ := C₁ * C₂ * ∏ j : Fin p, ‖fs j‖
    rcases hA_nn.eq_or_lt with hA0 | hApos
    · rw [← hA0]; exact sq_nonneg M
    · have hrt : Real.sqrt A ≤ M := by nlinarith [Real.sq_sqrt hA_nn, Real.sqrt_pos.2 hApos]
      calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA_nn).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
  have hnn : (0 : ℤ → ℝ) ≤ fun k : ℤ ↦ besselWeight k ^ (-(1 / 2 : ℝ)) * ‖fourierCoeff F k‖ ^ 2 :=
    fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k _) (sq_nonneg _)
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

private theorem kimKwak_energy_bound (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) :
    ∃ C > 0, ∀ fs : Fin p → HPer ℓ,
      Summable (fun k : ℤ ↦ besselWeight k ^ ℓ *
        ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2) ∧
      ∑' k : ℤ, besselWeight k ^ ℓ *
        ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 ≤
        (C * ∏ j : Fin p, ‖fs j‖) ^ 2 := by
  rcases lt_trichotomy ℓ (1 / 2 : ℝ) with hlt | heq | hgt
  · have hℓ' : 1 / 2 - 1 / ((p : ℝ) * 1) ≤ ℓ := by
      rw [mul_one, ← kimKwakExp_eq_half_sub_inv hp]; exact hℓ
    obtain ⟨C₁, hC₁pos, hL1⟩ :=
      finProdL2_memLp_and_bound hp le_rfl hℓ' (nonneg_of_kimKwak_exp hp hℓ)
    have hS := summable_besselWeight_rpow hlt
    have hS_pos : 0 < ∑' k : ℤ, besselWeight k ^ (ℓ - 1) := by
      have h0 : (1 : ℝ) ≤ ∑' k : ℤ, besselWeight k ^ (ℓ - 1) := by
        simpa [besselWeight_zero] using hS.le_tsum 0 fun k _ ↦ besselWeight_rpow_nonneg k _
      linarith
    refine ⟨Real.sqrt (∑' k : ℤ, besselWeight k ^ (ℓ - 1)) * C₁, by positivity, fun fs ↦ ?_⟩
    obtain ⟨hmem1, hbd1⟩ := hL1 fs
    rw [ENNReal.ofReal_one] at hmem1 hbd1
    have hpt (k : ℤ) :
        besselWeight k ^ ℓ *
          ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
            fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 ≤
        besselWeight k ^ (ℓ - 1) * (C₁ * ∏ j : Fin p, ‖fs j‖) ^ 2 :=
      (mult_symbol_energy_le ℓ k _).trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_fourierCoeff_le_eLpNorm_one hmem1.aestronglyMeasurable k).trans hbd1) 2)
        (besselWeight_rpow_nonneg k _)
    have hdom := hS.mul_right ((C₁ * ∏ j : Fin p, ‖fs j‖) ^ 2)
    have hsum := hdom.of_nonneg_of_le
      (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _)) hpt
    refine ⟨hsum, ?_⟩
    calc _ ≤ ∑' k : ℤ, besselWeight k ^ (ℓ - 1) * (C₁ * ∏ j : Fin p, ‖fs j‖) ^ 2 :=
          hsum.tsum_mono hdom hpt
      _ = (∑' k : ℤ, besselWeight k ^ (ℓ - 1)) * (C₁ * ∏ j : Fin p, ‖fs j‖) ^ 2 := tsum_mul_right
      _ = (Real.sqrt (∑' k : ℤ, besselWeight k ^ (ℓ - 1)) * C₁ * ∏ j : Fin p, ‖fs j‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS_pos.le]; ring
  · subst heq
    obtain ⟨C, hCpos, hbd⟩ := kimKwak_energy_bound_half p hp
    refine ⟨C, hCpos, fun fs ↦ ?_⟩
    obtain ⟨hS, hle⟩ := hbd fs
    have hpt (k : ℤ) :
        besselWeight k ^ (1 / 2 : ℝ) *
          ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
            fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 ≤
        besselWeight k ^ (-(1 / 2 : ℝ)) *
          ‖fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 := by
      simpa only [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] using
        mult_symbol_energy_le (1 / 2 : ℝ) k _
    have hsum := hS.of_nonneg_of_le
      (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k _) (sq_nonneg _)) hpt
    exact ⟨hsum, (hsum.tsum_mono hS hpt).trans hle⟩
  · obtain ⟨C, hCpos, hbd⟩ := exists_norm_hPerFinProd_le hgt p
    refine ⟨C, hCpos, fun fs ↦ ?_⟩
    let w : HPer ℓ := PeriodicSobolev.inclusion (by linarith : ℓ ≤ ℓ + 1)
      (invHelmholtz_deriv ℓ (hPerFinProd hgt fs))
    have hfc (k : ℤ) :
        fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k =
          (hPerFinProd hgt fs).coeff k := by
      rw [← fourierCoeff_hPerToL2 (nonneg_of_kimKwak_exp hp hℓ) (hPerFinProd hgt fs) k]
      exact (congr_fun (fourierCoeff_congr_ae (hPerToL2_hPerFinProd_ae hgt fs)) k).symm
    have hw_coeff (k : ℤ) :
        w.coeff k =
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
            fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k := by
      simp only [w, PeriodicSobolev.coeff_inclusion, coeff_invHelmholtz_deriv, hfc]
    have hsum := hPer_hasSum_norm_sq_bessel w
    simp_rw [hw_coeff] at hsum
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg w) ((PeriodicSobolev.norm_inclusion_le _ _).trans
      ((norm_invHelmholtz_deriv_le ℓ _).trans (hbd fs))) 2

end KimKwakCore

/-! ### Section 2: Multilinear smoothing operator `bbmMultilin` and `bbmDerivProd` -/

section MultilinOperator

/-- The $p$-linear smoothing operator $(I - \Delta)^{-1}\partial_x(\prod_{j=0}^{p-1} f_j)$
mapping `Fin p → HPer ℓ` into `HPerZero ℓ` for every $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
def bbmMultilin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (fs : Fin p → HPer ℓ) : HPerZero ℓ :=
  HPerZero.mkOfCoeff
    (fun k ↦ (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
      fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k)
    (by simp)
    ((kimKwak_energy_bound p hp hℓ).choose_spec.2 fs).1

/-- Explicit Fourier-coefficient formula for `bbmMultilin`. -/
@[simp, grind =] theorem bbmMultilin_coeff (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (k : ℤ) :
    (bbmMultilin p hp hℓ fs).1.coeff k =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
        fourierCoeff (fun x : UnitAddCircle ↦ ∏ j : Fin p,
          (hPerToL2 (nonneg_of_kimKwak_exp hp hℓ) (fs j) : UnitAddCircle → ℂ) x) k :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

private theorem bbmDerivProd_energy_eq (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (k : ℤ) :
    besselWeight k ^ (ℓ - 2) *
        ‖Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
          fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 =
      besselWeight k ^ ℓ * ‖(bbmMultilin p hp hℓ fs).1.coeff k‖ ^ 2 := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  rw [bbmMultilin_coeff]
  change besselWeight k ^ (ℓ - 2) *
      ‖Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
        fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2 =
    besselWeight k ^ ℓ *
      ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
        fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k‖ ^ 2
  rw [norm_mul (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)),
    norm_mul (Complex.I * _ / _), norm_div, Complex.norm_real, Real.norm_of_nonneg hbw.le,
    mul_pow, mul_pow, div_pow,
    show besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 2) * besselWeight k ^ 2 by
      rw [← Real.rpow_natCast (besselWeight k) 2, ← Real.rpow_add hbw]; norm_num]
  have hne : besselWeight k ≠ 0 := hbw.ne'
  field_simp

/-- The derivative-of-product operator $\partial_x(\prod_{j=0}^{p-1} f_j)$ valued in
`HPerZero (ℓ - 2)` for every $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
def bbmDerivProd (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (fs : Fin p → HPer ℓ) : HPerZero (ℓ - 2) :=
  HPerZero.mkOfCoeff
    (fun k ↦ Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
      fourierCoeff (finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs) k)
    (by simp)
    ((hPer_hasSum_norm_sq_bessel (bbmMultilin p hp hℓ fs).1).summable.congr fun k ↦
      (bbmDerivProd_energy_eq p hp hℓ fs k).symm)

/-- Explicit Fourier-coefficient formula for `bbmDerivProd`. -/
@[simp, grind =] theorem bbmDerivProd_coeff (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (k : ℤ) :
    (bbmDerivProd p hp hℓ fs).1.coeff k =
      Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
        fourierCoeff (fun x : UnitAddCircle ↦ ∏ j : Fin p,
          (hPerToL2 (nonneg_of_kimKwak_exp hp hℓ) (fs j) : UnitAddCircle → ℂ) x) k :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

/-- Applying $(I - \Delta)^{-1}$ to `bbmDerivProd` recovers `bbmMultilin`. -/
theorem invHelmholtzSubTwo_bbmDerivProd (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) :
    invHelmholtzSubTwo ℓ (bbmDerivProd p hp hℓ fs) = bbmMultilin p hp hℓ fs := by
  refine HPerZero.ext fun k ↦ ?_
  rw [coeff_invHelmholtzSubTwo, bbmDerivProd_coeff, bbmMultilin_coeff]; ring

/-- Exact Bessel-potential norm identity
$\|(I - \Delta)^{-1}\partial_x(\prod f_j)\|_{H^\ell} = \|\partial_x(\prod f_j)\|_{H^{\ell - 2}}$. -/
theorem norm_bbmMultilin_eq_norm_bbmDerivProd (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) :
    ‖bbmMultilin p hp hℓ fs‖ = ‖bbmDerivProd p hp hℓ fs‖ := by
  rw [← invHelmholtzSubTwo_bbmDerivProd, norm_invHelmholtzSubTwo]

/-- Exact Bessel-potential norm identity on `HPer`:
$\|(I - \Delta)^{-1}\partial_x u\|_{H^{s+1}} = \|\partial_x u\|_{H^{s-1}}$. -/
theorem norm_invHelmholtz_deriv_eq_norm_deriv (s : ℝ) (u : HPer s) :
    ‖invHelmholtz_deriv s u‖ = ‖PeriodicSobolev.deriv u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hPer_hasSum_norm_sq_bessel (invHelmholtz_deriv s u)).unique ?_
  convert hPer_hasSum_norm_sq_bessel (PeriodicSobolev.deriv u) using 2 with k
  have hbw : 0 < besselWeight k := besselWeight_pos k
  rw [coeff_invHelmholtz_deriv, PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale,
    norm_mul (Complex.I * _ / _), norm_div, Complex.norm_real (besselWeight k),
    Real.norm_of_nonneg hbw.le, norm_mul (Complex.I * _), mul_pow, div_pow, mul_pow,
    show besselWeight k ^ (s + 1) = besselWeight k ^ (s - 1) * besselWeight k ^ 2 by
      rw [← Real.rpow_natCast (besselWeight k) 2, ← Real.rpow_add hbw]; ring_nf]
  have hne : besselWeight k ≠ 0 := hbw.ne'
  field_simp

/-- Above the algebra threshold $\ell > 1/2$, `bbmMultilin` agrees with
$(I - \Delta)^{-1}\partial_x$ applied to the Banach-algebra product `hPerFinProd`. -/
theorem bbmMultilin_eq_invHelmholtzDeriv_hPerFinProd (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (hℓ_half : 1 / 2 < ℓ) (fs : Fin p → HPer ℓ) :
    bbmMultilin p hp hℓ fs =
      HPerZero.inclusion (by linarith : ℓ ≤ ℓ + 1)
        (invHelmholtzDerivToZero ℓ (hPerFinProd hℓ_half fs)) := by
  refine HPerZero.ext fun k ↦ ?_
  rw [bbmMultilin_coeff, HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion,
    coeff_invHelmholtzDerivToZero]
  congr 1
  rw [← fourierCoeff_hPerToL2 (nonneg_of_kimKwak_exp hp hℓ) (hPerFinProd hℓ_half fs) k]
  exact (congr_fun (fourierCoeff_congr_ae (hPerToL2_hPerFinProd_ae hℓ_half fs)) k).symm

/-- Compatibility of `bbmMultilin` with contractive Sobolev inclusions. -/
theorem bbmMultilin_inclusion (p : ℕ) (hp : 2 ≤ p) {ℓ' ℓ : ℝ}
    (hℓ' : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) (fs : Fin p → HPer ℓ) :
    bbmMultilin p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j)) =
      HPerZero.inclusion hℓ'ℓ (bbmMultilin p hp (hℓ'.trans hℓ'ℓ) fs) := by
  refine HPerZero.ext fun k ↦ ?_
  rw [bbmMultilin_coeff, HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, bbmMultilin_coeff]
  congr 2; funext x
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [hPerToL2_inclusion (nonneg_of_kimKwak_exp hp hℓ') hℓ'ℓ (fs j)]

/-- `bbmMultilin` preserves real-valuedness. -/
theorem bbmMultilin_isReal (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) {fs : Fin p → HPer ℓ}
    (hfs : ∀ j : Fin p, (fs j).IsRealValued) :
    (bbmMultilin p hp hℓ fs).IsReal := by
  rw [HPerZero.isReal_iff]; intro k
  rw [bbmMultilin_coeff, bbmMultilin_coeff]
  let F := finProdL2 (nonneg_of_kimKwak_exp hp hℓ) fs
  have hF_star : (fun x : UnitAddCircle ↦ star (F x)) =ᵐ[AddCircle.haarAddCircle (T := 1)] F := by
    filter_upwards [ae_all_iff.2 fun j ↦
      hPerToL2_star_ae_of_isReal (nonneg_of_kimKwak_exp hp hℓ) (hfs j)] with x hx
    dsimp only [F, finProdL2]; rw [star_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hx j
  have hfc : fourierCoeff F (-k) = star (fourierCoeff F k) := by
    rw [← congr_fun (fourierCoeff_congr_ae hF_star) (-k)]
    simp only [fourierCoeff, neg_neg, smul_eq_mul, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  change _ * fourierCoeff F (-k) = star (_ * fourierCoeff F k)
  rw [hfc]
  simp only [besselWeight_neg, Int.cast_neg, Complex.ofReal_neg, map_mul, map_div₀,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, mul_neg]
  ring

/-- Symmetry of `bbmMultilin` under permutations of its $p$ arguments. -/
theorem bbmMultilin_symm (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (e : Equiv.Perm (Fin p)) :
    bbmMultilin p hp hℓ (fs ∘ e) = bbmMultilin p hp hℓ fs := by
  refine HPerZero.ext fun k ↦ ?_
  rw [bbmMultilin_coeff, bbmMultilin_coeff]
  congr 2; funext x
  exact Equiv.prod_comp e fun j ↦
    (hPerToL2 (nonneg_of_kimKwak_exp hp hℓ) (fs j) : UnitAddCircle → ℂ) x

/-- Additivity of `bbmMultilin` in each coordinate `j : Fin p`. -/
theorem bbmMultilin_update_add (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (j : Fin p) (u v : HPer ℓ) :
    bbmMultilin p hp hℓ (Function.update fs j (u + v)) =
      bbmMultilin p hp hℓ (Function.update fs j u) +
        bbmMultilin p hp hℓ (Function.update fs j v) := by
  have hℓ0 := nonneg_of_kimKwak_exp hp hℓ
  refine HPerZero.ext fun k ↦ ?_
  rw [Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply, bbmMultilin_coeff,
    bbmMultilin_coeff, bbmMultilin_coeff]
  have hae : finProdL2 hℓ0 (Function.update fs j (u + v)) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (finProdL2 hℓ0 (Function.update fs j u) + finProdL2 hℓ0 (Function.update fs j v)) := by
    have hadd : (hPerToL2 hℓ0 (u + v) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (hPerToL2 hℓ0 u : UnitAddCircle → ℂ) + (hPerToL2 hℓ0 v : UnitAddCircle → ℂ) := by
      rw [map_add]; exact Lp.coeFn_add _ _
    filter_upwards [hadd] with x hx
    simp only [finProdL2, Pi.add_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest (w : HPer ℓ) :
        ∏ i ∈ Finset.univ.erase j,
            (hPerToL2 hℓ0 (Function.update fs j w i) : UnitAddCircle → ℂ) x =
          ∏ i ∈ Finset.univ.erase j, (hPerToL2 hℓ0 (fs i) : UnitAddCircle → ℂ) x :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest (u + v), hrest u, hrest v, hx, Pi.add_apply, add_mul]
  have hfc : fourierCoeff (finProdL2 hℓ0 (Function.update fs j (u + v))) k =
      fourierCoeff (finProdL2 hℓ0 (Function.update fs j u)) k +
        fourierCoeff (finProdL2 hℓ0 (Function.update fs j v)) k := by
    rw [congr_fun (fourierCoeff_congr_ae hae) k,
      congr_fun (fourierCoeff.add (finProdL2_integrable hp hℓ _)
        (finProdL2_integrable hp hℓ _)) k, Pi.add_apply]
  change _ * fourierCoeff (finProdL2 hℓ0 _) k =
    _ * fourierCoeff (finProdL2 hℓ0 _) k + _ * fourierCoeff (finProdL2 hℓ0 _) k
  rw [hfc]; ring

/-- Complex homogeneity of `bbmMultilin` in each coordinate `j : Fin p`. -/
theorem bbmMultilin_update_smul (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (j : Fin p) (c : ℂ)
    (u : HPer ℓ) :
    bbmMultilin p hp hℓ (Function.update fs j (c • u)) =
      c • bbmMultilin p hp hℓ (Function.update fs j u) := by
  have hℓ0 := nonneg_of_kimKwak_exp hp hℓ
  refine HPerZero.ext fun k ↦ ?_
  rw [Submodule.coe_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    bbmMultilin_coeff, bbmMultilin_coeff]
  have hae : finProdL2 hℓ0 (Function.update fs j (c • u)) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (fun x ↦ c * finProdL2 hℓ0 (Function.update fs j u) x) := by
    have hsmul : (hPerToL2 hℓ0 (c • u) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun x ↦ c * (hPerToL2 hℓ0 u : UnitAddCircle → ℂ) x := by
      rw [map_smul]; exact Lp.coeFn_smul c (hPerToL2 hℓ0 u)
    filter_upwards [hsmul] with x hx
    simp only [finProdL2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest (w : HPer ℓ) :
        ∏ i ∈ Finset.univ.erase j,
            (hPerToL2 hℓ0 (Function.update fs j w i) : UnitAddCircle → ℂ) x =
          ∏ i ∈ Finset.univ.erase j, (hPerToL2 hℓ0 (fs i) : UnitAddCircle → ℂ) x :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest (c • u), hrest u, hx, mul_assoc]
  have hfc : fourierCoeff (finProdL2 hℓ0 (Function.update fs j (c • u))) k =
      c * fourierCoeff (finProdL2 hℓ0 (Function.update fs j u)) k := by
    rw [congr_fun (fourierCoeff_congr_ae hae) k, fourierCoeff.const_mul]
  change _ * fourierCoeff (finProdL2 hℓ0 _) k = c * (_ * fourierCoeff (finProdL2 hℓ0 _) k)
  rw [hfc]; ring

theorem bbmMultilin_update_zero (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (j : Fin p) :
    bbmMultilin p hp hℓ (Function.update fs j 0) = 0 := by
  simpa using bbmMultilin_update_smul p hp hℓ fs j (0 : ℂ) (0 : HPer ℓ)

theorem bbmMultilin_update_neg (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (j : Fin p) (u : HPer ℓ) :
    bbmMultilin p hp hℓ (Function.update fs j (-u)) =
      -bbmMultilin p hp hℓ (Function.update fs j u) := by
  simpa using bbmMultilin_update_smul p hp hℓ fs j (-1 : ℂ) u

/-- Subtractivity of `bbmMultilin` in each coordinate `j : Fin p`. -/
theorem bbmMultilin_update_sub (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) (j : Fin p) (u v : HPer ℓ) :
    bbmMultilin p hp hℓ (Function.update fs j (u - v)) =
      bbmMultilin p hp hℓ (Function.update fs j u) -
        bbmMultilin p hp hℓ (Function.update fs j v) := by
  rw [sub_eq_add_neg, bbmMultilin_update_add, bbmMultilin_update_neg, sub_eq_add_neg]

end MultilinOperator

/-! ### Section 3: Kim–Kwak multilinear estimate, telescoping difference, and continuity -/

section KimKwakBounds

/-- Deterministic Kim–Kwak multilinear constant $C(p, \ell) > 0$. -/
def kimKwakConst (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) : ℝ :=
  (kimKwak_energy_bound p hp hℓ).choose

theorem kimKwakConst_pos (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) : 0 < kimKwakConst p hp hℓ :=
  (kimKwak_energy_bound p hp hℓ).choose_spec.1

/-- Deterministic Kim–Kwak multilinear estimate
$\|(I - \Delta)^{-1}\partial_x(\prod_{j=1}^p f_j)\|_{H^\ell} \le
C \prod_{j=1}^p \|f_j\|_{H^\ell}$. -/
theorem norm_bbmMultilin_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs : Fin p → HPer ℓ) :
    ‖bbmMultilin p hp hℓ fs‖ ≤ kimKwakConst p hp hℓ * ∏ j : Fin p, ‖fs j‖ := by
  have hprod_nn : 0 ≤ ∏ j : Fin p, ‖fs j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (kimKwakConst_pos p hp hℓ).le hprod_nn) two_ne_zero).1 ?_
  rw [HPerZero.norm_eq, ← (hPer_hasSum_norm_sq_bessel (bbmMultilin p hp hℓ fs).1).tsum_eq]
  simp_rw [bbmMultilin_coeff]
  exact ((kimKwak_energy_bound p hp hℓ).choose_spec.2 fs).2

/-- Sharp Kim–Kwak multilinear estimate for all integers $p \ge 2$ and real
$\ell \ge (p - 2)/(2p)$. -/
theorem lemma_kimKwak_multilinear (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) :
    ∃ C > 0, ∀ fs : Fin p → HPer ℓ,
      ‖bbmMultilin p hp hℓ fs‖ ≤ C * ∏ j : Fin p, ‖fs j‖ :=
  ⟨kimKwakConst p hp hℓ, kimKwakConst_pos p hp hℓ, norm_bbmMultilin_le p hp hℓ⟩

/-- Exact telescoping difference identity for `bbmMultilin`. -/
theorem bbmMultilin_sub_eq_sum (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs gs : Fin p → HPer ℓ) :
    bbmMultilin p hp hℓ fs - bbmMultilin p hp hℓ gs =
      ∑ j : Fin p, bbmMultilin p hp hℓ
        (fun i ↦ if i.1 < j.1 then fs i else if i.1 = j.1 then fs i - gs i else gs i) := by
  let mix : ℕ → Fin p → HPer ℓ := fun m i ↦ if i.1 < m then fs i else gs i
  have hstep (j : Fin p) :
      bbmMultilin p hp hℓ (mix (j.1 + 1)) - bbmMultilin p hp hℓ (mix j.1) =
        bbmMultilin p hp hℓ
          (fun i ↦ if i.1 < j.1 then fs i else if i.1 = j.1 then fs i - gs i else gs i) := by
    have h1 : mix (j.1 + 1) = Function.update (mix j.1) j (fs j) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [mix]
      · rw [Function.update_of_ne hij]; have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        dsimp only [mix]
        by_cases hlt : i.1 < j.1 <;> simp [hlt, show i.1 < j.1 + 1 ↔ i.1 < j.1 by omega]
    have h2 : mix j.1 = Function.update (mix j.1) j (gs j) := by
      funext i; by_cases hij : i = j
      · subst hij; simp [mix]
      · rw [Function.update_of_ne hij]
    have h3 : Function.update (mix j.1) j (fs j - gs j) =
        (fun i ↦ if i.1 < j.1 then fs i else if i.1 = j.1 then fs i - gs i else gs i) := by
      funext i; by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]; have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        dsimp only [mix]; by_cases hlt : i.1 < j.1 <;> simp [hlt, hne]
    conv_lhs => rw [h1]; arg 2; rw [h2]
    rw [← bbmMultilin_update_sub, h3]
  calc bbmMultilin p hp hℓ fs - bbmMultilin p hp hℓ gs
      = bbmMultilin p hp hℓ (mix p) - bbmMultilin p hp hℓ (mix 0) := by
        rw [show mix p = fs from funext fun i ↦ by simp [mix, i.2],
          show mix 0 = gs from funext fun i ↦ by simp [mix]]
    _ = ∑ m ∈ Finset.range p,
          (bbmMultilin p hp hℓ (mix (m + 1)) - bbmMultilin p hp hℓ (mix m)) :=
        (Finset.sum_range_sub (fun m ↦ bbmMultilin p hp hℓ (mix m)) p).symm
    _ = ∑ j : Fin p, (bbmMultilin p hp hℓ (mix (j.1 + 1)) - bbmMultilin p hp hℓ (mix j.1)) :=
        (Fin.sum_univ_eq_sum_range _ p).symm
    _ = _ := Finset.sum_congr rfl fun j _ ↦ hstep j

/-- Telescoping Lipschitz difference bound for `bbmMultilin`. -/
theorem bbmMultilin_sub_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (fs gs : Fin p → HPer ℓ) :
    ‖bbmMultilin p hp hℓ fs - bbmMultilin p hp hℓ gs‖ ≤
      kimKwakConst p hp hℓ * ∑ j : Fin p,
        ‖fs j - gs j‖ * ∏ i ∈ Finset.univ.erase j, max ‖fs i‖ ‖gs i‖ := by
  rw [bbmMultilin_sub_eq_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_bbmMultilin_le p hp hℓ _).trans <|
    mul_le_mul_of_nonneg_left ?_ (kimKwakConst_pos p hp hℓ).le
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [lt_self_iff_false, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_) (norm_nonneg _)
  have hne : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Continuity of `bbmMultilin` on the product Banach space `Fin p → HPer ℓ`. -/
theorem continuous_bbmMultilin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) :
    Continuous (bbmMultilin p hp hℓ) := by
  rw [Metric.continuous_iff]; intro gs ε hε
  set R : ℝ := ‖gs‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg gs]
  set L : ℝ := kimKwakConst p hp hℓ * (p : ℝ) * R ^ (p - 1)
  have hL_pos : 0 < L := by
    have hC := kimKwakConst_pos p hp hℓ; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
    positivity
  refine ⟨min 1 (ε / (2 * L)), lt_min zero_lt_one (by positivity), fun fs hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hlt1 : ‖fs - gs‖ < 1 := hdist.trans_le (min_le_left _ _)
  have hltε : ‖fs - gs‖ < ε / (2 * L) := hdist.trans_le (min_le_right _ _)
  have hmax (i : Fin p) : max ‖fs i‖ ‖gs i‖ ≤ R := by
    have hgi : ‖gs i‖ ≤ ‖gs‖ := norm_le_pi_norm gs i
    have hdiff : ‖fs i - gs i‖ ≤ ‖fs - gs‖ := norm_le_pi_norm (fs - gs) i
    have htri : ‖fs i‖ ≤ ‖fs i - gs i‖ + ‖gs i‖ := by
      simpa [sub_add_cancel] using norm_add_le (fs i - gs i) (gs i)
    exact max_le (by linarith) (by linarith)
  have hbd : ‖bbmMultilin p hp hℓ fs - bbmMultilin p hp hℓ gs‖ ≤ L * ‖fs - gs‖ := by
    refine (bbmMultilin_sub_le p hp hℓ fs gs).trans ?_
    have hsum : ∑ j : Fin p, ‖fs j - gs j‖ * ∏ i ∈ Finset.univ.erase j, max ‖fs i‖ ‖gs i‖ ≤
        (p : ℝ) * R ^ (p - 1) * ‖fs - gs‖ := by
      calc _ ≤ ∑ _j : Fin p, (‖fs - gs‖ * R ^ (p - 1)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_le_pi_norm (fs - gs) j)
              ((Finset.prod_le_prod₀ (fun _ _ ↦ le_max_of_le_left (norm_nonneg _))
                fun i _ ↦ hmax i).trans_eq (by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                    Finset.card_univ, Fintype.card_fin]))
              (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _)) (norm_nonneg _)
        _ = (p : ℝ) * R ^ (p - 1) * ‖fs - gs‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left hsum (kimKwakConst_pos p hp hℓ).le).trans_eq (by
      dsimp only [L]; ring)
  have hmul : L * ‖fs - gs‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hltε hL_pos
  have hsimp : L * (ε / (2 * L)) = ε / 2 := by field_simp
  linarith

/-- Continuity of `bbmMultilin` along continuous trajectories on a compact time interval. -/
theorem continuousOn_bbmMultilin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) {a b : ℝ} {fs : Fin p → ℝ → HPer ℓ}
    (hfs : ∀ j : Fin p, ContinuousOn (fs j) (Set.Icc a b)) :
    ContinuousOn (fun t ↦ bbmMultilin p hp hℓ (fun j ↦ fs j t)) (Set.Icc a b) :=
  (continuous_bbmMultilin p hp hℓ).comp_continuousOn (continuousOn_pi.2 hfs)

end KimKwakBounds

/-! ### Section 4: Power nonlinearity `bbmNonlin` and bilinear operator `bbmBilin` -/

section NonlinearityAndBilin

/-- The generalized BBM power nonlinearity $\frac{1}{p}(I - \Delta)^{-1}\partial_x(u^p)$ on
`HPerZero ℓ` for $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
def bbmNonlin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (u : HPerZero ℓ) : HPerZero ℓ :=
  ((p : ℂ)⁻¹) • bbmMultilin p hp hℓ (fun _ ↦ u.1)

theorem bbmNonlin_def (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ} (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (u : HPerZero ℓ) :
    bbmNonlin p hp hℓ u = ((p : ℂ)⁻¹) • bbmMultilin p hp hℓ (fun _ ↦ u.1) := by rfl

/-- The quadratic BBM bilinear operator $(I - \Delta)^{-1}\partial_x(uv)$ on `HPerZero ℓ` for
$\ell \ge 0$. -/
def bbmBilin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v : HPerZero ℓ) : HPerZero ℓ :=
  bbmMultilin 2 le_rfl (kimKwakExp_two_le hℓ) ![u.1, v.1]

theorem bbmBilin_def {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v : HPerZero ℓ) :
    bbmBilin hℓ u v = bbmMultilin 2 le_rfl (kimKwakExp_two_le hℓ) ![u.1, v.1] := by rfl

theorem bbmBilin_comm {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v : HPerZero ℓ) :
    bbmBilin hℓ u v = bbmBilin hℓ v u := by
  rw [bbmBilin_def, bbmBilin_def]
  have hcomp : (![u.1, v.1] : Fin 2 → HPer ℓ) ∘ Equiv.swap 0 1 = ![v.1, u.1] := by
    funext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact (bbmMultilin_symm 2 le_rfl (kimKwakExp_two_le hℓ) ![u.1, v.1] (Equiv.swap 0 1)).symm

theorem bbmBilin_isReal {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {u v : HPerZero ℓ}
    (hu : u.IsReal) (hv : v.IsReal) : (bbmBilin hℓ u v).IsReal := by
  rw [bbmBilin_def]
  refine bbmMultilin_isReal 2 le_rfl (kimKwakExp_two_le hℓ) fun j ↦ ?_
  fin_cases j
  · exact isRealValued_of_isReal hu
  · exact isRealValued_of_isReal hv

theorem bbmBilin_add_left {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u₁ u₂ v : HPerZero ℓ) :
    bbmBilin hℓ (u₁ + u₂) v = bbmBilin hℓ u₁ v + bbmBilin hℓ u₂ v := by
  rw [bbmBilin_def, bbmBilin_def, bbmBilin_def]
  have h1 : ![(u₁ + u₂).1, v.1] = Function.update ![u₁.1, v.1] 0 (u₁.1 + u₂.1) := by
    funext i; fin_cases i <;> rfl
  have h2 : ![u₁.1, v.1] = Function.update ![u₁.1, v.1] 0 u₁.1 := by
    funext i; fin_cases i <;> rfl
  have h3 : ![u₂.1, v.1] = Function.update ![u₁.1, v.1] 0 u₂.1 := by
    funext i; fin_cases i <;> rfl
  rw [h1, bbmMultilin_update_add, ← h2, ← h3]

theorem bbmBilin_add_right {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v₁ v₂ : HPerZero ℓ) :
    bbmBilin hℓ u (v₁ + v₂) = bbmBilin hℓ u v₁ + bbmBilin hℓ u v₂ := by
  rw [bbmBilin_comm hℓ u (v₁ + v₂), bbmBilin_add_left, bbmBilin_comm hℓ v₁ u,
    bbmBilin_comm hℓ v₂ u]

theorem bbmBilin_smul_left {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : ℂ) (u v : HPerZero ℓ) :
    bbmBilin hℓ (c • u) v = c • bbmBilin hℓ u v := by
  rw [bbmBilin_def, bbmBilin_def]
  have h1 : ![(c • u).1, v.1] = Function.update ![u.1, v.1] 0 (c • u.1) := by
    funext i; fin_cases i <;> rfl
  have h2 : ![u.1, v.1] = Function.update ![u.1, v.1] 0 u.1 := by
    funext i; fin_cases i <;> rfl
  rw [h1, bbmMultilin_update_smul, ← h2]

theorem bbmBilin_smul_right {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : ℂ) (u v : HPerZero ℓ) :
    bbmBilin hℓ u (c • v) = c • bbmBilin hℓ u v := by
  rw [bbmBilin_comm hℓ u (c • v), bbmBilin_smul_left, bbmBilin_comm hℓ v u]

theorem norm_bbmBilin_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u v : HPerZero ℓ) :
    ‖bbmBilin hℓ u v‖ ≤ kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ) * ‖u‖ * ‖v‖ := by
  rw [bbmBilin_def]
  refine (norm_bbmMultilin_le 2 le_rfl (kimKwakExp_two_le hℓ) ![u.1, v.1]).trans_eq ?_
  rw [Fin.prod_univ_two, mul_assoc]; rfl

theorem bbmNonlin_two_eq {ℓ : ℝ} (hℓ : ((2 : ℕ) - 2 : ℝ) / (2 * (2 : ℕ)) ≤ ℓ) (u : HPerZero ℓ) :
    bbmNonlin 2 le_rfl hℓ u = ((2 : ℂ)⁻¹) • bbmMultilin 2 le_rfl hℓ (fun _ ↦ u.1) := by
  simp [bbmNonlin_def]

theorem bbmNonlin_two_eq_half_bbmBilin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : HPerZero ℓ) :
    bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) u = ((2 : ℂ)⁻¹) • bbmBilin hℓ u u := by
  rw [bbmNonlin_two_eq, bbmBilin_def]
  congr 2; funext i; fin_cases i <;> rfl

/-- For $\ell \ge 1$ and $u \in H^\ell_{\mathrm{per}}$, $u u_x \in H^{\ell-1}_{\mathrm{per}}$
has zero mean because $2 u u_x = \partial_x(u^2)$. -/
theorem hPerMulRight_self_deriv_hasZeroMean {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u : HPer ℓ) :
    (hPerMulRight (by linarith) (by linarith : (0 : ℝ) ≤ ℓ - 1) (by linarith)
      u (PeriodicSobolev.deriv u)).HasZeroMean := by
  rw [PeriodicSobolev.hasZeroMean_iff]
  have hleib := congrArg (fun f : HPer (ℓ - 1) ↦ f.coeff 0) (deriv_hPerMul hℓ u u)
  simp only [PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale, Int.cast_zero, mul_zero,
    Complex.ofReal_zero, zero_mul, PeriodicSobolev.coeff_add, Pi.add_apply] at hleib
  have h2 : (2 : ℂ) * (hPerMulRight (by linarith) (by linarith : (0 : ℝ) ≤ ℓ - 1)
      (by linarith) u (PeriodicSobolev.deriv u)).coeff 0 = 0 := by linear_combination -hleib
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For $p = 2$ and $\ell \ge 1$, `bbmNonlin` equals $(I - \Delta)^{-1}(u u_x)$ via the Leibniz
product rule $\frac{1}{2}\partial_x(u^2) = u u_x$. -/
theorem bbmNonlin_two_eq_invHelmholtzSubTwo {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u : HPerZero ℓ) :
    bbmNonlin 2 le_rfl (kimKwakExp_two_le (by linarith)) u =
      invHelmholtzSubTwo ℓ
        ⟨PeriodicSobolev.inclusion (by linarith : ℓ - 2 ≤ ℓ - 1)
          (hPerMulRight (by linarith) (by linarith : (0 : ℝ) ≤ ℓ - 1) (by linarith)
            u.1 (PeriodicSobolev.deriv u.1)),
          (mem_hPerZeroSubmodule_iff _).2 (by
            rw [PeriodicSobolev.coeff_inclusion]
            exact (PeriodicSobolev.hasZeroMean_iff _).1
              (hPerMulRight_self_deriv_hasZeroMean hℓ u.1))⟩ := by
  have hℓ_half : (1 / 2 : ℝ) < ℓ := by linarith
  have hfin_eq : hPerFinProd hℓ_half (fun _ : Fin 2 ↦ u.1) = hPerMul hℓ_half u.1 u.1 := by
    refine PeriodicSobolev.ext (funext fun k ↦ ?_)
    have hae : (hPerToL2 (by linarith)
          (hPerFinProd hℓ_half (fun _ : Fin 2 ↦ u.1)) : UnitAddCircle → ℂ)
        =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (hPerToL2 (by linarith) (hPerMul hℓ_half u.1 u.1) : UnitAddCircle → ℂ) := by
      filter_upwards [hPerToL2_hPerFinProd_ae hℓ_half (fun _ : Fin 2 ↦ u.1),
        hPerToL2_hPerMul_ae hℓ_half u.1 u.1] with x hfp hm
      rw [hfp, hm, Fin.prod_univ_two]
    simpa only [fourierCoeff_hPerToL2] using congr_fun (fourierCoeff_congr_ae hae) k
  rw [bbmNonlin_two_eq, bbmMultilin_eq_invHelmholtzDeriv_hPerFinProd 2 le_rfl _ hℓ_half, hfin_eq]
  refine HPerZero.ext fun k ↦ ?_
  rw [Submodule.coe_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, coeff_invHelmholtzDerivToZero,
    coeff_invHelmholtzSubTwo, PeriodicSobolev.coeff_inclusion]
  have hleib := congrArg (fun f : HPer (ℓ - 1) ↦ f.coeff k) (deriv_hPerMul hℓ u.1 u.1)
  simp only [PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale, PeriodicSobolev.coeff_add,
    Pi.add_apply] at hleib
  have hhalf : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
      (hPerMul hℓ_half u.1 u.1).coeff k =
      2 * (hPerMulRight hℓ_half (by linarith) (by linarith) u.1
        (PeriodicSobolev.deriv u.1)).coeff k := by linear_combination hleib
  calc (2 : ℂ)⁻¹ *
        ((Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          (hPerMul hℓ_half u.1 u.1).coeff k)
      = (besselWeight k : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
            (hPerMul hℓ_half u.1 u.1).coeff k)) := by ring
    _ = (besselWeight k : ℂ)⁻¹ * ((2 : ℂ)⁻¹ *
          (2 * (hPerMulRight hℓ_half (by linarith) (by linarith) u.1
            (PeriodicSobolev.deriv u.1)).coeff k)) := by rw [hhalf]
    _ = _ := by ring

/-- Exact quadratic expansion
$\frac{1}{2}(I - \Delta)^{-1}\partial_x((v + w)^2) =
\frac{1}{2}(I - \Delta)^{-1}\partial_x(v^2) + (I - \Delta)^{-1}\partial_x(vw) +
\frac{1}{2}(I - \Delta)^{-1}\partial_x(w^2)$. -/
theorem bbmNonlin_two_add {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (v w : HPerZero ℓ) :
    bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) (v + w) =
      bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) v +
        bbmBilin hℓ v w +
        bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) w := by
  rw [bbmNonlin_two_eq_half_bbmBilin hℓ (v + w), bbmNonlin_two_eq_half_bbmBilin hℓ v,
    bbmNonlin_two_eq_half_bbmBilin hℓ w, bbmBilin_add_left, bbmBilin_add_right,
    bbmBilin_add_right, bbmBilin_comm hℓ w v, smul_add, smul_add, smul_add]
  have hmid : ((2 : ℂ)⁻¹) • bbmBilin hℓ v w + ((2 : ℂ)⁻¹) • bbmBilin hℓ v w =
      bbmBilin hℓ v w := by
    rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  rw [add_assoc (((2 : ℂ)⁻¹) • bbmBilin hℓ v v),
    ← add_assoc (((2 : ℂ)⁻¹) • bbmBilin hℓ v w) (((2 : ℂ)⁻¹) • bbmBilin hℓ v w),
    hmid, ← add_assoc]

/-- Exact telescoping difference identity for `bbmNonlin` for all $p \ge 2$ and
$\ell \ge (p - 2)/(2p)$. -/
theorem bbmNonlin_sub_eq_sum (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (u v : HPerZero ℓ) :
    bbmNonlin p hp hℓ u - bbmNonlin p hp hℓ v =
      ((p : ℂ)⁻¹) • ∑ j : Fin p, bbmMultilin p hp hℓ
        (fun i ↦ if i.1 < j.1 then u.1 else if i.1 = j.1 then (u - v).1 else v.1) := by
  rw [bbmNonlin_def, bbmNonlin_def, ← smul_sub, bbmMultilin_sub_eq_sum]; rfl

theorem bbmNonlin_isReal (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) {u : HPerZero ℓ} (hu : u.IsReal) :
    (bbmNonlin p hp hℓ u).IsReal := by
  rw [bbmNonlin_def]
  have hm := bbmMultilin_isReal p hp hℓ (fs := fun _ ↦ u.1) (fun _ ↦ isRealValued_of_isReal hu)
  have hsmul : ((p : ℂ)⁻¹) • bbmMultilin p hp hℓ (fun _ ↦ u.1) =
      ((p : ℝ)⁻¹ : ℝ) • bbmMultilin p hp hℓ (fun _ ↦ u.1) := by
    refine HPerZero.ext fun k ↦ ?_
    change ((p : ℂ)⁻¹) * _ = (((p : ℝ)⁻¹ : ℝ) : ℂ) * _; simp
  rw [hsmul]
  exact hm.smul_real ((p : ℝ)⁻¹)

theorem norm_bbmNonlin_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (u : HPerZero ℓ) :
    ‖bbmNonlin p hp hℓ u‖ ≤ (kimKwakConst p hp hℓ / (p : ℝ)) * ‖u‖ ^ p := by
  rw [bbmNonlin_def, norm_smul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖bbmMultilin p hp hℓ (fun _ ↦ u.1)‖
      ≤ (p : ℝ)⁻¹ * (kimKwakConst p hp hℓ * ∏ _j : Fin p, ‖u.1‖) :=
        mul_le_mul_of_nonneg_left (norm_bbmMultilin_le p hp hℓ _) (by positivity)
    _ = (kimKwakConst p hp hℓ / (p : ℝ)) * ‖u‖ ^ p := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, HPerZero.norm_eq]; ring

theorem norm_bbmNonlin_sub_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (u v : HPerZero ℓ) :
    ‖bbmNonlin p hp hℓ u - bbmNonlin p hp hℓ v‖ ≤
      kimKwakConst p hp hℓ * max ‖u‖ ‖v‖ ^ (p - 1) * ‖u - v‖ := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [bbmNonlin_def, bbmNonlin_def, ← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (bbmMultilin_sub_le p hp hℓ (fun _ ↦ u.1) (fun _ ↦ v.1))
    (by positivity)).trans_eq ?_
  have hterm (j : Fin p) :
      ‖u.1 - v.1‖ * ∏ _i ∈ Finset.univ.erase j, max ‖u.1‖ ‖v.1‖ =
        ‖u - v‖ * max ‖u‖ ‖v‖ ^ (p - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]; rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem continuous_bbmNonlin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) :
    Continuous (bbmNonlin p hp hℓ) :=
  ((continuous_bbmMultilin p hp hℓ).comp
    (continuous_pi fun _ ↦ continuous_subtype_val)).const_smul ((p : ℂ)⁻¹)

theorem continuousOn_bbmNonlin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) {a b : ℝ} {u : ℝ → HPerZero ℓ}
    (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (fun t ↦ bbmNonlin p hp hℓ (u t)) (Set.Icc a b) :=
  (continuous_bbmNonlin p hp hℓ).comp_continuousOn hu

end NonlinearityAndBilin

/-! ### Section 5: Space-time multilinear, bilinear, and $Y$-norm product estimates -/

section SpaceTimeEstimates

private theorem yNorm_coe_hPerZero {ℓ : ℝ} (τ T : ℝ) (u : ℝ → HPerZero ℓ) :
    yNorm τ T (fun r ↦ (u r).1) = yNorm τ T u := by
  simp only [yNorm_def, supNormIcc_def, l2NormIcc_def, HPerZero.norm_eq]

private theorem integral_fin_prod_sq_le_yNorm {E : Type*} [NormedAddCommGroup E]
    {p : ℕ} (hp : 1 ≤ p) {s t : ℝ} {fs : Fin p → ℝ → E}
    (hfs : ∀ j : Fin p, ContinuousOn (fs j) (Set.Icc s (s + t))) :
    ∫ r in Set.Icc s (s + t), (∏ j : Fin p, ‖fs j r‖) ^ 2 ≤
      ∏ j : Fin p, yNorm s t (fs j) ^ 2 := by
  let j₀ : Fin p := ⟨0, by omega⟩
  have hcont_prod : ContinuousOn (fun r ↦ (∏ j : Fin p, ‖fs j r‖) ^ 2) (Set.Icc s (s + t)) :=
    (continuousOn_finsetProd Finset.univ fun j _ ↦ (hfs j).norm).pow 2
  set P : ℝ := ∏ j ∈ Finset.univ.erase j₀, supNormIcc s t (fs j) ^ 2
  have hpt (r : ℝ) (hr : r ∈ Set.Icc s (s + t)) :
      (∏ j : Fin p, ‖fs j r‖) ^ 2 ≤ P * ‖fs j₀ r‖ ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖fs j r‖ ^ 2)
      (Finset.mem_univ j₀), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_supNormIcc (hfs j) hr) 2) (sq_nonneg _)
  have hmono : ∫ r in Set.Icc s (s + t), (∏ j : Fin p, ‖fs j r‖) ^ 2 ≤
      P * l2NormIcc s t (fs j₀) ^ 2 := by
    have hcont_rhs : ContinuousOn (fun r ↦ P * ‖fs j₀ r‖ ^ 2) (Set.Icc s (s + t)) :=
      ((hfs j₀).norm.pow 2).const_mul P
    have h1 : ∫ r in Set.Icc s (s + t), (∏ j : Fin p, ‖fs j r‖) ^ 2 ≤
        ∫ r in Set.Icc s (s + t), P * ‖fs j₀ r‖ ^ 2 :=
      setIntegral_mono_on hcont_prod.integrableOn_Icc hcont_rhs.integrableOn_Icc
        measurableSet_Icc hpt
    rwa [integral_const_mul, ← l2NormIcc_sq s t (fs j₀)] at h1
  have hP_le : P ≤ ∏ j ∈ Finset.univ.erase j₀, yNorm s t (fs j) ^ 2 :=
    Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦
      pow_le_pow_left₀ (supNormIcc_nonneg _ _ _) (supNormIcc_le_yNorm _ _ _) 2
  have hl2_le : l2NormIcc s t (fs j₀) ^ 2 ≤ yNorm s t (fs j₀) ^ 2 :=
    pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _) (l2NormIcc_le_yNorm _ _ _) 2
  calc ∫ r in Set.Icc s (s + t), (∏ j : Fin p, ‖fs j r‖) ^ 2
      ≤ P * l2NormIcc s t (fs j₀) ^ 2 := hmono
    _ ≤ (∏ j ∈ Finset.univ.erase j₀, yNorm s t (fs j) ^ 2) * yNorm s t (fs j₀) ^ 2 :=
        mul_le_mul hP_le hl2_le (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∏ j : Fin p, yNorm s t (fs j) ^ 2 := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ yNorm s t (fs j) ^ 2)
          (Finset.mem_univ j₀)]

private theorem yNorm_of_pointwise_fin_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℕ} (hp : 1 ≤ p) {τ T C : ℝ} (hC : 0 ≤ C) {fs : Fin p → ℝ → E} {g : ℝ → F}
    (hfs : ∀ j : Fin p, ContinuousOn (fs j) (Set.Icc τ (τ + T)))
    (hg : ContinuousOn g (Set.Icc τ (τ + T)))
    (hbd : ∀ r ∈ Set.Icc τ (τ + T), ‖g r‖ ≤ C * ∏ j : Fin p, ‖fs j r‖) :
    yNorm τ T g ≤ 2 * C * ∏ j : Fin p, yNorm τ T (fs j) := by
  have hprod_y_nn : 0 ≤ ∏ j : Fin p, yNorm τ T (fs j) :=
    Finset.prod_nonneg fun _ _ ↦ yNorm_nonneg _ _ _
  have hsup : supNormIcc τ T g ≤ C * ∏ j : Fin p, yNorm τ T (fs j) :=
    supNormIcc_le (mul_nonneg hC hprod_y_nn) fun r hr ↦ (hbd r hr).trans <|
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ norm_le_yNorm (hfs j) hr) hC
  have hl2 : l2NormIcc τ T g ≤ C * ∏ j : Fin p, yNorm τ T (fs j) := by
    rcases lt_or_ge T 0 with hT | hT
    · rw [l2NormIcc_of_neg hT]; exact mul_nonneg hC hprod_y_nn
    · refine (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _) (mul_nonneg hC hprod_y_nn)
        two_ne_zero).1 ?_
      rw [l2NormIcc_sq, mul_pow, ← Finset.prod_pow]
      have hcont_lhs : ContinuousOn (fun r ↦ ‖g r‖ ^ 2) (Set.Icc τ (τ + T)) :=
        (hg.norm).pow 2
      have hcont_rhs : ContinuousOn (fun r ↦ C ^ 2 * (∏ j : Fin p, ‖fs j r‖) ^ 2)
          (Set.Icc τ (τ + T)) :=
        ((continuousOn_finsetProd Finset.univ fun j _ ↦ (hfs j).norm).pow 2).const_mul (C ^ 2)
      have hmono : ∫ r in Set.Icc τ (τ + T), ‖g r‖ ^ 2 ≤
          ∫ r in Set.Icc τ (τ + T), C ^ 2 * (∏ j : Fin p, ‖fs j r‖) ^ 2 :=
        setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
          measurableSet_Icc fun r hr ↦ by
            have hp2 := pow_le_pow_left₀ (norm_nonneg _) (hbd r hr) 2
            rwa [mul_pow] at hp2
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (integral_fin_prod_sq_le_yNorm hp hfs)
        (sq_nonneg C))
  rw [yNorm_def]; linarith

private theorem yNorm_of_pointwise_mul {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup F]
    {τ T C : ℝ} (hC : 0 ≤ C) {u : ℝ → E₁} {v : ℝ → E₂} {g : ℝ → F}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T)))
    (hg : ContinuousOn g (Set.Icc τ (τ + T)))
    (hbd : ∀ r ∈ Set.Icc τ (τ + T), ‖g r‖ ≤ C * ‖u r‖ * ‖v r‖) :
    yNorm τ T g ≤ 2 * C * yNorm τ T u * yNorm τ T v := by
  have hCu_nn : 0 ≤ C * yNorm τ T u := mul_nonneg hC (yNorm_nonneg _ _ _)
  have hy_nn : 0 ≤ C * yNorm τ T u * yNorm τ T v := mul_nonneg hCu_nn (yNorm_nonneg _ _ _)
  have hsup : supNormIcc τ T g ≤ C * yNorm τ T u * yNorm τ T v :=
    supNormIcc_le hy_nn fun r hr ↦ (hbd r hr).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_yNorm hu hr) hC)
        (norm_le_yNorm hv hr) (norm_nonneg _) hCu_nn
  have hl2 : l2NormIcc τ T g ≤ C * yNorm τ T u * yNorm τ T v := by
    rcases lt_or_ge T 0 with hT | hT
    · rw [l2NormIcc_of_neg hT]; exact hy_nn
    · refine (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _) hy_nn two_ne_zero).1 ?_
      rw [l2NormIcc_sq]
      set K : ℝ := C ^ 2 * supNormIcc τ T v ^ 2
      have hcont_lhs : ContinuousOn (fun r ↦ ‖g r‖ ^ 2) (Set.Icc τ (τ + T)) := (hg.norm).pow 2
      have hcont_rhs : ContinuousOn (fun r ↦ K * ‖u r‖ ^ 2) (Set.Icc τ (τ + T)) :=
        ((hu.norm).pow 2).const_mul K
      have hmono : ∫ r in Set.Icc τ (τ + T), ‖g r‖ ^ 2 ≤ K * l2NormIcc τ T u ^ 2 := by
        have h1 : ∫ r in Set.Icc τ (τ + T), ‖g r‖ ^ 2 ≤
            ∫ r in Set.Icc τ (τ + T), K * ‖u r‖ ^ 2 :=
          setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
            measurableSet_Icc fun r hr ↦ by
              have ha : ‖g r‖ ^ 2 ≤ C ^ 2 * ‖u r‖ ^ 2 * ‖v r‖ ^ 2 := by
                have hp2 := pow_le_pow_left₀ (norm_nonneg _) (hbd r hr) 2
                rwa [mul_pow, mul_pow] at hp2
              have hb : ‖v r‖ ^ 2 ≤ supNormIcc τ T v ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_le_supNormIcc hv hr) 2
              refine ha.trans ?_
              rw [mul_right_comm]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hb (sq_nonneg C)) (sq_nonneg _)
        rwa [integral_const_mul, ← l2NormIcc_sq τ T u] at h1
      have hlu : l2NormIcc τ T u ^ 2 ≤ yNorm τ T u ^ 2 :=
        pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _) (l2NormIcc_le_yNorm _ _ _) 2
      have hsv : supNormIcc τ T v ^ 2 ≤ yNorm τ T v ^ 2 :=
        pow_le_pow_left₀ (supNormIcc_nonneg _ _ _) (supNormIcc_le_yNorm _ _ _) 2
      calc ∫ r in Set.Icc τ (τ + T), ‖g r‖ ^ 2
          ≤ C ^ 2 * supNormIcc τ T v ^ 2 * l2NormIcc τ T u ^ 2 := hmono
        _ ≤ C ^ 2 * yNorm τ T v ^ 2 * yNorm τ T u ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsv (sq_nonneg C)) hlu
              (sq_nonneg _) (mul_nonneg (sq_nonneg C) (sq_nonneg _))
        _ = (C * yNorm τ T u * yNorm τ T v) ^ 2 := by ring
  rw [yNorm_def]; linarith

private theorem yNorm_finset_sum_le {ι E : Type*} [NormedAddCommGroup E]
    (τ T : ℝ) (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc τ (τ + T))) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, f i r) (Set.Icc τ (τ + T)) ∧
      yNorm τ T (fun r ↦ ∑ i ∈ s, f i r) ≤ ∑ i ∈ s, yNorm τ T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuousOn_const, ?_⟩
    simp only [Finset.sum_empty]
    change yNorm τ T (0 : ℝ → E) ≤ 0
    rw [yNorm_zero]
  | @insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    obtain ⟨hft, hle⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hft, (yNorm_add_le hfa hft).trans (add_le_add le_rfl hle)⟩

/-- Space-time multilinear estimate in `HPerZero ℓ'`: for $p \ge 2$ and
$(p - 2)/(2p) \le \ell' \le \ell$, there exists $C > 0$ independent of $s, t$ controlling the
time-$L^2$ integral by $\prod \|f_j\|_{Y^\ell_{s,t}}^2$. -/
theorem lemma_multi2_spacetime (p : ℕ) (hp : 2 ≤ p) {ℓ' ℓ : ℝ}
    (hℓ' : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) :
    ∃ C > 0, ∀ (s t : ℝ), 0 ≤ t → ∀ (fs : Fin p → ℝ → HPer ℓ),
      (∀ j : Fin p, ContinuousOn (fs j) (Set.Icc s (s + t))) →
      ∫ r in s..(s + t),
          ‖bbmMultilin p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r))‖ ^ 2 ≤
        C * ∏ j : Fin p, yNorm s t (fs j) ^ 2 := by
  let C := kimKwakConst p hp hℓ' ^ 2
  refine ⟨C, sq_pos_of_pos (kimKwakConst_pos p hp hℓ'), fun s t ht fs hfs ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hcont_inc (j : Fin p) :
      ContinuousOn (fun r ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r)) (Set.Icc s (s + t)) :=
    (PeriodicSobolev.inclusion hℓ'ℓ).continuous.comp_continuousOn (hfs j)
  have hcont_lhs : ContinuousOn (fun r ↦
      ‖bbmMultilin p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r))‖ ^ 2)
      (Set.Icc s (s + t)) :=
    ((continuousOn_bbmMultilin p hp hℓ' hcont_inc).norm).pow 2
  have hcont_rhs : ContinuousOn (fun r ↦ C * (∏ j : Fin p, ‖fs j r‖) ^ 2)
      (Set.Icc s (s + t)) :=
    ((continuousOn_finsetProd Finset.univ fun j _ ↦ (hfs j).norm).pow 2).const_mul C
  have hmono : ∫ r in Set.Icc s (s + t),
        ‖bbmMultilin p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r))‖ ^ 2 ≤
      ∫ r in Set.Icc s (s + t), C * (∏ j : Fin p, ‖fs j r‖) ^ 2 :=
    setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
      measurableSet_Icc fun r _ ↦ by
        have h1 : ‖bbmMultilin p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r))‖ ≤
            kimKwakConst p hp hℓ' * ∏ j : Fin p, ‖fs j r‖ :=
          (norm_bbmMultilin_le p hp hℓ' _).trans <|
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
                PeriodicSobolev.norm_inclusion_le hℓ'ℓ (fs j r))
              (kimKwakConst_pos p hp hℓ').le
        have hp2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [mul_pow] at hp2
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (integral_fin_prod_sq_le_yNorm (by omega) hfs) (sq_nonneg _))

/-- Equivalent $\partial_x(\prod f_j)$ form in $H^{\ell' - 2}_{\mathrm{per},0}$ of the
space-time multilinear estimate. -/
theorem lemma_multi2_spacetime_deriv (p : ℕ) (hp : 2 ≤ p) {ℓ' ℓ : ℝ}
    (hℓ' : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ') (hℓ'ℓ : ℓ' ≤ ℓ) :
    ∃ C > 0, ∀ (s t : ℝ), 0 ≤ t → ∀ (fs : Fin p → ℝ → HPer ℓ),
      (∀ j : Fin p, ContinuousOn (fs j) (Set.Icc s (s + t))) →
      ∫ r in s..(s + t),
          ‖bbmDerivProd p hp hℓ' (fun j ↦ PeriodicSobolev.inclusion hℓ'ℓ (fs j r))‖ ^ 2 ≤
        C * ∏ j : Fin p, yNorm s t (fs j) ^ 2 := by
  obtain ⟨C, hCpos, hbd⟩ := lemma_multi2_spacetime p hp hℓ' hℓ'ℓ
  exact ⟨C, hCpos, fun s t ht fs hfs ↦ by
    simpa only [norm_bbmMultilin_eq_norm_bbmDerivProd] using hbd s t ht fs hfs⟩

/-- Space-time bilinear derivative estimate for $\ell \ge 1$ and $0 \le \ell' \le \ell - 1$,
with constant independent of $s, t, T$. -/
theorem lemma2_1_bilinear {ℓ ℓ' : ℝ} (hℓ : 1 ≤ ℓ) (hℓ'0 : 0 ≤ ℓ') (hℓ' : ℓ' ≤ ℓ - 1) :
    ∃ C > 0, ∀ (T s t : ℝ), 0 ≤ T → s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 (T - s) →
      ∀ (v w : ℝ → HPer ℓ),
        ContinuousOn v (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
        ∫ r in s..(s + t),
            ‖PeriodicSobolev.inclusion hℓ'
              (PeriodicSobolev.deriv (hPerMul (by linarith) (v r) (w r)))‖ ^ 2 ≤
          C * yNorm s t v ^ 2 * yNorm s t w ^ 2 := by
  have hℓ_half : (1 / 2 : ℝ) < ℓ := by linarith
  have hℓ'ℓ : ℓ' ≤ ℓ := by linarith
  let M := hPerMulRight hℓ_half hℓ'0 hℓ'ℓ
  let C₀ : ℝ := 2 * (‖M‖ + 1)
  refine ⟨C₀ ^ 2, by dsimp only [C₀]; positivity, fun T s t _hT hs ht v w hv hw ↦ ?_⟩
  have hsub : Set.Icc s (s + t) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hs.1 (by linarith [ht.2])
  have hvs := hv.mono hsub; have hws := hw.mono hsub
  rw [intervalIntegral.integral_of_le (by linarith [ht.1]), ← integral_Icc_eq_integral_Ioc]
  have hleib_inc (u₁ u₂ : HPer ℓ) :
      PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (hPerMul hℓ_half u₁ u₂)) =
        M u₁ (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv u₂)) +
          M u₂ (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv u₁)) := by
    rw [deriv_hPerMul hℓ u₁ u₂, map_add]
    refine congrArg₂ (· + ·)
      (PeriodicSobolev.ext (funext fun k ↦ by
        simp [M, coeff_hPerMulRight]))
      (PeriodicSobolev.ext (funext fun k ↦ by
        simp [M, coeff_hPerMulRight]))
  have hderiv_le (u : HPer ℓ) :
      ‖PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv u)‖ ≤ ‖u‖ := by
    refine (PeriodicSobolev.norm_inclusion_le hℓ' _).trans ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg u) two_ne_zero).1 ?_
    have hsp := hPer_norm_sq_split u
    linarith [sq_nonneg ‖PeriodicSobolev.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖]
  have hpt (r : ℝ) :
      ‖PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ≤
        C₀ * ‖v r‖ * ‖w r‖ := by
    rw [hleib_inc (v r) (w r)]
    have h1 : ‖M (v r) (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (w r)))‖ ≤
        ‖M‖ * ‖v r‖ * ‖w r‖ :=
      (M.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hderiv_le (w r)) (by positivity))
    have h2 : ‖M (w r) (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (v r)))‖ ≤
        ‖M‖ * ‖w r‖ * ‖v r‖ :=
      (M.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hderiv_le (v r)) (by positivity))
    have htri := norm_add_le
      (M (v r) (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (w r))))
      (M (w r) (PeriodicSobolev.inclusion hℓ' (PeriodicSobolev.deriv (v r))))
    dsimp only [C₀]
    nlinarith [mul_nonneg (norm_nonneg (v r)) (norm_nonneg (w r))]
  have hcont_mul : ContinuousOn (fun r ↦ hPerMul hℓ_half (v r) (w r)) (Set.Icc s (s + t)) :=
    (hPerMul hℓ_half).continuous₂.comp_continuousOn (hvs.prodMk hws)
  have hcont_lhs : ContinuousOn (fun r ↦
      ‖PeriodicSobolev.inclusion hℓ'
        (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ^ 2) (Set.Icc s (s + t)) :=
    ((((PeriodicSobolev.inclusion hℓ').continuous.comp
      (PeriodicSobolev.deriv (L := bbmScale) (s := ℓ)).continuous).comp_continuousOn
      hcont_mul).norm).pow 2
  set K : ℝ := C₀ ^ 2 * supNormIcc s t w ^ 2
  have hcont_rhs : ContinuousOn (fun r ↦ K * ‖v r‖ ^ 2) (Set.Icc s (s + t)) :=
    ((hvs.norm).pow 2).const_mul K
  have hmono : ∫ r in Set.Icc s (s + t),
        ‖PeriodicSobolev.inclusion hℓ'
          (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ^ 2 ≤
      K * l2NormIcc s t v ^ 2 := by
    have h1 : ∫ r in Set.Icc s (s + t),
          ‖PeriodicSobolev.inclusion hℓ'
            (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ^ 2 ≤
        ∫ r in Set.Icc s (s + t), K * ‖v r‖ ^ 2 :=
      setIntegral_mono_on hcont_lhs.integrableOn_Icc hcont_rhs.integrableOn_Icc
        measurableSet_Icc fun r hr ↦ by
          have ha : ‖PeriodicSobolev.inclusion hℓ'
                (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ^ 2 ≤
              C₀ ^ 2 * ‖v r‖ ^ 2 * ‖w r‖ ^ 2 := by
            have hp2 := pow_le_pow_left₀ (norm_nonneg _) (hpt r) 2
            rwa [mul_pow, mul_pow] at hp2
          have hc : ‖w r‖ ^ 2 ≤ supNormIcc s t w ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_supNormIcc hws hr) 2
          refine ha.trans ?_
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc (sq_nonneg C₀)) (sq_nonneg _)
    rwa [integral_const_mul, ← l2NormIcc_sq s t v] at h1
  have hlv : l2NormIcc s t v ^ 2 ≤ yNorm s t v ^ 2 :=
    pow_le_pow_left₀ (l2NormIcc_nonneg _ _ _) (l2NormIcc_le_yNorm _ _ _) 2
  have hsw : supNormIcc s t w ^ 2 ≤ yNorm s t w ^ 2 :=
    pow_le_pow_left₀ (supNormIcc_nonneg _ _ _) (supNormIcc_le_yNorm _ _ _) 2
  calc ∫ r in Set.Icc s (s + t),
        ‖PeriodicSobolev.inclusion hℓ'
          (PeriodicSobolev.deriv (hPerMul hℓ_half (v r) (w r)))‖ ^ 2
      ≤ C₀ ^ 2 * supNormIcc s t w ^ 2 * l2NormIcc s t v ^ 2 := hmono
    _ ≤ C₀ ^ 2 * yNorm s t w ^ 2 * yNorm s t v ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsw (sq_nonneg _)) hlv
          (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = C₀ ^ 2 * yNorm s t v ^ 2 * yNorm s t w ^ 2 := by ring

/-- Space-time $Y$-norm estimate for `bbmMultilin` across all $p \ge 2$ and
$\ell \ge (p - 2)/(2p)$. -/
theorem yNorm_bbmMultilin_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (τ T : ℝ) {fs : Fin p → ℝ → HPer ℓ}
    (hfs : ∀ j : Fin p, ContinuousOn (fs j) (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ bbmMultilin p hp hℓ (fun j ↦ fs j r)) ≤
      2 * kimKwakConst p hp hℓ * ∏ j : Fin p, yNorm τ T (fs j) :=
  yNorm_of_pointwise_fin_prod (by omega) (kimKwakConst_pos p hp hℓ).le hfs
    (continuousOn_bbmMultilin p hp hℓ hfs) fun r _ ↦ norm_bbmMultilin_le p hp hℓ _

/-- Space-time $Y$-norm estimate for `bbmBilin` for all $\ell \ge 0$. -/
theorem yNorm_bbmBilin_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (τ T : ℝ) {u v : ℝ → HPerZero ℓ}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ bbmBilin hℓ (u r) (v r)) ≤
      2 * kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ) * yNorm τ T u * yNorm τ T v := by
  have hcont : ContinuousOn (fun r ↦ bbmBilin hℓ (u r) (v r)) (Set.Icc τ (τ + T)) := by
    have hfs : ∀ j : Fin 2, ContinuousOn (fun r ↦ (![(u r).1, (v r).1] : Fin 2 → HPer ℓ) j)
        (Set.Icc τ (τ + T)) := fun j ↦ by
      fin_cases j
      · exact continuous_subtype_val.comp_continuousOn hu
      · exact continuous_subtype_val.comp_continuousOn hv
    simpa only [bbmBilin_def] using continuousOn_bbmMultilin 2 le_rfl (kimKwakExp_two_le hℓ) hfs
  exact yNorm_of_pointwise_mul (kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)).le hu hv hcont
    fun r _ ↦ norm_bbmBilin_le hℓ (u r) (v r)

/-- Space-time $Y$-norm estimate for `bbmNonlin`. -/
theorem yNorm_bbmNonlin_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (τ T : ℝ) {u : ℝ → HPerZero ℓ}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ bbmNonlin p hp hℓ (u r)) ≤
      (2 * kimKwakConst p hp hℓ / (p : ℝ)) * yNorm τ T u ^ p := by
  have hC : 0 ≤ kimKwakConst p hp hℓ / (p : ℝ) :=
    div_nonneg (kimKwakConst_pos p hp hℓ).le (Nat.cast_nonneg p)
  have h := yNorm_of_pointwise_fin_prod (p := p) (by omega) hC (fs := fun _ r ↦ u r)
    (fun _ ↦ hu) (continuousOn_bbmNonlin p hp hℓ hu) fun r _ ↦ by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        norm_bbmNonlin_le p hp hℓ (u r)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc] using h

/-- Space-time $Y$-norm Lipschitz difference estimate for `bbmNonlin` for all $p \ge 2$ and
$\ell \ge (p - 2)/(2p)$. -/
theorem yNorm_bbmNonlin_sub_le (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (τ T : ℝ) {u v : ℝ → HPerZero ℓ}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ bbmNonlin p hp hℓ (u r) - bbmNonlin p hp hℓ (v r)) ≤
      2 * kimKwakConst p hp hℓ * max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) *
        yNorm τ T (fun r ↦ u r - v r) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let term : Fin p → ℝ → HPerZero ℓ := fun j r ↦
    bbmMultilin p hp hℓ
      (fun i ↦ if i.1 < j.1 then (u r).1 else if i.1 = j.1 then (u r - v r).1 else (v r).1)
  have heq : (fun r ↦ bbmNonlin p hp hℓ (u r) - bbmNonlin p hp hℓ (v r)) =
      fun r ↦ ((p : ℂ)⁻¹) • ∑ j : Fin p, term j r := by
    funext r; exact bbmNonlin_sub_eq_sum p hp hℓ (u r) (v r)
  have hcont_arg (j i : Fin p) :
      ContinuousOn (fun r ↦ if i.1 < j.1 then (u r).1 else
          if i.1 = j.1 then (u r - v r).1 else (v r).1) (Set.Icc τ (τ + T)) := by
    split_ifs
    · exact continuous_subtype_val.comp_continuousOn hu
    · exact continuous_subtype_val.comp_continuousOn (hu.sub hv)
    · exact continuous_subtype_val.comp_continuousOn hv
  have hterm_le (j : Fin p) :
      yNorm τ T (term j) ≤
        2 * kimKwakConst p hp hℓ * max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) *
          yNorm τ T (fun r ↦ u r - v r) := by
    refine (yNorm_bbmMultilin_le p hp hℓ τ T (hcont_arg j)).trans ?_
    rw [mul_assoc (2 * kimKwakConst p hp hℓ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [kimKwakConst_pos p hp hℓ])
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    have hdiag : yNorm τ T (fun r ↦ if j.1 < j.1 then (u r).1 else
        if j.1 = j.1 then (u r - v r).1 else (v r).1) = yNorm τ T (fun r ↦ u r - v r) := by
      simp only [lt_self_iff_false, ↓reduceIte]
      exact yNorm_coe_hPerZero τ T (fun r ↦ u r - v r)
    rw [hdiag]
    refine mul_le_mul_of_nonneg_right ?_ (yNorm_nonneg _ _ _)
    calc _ ≤ ∏ _i ∈ Finset.univ.erase j, max (yNorm τ T u) (yNorm τ T v) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ yNorm_nonneg _ _ _) fun i hi ↦ ?_
          have hne : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)
          split_ifs
          · rw [yNorm_coe_hPerZero]; exact le_max_left _ _
          · rw [yNorm_coe_hPerZero]; exact le_max_right _ _
      _ = max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin]
  rw [heq, yNorm_smul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * yNorm τ T (fun r ↦ ∑ j : Fin p, term j r)
      ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, yNorm τ T (term j) :=
        mul_le_mul_of_nonneg_left (yNorm_finset_sum_le τ T Finset.univ term
          fun j _ ↦ continuousOn_bbmMultilin p hp hℓ (hcont_arg j)).2 (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin p,
          (2 * kimKwakConst p hp hℓ * max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) *
            yNorm τ T (fun r ↦ u r - v r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
    _ = 2 * kimKwakConst p hp hℓ * max (yNorm τ T u) (yNorm τ T v) ^ (p - 1) *
          yNorm τ T (fun r ↦ u r - v r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Space-time $Y$-norm estimate for the Banach-algebra product `hPerMul` ($\ell > 1/2$). -/
theorem yNorm_hPerMul_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (τ T : ℝ) {u v : ℝ → HPer ℓ}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ hPerMul hℓ (u r) (v r)) ≤
      2 * hPerAlgebraConst hℓ * yNorm τ T u * yNorm τ T v := by
  have hcont : ContinuousOn (fun r ↦ hPerMul hℓ (u r) (v r)) (Set.Icc τ (τ + T)) :=
    (hPerMul hℓ).continuous₂.comp_continuousOn (hu.prodMk hv)
  exact yNorm_of_pointwise_mul (hPerAlgebraConst_pos hℓ).le hu hv hcont
    fun r _ ↦ norm_hPerMul_le hℓ (u r) (v r)

/-- Space-time $Y$-norm estimate for the asymmetric product `hPerMulRight`
($s > 1/2$, $0 \le t \le s$). -/
theorem yNorm_hPerMulRight_le {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (τ T : ℝ) {u : ℝ → HPer s} {v : ℝ → HPer t}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun r ↦ hPerMulRight hs ht0 hts (u r) (v r)) ≤
      2 * ‖hPerMulRight hs ht0 hts‖ * yNorm τ T u * yNorm τ T v := by
  have hcont : ContinuousOn (fun r ↦ hPerMulRight hs ht0 hts (u r) (v r)) (Set.Icc τ (τ + T)) :=
    (hPerMulRight hs ht0 hts).continuous₂.comp_continuousOn (hu.prodMk hv)
  exact yNorm_of_pointwise_mul (norm_nonneg (hPerMulRight hs ht0 hts)) hu hv hcont
    fun r _ ↦ (hPerMulRight hs ht0 hts).le_opNorm₂ (u r) (v r)

end SpaceTimeEstimates

end Papers.arxiv_2607_23431
