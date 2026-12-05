module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.FourierMomentsMap

/-!
# Angular Jacobian Rank for Two Regular $(k+1)$-Gons (`Lemma 5.1`)

Formalization of `Lemma 5.1` from `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski): at $(m^0, \theta^0)$ with $e^{i(k+1)\phi_0} \ne 1$, the kernel of
$D_\theta \mathcal{F}(m^0, \theta^0)$ is spanned by `rotVecFirst k` and `rotVecSecond k`
(nullity $2$), and $D_\theta \mathcal{F}(m^0, \theta^0)$ is surjective of rank $2k = 2n - 2$.

## Main declarations

* `Papers.arxiv_2610_04136.rotVecFirst`, `Papers.arxiv_2610_04136.rotVecSecond`,
  `Papers.arxiv_2610_04136.angularJacobian_ker_eq`,
  `Papers.arxiv_2610_04136.angularJacobian_surjective`,
  `Papers.arxiv_2610_04136.finrank_ker_angularJacobian_eq`,
  `Papers.arxiv_2610_04136.finrank_range_angularJacobian_eq`,
  `Papers.arxiv_2610_04136.rank_angularJacobian_eq`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{lem:angular-jacobian-rank}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1, Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset
open Papers.arxiv_2610_04136.Quadrature

/-! ### 1. Discrete Fourier inversion and angular Jacobian rank (`Lemma 5.1`) -/

section AngularJacobianRank

private def dftCoeff (n : ℕ) (u : Fin n → ℝ) (m : ℕ) : ℂ :=
  ∑ j : Fin n, (u j : ℂ) * (regularPolygon n j) ^ m

private lemma unit_mul_star_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz]; simp

private lemma star_dftCoeff_eq {n : ℕ} (u : Fin n → ℝ) {l : ℕ} (hl : l ≤ n) :
    star (dftCoeff n u l) = dftCoeff n u (n - l) := by
  dsimp only [dftCoeff]; rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (regularPolygon n j) ^ l * star ((regularPolygon n j) ^ l) = 1 :=
    unit_mul_star_eq_one (by rw [norm_pow, norm_regularPolygon, one_pow])
  have hpow_n : (regularPolygon n j) ^ (n - l) * (regularPolygon n j) ^ l = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hl, regularPolygon_pow_nat]
  have hstar_pow : star ((regularPolygon n j) ^ l) = (regularPolygon n j) ^ (n - l) := by
    rw [← one_mul (star _), ← hpow_n, mul_assoc, hmul, mul_one]
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_pow, mul_comm]

private lemma dft_inversion {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) (j₀ : Fin n) :
    ∑ m : Fin n, dftCoeff n u m.1 * star ((regularPolygon n j₀) ^ m.1) =
      (n : ℂ) * (u j₀ : ℂ) := by
  dsimp only [dftCoeff]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner (j : Fin n) :
      ∑ m : Fin n, (u j : ℂ) * (regularPolygon n j) ^ m.1 * star ((regularPolygon n j₀) ^ m.1) =
        if j = j₀ then (n : ℂ) * (u j₀ : ℂ) else 0 := by
    have hterm (m : Fin n) :
        (u j : ℂ) * (regularPolygon n j) ^ m.1 * star ((regularPolygon n j₀) ^ m.1) =
          (u j : ℂ) * (regularPolygon n j * star (regularPolygon n j₀)) ^ m.1 := by
      rw [mul_pow, star_pow]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    split_ifs with hjj
    · subst hjj; simp_rw [unit_mul_star_eq_one (norm_regularPolygon n j), one_pow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_comm]
    · have hstar_zpow : star (regularPolygon n j₀) = (regularPolygon n j₀) ^ (-1 : ℤ) := by
        rw [zpow_neg_one, eq_inv_of_mul_eq_one_right
          (unit_mul_star_eq_one (norm_regularPolygon n j₀))]
      have hgeom : ∑ m : Fin n, (regularPolygon n j * star (regularPolygon n j₀)) ^ m.1 = 0 := by
        have hrew (m : Fin n) : (regularPolygon n j * star (regularPolygon n j₀)) ^ m.1 =
            (regularPolygon n m) ^ ((j.1 : ℤ) - (j₀.1 : ℤ)) := by
          rw [hstar_zpow, zpow_neg_one, regularPolygon_def, regularPolygon_def,
            regularPolygon_def, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul,
            ← Complex.exp_int_mul]; congr 1; push_cast; ring
        simp_rw [hrew]; refine sum_regularPolygon_zpow_eq_zero hn fun hdvd ↦ ?_
        have hne_sub : (j.1 : ℤ) - (j₀.1 : ℤ) ≠ 0 := fun h0 ↦ hjj (Fin.ext (by omega))
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne_sub) (Int.ofNat_dvd_left.mp hdvd)
        have := j.2; have := j₀.2; omega
      rw [hgeom, mul_zero]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Infinitesimal rigid-rotation generator of the first regular $(k+1)$-gon. -/
@[expose] def rotVecFirst (k : ℕ) (i : Fin (2 * (k + 1))) : ℝ :=
  if i.1 < k + 1 then 1 else 0

/-- Infinitesimal rigid-rotation generator of the second regular $(k+1)$-gon. -/
@[expose] def rotVecSecond (k : ℕ) (i : Fin (2 * (k + 1))) : ℝ :=
  if k + 1 ≤ i.1 then 1 else 0

private lemma dftCoeff_add_exp_mul_eq_zero {k : ℕ} {φ₀ : ℝ} {w : Fin (2 * (k + 1)) → ℝ}
    (hw : fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀) w = 0)
    {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) :
    dftCoeff (k + 1) (fun j ↦ w ⟨j.1, by omega⟩) l +
      Complex.exp ((l : ℂ) * (φ₀ : ℂ) * Complex.I) *
        dftCoeff (k + 1) (fun j ↦ w ⟨k + 1 + j.1, by omega⟩) l = 0 := by
  let n : ℕ := k + 1
  let lFin : Fin k := ⟨l - 1, by omega⟩
  have hpair := congrFun hw lFin
  rw [fderiv_fourierMomentMap_snd_apply, show lFin.1 + 1 = l by dsimp only [lFin]; omega] at hpair
  simp only [equalMassVec_apply, one_mul, Pi.zero_apply, Prod.mk_eq_zero] at hpair
  have hcmplx : ∑ j : Fin (2 * (k + 1)), (w j : ℂ) *
      Complex.exp (((l : ℝ) * baseTwoNgonAngles k φ₀ j : ℝ) * Complex.I) = 0 := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.zero_re]
      have h3 : (l : ℝ) * ∑ j : Fin (2 * (k + 1)),
          w j * Real.cos ((l : ℝ) * baseTwoNgonAngles k φ₀ j) = 0 := by
        rw [Finset.mul_sum]; convert hpair.2 using 2 with j; ring
      exact (mul_eq_zero.mp h3).resolve_left (by positivity)
    · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.zero_im]
      have h3 : (-(l : ℝ)) * ∑ j : Fin (2 * (k + 1)),
          w j * Real.sin ((l : ℝ) * baseTwoNgonAngles k φ₀ j) = 0 := by
        rw [Finset.mul_sum]; convert hpair.1 using 2 with j; ring
      have hl_pos : (0 : ℝ) < l := by positivity
      exact (mul_eq_zero.mp h3).resolve_left (by linarith)
  let eSplit : Fin n ⊕ Fin n ≃ Fin (2 * (k + 1)) :=
    (finSumFinEquiv).trans (finCongr (by dsimp only [n]; omega))
  rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type] at hcmplx
  convert hcmplx using 1; congr 1
  · dsimp only [dftCoeff]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heL : eSplit (Sum.inl j) = ⟨j.1, by omega⟩ := by ext; simp [eSplit]
    rw [heL, baseTwoNgonAngles_apply_left k φ₀ j, regularPolygon_def, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  · dsimp only [dftCoeff]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heR : eSplit (Sum.inr j) = ⟨k + 1 + j.1, by omega⟩ := by
      ext
      simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
        finCongr_apply, Fin.val_cast, Fin.val_addNat, eSplit]
      omega
    rw [heR, baseTwoNgonAngles_apply_right k φ₀ j, regularPolygon_def, ← Complex.exp_nat_mul,
      ← mul_assoc, mul_comm (Complex.exp ((l : ℂ) * (φ₀ : ℂ) * Complex.I)) _, mul_assoc,
      ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma angularJacobian_ker_le {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1)
    {w : Fin (2 * (k + 1)) → ℝ}
    (hw : fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀) w = 0) :
    w ∈ (ℝ ∙ rotVecFirst k) ⊔ (ℝ ∙ rotVecSecond k) := by
  let n : ℕ := k + 1
  have hn : 1 ≤ n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : Fin n → ℝ := fun j ↦ w ⟨j.1, by omega⟩
  let v : Fin n → ℝ := fun j ↦ w ⟨n + j.1, by omega⟩
  have hdft_rel (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
      dftCoeff n u l + Complex.exp ((l : ℂ) * (φ₀ : ℂ) * Complex.I) * dftCoeff n v l = 0 :=
    dftCoeff_add_exp_mul_eq_zero hw hl1 hlk
  have hv_zero (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) : dftCoeff n v (n - l) = 0 := by
    have h1 := congrArg star (hdft_rel l hl1 hlk)
    rw [star_add, star_mul, star_zero, star_dftCoeff_eq u (by omega),
      star_dftCoeff_eq v (by omega)] at h1
    have hnorm : ‖Complex.exp ((l : ℂ) * (φ₀ : ℂ) * Complex.I)‖ = 1 := by
      rw [show (l : ℂ) * (φ₀ : ℂ) * Complex.I = (((l : ℝ) * φ₀ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    rw [eq_inv_of_mul_eq_one_right (unit_mul_star_eq_one hnorm), ← Complex.exp_neg] at h1
    have hdiff : (Complex.exp (((n - l : ℕ) : ℂ) * (φ₀ : ℂ) * Complex.I) -
          Complex.exp (-((l : ℂ) * (φ₀ : ℂ) * Complex.I))) * dftCoeff n v (n - l) = 0 := by
      linear_combination (hdft_rel (n - l) (by omega) (by omega)) - h1
    have hfac : Complex.exp (((n - l : ℕ) : ℂ) * (φ₀ : ℂ) * Complex.I) -
          Complex.exp (-((l : ℂ) * (φ₀ : ℂ) * Complex.I)) =
        Complex.exp (-((l : ℂ) * (φ₀ : ℂ) * Complex.I)) *
          (Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
      rw [Nat.cast_sub (by omega : l ≤ n)]; dsimp only [n]; push_cast; ring
    rw [hfac, mul_assoc, mul_eq_zero, mul_eq_zero] at hdiff
    rcases hdiff with h_exp_neg | h_exp_n | hv_nl
    · exact absurd h_exp_neg (Complex.exp_ne_zero _)
    · exact absurd (sub_eq_zero.mp h_exp_n) hexp
    · exact hv_nl
  have hv_zero' (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) : dftCoeff n v m = 0 := by
    rw [show m = n - (n - m) by omega]; exact hv_zero (n - m) (by omega) (by omega)
  have hu_zero' (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) : dftCoeff n u m = 0 := by
    have h := hdft_rel m hm1 hmk; rw [hv_zero' m hm1 hmk, mul_zero, add_zero] at h; exact h
  have hconst_of_dft (x : Fin n → ℝ) (hx : ∀ m, 1 ≤ m → m ≤ k → dftCoeff n x m = 0)
      (j₀ : Fin n) : x j₀ = x ⟨0, by omega⟩ := by
    have hinv (j : Fin n) : (n : ℂ) * (x j : ℂ) = dftCoeff n x 0 := by
      rw [← dft_inversion hn x j, Fin.sum_univ_succ,
        Finset.sum_eq_zero (s := Finset.univ) fun m _ ↦ by
          have := m.2; rw [hx m.succ.1 (Nat.succ_pos _) (by simp), zero_mul], add_zero]; simp
    exact Complex.ofReal_injective
      (mul_left_cancel₀ hn_ne ((hinv j₀).trans (hinv ⟨0, by omega⟩).symm))
  have hw_decomp :
      w = w ⟨0, by omega⟩ • rotVecFirst k + w ⟨k + 1, by omega⟩ • rotVecSecond k := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rotVecFirst, rotVecSecond]
    by_cases hi : i.1 < k + 1
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_one, mul_zero,
        add_zero]; exact hconst_of_dft u hu_zero' ⟨i.1, hi⟩
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), mul_zero, zero_add,
        mul_one]
      have hv_eq := hconst_of_dft v hv_zero' ⟨i.1 - n, by omega⟩; dsimp only [v, n] at hv_eq
      rw [show (⟨k + 1 + (i.1 - (k + 1)), _⟩ : Fin (2 * (k + 1))) = i from by
          ext; simp only; omega,
        show (⟨k + 1 + 0, _⟩ : Fin (2 * (k + 1))) = ⟨k + 1, by omega⟩ from by ext; simp]
        at hv_eq; exact hv_eq
  rw [hw_decomp]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨w ⟨0, by omega⟩, rfl⟩)
    (Submodule.mem_span_singleton.mpr ⟨w ⟨k + 1, by omega⟩, rfl⟩)

private lemma angularJacobian_ker_ge {k : ℕ} {φ₀ : ℝ} {w : Fin (2 * (k + 1)) → ℝ}
    (hw : w ∈ (ℝ ∙ rotVecFirst k) ⊔ (ℝ ∙ rotVecSecond k)) :
    fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀) w = 0 := by
  rw [Submodule.mem_sup] at hw; rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  rw [map_add, map_smul, map_smul]
  let eSplit : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (2 * (k + 1)) :=
    (finSumFinEquiv).trans (finCongr (by omega))
  have hpoly_sum (l : Fin k) :
      ∑ j : Fin (k + 1), (regularPolygon (k + 1) j) ^ ((l.1 + 1 : ℕ) : ℤ) = 0 :=
    sum_regularPolygon_zpow_eq_zero (n := k + 1) (by omega)
      (l := ((l.1 + 1 : ℕ) : ℤ)) fun hdvd ↦ by
        have hle := Int.le_of_dvd (by positivity) hdvd; omega
  have hsum1_cmplx (l : Fin k) : ∑ j : Fin (2 * (k + 1)), (rotVecFirst k j : ℂ) *
      Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I) = 0 := by
    have hright : ∑ j : Fin (k + 1), (rotVecFirst k (eSplit (Sum.inr j)) : ℂ) *
        Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ (eSplit (Sum.inr j)) : ℂ) *
          Complex.I) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [rotVecFirst, ite_eq_right_iff.mpr (by
          simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat,
            finCongr_apply, Fin.val_cast, Fin.val_addNat, Order.lt_add_one_iff, one_ne_zero,
            imp_false, not_le, eSplit]
          omega), Complex.ofReal_zero, zero_mul]
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type, hright, add_zero]
    have hpt (j : Fin (k + 1)) : (rotVecFirst k (eSplit (Sum.inl j)) : ℂ) *
        Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ (eSplit (Sum.inl j)) : ℂ) *
          Complex.I) = (regularPolygon (k + 1) j) ^ ((l.1 + 1 : ℕ) : ℤ) := by
      have hj_eq : eSplit (Sum.inl j) = ⟨j.1, by omega⟩ := by ext; simp [eSplit]
      rw [hj_eq, rotVecFirst, ite_eq_left_iff.mpr (by dsimp only; omega), Complex.ofReal_one,
        one_mul, baseTwoNgonAngles_apply_left k φ₀ j, regularPolygon_def, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    simp_rw [hpt]; exact hpoly_sum l
  have hsum2_cmplx (l : Fin k) : ∑ j : Fin (2 * (k + 1)), (rotVecSecond k j : ℂ) *
      Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I) = 0 := by
    have hleft : ∑ j : Fin (k + 1), (rotVecSecond k (eSplit (Sum.inl j)) : ℂ) *
        Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ (eSplit (Sum.inl j)) : ℂ) *
          Complex.I) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [rotVecSecond, ite_eq_right_iff.mpr (by
          simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
            Fin.val_castAdd, Order.add_one_le_iff, one_ne_zero, imp_false, not_lt, eSplit]
          omega), Complex.ofReal_zero, zero_mul]
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type, hleft, zero_add]
    have hpt (j : Fin (k + 1)) : (rotVecSecond k (eSplit (Sum.inr j)) : ℂ) *
        Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ (eSplit (Sum.inr j)) : ℂ) *
          Complex.I) = Complex.exp (((l.1 + 1 : ℕ) : ℂ) * φ₀ * Complex.I) *
          (regularPolygon (k + 1) j) ^ ((l.1 + 1 : ℕ) : ℤ) := by
      have hj_eq : eSplit (Sum.inr j) = ⟨k + 1 + j.1, by omega⟩ := by ext; simp [eSplit]; omega
      rw [hj_eq, rotVecSecond, ite_eq_left_iff.mpr (by dsimp only; omega), Complex.ofReal_one,
        one_mul, baseTwoNgonAngles_apply_right k φ₀ j, regularPolygon_def, ← Complex.exp_int_mul,
        ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hpt, ← Finset.mul_sum, hpoly_sum l, mul_zero]
  have hrot_of_cmplx (v_rot : Fin (2 * (k + 1)) → ℝ)
      (hv_cmplx : ∀ l : Fin k, ∑ j : Fin (2 * (k + 1)), (v_rot j : ℂ) *
          Complex.exp (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I) = 0) :
      fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀) v_rot = 0 := by
    have hexp_pt (l : Fin k) (j : Fin (2 * (k + 1))) :
        (((l.1 + 1 : ℕ) : ℂ) * (baseTwoNgonAngles k φ₀ j : ℂ) * Complex.I) =
          ((((l.1 + 1 : ℕ) : ℝ) * baseTwoNgonAngles k φ₀ j : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    ext l
    · have him := congrArg Complex.im (hv_cmplx l)
      rw [fderiv_fourierMomentMap_snd_apply]
      simp only [equalMassVec_apply, one_mul, Pi.zero_apply, Prod.fst_zero, Complex.im_sum,
        Complex.zero_im, hexp_pt, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him ⊢
      rw [show ∑ j : Fin (2 * (k + 1)), -(((l.1 + 1 : ℕ) : ℝ)) *
          Real.sin (((l.1 + 1 : ℕ) : ℝ) * baseTwoNgonAngles k φ₀ j) * v_rot j =
          -(((l.1 + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * (k + 1)),
            v_rot j * Real.sin (((l.1 + 1 : ℕ) : ℝ) * baseTwoNgonAngles k φ₀ j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, him, mul_zero]
    · have hre := congrArg Complex.re (hv_cmplx l)
      rw [fderiv_fourierMomentMap_snd_apply]
      simp only [equalMassVec_apply, one_mul, Pi.zero_apply, Prod.snd_zero, Complex.re_sum,
        Complex.zero_re, hexp_pt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre ⊢
      rw [show ∑ j : Fin (2 * (k + 1)), (((l.1 + 1 : ℕ) : ℝ)) *
          Real.cos (((l.1 + 1 : ℕ) : ℝ) * baseTwoNgonAngles k φ₀ j) * v_rot j =
          (((l.1 + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * (k + 1)),
            v_rot j * Real.cos (((l.1 + 1 : ℕ) : ℝ) * baseTwoNgonAngles k φ₀ j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hre, mul_zero]
  rw [hrot_of_cmplx (rotVecFirst k) hsum1_cmplx, hrot_of_cmplx (rotVecSecond k) hsum2_cmplx,
    smul_zero, smul_zero, add_zero]

/-- **Lemma 5.1 (`\label{lem:angular-jacobian-rank}`, kernel)**: at $(m^0, \theta^0)$ with
$e^{i(k+1)\phi_0} \ne 1$, the kernel of $D_\theta \mathcal{F}(m^0, \theta^0)$ is the
$2$-dimensional subspace spanned by independent rigid rotations of the two regular $(k+1)$-gons.
-/
theorem angularJacobian_ker_eq {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    LinearMap.ker
        (fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀)).toLinearMap =
      (ℝ ∙ rotVecFirst k) ⊔ (ℝ ∙ rotVecSecond k) := by
  ext w
  exact ⟨fun hw ↦ angularJacobian_ker_le hk hexp hw, fun hw ↦ angularJacobian_ker_ge hw⟩

private lemma finrank_ker_angularJacobian (k : ℕ) :
    Module.finrank ℝ ((Submodule.span ℝ {rotVecFirst k} ⊔ Submodule.span ℝ {rotVecSecond k} :
        Submodule ℝ (Fin (2 * (k + 1)) → ℝ))) = 2 := by
  have hr1_0 : rotVecFirst k ⟨0, by omega⟩ = 1 := ite_eq_left_iff.mpr (by simp only; omega)
  have hr2_0 : rotVecSecond k ⟨0, by omega⟩ = 0 := ite_eq_right_iff.mpr (by simp only; omega)
  have hr2_rel : rotVecSecond k ⟨k + 1, by omega⟩ = 1 := ite_eq_left_iff.mpr (by simp only; omega)
  let S₁ : Submodule ℝ (Fin (2 * (k + 1)) → ℝ) := Submodule.span ℝ {rotVecFirst k}
  let S₂ : Submodule ℝ (Fin (2 * (k + 1)) → ℝ) := Submodule.span ℝ {rotVecSecond k}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]; intro w hw₁ hw₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hw₂
    have h0 := congrFun hc₂ ⟨0, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, hr1_0, hr2_0, mul_one, mul_zero] at h0; subst h0; simp
  have hne1 : rotVecFirst k ≠ 0 := fun h ↦ one_ne_zero (hr1_0.symm.trans (congrFun h ⟨0, by omega⟩))
  have hne2 : rotVecSecond k ≠ 0 :=
    fun h ↦ one_ne_zero (hr2_rel.symm.trans (congrFun h ⟨k + 1, by omega⟩))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum; dsimp only [S₁, S₂] at hsum
  rw [finrank_span_singleton hne1, finrank_span_singleton hne2] at hsum; exact hsum

/-- **Lemma 5.1 (`\label{lem:angular-jacobian-rank}`, surjectivity / rank $2k$)**: at
$(m^0, \theta^0)$ with $e^{i(k+1)\phi_0} \ne 1$, $D_\theta \mathcal{F}(m^0, \theta^0)$ is
surjective (rank $2k = 2n - 2$). -/
theorem angularJacobian_surjective {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    Function.Surjective
      (fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀)) := by
  let L := (fderiv ℝ (fourierMomentMap k (equalMassVec k)) (baseTwoNgonAngles k φ₀)).toLinearMap
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [angularJacobian_ker_eq hk hexp, finrank_ker_angularJacobian k,
    Module.finrank_pi, Fintype.card_fin] at hrk
  have hcod : Module.finrank ℝ (Fin k → ℝ × ℝ) = 2 * k := by
    simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hrange : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (Fin k → ℝ × ℝ) := by omega
  change Function.Surjective L; rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq hrange

/-- **Lemma 5.1 (`\label{lem:angular-jacobian-rank}`, nullity $2$)**: at $(m^0, \theta^0)$ with
$e^{i(k+1)\phi_0} \ne 1$, the kernel of $D_\theta \mathcal{F}(m^0, \theta^0)$ has dimension $2$. -/
theorem finrank_ker_angularJacobian_eq {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    Module.finrank ℝ (LinearMap.ker
      (fderiv ℝ (fourierMomentMap k (equalMassVec k))
        (baseTwoNgonAngles k φ₀)).toLinearMap) = 2 := by
  rw [angularJacobian_ker_eq hk hexp, finrank_ker_angularJacobian k]

/-- **Lemma 5.1 (`\label{lem:angular-jacobian-rank}`, range dimension $2k$)**: at
$(m^0, \theta^0)$ with $e^{i(k+1)\phi_0} \ne 1$, the range of
$D_\theta \mathcal{F}(m^0, \theta^0)$ has dimension $2k = 2n - 2$. -/
theorem finrank_range_angularJacobian_eq {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fourierMomentMap k (equalMassVec k))
        (baseTwoNgonAngles k φ₀)).toLinearMap) = 2 * k := by
  rw [LinearMap.range_eq_top.mpr (angularJacobian_surjective hk hexp), finrank_top]
  simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **Lemma 5.1 (`\label{lem:angular-jacobian-rank}`, rank $2k$)**: at $(m^0, \theta^0)$ with
$e^{i(k+1)\phi_0} \ne 1$, `LinearMap.rank` of $D_\theta \mathcal{F}(m^0, \theta^0)$ equals
$(2k : \mathbb{N})$. -/
theorem rank_angularJacobian_eq {k : ℕ} (hk : 2 ≤ k) {φ₀ : ℝ}
    (hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * φ₀ * Complex.I) ≠ 1) :
    LinearMap.rank
      (fderiv ℝ (fourierMomentMap k (equalMassVec k))
        (baseTwoNgonAngles k φ₀)).toLinearMap = (2 * k : ℕ) := by
  change Module.rank ℝ ↥(LinearMap.range _) = ↑(2 * k)
  rw [← Module.finrank_eq_rank, finrank_range_angularJacobian_eq hk hexp]

end AngularJacobianRank

end Papers.arxiv_2610_04136
