module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Pietro Antonio Grassi, Helmuth
   Robert Malonek, "Arithmetic triangular structures in the transfer-matrix of finite
   Kronig-Penney models", arXiv:2609.08523 (v1), https://arxiv.org/abs/2609.08523v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2609_08523.CliffordAppell

import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Cauchy-Kernel Generating Function for Hypercomplex Appell Polynomials (Appendix A)

This module formalizes Proposition 4 (Eq. 25) and Remark 1 (Eq. 26) of Appendix A of
Aceto–Grassi–Malonek (`arXiv:2609.08523v1`) on canonical Clifford-analysis carriers
`CliffordAlgebra (TauCeti.realCliffordForm 0 m)`, `CliffordAlgebra.paravector`, `star`, and
`EuclideanSpace ℝ (Fin (m + 1))`:
* For any paravector `z = CliffordAlgebra.paravector m x` (`x ∈ ℝ^{m+1}`) with `‖x‖ < 1` (`m ≥ 1`),
  `1 - z` is invertible in `𝓒ℓ_{0,m}` with inverse `(1 - z)^{-1} = ‖e_0 - x‖^{-2} (1 - star z)`
  (`ringInverse_one_sub_paravector`), and the hypercomplex generalized Appell polynomials
  satisfy the Cauchy-kernel generating function (`hasSum_hypercomplexAppellPoly` and
  `hasSum_hypercomplexAppellPoly_cauchyKernel`)
  `g(z) = (1 - z)^{-1} ‖e_0 - x‖^{1 - m} = (1 - star z) ‖e_0 - x‖^{-(m + 1)} =`
  `∑_{k=0}^∞ ((m)_k / k!) P_k^m(z, star z)`, converging in `𝓒ℓ_{0,m}`.
* Specialization to the classical complex generalized geometric series
  `(1 - z)^{-m} = ∑_{k=0}^∞ ((m)_k / k!) z^k` for `z ∈ ℂ` with `‖z‖ < 1`
  (`hasSum_complex_geom_series`, Remark 1, Eq. 26).
-/

namespace Papers.arxiv_2609_08523

open PaperLib

public section

section CauchyKernel

private lemma one_sub_paravector_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) - CliffordAlgebra.paravector m x =
      CliffordAlgebra.paravector m (EuclideanSpace.single 0 1 - x) := by
  simp only [CliffordAlgebra.paravector_def, PiLp.sub_apply, PiLp.single_apply, reduceIte,
    map_sub, map_one]
  have hsum :
      ∑ i : Fin m,
        ((if i.succ = (0 : Fin (m + 1)) then (1 : ℝ) else 0) - x i.succ) •
          CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) =
      -(∑ i : Fin m, x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
    simp [hne, neg_smul]
  rw [hsum]
  abel

private lemma norm_one_sub_pos {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ‖x‖ < 1) :
    0 < ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ := by
  have h1 : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp
  have htri := norm_sub_norm_le (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) x
  rw [h1] at htri
  linarith

/-- For a paravector `z = CliffordAlgebra.paravector m x` with `‖x‖ < 1`, `1 - z` is invertible in
`𝓒ℓ_{0,m}` with explicit inverse `(1 - z)^{-1} = ‖e_0 - x‖^{-2} (1 - star z)` (Appendix A,
lines 680–682). -/
theorem ringInverse_one_sub_paravector {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ‖x‖ < 1) :
    Ring.inverse
        ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) - CliffordAlgebra.paravector m x) =
      (‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ ^ 2)⁻¹ •
        ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
          star (CliffordAlgebra.paravector m x)) := by
  set y : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - x
  have hy_eq :
      (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) - CliffordAlgebra.paravector m x =
        CliffordAlgebra.paravector m y :=
    one_sub_paravector_eq x
  have hyc_eq :
      (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
          star (CliffordAlgebra.paravector m x) =
        star (CliffordAlgebra.paravector m y) := by
    rw [← hy_eq, star_sub, star_one]
  have hnorm_pos : 0 < ‖y‖ := norm_one_sub_pos hx
  have hnorm_sq_ne : ‖y‖ ^ 2 ≠ 0 := by positivity
  have hmul1 :
      CliffordAlgebra.paravector m y *
        ((‖y‖ ^ 2)⁻¹ • star (CliffordAlgebra.paravector m y)) = 1 := by
    rw [mul_smul_comm, paravector_mul_star_eq_norm_sq, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hnorm_sq_ne, one_smul]
  have hmul2 :
      ((‖y‖ ^ 2)⁻¹ • star (CliffordAlgebra.paravector m y)) *
        CliffordAlgebra.paravector m y = 1 := by
    rw [smul_mul_assoc, CliffordAlgebra.paravector_star_mul_self, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hnorm_sq_ne, one_smul]
  let u : (CliffordAlgebra (TauCeti.realCliffordForm 0 m))ˣ :=
    ⟨CliffordAlgebra.paravector m y, (‖y‖ ^ 2)⁻¹ • star (CliffordAlgebra.paravector m y),
      hmul1, hmul2⟩
  rw [hy_eq, hyc_eq]
  exact Ring.inverse_unit u

private noncomputable def imaginaryCliffordUnit {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
  let r : ℝ := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
  if r = 0 then CliffordAlgebra.euclidVec m (EuclideanSpace.single ⟨0, hm⟩ 1)
  else r⁻¹ • ∑ i : Fin m, x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)

private lemma imaginaryCliffordUnit_sq {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    imaginaryCliffordUnit hm x * imaginaryCliffordUnit hm x = -1 := by
  dsimp only [imaginaryCliffordUnit]
  set r : ℝ := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
  split_ifs with hr
  · exact cliffordGen_sq m ⟨0, hm⟩
  · have hr_sq : r ^ 2 = ∑ i : Fin m, x i.succ ^ 2 := by
      dsimp only [r]
      refine Real.sq_sqrt ?_
      positivity
    let v : EuclideanSpace ℝ (Fin m) :=
      (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ x i.succ
    have hv_eq :
        ∑ i : Fin m, x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) =
          CliffordAlgebra.euclidVec m v := by
      rw [CliffordAlgebra.euclidVec_eq_sum m v]
      rfl
    have hv_norm : ‖v‖ ^ 2 = ∑ i : Fin m, x i.succ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq v]
      rfl
    rw [hv_eq, smul_mul_smul_comm, CliffordAlgebra.euclidVec_mul_self, hv_norm, ← hr_sq,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    have hcoeff : r⁻¹ * r⁻¹ * -(r ^ 2) = -1 := by
      field_simp [hr]
    rw [hcoeff, neg_one_smul]

private lemma smul_imaginaryCliffordUnit_eq_vec {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Real.sqrt (∑ i : Fin m, x i.succ ^ 2) • imaginaryCliffordUnit hm x =
      ∑ i : Fin m, x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) := by
  dsimp only [imaginaryCliffordUnit]
  set r : ℝ := Real.sqrt (∑ i : Fin m, x i.succ ^ 2)
  split_ifs with hr
  · rw [hr, zero_smul]
    have hsum_zero : ∑ i : Fin m, x i.succ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i : Fin m, x i.succ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne)
      have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      exact hr_ne hr
    have hxi : ∀ i : Fin m, x i.succ = 0 := by
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i.succ))).mp hsum_zero
      intro i
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    symm
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hxi i, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

private noncomputable def complexSliceAlgHom {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ℂ →ₐ[ℝ] CliffordAlgebra (TauCeti.realCliffordForm 0 m) where
  toFun z :=
    algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) z.re +
      z.im • imaginaryCliffordUnit hm x
  map_one' := by simp
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im]
    set ω := imaginaryCliffordUnit hm x
    have hsq : ω * ω = -1 := imaginaryCliffordUnit_sq hm x
    rw [add_mul, mul_add, mul_add,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      one_mul, one_mul, mul_one, hsq, smul_neg, sub_smul, add_smul]
    simp only [sub_eq_add_neg]
    abel
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, map_add, add_smul]
    abel
  commutes' r := by simp

private noncomputable def sliceComplex {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℂ :=
  ⟨x 0, Real.sqrt (∑ i : Fin m, x i.succ ^ 2)⟩

private lemma complexSliceAlgHom_sliceComplex {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    complexSliceAlgHom hm x (sliceComplex x) = CliffordAlgebra.paravector m x := by
  dsimp only [complexSliceAlgHom, sliceComplex, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [CliffordAlgebra.paravector_def, smul_imaginaryCliffordUnit_eq_vec hm x]

private lemma complexSliceAlgHom_conj_sliceComplex {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    complexSliceAlgHom hm x (starRingEnd ℂ (sliceComplex x)) =
      star (CliffordAlgebra.paravector m x) := by
  rw [CliffordAlgebra.star_paravector]
  dsimp only [complexSliceAlgHom, sliceComplex, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  simp only [Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg]
  rw [smul_imaginaryCliffordUnit_eq_vec hm x]

private lemma norm_sliceComplex_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖sliceComplex x‖ = ‖x‖ := by
  have hsq : ‖sliceComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq x,
      Fin.sum_univ_succ]
    dsimp only [sliceComplex]
    have hr : Real.sqrt (∑ i : Fin m, x i.succ ^ 2) * Real.sqrt (∑ i : Fin m, x i.succ ^ 2) =
        ∑ i : Fin m, x i.succ ^ 2 := by
      rw [← sq]
      refine Real.sq_sqrt ?_
      positivity
    linarith
  nlinarith [norm_nonneg (sliceComplex x), norm_nonneg x]

private lemma norm_one_sub_sliceComplex_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(1 : ℂ) - sliceComplex x‖ = ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ := by
  have hsq :
      ‖(1 : ℂ) - sliceComplex x‖ ^ 2 =
        ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.real_norm_sq_eq (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x),
      Fin.sum_univ_succ]
    dsimp only [sliceComplex]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      neg_mul_neg, PiLp.sub_apply, PiLp.single_apply, reduceIte]
    have hsum_succ :
        ∑ i : Fin m,
          ((if i.succ = (0 : Fin (m + 1)) then (1 : ℝ) else 0) - x i.succ) ^ 2 =
        ∑ i : Fin m, x i.succ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
      simp [hne]
    rw [hsum_succ]
    have hr : Real.sqrt (∑ i : Fin m, x i.succ ^ 2) * Real.sqrt (∑ i : Fin m, x i.succ ^ 2) =
        ∑ i : Fin m, x i.succ ^ 2 := by
      rw [← sq]
      refine Real.sq_sqrt ?_
      positivity
    linarith
  nlinarith [norm_nonneg ((1 : ℂ) - sliceComplex x),
    norm_nonneg (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x)]

private lemma ascPochhammer_real_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma summable_norm_pochhammer_series {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n‖ := by
  have hr_mem : ((‖z‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact hz
  have hsum := (Complex.hasSum_one_sub_cpow_neg a hr_mem).summable
  have hre := Complex.reCLM.summable hsum
  refine hre.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hpoch_nonneg : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_real_nonneg n ha
  have hcoeff_nonneg : 0 ≤ (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg, norm_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma pochhammer_cauchy_term_eq {m k s : ℕ} (hm : 1 ≤ m) (hsk : s ≤ k) :
    ((ascPochhammer ℝ (k - s)).eval (((m : ℝ) + 1) / 2) / ((k - s).factorial : ℝ)) *
        ((ascPochhammer ℝ s).eval (((m : ℝ) - 1) / 2) / (s.factorial : ℝ)) =
      ((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) * (hagn m k s : ℝ) := by
  have hq :
      ((ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) / ((k - s).factorial : ℚ)) *
          ((ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2) / (s.factorial : ℚ)) =
        ((ascPochhammer ℚ k).eval (m : ℚ) / (k.factorial : ℚ)) * hagn m k s := by
    rw [hagn_def]
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hden_ne : (ascPochhammer ℚ k).eval (m : ℚ) ≠ 0 :=
      ne_of_gt (ascPochhammer_pos k (m : ℚ) hmpos)
    have hfac_ne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hfac1_ne : ((k - s).factorial : ℚ) ≠ 0 := by positivity
    have hfac2_ne : (s.factorial : ℚ) ≠ 0 := by positivity
    have hchoose : ((k.choose s : ℕ) : ℚ) * (s.factorial : ℚ) * ((k - s).factorial : ℚ) =
        (k.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hsk
      have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
      push_cast at hcast
      exact hcast
    field_simp [hden_ne, hfac_ne, hfac1_ne, hfac2_ne]
    linear_combination
      -(ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) *
        (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2) * hchoose
  have hcast := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
  have hmap : ∀ (n : ℕ) (q : ℚ),
      (((ascPochhammer ℚ n).eval q : ℚ) : ℝ) = (ascPochhammer ℝ n).eval (q : ℝ) := by
    intro n q
    induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_eval, ih]
  push_cast at hcast
  rw [hmap, hmap, hmap] at hcast
  push_cast at hcast
  exact hcast

/-- **Proposition 4 (Appendix A, Eq. 25)**: Generalized Cauchy-kernel generating function for the
hypercomplex Appell polynomials `P_k^m(z, star z)` in `𝓒ℓ_{0,m}`:
for `m ≥ 1` and every paravector `z = CliffordAlgebra.paravector m x` with `‖x‖ < 1`,
`g(z) = (1 - z)^{-1} ‖e_0 - x‖^{1 - m} = ∑_{k=0}^∞ ((m)_k / k!) P_k^m(z, star z)`,
converging in the Banach algebra `CliffordAlgebra (TauCeti.realCliffordForm 0 m)`. -/
theorem hasSum_hypercomplexAppellPoly {m : ℕ} (hm : 1 ≤ m) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ‖x‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) •
          hypercomplexAppellPoly m k (CliffordAlgebra.paravector m x))
      ((‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ ^ (1 - (m : ℝ))) •
        Ring.inverse
          ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
            CliffordAlgebra.paravector m x)) := by
  set z : ℂ := sliceComplex x
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_sliceComplex_eq]
    exact hx
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_norm
  have hzc_norm : ‖starRingEnd ℂ z‖ < 1 := by
    rw [Complex.norm_conj]
    exact hz_norm
  have hzc_ball : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hzc_norm
  set a : ℝ := ((m : ℝ) + 1) / 2
  set b : ℝ := ((m : ℝ) - 1) / 2
  have ha_nonneg : 0 ≤ a := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    dsimp only [a]
    linarith
  have hb_nonneg : 0 ≤ b := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    dsimp only [b]
    linarith
  let f : ℕ → ℂ := fun n ↦
    (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n
  let g : ℕ → ℂ := fun n ↦
    (((ascPochhammer ℝ n).eval b / (n.factorial : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ n
  have hf_sum : HasSum f ((1 - z) ^ (-(a : ℂ))) := Complex.hasSum_one_sub_cpow_neg a hz_ball
  have hg_sum : HasSum g ((1 - starRingEnd ℂ z) ^ (-(b : ℂ))) :=
    Complex.hasSum_one_sub_cpow_neg b hzc_ball
  have hf_norm_sum : Summable fun n ↦ ‖f n‖ := summable_norm_pochhammer_series ha_nonneg hz_norm
  have hg_norm_sum : Summable fun n ↦ ‖g n‖ := summable_norm_pochhammer_series hb_nonneg hzc_norm
  have hprod :
      HasSum (fun k : ℕ ↦ ∑ s ∈ Finset.range (k + 1), g s * f (k - s))
        (((1 - starRingEnd ℂ z) ^ (-(b : ℂ))) * ((1 - z) ^ (-(a : ℂ)))) := by
    have hp := hasSum_sum_range_mul_of_summable_norm hg_norm_sum hf_norm_sum
    rw [hg_sum.tsum_eq, hf_sum.tsum_eq] at hp
    exact hp
  set y : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - x
  have hrhs_eq :
      ((1 - starRingEnd ℂ z) ^ (-(b : ℂ))) * ((1 - z) ^ (-(a : ℂ))) =
        (((‖y‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) * (1 - z)⁻¹) := by
    set w : ℂ := 1 - z
    have hw_re : 0 < w.re := by
      dsimp only [w]
      have hzr : z.re ≤ ‖z‖ := Complex.re_le_norm z
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hwc_eq : (1 : ℂ) - starRingEnd ℂ z = starRingEnd ℂ w := by
      dsimp only [w]
      simp
    have hwc_re : 0 < (starRingEnd ℂ w).re := by
      simp [hw_re]
    have hw_ne : w ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hw_re
      exact lt_irrefl 0 hw_re
    set e : ℂ := (((1 - (m : ℝ)) / 2 : ℝ) : ℂ)
    have ha_exp : -(a : ℂ) = e - 1 := by
      dsimp only [a, e]
      push_cast
      ring
    have hb_exp : -(b : ℂ) = e := by
      dsimp only [b, e]
      push_cast
      ring
    rw [hwc_eq, ha_exp, hb_exp, Complex.cpow_sub _ _ hw_ne, Complex.cpow_one, div_eq_mul_inv,
      ← mul_assoc, mul_comm ((starRingEnd ℂ w) ^ e) (w ^ e),
      ← TauCeti.mul_cpow_of_re_pos hw_re hwc_re e]
    congr 1
    have hwwc : w * starRingEnd ℂ w = (((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.mul_conj, ← Complex.sq_norm, norm_one_sub_sliceComplex_eq]
    have hnorm_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
    have hnorm_sq_nonneg : 0 ≤ ‖y‖ ^ 2 := by positivity
    rw [hwwc]
    dsimp only [e]
    rw [← Complex.ofReal_cpow hnorm_sq_nonneg, ← Real.rpow_natCast,
      ← Real.rpow_mul hnorm_nonneg]
    congr 2
    push_cast
    ring
  rw [hrhs_eq] at hprod
  let Φ := complexSliceAlgHom hm x
  have hΦ_inv :
      Φ ((1 - z)⁻¹) =
        Ring.inverse
          ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
            CliffordAlgebra.paravector m x) := by
    have hw_ne : (1 : ℂ) - z ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have hzr : z.re ≤ ‖z‖ := Complex.re_le_norm z
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have h1 :
        ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
            CliffordAlgebra.paravector m x) * Φ ((1 - z)⁻¹) = 1 := by
      have hΦ1 :
          Φ (1 - z) =
            (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
              CliffordAlgebra.paravector m x := by
        rw [map_sub, map_one, complexSliceAlgHom_sliceComplex]
      rw [← hΦ1, ← map_mul, mul_inv_cancel₀ hw_ne, map_one]
    have h2 :
        Φ ((1 - z)⁻¹) *
          ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
            CliffordAlgebra.paravector m x) = 1 := by
      have hΦ1 :
          Φ (1 - z) =
            (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
              CliffordAlgebra.paravector m x := by
        rw [map_sub, map_one, complexSliceAlgHom_sliceComplex]
      rw [← hΦ1, ← map_mul, inv_mul_cancel₀ hw_ne, map_one]
    let u : (CliffordAlgebra (TauCeti.realCliffordForm 0 m))ˣ :=
      ⟨(1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) - CliffordAlgebra.paravector m x,
        Φ ((1 - z)⁻¹), h1, h2⟩
    exact (Ring.inverse_unit u).symm
  have hΦ_rhs :
      Φ ((((‖y‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) * (1 - z)⁻¹)) =
        (‖y‖ ^ (1 - (m : ℝ))) •
          Ring.inverse
            ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
              CliffordAlgebra.paravector m x) := by
    rw [map_mul]
    change Φ (algebraMap ℝ ℂ (‖y‖ ^ (1 - (m : ℝ)))) * Φ ((1 - z)⁻¹) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hΦ_inv]
  have hΦ_term : ∀ k : ℕ,
      Φ (∑ s ∈ Finset.range (k + 1), g s * f (k - s)) =
        ((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) •
          hypercomplexAppellPoly m k (CliffordAlgebra.paravector m x) := by
    intro k
    rw [hypercomplexAppellPoly_def, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hmul_c :
        g s * f (k - s) =
        ((((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) * (hagn m k s : ℝ) : ℝ) : ℂ) *
          (z ^ (k - s) * (starRingEnd ℂ z) ^ s) := by
      dsimp only [f, g]
      rw [← pochhammer_cauchy_term_eq hm hsk, Complex.ofReal_mul]
      ring
    rw [hmul_c, map_mul]
    change Φ (algebraMap ℝ ℂ
      (((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) * (hagn m k s : ℝ))) *
      Φ (z ^ (k - s) * (starRingEnd ℂ z) ^ s) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_mul, map_pow, map_pow, complexSliceAlgHom_sliceComplex,
      complexSliceAlgHom_conj_sliceComplex, smul_smul]
  have hL_sum :=
    hprod.map Φ.toLinearMap.toAddMonoidHom Φ.toLinearMap.continuous_of_finiteDimensional
  have hterm_eq :
      (fun k : ℕ ↦ Φ.toLinearMap (∑ s ∈ Finset.range (k + 1), g s * f (k - s))) =
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) •
          hypercomplexAppellPoly m k (CliffordAlgebra.paravector m x)) := by
    ext k
    exact hΦ_term k
  change HasSum (fun k : ℕ ↦ Φ.toLinearMap (∑ s ∈ Finset.range (k + 1), g s * f (k - s))) (Φ _)
    at hL_sum
  rw [hterm_eq, hΦ_rhs] at hL_sum
  exact hL_sum

/-- **Cauchy-kernel form of Proposition 4 (Appendix A, Eqs. 680–682, 25)**:
`(1 - star z) ‖e_0 - x‖^{-(m + 1)} = ∑_{k=0}^∞ ((m)_k / k!) P_k^m(z, star z)` in `𝓒ℓ_{0,m}` for
`‖x‖ < 1`. -/
theorem hasSum_hypercomplexAppellPoly_cauchyKernel {m : ℕ} (hm : 1 ≤ m)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ)) •
          hypercomplexAppellPoly m k (CliffordAlgebra.paravector m x))
      ((‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) - x‖ ^ (-((m : ℝ) + 1))) •
        ((1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) -
          star (CliffordAlgebra.paravector m x))) := by
  have hsum := hasSum_hypercomplexAppellPoly hm hx
  rw [ringInverse_one_sub_paravector hx, smul_smul] at hsum
  set y : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - x
  have hexp :
      ‖y‖ ^ (1 - (m : ℝ)) * (‖y‖ ^ 2)⁻¹ = ‖y‖ ^ (-((m : ℝ) + 1)) := by
    have hpos : 0 < ‖y‖ := norm_one_sub_pos hx
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_neg (le_of_lt hpos), ← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  rw [hexp] at hsum
  exact hsum

/-- **Remark 1 (Appendix A, Eq. 26)**: Classical complex generalized geometric series
`(1 - z)^{-m} = ∑_{k=0}^∞ ((m)_k / k!) z^k` for `z ∈ ℂ` with `‖z‖ < 1` and `m : ℕ`. -/
theorem hasSum_complex_geom_series (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (((ascPochhammer ℝ k).eval (m : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
      ((1 - z) ^ (-(m : ℂ))) := by
  simpa using Complex.hasSum_one_sub_cpow_neg (m : ℝ) (mem_ball_zero_iff.mpr hz)

end CauchyKernel

end

end Papers.arxiv_2609_08523
