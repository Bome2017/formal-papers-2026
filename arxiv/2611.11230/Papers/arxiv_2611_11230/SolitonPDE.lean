module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitra C. Antonopoulou, Andreas
   Chatziafratis, Spyridon Kamvissis, "An elementary observation on the Robin problem for NLS",
   arXiv:2611.11230 (v1), https://arxiv.org/abs/2611.11230. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2611_11230/README.md.
-/

public import Papers.arxiv_2611_11230.SolitonDarboux

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Half-Line Robin Boundary Condition and Wall Trace Analysis

Proves the homogeneous Robin boundary condition for `nSoliton` with parameters `robinSolitonCoeff`
and establishes wall-trace quasi-periodicity and frequency-independence results (`Part 4`).
-/

public section
noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2611_11230


/-- Homogeneous Robin boundary condition $\partial_x U(0, t) + q\,U(0, t) = 0$ for the
$N$-breather with parameters `c_j = robinSolitonCoeff N (η j) q (±1)`. -/
theorem nSoliton_robin_bc {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ) (q : ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (hq : ∀ j, |q| < 2 * η j)
    (hc : ∀ j, c j = robinSolitonCoeff N (η j) q 1 ∨ c j = robinSolitonCoeff N (η j) q (-1))
    (t : ℝ) :
    deriv (fun x ↦ nSoliton η c x t) 0 + (q : ℂ) * nSoliton η c 0 t = 0 := by
  let z : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (2 * η j ^ 2 * t : ℝ))
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal z
  let u : Fin N → ℂ := fun j ↦ (c j : ℂ) * z j ^ 2
  have hz_star : ∀ j, star (z j) * z j = 1 := fun j ↦ by
    simp only [z, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have hu_cond : ∀ j,
      ((2 * η j - (-1 : ℝ) ^ (N + 1) * q : ℝ) : ℂ) * (star (u j) * u j) =
        ((2 * η j + (-1 : ℝ) ^ (N + 1) * q : ℝ) : ℂ) := fun j ↦ by
    have hqj := abs_lt.mp (hq j)
    have hnum : 0 < 2 * η j + q := by linarith
    have hden : 0 < 2 * η j - q := by linarith
    have hr_pos : 0 < (2 * η j + q) / (2 * η j - q) := div_pos hnum hden
    have hc_sq : (c j : ℝ) ^ 2 = ((2 * η j + q) / (2 * η j - q)) ^ ((-1 : ℝ) ^ (N + 1)) := by
      rcases hc j with h | h <;> rw [h, robinSolitonCoeff_apply, mul_pow]
      · have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
        rw [h1, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        congr 1; ring
      · have h1 : (-1 : ℝ) ^ 2 = 1 := neg_one_sq
        rw [h1, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        congr 1; ring
    have hpow : (((2 * η j + q) / (2 * η j - q)) ^ ((-1 : ℝ) ^ (N + 1)) : ℝ) =
        (2 * η j + (-1 : ℝ) ^ (N + 1) * q) / (2 * η j - (-1 : ℝ) ^ (N + 1) * q) := by
      rcases Nat.even_or_odd (N + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have he : (-1 : ℝ) ^ (N + 1) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
        rw [he, Real.rpow_one, one_mul]
      · have ho : (-1 : ℝ) ^ (N + 1) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
        rw [ho, Real.rpow_neg_one, inv_div]; congr 1 <;> ring
    have hu_sq : star (u j) * u j = (((c j) ^ 2 : ℝ) : ℂ) := by
      have hzz : star (z j ^ 2) * z j ^ 2 = 1 := by
        calc star (z j ^ 2) * z j ^ 2 = (star (z j) * z j) ^ 2 := by
              simp only [star_pow]; ring
          _ = 1 := by rw [hz_star j, one_pow]
      calc star (u j) * u j = ((c j : ℂ) * (c j : ℂ)) * (star (z j ^ 2) * z j ^ 2) := by
            simp only [u, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        _ = (((c j) ^ 2 : ℝ) : ℂ) := by rw [hzz, mul_one]; push_cast; ring
    rw [hu_sq, hc_sq, hpow]
    have hden' : 2 * η j - (-1 : ℝ) ^ (N + 1) * q ≠ 0 := by
      rcases Nat.even_or_odd (N + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have he : (-1 : ℝ) ^ (N + 1) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
        rw [he, one_mul]; exact hden.ne'
      · have ho : (-1 : ℝ) ^ (N + 1) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
        rw [ho]; linarith
    have hdenC : (2 * (η j : ℂ) - (-1 : ℂ) ^ (N + 1) * (q : ℂ)) ≠ 0 := by exact_mod_cast hden'
    push_cast; field_simp [hdenC]
  have hDD : Dᴴ * D = 1 := by
    ext j k
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply, hz_star]
  have hDD' : D * Dᴴ = 1 := by
    ext j k
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
    split_ifs
    · rw [mul_comm]; exact hz_star j
    · rfl
  have ha0 : sola η c 0 t = Dᴴ *ᵥ u := by
    ext j
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Pi.star_apply,
      u, sola_apply, mul_zero, Complex.ofReal_zero, zero_add, z]
    calc (c j : ℂ) * Complex.exp (Complex.I * (2 * η j ^ 2 * t : ℝ))
        = (c j : ℂ) * (star (z j) * z j) * Complex.exp (Complex.I * (2 * η j ^ 2 * t : ℝ)) := by
          rw [hz_star j, mul_one]
      _ = star (z j) * ((c j : ℂ) * z j ^ 2) := by simp [z, sq]; ring
  have hb0 : solb η 0 t = D *ᵥ (fun _ ↦ 1) := by
    ext j; simp [D, Matrix.mulVec_diagonal, solb_apply, z]
  have haStar0 : solaStar η c 0 t = D *ᵥ (star u) := by
    ext j
    have := congrArg star (congrFun ha0 j)
    simpa [D, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      apply_ite star, star_zero, solaStar_apply, star_sum, star_mul', mul_comm] using this
  have hbStar0 : solbStar η 0 t = Dᴴ *ᵥ (fun _ ↦ 1) := by
    ext j
    simp [D, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      apply_ite star, star_zero, solbStar_apply, solb_apply, z]
  have hA0 : solA η c 0 t = D * darbouxM η u * Dᴴ := by
    ext j k
    rw [solA_apply c hη_pos 0 t j k, haStar0, ha0, hb0, hbStar0]
    simp only [D, darbouxM_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.mulVec, dotProduct, Pi.star_apply, mul_one]
    simp only [apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hne : ((η j + η k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (add_pos (hη_pos j) (hη_pos k)).ne'
    field_simp [hne]
  have hB0 : solB η c 0 t = D * darbouxB η u * Dᴴ := by
    rw [solB_def]
    refine Matrix.inv_eq_right_inv ?_
    have hMB : darbouxM η u * darbouxB η u = 1 := by
      rw [darbouxB_def]
      exact Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (darbouxM_isUnit hη_inj hη_pos u))
    calc solA η c 0 t * (D * darbouxB η u * Dᴴ)
        = D * darbouxM η u * (Dᴴ * D) * (darbouxB η u * Dᴴ) := by
          rw [hA0]; simp only [Matrix.mul_assoc]
      _ = D * (darbouxM η u * darbouxB η u) * Dᴴ := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMB, Matrix.mul_one, hDD']
  let B := darbouxB η u
  have hB_H := darbouxB_isHermitian hη_inj hη_pos u
  have hS_01 : solf η c 0 t = u ⬝ᵥ (B *ᵥ 1) := by
    rw [solf_def, ha0, hb0, hB0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, D, B, Pi.one_apply, apply_ite star, star_zero, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : star (z j) * z j = 1 := hz_star j
    have hk : star (z k) * z k = 1 := hz_star k
    calc (star (z j) * u j) * (z j * darbouxB η u j k * star (z k) * (z k * 1))
        = u j * (star (z j) * z j) * darbouxB η u j k * (star (z k) * z k) := by ring
      _ = u j * (darbouxB η u j k * 1) := by rw [hj, hk]; ring
  have hAlpha_0 : solAlpha η c 0 t = u ⬝ᵥ (B *ᵥ star u) := by
    rw [solAlpha_def, ha0, haStar0, hB0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, D, B, Pi.star_apply, apply_ite star, star_zero, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : star (z j) * z j = 1 := hz_star j
    have hk : star (z k) * z k = 1 := hz_star k
    calc (star (z j) * u j) * (z j * darbouxB η u j k * star (z k) * (z k * star (u k)))
        = u j * (star (z j) * z j) * darbouxB η u j k * (star (z k) * z k) * star (u k) := by ring
      _ = u j * (darbouxB η u j k * star (u k)) := by rw [hj, hk]; ring
  have hBeta_0 : solBeta η c 0 t = (1 : Fin N → ℂ) ⬝ᵥ (B *ᵥ 1) := by
    rw [solBeta_def, hbStar0, hb0, hB0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, D, B, Pi.one_apply, apply_ite star, star_zero, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : star (z j) * z j = 1 := hz_star j
    have hk : star (z k) * z k = 1 := hz_star k
    calc (star (z j) * 1) * (z j * darbouxB η u j k * star (z k) * (z k * 1))
        = (star (z j) * z j) * darbouxB η u j k * (star (z k) * z k) := by ring
      _ = 1 * (darbouxB η u j k * 1) := by rw [hj, hk]; ring
  have hfLB_0 : solfLB η c 0 t = u ⬝ᵥ ((solLam η * B) *ᵥ 1) := by
    rw [solfLB_def, ha0, hb0, hB0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, D, B, solLam_def, Pi.one_apply, apply_ite star, star_zero, mul_ite,
      ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : star (z j) * z j = 1 := hz_star j
    have hk : star (z k) * z k = 1 := hz_star k
    calc (star (z j) * u j) * ((η j : ℂ) * (z j * darbouxB η u j k * star (z k)) * (z k * 1))
        = u j * (star (z j) * z j) * ((η j : ℂ) * darbouxB η u j k) * (star (z k) * z k) := by ring
      _ = u j * ((η j : ℂ) * darbouxB η u j k * 1) := by rw [hj, hk]; ring
  have hfBL_0 : solfBL η c 0 t = u ⬝ᵥ ((B * solLam η) *ᵥ 1) := by
    rw [solfBL_def, ha0, hb0, hB0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, D, B, solLam_def, Pi.one_apply, apply_ite star, star_zero, mul_ite,
      ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hj : star (z j) * z j = 1 := hz_star j
    have hk : star (z k) * z k = 1 := hz_star k
    calc (star (z j) * u j) * (z j * darbouxB η u j k * star (z k) * (η k : ℂ) * (z k * 1))
        = u j * (star (z j) * z j) * (darbouxB η u j k * (η k : ℂ)) * (star (z k) * z k) := by ring
      _ = u j * (darbouxB η u j k * (η k : ℂ) * 1) := by rw [hj, hk]; ring
  let S (a b : Fin 2) (μ : ℝ) : ℂ := ∑ j : Fin N, ∑ k : Fin N,
    darbouxW u j a * B j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ)
  let C (a b : Fin 2) : ℂ := ∑ j : Fin N, ∑ k : Fin N,
    darbouxW u j a * B j k * star (darbouxW u k b)
  let R (a b : Fin 2) (μ : ℝ) : ℂ := ∑ j : Fin N, ∑ k : Fin N,
    darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ) / ((μ + η k : ℝ) : ℂ)
  have hS_rel : ∀ a b : Fin 2, ∀ μ : ℝ, 0 < μ → (μ : ℂ) * S a b μ = C a b - R a b μ :=
    fun a b μ hμ ↦ by
      simp only [S, C, R, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : ((μ + η k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (add_pos hμ (hη_pos k)).ne'
      push_cast at hne ⊢; field_simp [hne]; ring
  have hC01 : C 0 1 = solf η c 0 t := by
    rw [hS_01]; simp [C, darbouxW_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hC10_star : star (C 1 0) = solf η c 0 t := by
    rw [hS_01]
    simp only [C, darbouxW_def, star_sum, star_mul', one_mul, star_star, dotProduct,
      Matrix.mulVec, Pi.one_apply, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : star (B k j) = B j k := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) hB_H.eq
    rw [hkj, mul_comm]
  have hC00_star : star (C 0 0) = solAlpha η c 0 t := by
    rw [hAlpha_0]
    simp only [C, darbouxW_def, Matrix.cons_val_zero, star_sum, star_mul', star_star, dotProduct,
      Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hkj : star (B k j) = B j k := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) hB_H.eq
    rw [hkj]; ring
  have hC11 : C 1 1 = solBeta η c 0 t := by
    rw [hBeta_0]; simp [C, darbouxW_def, dotProduct, Matrix.mulVec]
  have hsum_t : ∀ (T : Finset (Fin N)) (F : Fin N → ℝ → ℂ) (L : Fin N → ℂ),
      (∀ i ∈ T, Tendsto (fun μ ↦ F i μ) atTop (nhds (L i))) →
      Tendsto (fun μ ↦ ∑ i ∈ T, F i μ) atTop (nhds (∑ i ∈ T, L i)) := by
    intro T F L hF
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a T)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hR_lim : ∀ a b, Tendsto (fun μ : ℝ ↦ (μ : ℂ) * R a b μ) atTop
      (nhds (∑ j : Fin N, ∑ k : Fin N,
        darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ))) := fun a b ↦ by
    have hterm : ∀ j k : Fin N, Tendsto (fun μ : ℝ ↦
        (μ : ℂ) * (darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ) /
          ((μ + η k : ℝ) : ℂ))) atTop
        (nhds (darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ))) := fun j k ↦ by
      have hratio : Tendsto (fun μ : ℝ ↦ (μ : ℂ) / ((μ : ℂ) + (η k : ℂ))) atTop (nhds 1) := by
        have hr : Tendsto (fun μ : ℝ ↦ μ / (μ + η k)) atTop (nhds 1) := by
          have hinv : Tendsto (fun μ : ℝ ↦ (1 + η k / μ)⁻¹) atTop (nhds ((1 + 0 : ℝ)⁻¹)) :=
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
          rw [add_zero, inv_one] at hinv
          refine hinv.congr' ?_
          filter_upwards [eventually_gt_atTop (max 0 (-η k))] with μ hμ
          have hμ0 : μ ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hμ).ne'
          have hμk : μ + η k ≠ 0 := by linarith [le_max_right (0 : ℝ) (-η k)]
          field_simp [hμ0, hμk]
        convert Complex.continuous_ofReal.continuousAt.tendsto.comp hr using 1
        ext μ; simp [Complex.ofReal_div, Complex.ofReal_add]
      have heq : (fun μ : ℝ ↦
          (μ : ℂ) * (darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ) /
            ((μ + η k : ℝ) : ℂ))) =
          fun μ : ℝ ↦ ((μ : ℂ) / ((μ : ℂ) + (η k : ℂ))) *
            (darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ)) := by
        ext μ; push_cast; ring
      rw [heq]; simpa using hratio.mul tendsto_const_nhds
    refine (hsum_t Finset.univ _ _ fun j _ ↦
      hsum_t Finset.univ _ _ fun k _ ↦ hterm j k).congr fun μ ↦ ?_
    simp only [R, Finset.mul_sum]
  have hS_lim0 : ∀ a b, Tendsto (fun μ : ℝ ↦ S a b μ) atTop (nhds 0) := fun a b ↦ by
    have hterm : ∀ j k : Fin N, Tendsto (fun μ : ℝ ↦
        darbouxW u j a * B j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ)) atTop (nhds 0) :=
      fun j k ↦ by
        have hr : Tendsto (fun μ : ℝ ↦ (((μ + η k)⁻¹ : ℝ) : ℂ)) atTop (nhds 0) := by
          have h0 : Tendsto (fun μ : ℝ ↦ (μ + η k)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
          convert Complex.continuous_ofReal.continuousAt.tendsto.comp h0 using 1
          ext μ; simp
        have heq : (fun μ : ℝ ↦
            darbouxW u j a * B j k * star (darbouxW u k b) / ((μ + η k : ℝ) : ℂ)) =
            fun μ : ℝ ↦ (darbouxW u j a * B j k * star (darbouxW u k b)) *
              (((μ + η k)⁻¹ : ℝ) : ℂ) := by
          ext μ; simp [div_eq_mul_inv]
        rw [heq]; simpa using tendsto_const_nhds.mul hr
    have hsum : Tendsto (fun μ : ℝ ↦ S a b μ) atTop (nhds (∑ _j : Fin N, ∑ _k : Fin N, (0 : ℂ))) :=
      hsum_t Finset.univ _ _ fun j _ ↦ hsum_t Finset.univ _ _ fun k _ ↦ hterm j k
    simpa using hsum
  have hR_lim0 : ∀ a b, Tendsto (fun μ : ℝ ↦ R a b μ) atTop (nhds 0) := fun a b ↦ by
    have hterm : ∀ j k : Fin N, Tendsto (fun μ : ℝ ↦
        darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ) / ((μ + η k : ℝ) : ℂ))
        atTop (nhds 0) := fun j k ↦ by
      have hr : Tendsto (fun μ : ℝ ↦ (((μ + η k)⁻¹ : ℝ) : ℂ)) atTop (nhds 0) := by
        have h0 : Tendsto (fun μ : ℝ ↦ (μ + η k)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
        convert Complex.continuous_ofReal.continuousAt.tendsto.comp h0 using 1
        ext μ; simp
      have heq : (fun μ : ℝ ↦
          darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ) / ((μ + η k : ℝ) : ℂ)) =
          fun μ : ℝ ↦ (darbouxW u j a * B j k * star (darbouxW u k b) * (η k : ℂ)) *
            (((μ + η k)⁻¹ : ℝ) : ℂ) := by
        ext μ; simp [div_eq_mul_inv]
      rw [heq]; simpa using tendsto_const_nhds.mul hr
    have hsum : Tendsto (fun μ : ℝ ↦ R a b μ) atTop (nhds (∑ _j : Fin N, ∑ _k : Fin N, (0 : ℂ))) :=
      hsum_t Finset.univ _ _ fun j _ ↦ hsum_t Finset.univ _ _ fun k _ ↦ hterm j k
    simpa using hsum
  have hμS_lim : ∀ a b, Tendsto (fun μ : ℝ ↦ (μ : ℂ) * S a b μ) atTop (nhds (C a b)) :=
    fun a b ↦ by
      have h1 : Tendsto (fun μ : ℝ ↦ C a b - R a b μ) atTop (nhds (C a b - 0)) :=
        tendsto_const_nhds.sub (hR_lim0 a b)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ using (hS_rel a b μ hμ).symm
  have h01_zero : ∀ μ : ℝ, 0 < μ →
      -(1 - star (S 0 0 μ)) * ((2 * μ + q : ℝ) : ℂ) * S 0 1 μ +
        star (S 1 0 μ) * ((2 * μ - q : ℝ) : ℂ) * (1 - S 1 1 μ) = 0 := fun μ hμ ↦ by
    have hsym := congrFun (congrFun (darbouxPhi_symm N η u q hη_inj hη_pos hu_cond μ hμ) 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      robinH_def, Matrix.diagonal_apply, Fin.sum_univ_two, zero_ne_one, ↓reduceIte, mul_zero,
      zero_add] at hsym
    have hS : ∀ a b, darbouxPhi η u μ a b = (if a = b then 1 else 0) - S a b μ :=
      fun a b ↦ darbouxPhi_apply η u μ a b
    have hs1 : star (1 : ℂ) = 1 := by simp
    rw [hS 0 0, hS 0 1, hS 1 0, hS 1 1] at hsym
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, star_sub, star_neg, hs1] at hsym
    push_cast at hsym ⊢
    linear_combination hsym
  have h_id : ∀ μ : ℝ, 0 < μ →
      (μ : ℂ) * (-(1 - star (S 0 0 μ)) * ((2 * μ + q : ℝ) : ℂ) * S 0 1 μ +
        star (S 1 0 μ) * ((2 * μ - q : ℝ) : ℂ) * (1 - S 1 1 μ)) =
      2 * ((μ : ℂ) * R 0 1 μ - star ((μ : ℂ) * R 1 0 μ)) +
        2 * (star ((μ : ℂ) * S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) -
          star ((μ : ℂ) * S 1 0 μ) * ((μ : ℂ) * S 1 1 μ)) -
        (q : ℂ) * (((μ : ℂ) * S 0 1 μ) + star ((μ : ℂ) * S 1 0 μ)) +
        (q : ℂ) * (star (S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) +
          star ((μ : ℂ) * S 1 0 μ) * S 1 1 μ) := fun μ hμ ↦ by
    have hs01 : (μ : ℂ) * S 0 1 μ = C 0 1 - R 0 1 μ := hS_rel 0 1 μ hμ
    have hs10 : star ((μ : ℂ) * S 1 0 μ) = star (C 1 0) - star (R 1 0 μ) := by
      rw [hS_rel 1 0 μ hμ, star_sub]
    have hs10' : star (C 1 0) = C 0 1 := by rw [hC10_star, hC01]
    have h_conj_μ : star (μ : ℂ) = (μ : ℂ) := by simp
    have hs01_2 : (μ : ℂ) ^ 2 * S 0 1 μ = (μ : ℂ) * C 0 1 - (μ : ℂ) * R 0 1 μ := by
      calc (μ : ℂ) ^ 2 * S 0 1 μ = (μ : ℂ) * ((μ : ℂ) * S 0 1 μ) := by ring
        _ = (μ : ℂ) * (C 0 1 - R 0 1 μ) := by rw [hs01]
        _ = _ := by ring
    have hs10_2 : (μ : ℂ) ^ 2 * star (S 1 0 μ) =
        (μ : ℂ) * C 0 1 - star ((μ : ℂ) * R 1 0 μ) := by
      calc (μ : ℂ) ^ 2 * star (S 1 0 μ)
          = (μ : ℂ) * ((μ : ℂ) * star (S 1 0 μ)) := by ring
        _ = (μ : ℂ) * (star ((μ : ℂ) * S 1 0 μ)) := by rw [star_mul', h_conj_μ]
        _ = (μ : ℂ) * (C 0 1 - star (R 1 0 μ)) := by rw [hs10, hs10']
        _ = (μ : ℂ) * C 0 1 - (μ : ℂ) * star (R 1 0 μ) := by ring
        _ = (μ : ℂ) * C 0 1 - star ((μ : ℂ) * R 1 0 μ) := by rw [star_mul', h_conj_μ]
    have hstar00 : star ((μ : ℂ) * S 0 0 μ) = (μ : ℂ) * star (S 0 0 μ) := by
      rw [star_mul', h_conj_μ]
    have hstar10 : star ((μ : ℂ) * S 1 0 μ) = (μ : ℂ) * star (S 1 0 μ) := by
      rw [star_mul', h_conj_μ]
    have h_split :
        (μ : ℂ) * (-(1 - star (S 0 0 μ)) * ((2 * μ + q : ℝ) : ℂ) * S 0 1 μ +
          star (S 1 0 μ) * ((2 * μ - q : ℝ) : ℂ) * (1 - S 1 1 μ)) =
        -2 * ((μ : ℂ) ^ 2 * S 0 1 μ) + 2 * ((μ : ℂ) ^ 2 * star (S 1 0 μ)) +
          2 * (star ((μ : ℂ) * S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) -
            star ((μ : ℂ) * S 1 0 μ) * ((μ : ℂ) * S 1 1 μ)) -
          (q : ℂ) * (((μ : ℂ) * S 0 1 μ) + star ((μ : ℂ) * S 1 0 μ)) +
          (q : ℂ) * (star (S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) +
            star ((μ : ℂ) * S 1 0 μ) * S 1 1 μ) := by
      rw [hstar00, hstar10]; push_cast; ring
    rw [h_split, hs01_2, hs10_2]; ring
  have hR01_lim : Tendsto (fun μ : ℝ ↦ (μ : ℂ) * R 0 1 μ) atTop (nhds (solfBL η c 0 t)) := by
    have heq : ∑ j : Fin N, ∑ k : Fin N,
        darbouxW u j 0 * B j k * star (darbouxW u k 1) * (η k : ℂ) = solfBL η c 0 t := by
      rw [hfBL_0]
      simp only [darbouxW_def, dotProduct, Matrix.mulVec, solLam_def, Matrix.mul_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Pi.one_apply, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h := hR_lim 0 1
    rwa [heq] at h
  have hR10_lim : Tendsto (fun μ : ℝ ↦ star ((μ : ℂ) * R 1 0 μ)) atTop (nhds (solfLB η c 0 t)) := by
    have heq : star (∑ j : Fin N, ∑ k : Fin N,
        darbouxW u j 1 * B j k * star (darbouxW u k 0) * (η k : ℂ)) = solfLB η c 0 t := by
      rw [hfLB_0]
      simp only [darbouxW_def, Matrix.cons_val_one, Matrix.cons_val_zero, star_sum,
        star_mul', one_mul, star_star, dotProduct, Matrix.mulVec, solLam_def,
        Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.one_apply, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : star (B k j) = B j k := by
        simpa [Matrix.conjTranspose_apply] using
          congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ X j k) hB_H.eq
      have hη_star : star ((η j : ℝ) : ℂ) = (η j : ℂ) := by simp
      rw [hkj, hη_star]; ring
    rw [← heq]
    exact Complex.continuous_conj.continuousAt.tendsto.comp (hR_lim 1 0)
  have hlim_rhs : Tendsto (fun μ : ℝ ↦
      2 * ((μ : ℂ) * R 0 1 μ - star ((μ : ℂ) * R 1 0 μ)) +
        2 * (star ((μ : ℂ) * S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) -
          star ((μ : ℂ) * S 1 0 μ) * ((μ : ℂ) * S 1 1 μ)) -
        (q : ℂ) * (((μ : ℂ) * S 0 1 μ) + star ((μ : ℂ) * S 1 0 μ)) +
        (q : ℂ) * (star (S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) +
          star ((μ : ℂ) * S 1 0 μ) * S 1 1 μ)) atTop
      (nhds (2 * (solfBL η c 0 t - solfLB η c 0 t) +
        2 * (solAlpha η c 0 t * solf η c 0 t - solf η c 0 t * solBeta η c 0 t) -
        (q : ℂ) * (solf η c 0 t + solf η c 0 t))) := by
    have hs00_c : Tendsto (fun μ : ℝ ↦ star ((μ : ℂ) * S 0 0 μ)) atTop
        (nhds (solAlpha η c 0 t)) := by
      rw [← hC00_star]
      exact Complex.continuous_conj.continuousAt.tendsto.comp (hμS_lim 0 0)
    have hs10_c : Tendsto (fun μ : ℝ ↦ star ((μ : ℂ) * S 1 0 μ)) atTop (nhds (solf η c 0 t)) := by
      rw [← hC10_star]
      exact Complex.continuous_conj.continuousAt.tendsto.comp (hμS_lim 1 0)
    have hs00_0c : Tendsto (fun μ : ℝ ↦ star (S 0 0 μ)) atTop (nhds (0 : ℂ)) := by
      convert Complex.continuous_conj.continuousAt.tendsto.comp (hS_lim0 0 0) using 1
      · ext μ; simp
      · simp
    have h01 := hμS_lim 0 1; rw [hC01] at h01
    have h11 := hμS_lim 1 1; rw [hC11] at h11
    have hres := ((((tendsto_const_nhds (x := (2 : ℂ))).mul (hR01_lim.sub hR10_lim)).add
      ((tendsto_const_nhds (x := (2 : ℂ))).mul ((hs00_c.mul h01).sub (hs10_c.mul h11)))).sub
      ((tendsto_const_nhds (x := (q : ℂ))).mul (h01.add hs10_c))).add
      ((tendsto_const_nhds (x := (q : ℂ))).mul ((hs00_0c.mul h01).add (hs10_c.mul (hS_lim0 1 1))))
    simpa [zero_mul, mul_zero, add_zero] using hres
  have hlim0 : Tendsto (fun μ : ℝ ↦
      2 * ((μ : ℂ) * R 0 1 μ - star ((μ : ℂ) * R 1 0 μ)) +
        2 * (star ((μ : ℂ) * S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) -
          star ((μ : ℂ) * S 1 0 μ) * ((μ : ℂ) * S 1 1 μ)) -
        (q : ℂ) * (((μ : ℂ) * S 0 1 μ) + star ((μ : ℂ) * S 1 0 μ)) +
        (q : ℂ) * (star (S 0 0 μ) * ((μ : ℂ) * S 0 1 μ) +
          star ((μ : ℂ) * S 1 0 μ) * S 1 1 μ)) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    rw [← h_id μ hμ, h01_zero μ hμ, mul_zero]
  have hrel : 2 * (solfBL η c 0 t - solfLB η c 0 t) +
      2 * (solAlpha η c 0 t * solf η c 0 t - solf η c 0 t * solBeta η c 0 t) -
      (q : ℂ) * (solf η c 0 t + solf η c 0 t) = 0 :=
    tendsto_nhds_unique hlim_rhs hlim0
  have hfx := (hasDerivAt_solf_x c hη_inj hη_pos 0 t).deriv
  have hU_deriv : deriv (fun x ↦ nSoliton η c x t) 0 =
      -2 * (solfLB η c 0 t - solfBL η c 0 t +
        (solBeta η c 0 t - solAlpha η c 0 t) * solf η c 0 t) := by
    have hfun : (fun x ↦ nSoliton η c x t) = fun x ↦ -2 * solf η c x t :=
      funext fun x ↦ nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos x t
    rw [hfun, deriv_const_mul (-2) (hasDerivAt_solf_x c hη_inj hη_pos 0 t).differentiableAt, hfx]
  rw [hU_deriv, nSoliton_eq_neg_two_mul_solf c hη_inj hη_pos 0 t]
  linear_combination hrel

/-- The $N$-breather with `c_j = robinSolitonCoeff N (η j) q (±1)` solves the half-line
focusing NLS with homogeneous Robin boundary condition $u_x(0, t) + q\,u(0, t) = 0$. -/
theorem nSoliton_isHalfLineRobinNLSSolution {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ) (q : ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) (hq : ∀ j, |q| < 2 * η j)
    (hc : ∀ j, c j = robinSolitonCoeff N (η j) q 1 ∨ c j = robinSolitonCoeff N (η j) q (-1)) :
    IsHalfLineRobinNLSSolution q 0 (fun x ↦ nSoliton η c x 0) (nSoliton η c) :=
  nSoliton_isHalfLineRobin_of_bc c hη_inj hη_pos q (nSoliton_robin_bc c q hη_inj hη_pos hq hc)

/-! ### Part 4: Wall trace quasi-periodicity and frequency independence -/

/-- Exact factorization of the Dirichlet wall trace $U(0,t)$ through `phaseTrace`. -/
theorem nSoliton_zero_eq_phaseTrace {N : ℕ} (η c : Fin N → ℝ) (t : ℝ) :
    nSoliton η c 0 t =
      phaseTrace η c (fun j ↦ Complex.exp (Complex.I * (2 * η j ^ 2 * t : ℝ))) := by
  let z : Fin N → ℂ := fun j ↦ Complex.exp (Complex.I * (2 * η j ^ 2 * t : ℝ))
  have hv1 : ∀ j, solitonVec1 η c 0 t j = (c j : ℂ) * z j := fun j ↦ by
    simp [solitonVec1_apply, solitonPhase_apply, z]
  have hv2 : ∀ j, solitonVec2 η 0 t j = star (z j) := fun j ↦ by
    simp only [solitonVec2_apply, solitonPhase_apply, z, mul_zero, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_zero]
    ring_nf
  have hM : solitonMatrix η c 0 t = phaseSolitonMatrix η c z := by
    ext j k
    rw [solitonMatrix_apply, phaseSolitonMatrix_apply, hv1 j, hv1 k, hv2 j, hv2 k]
    have hden : Complex.I * (η k : ℂ) - star (Complex.I * (η j : ℂ)) =
        Complex.I * ((η j + η k : ℝ) : ℂ) := by simp; ring
    have hstar_c : star (c j : ℂ) = (c j : ℂ) := by simp
    rw [hden, star_mul', hstar_c, star_star]
  simp only [nSoliton_apply, phaseTrace_apply, hM, hv1, hv2, star_star, z]

/-- Explicit adjugate/determinant representation of `phaseTrace η c z` for nonzero phases. -/
theorem phaseTrace_eq_adjugate_ratio {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) {z : Fin N → ℂ}
    (hz : ∀ j, z j ≠ 0) :
    (phaseSolitonMatrix η c z).det ≠ 0 ∧
      phaseTrace η c z =
        2 * Complex.I * (phaseSolitonMatrix η c z).det⁻¹ *
          ∑ j : Fin N, ∑ k : Fin N,
            ((c j : ℂ) * z j) * (phaseSolitonMatrix η c z).adjugate j k * z k := by
  refine ⟨phaseSolitonMatrix_det_ne_zero hη_inj hη_pos hz, ?_⟩
  simp only [phaseTrace_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Continuity of `phaseTrace η c` on the $N$-torus $\{z : \mathrm{Fin}\,N \to \mathbb{C} \mid
\forall j, \|z_j\| = 1\}$. -/
theorem phaseTrace_continuousOn_torus {N : ℕ} {η : Fin N → ℝ} (c : Fin N → ℝ)
    (hη_inj : Function.Injective η) (hη_pos : ∀ j, 0 < η j) :
    ContinuousOn (phaseTrace η c) {z : Fin N → ℂ | ∀ j, ‖z j‖ = 1} := by
  have hcont_sum : ∀ {ι : Type} [DecidableEq ι] (T : Finset ι)
      (F : ι → (Fin N → ℂ) → ℂ), (∀ i ∈ T, Continuous (F i)) →
      Continuous (fun z ↦ ∑ i ∈ T, F i z) := by
    intro ι _ T F hF
    induction T using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a T)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hcont_prod : ∀ {ι : Type} [DecidableEq ι] (T : Finset ι)
      (F : ι → (Fin N → ℂ) → ℂ), (∀ i ∈ T, Continuous (F i)) →
      Continuous (fun z ↦ ∏ i ∈ T, F i z) := by
    intro ι _ T F hF
    induction T using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a T ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hF a (Finset.mem_insert_self a T)).mul
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hcontOn_sum : ∀ {ι : Type} [DecidableEq ι] (T : Finset ι)
      (F : ι → (Fin N → ℂ) → ℂ) (S : Set (Fin N → ℂ)),
      (∀ i ∈ T, ContinuousOn (F i) S) →
      ContinuousOn (fun z ↦ ∑ i ∈ T, F i z) S := by
    intro ι _ T F S hF
    induction T using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a T)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  have hM_cont : ∀ j k, Continuous (fun z : Fin N → ℂ ↦ phaseSolitonMatrix η c z j k) :=
    fun j k ↦ by simp only [phaseSolitonMatrix_apply]; fun_prop
  have hdet_cont : Continuous (fun z : Fin N → ℂ ↦ (phaseSolitonMatrix η c z).det) := by
    rw [show (fun z ↦ (phaseSolitonMatrix η c z).det) = fun z ↦
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin N, phaseSolitonMatrix η c z (σ i) i from
      funext fun z ↦ by simp [Matrix.det_apply']]
    exact hcont_sum Finset.univ _ fun σ _ ↦ continuous_const.mul
      (hcont_prod Finset.univ _ fun i _ ↦ hM_cont (σ i) i)
  have hadj_cont : ∀ j k,
      Continuous (fun z : Fin N → ℂ ↦ (phaseSolitonMatrix η c z).adjugate j k) :=
    fun j k ↦ by
      rw [show (fun z ↦ (phaseSolitonMatrix η c z).adjugate j k) = fun z ↦
          ((phaseSolitonMatrix η c z).updateRow k (Pi.single j (1 : ℂ))).det from
        funext fun z ↦ Matrix.adjugate_apply _ j k]
      rw [show (fun z ↦ ((phaseSolitonMatrix η c z).updateRow k (Pi.single j (1 : ℂ))).det) =
          fun z ↦ ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin N,
              ((phaseSolitonMatrix η c z).updateRow k (Pi.single j (1 : ℂ))) (σ i) i from
        funext fun z ↦ by simp [Matrix.det_apply']]
      refine hcont_sum Finset.univ _ fun σ _ ↦ continuous_const.mul
        (hcont_prod Finset.univ _ fun i _ ↦ ?_)
      by_cases hi : σ i = k
      · simp_rw [hi, Matrix.updateRow_self]; exact continuous_const
      · simp_rw [Matrix.updateRow_ne hi]; exact hM_cont (σ i) i
  have htorus_ne : ∀ z ∈ {z : Fin N → ℂ | ∀ j, ‖z j‖ = 1},
      (phaseSolitonMatrix η c z).det ≠ 0 := fun z hz ↦
    phaseSolitonMatrix_det_ne_zero hη_inj hη_pos fun j ↦
      norm_ne_zero_iff.mp (by rw [hz j]; norm_num)
  have hcont_inv : ContinuousOn (fun z : Fin N → ℂ ↦ (phaseSolitonMatrix η c z).det⁻¹)
      {z : Fin N → ℂ | ∀ j, ‖z j‖ = 1} :=
    ContinuousOn.inv₀ hdet_cont.continuousOn htorus_ne
  have hcont_rhs : ContinuousOn (fun z : Fin N → ℂ ↦
      2 * Complex.I * (phaseSolitonMatrix η c z).det⁻¹ *
        ∑ j : Fin N, ∑ k : Fin N,
          ((c j : ℂ) * z j) * (phaseSolitonMatrix η c z).adjugate j k * z k)
      {z : Fin N → ℂ | ∀ j, ‖z j‖ = 1} :=
    (continuousOn_const.mul hcont_inv).mul
      (hcontOn_sum Finset.univ _ _ fun j _ ↦ hcontOn_sum Finset.univ _ _ fun k _ ↦
        (((continuous_const.mul (continuous_apply j)).mul (hadj_cont j k)).mul
          (continuous_apply k)).continuousOn)
  refine hcont_rhs.congr fun z hz ↦ ?_
  exact (phaseTrace_eq_adjugate_ratio c hη_inj hη_pos
    fun j ↦ norm_ne_zero_iff.mp (by rw [hz j]; norm_num)).2

/-- Existence of $N$ strictly decreasing parameters $\eta_0 > \dots > \eta_{N-1} \in (a, b)$
whose soliton temporal frequencies $\omega_j = 2\eta_j^2$ are $\mathbb{Q}$-linearly
independent. -/
theorem exists_linearIndependent_frequencies (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ η : Fin N → ℝ, StrictAnti η ∧ (∀ j, η j ∈ Ioo a b) ∧
      LinearIndependent ℚ (fun j ↦ 2 * (η j) ^ 2) := by
  have h2ab : 2 * a ^ 2 < 2 * b ^ 2 := by nlinarith
  have hex : ∀ n : ℕ, ∃ w : Fin n → ℝ,
      (∀ j, w j ∈ Ioo (2 * a ^ 2) (2 * b ^ 2)) ∧ LinearIndependent ℚ w := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨w, hw_mem, hw_li⟩ := ih
      let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w)
      have hmem : ∀ x ∈ S, ∃ c : Fin n → ℚ, x = ∑ i : Fin n, c i • w i := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact ⟨fun j ↦ if j = i then 1 else 0, by simp⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ ih1 ih2 =>
          obtain ⟨c1, rfl⟩ := ih1
          obtain ⟨c2, rfl⟩ := ih2
          exact ⟨c1 + c2, by simp [add_smul, Finset.sum_add_distrib]⟩
        | smul a _ _ ih =>
          obtain ⟨c, rfl⟩ := ih
          exact ⟨fun i ↦ a * c i, by simp [Finset.smul_sum, mul_smul]⟩
      let φ : (Fin n → ℚ) → S := fun c ↦
        ⟨∑ i : Fin n, c i • w i, S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
        obtain ⟨c, rfl⟩ := hmem x hx
        exact ⟨c, rfl⟩
      have : Countable S := hφ_surj.countable
      have hIoo_unc : Uncountable (Ioo (2 * a ^ 2) (2 * b ^ 2)) := by
        rw [← not_countable_iff]
        intro hcnt
        have hle := Cardinal.mk_le_aleph0_iff.mpr hcnt
        rw [Cardinal.mk_Ioo_real h2ab] at hle
        exact Cardinal.aleph0_lt_continuum.not_ge hle
      obtain ⟨y, hy⟩ : ∃ y ∈ Ioo (2 * a ^ 2) (2 * b ^ 2), y ∉ S := by
        by_contra h
        push Not at h
        have hinj : Function.Injective
            (fun x : Ioo (2 * a ^ 2) (2 * b ^ 2) ↦ (⟨x.1, h x.1 x.2⟩ : S)) :=
          fun x₁ x₂ hx ↦ Subtype.ext (congrArg (fun z : S ↦ (z : ℝ)) hx)
        exact absurd hinj.countable (not_countable_iff.mpr hIoo_unc)
      refine ⟨Fin.snoc w y, fun j ↦ Fin.lastCases (by simpa using hy.1)
        (fun i ↦ by simpa using hw_mem i) j, ?_⟩
      refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
      have hsum : (∑ i : Fin n, g (Fin.castSucc i) • w i) + g (Fin.last n) • y = 0 := by
        simpa [Fin.sum_univ_castSucc] using hg
      have hglast : g (Fin.last n) = 0 := by
        by_contra hgn
        have hyS : y ∈ S := by
          have hy_eq : y = (-g (Fin.last n))⁻¹ • ∑ i : Fin n, g (Fin.castSucc i) • w i := by
            have h1 : g (Fin.last n) • y = -∑ i : Fin n, g (Fin.castSucc i) • w i :=
              eq_neg_of_add_eq_zero_right hsum
            rw [← inv_smul_smul₀ (neg_ne_zero.mpr hgn) y]
            rw [neg_smul, h1]
            simp only [neg_neg]
          rw [hy_eq]
          exact S.smul_mem _ (S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
        exact hy.2 hyS
      have hwsum : ∑ i : Fin n, g (Fin.castSucc i) • w i = 0 := by
        simpa [hglast] using hsum
      have hgcast : ∀ i : Fin n, g (Fin.castSucc i) = 0 :=
        Fintype.linearIndependent_iff.mp hw_li _ hwsum
      exact Fin.lastCases hglast hgcast j
  obtain ⟨w, hw_mem, hw_li⟩ := hex N
  let T : Finset ℝ := Finset.univ.image w
  have hT_card : T.card = N := by
    rw [Finset.card_image_of_injective _ hw_li.injective, Finset.card_fin]
  let e : Fin N ≃o T := T.orderIsoOfFin hT_card
  let w' : Fin N → ℝ := fun j ↦ (e (Fin.rev j)).1
  have hw'_anti : StrictAnti w' := fun i j hij ↦ e.strictMono (Fin.rev_lt_rev.mpr hij)
  have hw'_mem : ∀ j, w' j ∈ Ioo (2 * a ^ 2) (2 * b ^ 2) := fun j ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e (Fin.rev j)).2
    dsimp [w']; rw [← hk]; exact hw_mem k
  have hw'_li : LinearIndependent ℚ w' := by
    choose σ hσ using fun j : Fin N ↦ Finset.mem_image.mp (e (Fin.rev j)).2
    have hσ_inj : Function.Injective σ := fun i j hij ↦ by
      have heq : w' i = w' j := by dsimp [w']; rw [← (hσ i).2, ← (hσ j).2, hij]
      exact hw'_anti.injective heq
    have hw'_eq : w' = w ∘ σ := funext fun j ↦ (hσ j).2.symm
    exact hw'_eq.symm ▸ hw_li.comp σ hσ_inj
  refine ⟨fun j ↦ Real.sqrt (w' j / 2), fun i j hij ↦ ?_, fun j ↦ ?_, ?_⟩
  · exact Real.sqrt_lt_sqrt (by linarith [(hw'_mem j).1, sq_nonneg a]) (by linarith [hw'_anti hij])
  · obtain ⟨hlo, hhi⟩ := hw'_mem j
    have hpos : 0 < w' j / 2 := by linarith [sq_nonneg a]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq ha.le]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    · rw [← Real.sqrt_sq (ha.le.trans hab.le)]; exact Real.sqrt_lt_sqrt hpos.le (by linarith)
  · have heq : (fun j ↦ 2 * (Real.sqrt (w' j / 2)) ^ 2) = w' := funext fun j ↦ by
      rw [Real.sq_sqrt (by linarith [(hw'_mem j).1, sq_nonneg a])]; ring
    rwa [heq]

/-- Arbitrarily small initial-data perturbations of a Robin-compatible $1$-soliton can produce
a non-decaying difference along the wall $x = 0$ as $t \to \infty$. -/
theorem robin_wall_trace_nondecaying_perturbation {q η s ε : ℝ} (hq : |q| < 2 * η)
    (hs : s = 1 ∨ s = -1) (hε : 0 < ε) :
    ∃ η' : ℝ, η' ≠ η ∧ |q| < 2 * η' ∧
      (let c := robinSolitonCoeff 1 η q s
       let c' := robinSolitonCoeff 1 η' q s
       (∀ x ≥ 0, ‖nSoliton ![η] ![c] x 0 - nSoliton ![η'] ![c'] x 0‖ < ε) ∧
       (∃ δ > 0, ∀ T : ℝ, ∃ t ≥ T,
         δ ≤ ‖nSoliton ![η] ![c] 0 t - nSoliton ![η'] ![c'] 0 t‖)) := by
  have hq_bds := abs_lt.mp hq
  have hη : 0 < η := by linarith
  let f : ℝ → ℝ → ℝ := fun r x ↦
    -s * (2 * r) * (Real.cosh (2 * r * x + Real.log |robinSolitonCoeff 1 r q s|))⁻¹
  have hf_eq : ∀ r x t : ℝ, |q| < 2 * r →
      nSoliton ![r] ![robinSolitonCoeff 1 r q s] x t =
        ((f r x : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * r ^ 2 * t : ℝ)) := by
    intro r x t hr
    have hr_pos : 0 < r := by linarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2]
    have hc_ne : robinSolitonCoeff 1 r q s ≠ 0 := robinSolitonCoeff_ne_zero hr hs
    have hsgn : Real.sign (robinSolitonCoeff 1 r q s) = s := sign_robinSolitonCoeff hr hs
    rw [nSoliton_one_eq (by simpa using hr_pos) (by simpa using hc_ne) x t]
    simp only [Matrix.cons_val_zero, hsgn, f]
  have hcosh_bound : ∀ y : ℝ, (Real.cosh y)⁻¹ ≤ 2 * Real.exp (-y) := fun y ↦ by
    have h1 : Real.exp y / 2 ≤ Real.cosh y := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
    have h2 : (Real.cosh y)⁻¹ ≤ (Real.exp y / 2)⁻¹ := inv_anti₀ (by positivity) h1
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg] at h2
    exact h2
  have hlog_bd : ∀ r ∈ Icc η (η + 1),
      |robinSolitonCoeff 1 r q s|⁻¹ ≤ Real.sqrt ((2 * (η + 1) + |q|) / (2 * η - |q|)) :=
    fun r hr ↦ by
      have hr1 : η ≤ r := hr.1
      have hr2 : r ≤ η + 1 := hr.2
      have hq_r : |q| < 2 * r := lt_of_lt_of_le hq (by linarith)
      have hnum : 0 < 2 * r + q := by linarith [(abs_lt.mp hq_r).1]
      have hden : 0 < 2 * r - q := by linarith [(abs_lt.mp hq_r).2]
      have h1 : |robinSolitonCoeff 1 r q s| = Real.sqrt ((2 * r + q) / (2 * r - q)) := by
        rw [robinSolitonCoeff_apply, abs_mul]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs1, one_mul, show ((-1 : ℝ) ^ ((1 : ℕ) + 1) / 2 : ℝ) = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [h1, ← Real.sqrt_inv, inv_div]
      refine Real.sqrt_le_sqrt ?_
      have hden_lo : 2 * η - |q| ≤ 2 * r + q := by linarith [neg_abs_le q]
      have hnum_hi : 2 * r - q ≤ 2 * (η + 1) + |q| := by linarith [neg_le_abs q]
      exact div_le_div₀ (by linarith [abs_nonneg q]) hnum_hi (by linarith) hden_lo
  let Ctail : ℝ := 4 * (η + 1) * Real.sqrt ((2 * (η + 1) + |q|) / (2 * η - |q|))
  have hCtail_pos : 0 < Ctail := by
    have h1 : 0 < 2 * η - |q| := by linarith
    have h2 : 0 < 2 * (η + 1) + |q| := by linarith [abs_nonneg q]
    have h3 : 0 < Real.sqrt ((2 * (η + 1) + |q|) / (2 * η - |q|)) :=
      Real.sqrt_pos.mpr (div_pos h2 h1)
    positivity
  have htail : ∀ r ∈ Icc η (η + 1), ∀ x ≥ 0,
      |f r x| ≤ Ctail * Real.exp (-2 * η * x) := fun r hr x hx ↦ by
    have hq_r : |q| < 2 * r := lt_of_lt_of_le hq (by linarith [hr.1])
    have hr_pos : 0 < r := by linarith [(abs_lt.mp hq_r).1, (abs_lt.mp hq_r).2]
    have hc_ne : robinSolitonCoeff 1 r q s ≠ 0 := robinSolitonCoeff_ne_zero hq_r hs
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hc_pos : 0 < |robinSolitonCoeff 1 r q s| := abs_pos.mpr hc_ne
    calc |f r x|
        = 2 * r * (Real.cosh (2 * r * x + Real.log |robinSolitonCoeff 1 r q s|))⁻¹ := by
          simp only [f, abs_mul, abs_neg, hs1, one_mul, abs_of_pos hr_pos,
            abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]; norm_num
      _ ≤ 2 * r * (2 * Real.exp (-(2 * r * x + Real.log |robinSolitonCoeff 1 r q s|))) :=
          mul_le_mul_of_nonneg_left (hcosh_bound _) (by positivity)
      _ = 4 * r * |robinSolitonCoeff 1 r q s|⁻¹ * Real.exp (-2 * r * x) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hc_pos,
            ← Real.exp_neg]
          ring
      _ ≤ Ctail * Real.exp (-2 * η * x) := by
          have he : Real.exp (-2 * r * x) ≤ Real.exp (-2 * η * x) :=
            Real.exp_le_exp.mpr (by nlinarith [hr.1])
          exact mul_le_mul
            (mul_le_mul (by linarith [hr.2]) (hlog_bd r hr) (by positivity) (by linarith))
            he (Real.exp_pos _).le hCtail_pos.le
  obtain ⟨R, hR_pos, hR_bd⟩ : ∃ R > 0, Ctail * Real.exp (-2 * η * R) < ε / 3 := by
    have hr_neg : -2 * η < 0 := by linarith
    have hlim : Tendsto (fun x : ℝ ↦ Ctail * Real.exp (-2 * η * x)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Ctail * Real.exp ((-2 * η) * x)) atTop (nhds (Ctail * 0)) :=
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr_neg)).const_mul Ctail
      simpa [mul_assoc] using h0
    obtain ⟨R₀, hR₀⟩ :=
      Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 3) (by positivity))
    refine ⟨max R₀ 1, by positivity, hR₀ _ (le_max_left _ _)⟩
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc η (η + 1) ×ˢ Icc 0 R) := by
    refine ContinuousOn.mul
      (ContinuousOn.mul continuousOn_const (continuous_fst.continuousOn.const_mul _)) ?_
    refine ContinuousOn.inv₀ (Real.continuous_cosh.comp_continuousOn ?_)
      fun p _ ↦ (Real.cosh_pos _).ne'
    refine (continuous_fst.continuousOn.const_mul _ |>.mul continuous_snd.continuousOn).add ?_
    refine ContinuousOn.log ?_ fun p hp ↦ ?_
    · refine ContinuousOn.abs ?_
      refine ContinuousOn.congr ?_ fun p _ ↦ by
        rw [robinSolitonCoeff_apply,
          show ((-1 : ℝ) ^ ((1 : ℕ) + 1) / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      refine continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ?_)
      exact (continuous_fst.continuousOn.const_mul _ |>.add continuousOn_const).div
        (continuous_fst.continuousOn.const_mul _ |>.sub continuousOn_const)
        fun p hp ↦ by
          have hp1 : |q| < 2 * p.1 := lt_of_lt_of_le hq (by linarith [hp.1.1])
          linarith [(abs_lt.mp hp1).2]
    · have hp1 : |q| < 2 * p.1 := lt_of_lt_of_le hq (by linarith [hp.1.1])
      exact (abs_pos.mpr (robinSolitonCoeff_ne_zero hp1 hs)).ne'
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  let η' : ℝ := η + min (δ₀ / 2) 1
  have hη'_gt : η < η' := by dsimp [η']; linarith [lt_min (half_pos hδ₀_pos) one_pos]
  have hη'_mem : η' ∈ Icc η (η + 1) :=
    ⟨hη'_gt.le, by dsimp [η']; linarith [min_le_right (δ₀ / 2) 1]⟩
  have hη_mem : η ∈ Icc η (η + 1) := ⟨le_rfl, by linarith⟩
  have hq' : |q| < 2 * η' := lt_of_lt_of_le hq (by linarith [hη'_gt])
  refine ⟨η', hη'_gt.ne', hq', fun x hx ↦ ?_, |f η 0|, ?_, fun T ↦ ?_⟩
  · rw [hf_eq η x 0 hq, hf_eq η' x 0 hq']
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    by_cases hxR : x ≤ R
    · refine lt_trans (hδ₀ (η, x) ⟨hη_mem, hx, hxR⟩ (η', x) ⟨hη'_mem, hx, hxR⟩ ?_) (by linarith)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      refine ⟨?_, hδ₀_pos⟩
      dsimp [η']
      rw [show η - (η + min (δ₀ / 2) 1) = -min (δ₀ / 2) 1 by ring, abs_neg,
        abs_of_pos (lt_min (half_pos hδ₀_pos) one_pos)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
    · push Not at hxR
      have hexp : Real.exp (-2 * η * x) ≤ Real.exp (-2 * η * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 := (htail η hη_mem x hx).trans (mul_le_mul_of_nonneg_left hexp hCtail_pos.le)
      have h2 := (htail η' hη'_mem x hx).trans (mul_le_mul_of_nonneg_left hexp hCtail_pos.le)
      calc |f η x - f η' x| ≤ |f η x| + |f η' x| := abs_sub _ _
        _ ≤ Ctail * Real.exp (-2 * η * R) + Ctail * Real.exp (-2 * η * R) := add_le_add h1 h2
        _ < ε := by linarith
  · simp only [f, abs_mul, abs_neg, abs_of_pos hη, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs1, one_mul]; positivity
  · have hΔ : 0 < 4 * η' ^ 2 - 4 * η ^ 2 := by nlinarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((T * (4 * η' ^ 2 - 4 * η ^ 2) / Real.pi - 1) / 2)
    let t : ℝ := ((2 * (k : ℝ) + 1) * Real.pi) / (4 * η' ^ 2 - 4 * η ^ 2)
    have ht_ge : T ≤ t := by
      have hk1 : T * (4 * η' ^ 2 - 4 * η ^ 2) / Real.pi - 1 < 2 * (k : ℝ) := by
        have h := (div_lt_iff₀ (zero_lt_two' ℝ)).mp hk
        linarith
      have hk2 : T * (4 * η' ^ 2 - 4 * η ^ 2) < (2 * (k : ℝ) + 1) * Real.pi := by
        have h := (div_lt_iff₀ Real.pi_pos).mp (sub_lt_iff_lt_add.mp hk1)
        linarith
      exact (le_div_iff₀ hΔ).mpr hk2.le
    refine ⟨t, ht_ge, ?_⟩
    rw [hf_eq η 0 t hq, hf_eq η' 0 t hq']
    have hexp_t : Complex.exp (Complex.I * (4 * η' ^ 2 * t : ℝ)) =
        -Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ)) := by
      have hΔ1 : η' ^ 2 - η ^ 2 ≠ 0 := by linarith
      have hangle : (4 * η' ^ 2 * t : ℝ) =
          4 * η ^ 2 * t + ((2 * (k : ℝ) + 1) * Real.pi) := by
        dsimp [t]; field_simp [hΔ1]; ring
      rw [hangle, Complex.ofReal_add, mul_add, Complex.exp_add]
      have hpi_k : Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) = -1 := by
        rw [show Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
            k • (2 * Real.pi * Complex.I) + Real.pi * Complex.I from by
              push_cast; simp [nsmul_eq_mul]; ring,
          Complex.exp_add, Complex.exp_nsmul, Complex.exp_two_pi_mul_I, one_pow,
          Complex.exp_pi_mul_I, one_mul]
      rw [hpi_k]; ring
    rw [hexp_t, show ((f η 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ)) -
        ((f η' 0 : ℝ) : ℂ) * (-Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ))) =
        ((f η 0 + f η' 0 : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * η ^ 2 * t : ℝ)) by
          push_cast; ring,
      norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsame : 0 ≤ f η 0 * f η' 0 := by
      simp only [f]
      have hs2 : (-s) * (-s) = 1 := by rcases hs with rfl | rfl <;> norm_num
      have h1 : 0 < (Real.cosh (2 * η * 0 + Real.log |robinSolitonCoeff 1 η q s|))⁻¹ :=
        inv_pos.mpr (Real.cosh_pos _)
      have h2 : 0 < (Real.cosh (2 * η' * 0 + Real.log |robinSolitonCoeff 1 η' q s|))⁻¹ :=
        inv_pos.mpr (Real.cosh_pos _)
      have hprod :
          (-s * (2 * η) * (Real.cosh (2 * η * 0 + Real.log |robinSolitonCoeff 1 η q s|))⁻¹) *
            (-s * (2 * η') * (Real.cosh (2 * η' * 0 + Real.log |robinSolitonCoeff 1 η' q s|))⁻¹) =
          ((-s) * (-s)) * (4 * η * η' *
            (Real.cosh (2 * η * 0 + Real.log |robinSolitonCoeff 1 η q s|))⁻¹ *
            (Real.cosh (2 * η' * 0 + Real.log |robinSolitonCoeff 1 η' q s|))⁻¹) := by ring
      rw [hprod, hs2, one_mul]
      positivity
    have habs_add : |f η 0| + |f η' 0| = |f η 0 + f η' 0| := by
      rcases le_total 0 (f η 0) with h1 | h1 <;> rcases le_total 0 (f η' 0) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
      · have h0 : f η 0 = 0 ∨ f η' 0 = 0 :=
          mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos h1 h2) hsame)
        rcases h0 with h0 | h0 <;> simp [h0]
      · have h0 : f η 0 = 0 ∨ f η' 0 = 0 :=
          mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg h1 h2) hsame)
        rcases h0 with h0 | h0 <;> simp [h0]
      · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)]; ring
    rw [← habs_add]
    linarith [abs_nonneg (f η' 0)]

end Papers.arxiv_2611_11230


