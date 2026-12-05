module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.DeterminantResponse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Failure of Isotropic Determinant Response Without Extra Lattice Units

This module formalizes Remark 3.7 of Michel Planat's paper
*Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries: A Square Parent
Manifold for a Qubit and a Hexagonal Qutrit Manifold* (`arXiv:2608.16501v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_16501.twoIModulus`:
  the purely imaginary rectangular modulus $\tau = 2\mathrm{i} \in \mathbb{H}$.
- `Papers.arxiv_2608_16501.hessian_logZetaDet_twoI_half_ne`:
  **Remark 3.7**: failure of the isotropic Hessian identity
  $-\mathrm{Hess}_a \log D_\tau = 2\pi(\Im\tau)G_\tau^{-1}$ at $\tau = 2\mathrm{i}$ and
  $a = (1/2, 1/2)$, where only order-two inversion $a \mapsto -a$ fixes the holonomy.
-/

public section

open Complex Real Filter Topology UpperHalfPlane Matrix
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### Non-Isotropy of the Determinant Hessian at $\tau = 2\mathrm{i}$ (`rem:not-general`) -/

/-- The purely imaginary rectangular modulus $\tau = 2\mathrm{i} \in \mathbb{H}$. -/
@[expose] noncomputable def twoIModulus : ℍ :=
  imaginaryModulus (by norm_num : (0 : ℝ) < 2)

lemma twoIModulus_def :
    twoIModulus = imaginaryModulus (by norm_num : (0 : ℝ) < 2) := rfl

@[simp]
lemma twoIModulus_re : twoIModulus.re = 0 := by
  rw [twoIModulus_def, imaginaryModulus_re]

@[simp]
lemma twoIModulus_im : twoIModulus.im = 2 := by
  rw [twoIModulus_def, imaginaryModulus_im]

private lemma quad_twoIModulus_e0 :
    (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (invGramMatrix twoIModulus *ᵥ ![1, 0]) = 1 := by
  rw [invGramMatrix_def]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, mat2_00, mat2_01, mat2_10, mat2_11,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, twoIModulus_re, twoIModulus_im,
    Complex.normSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma exp_add_exp_neg_sub_two_le {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u + Real.exp (-u) - 2 ≤ 2 * u ^ 2 := by
  have hb1 := Real.exp_bound (x := u) (n := 2) hu (by decide)
  have hu_neg : |-u| ≤ 1 := by rwa [abs_neg]
  have hb2 := Real.exp_bound (x := -u) (n := 2) hu_neg (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hb1 hb2
  have h1 := (abs_le.mp hb1).2
  have h2 := (abs_le.mp hb2).2
  have habs2 : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [abs_neg, habs2] at h2
  rw [habs2] at h1
  norm_num at h1 h2
  linarith [sq_nonneg u]

private lemma log_symm_ratio_le {x u : ℝ} (hx : 0 ≤ x) (hu : |u| ≤ 1) :
    Real.log ((1 + x * Real.exp u) * (1 + x * Real.exp (-u)) / (1 + x) ^ 2) ≤ 2 * x * u ^ 2 := by
  have hnum_pos : 0 < (1 + x * Real.exp u) * (1 + x * Real.exp (-u)) := by positivity
  have hden_pos : 0 < (1 + x) ^ 2 := by positivity
  have hratio_pos : 0 < (1 + x * Real.exp u) * (1 + x * Real.exp (-u)) / (1 + x) ^ 2 :=
    div_pos hnum_pos hden_pos
  have hlog_le :
      Real.log ((1 + x * Real.exp u) * (1 + x * Real.exp (-u)) / (1 + x) ^ 2) ≤
        (1 + x * Real.exp u) * (1 + x * Real.exp (-u)) / (1 + x) ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hexp_mul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff_eq :
      (1 + x * Real.exp u) * (1 + x * Real.exp (-u)) / (1 + x) ^ 2 - 1 =
        (x / (1 + x) ^ 2) * (Real.exp u + Real.exp (-u) - 2) := by
    have hden_ne : (1 + x) ^ 2 ≠ 0 := hden_pos.ne'
    field_simp [hden_ne]
    calc (1 + x * Real.exp u) * (1 + x * Real.exp (-u)) - (1 + x) ^ 2
      _ = x * (Real.exp u + Real.exp (-u) - 2) + x ^ 2 * (Real.exp u * Real.exp (-u) - 1) := by
          ring
      _ = x * (Real.exp u + Real.exp (-u) - 2) := by rw [hexp_mul]; ring
  have hden_ge : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have hfrac_le : x / (1 + x) ^ 2 ≤ x := div_le_self hx hden_ge
  have hcosh_nonneg : 0 ≤ Real.exp u + Real.exp (-u) - 2 := by
    have hsq : 0 ≤ (Real.exp u - 1) ^ 2 * Real.exp (-u) := by positivity
    have hid : (Real.exp u - 1) ^ 2 * Real.exp (-u) = Real.exp u + Real.exp (-u) - 2 := by
      calc (Real.exp u - 1) ^ 2 * Real.exp (-u)
        _ = Real.exp u * (Real.exp u * Real.exp (-u)) - 2 * (Real.exp u * Real.exp (-u)) +
              Real.exp (-u) := by ring
        _ = Real.exp u + Real.exp (-u) - 2 := by rw [hexp_mul]; ring
    linarith
  have hbound1 :
      (x / (1 + x) ^ 2) * (Real.exp u + Real.exp (-u) - 2) ≤
        x * (Real.exp u + Real.exp (-u) - 2) :=
    mul_le_mul_of_nonneg_right hfrac_le hcosh_nonneg
  have hbound2 : x * (Real.exp u + Real.exp (-u) - 2) ≤ x * (2 * u ^ 2) :=
    mul_le_mul_of_nonneg_left (exp_add_exp_neg_sub_two_le hu) hx
  linarith

private lemma summable_exp_odd_two_pi :
    Summable (fun m : ℕ ↦ Real.exp (-2 * Real.pi * (2 * (m : ℝ) + 1))) := by
  have hgeom : Summable (fun m : ℕ ↦ Real.exp (-2 * Real.pi) * (Real.exp (-4 * Real.pi)) ^ m) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
  refine hgeom.congr fun m ↦ ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private lemma tsum_exp_odd_two_pi_le :
    (∑' m : ℕ, Real.exp (-2 * Real.pi * (2 * (m : ℝ) + 1))) ≤ 1 / 239 := by
  have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hexp6 : (240 : ℝ) ≤ Real.exp (2 * Real.pi) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 2 * Real.pi) (by positivity) 7
    have hpow : ∑ i ∈ Finset.range 7, (6 : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range 7, (2 * Real.pi) ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by gcongr
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum hpow
    norm_num at hpow; linarith
  let r : ℝ := Real.exp (-4 * Real.pi)
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_eq : r = (Real.exp (2 * Real.pi))⁻¹ ^ 2 := by
    simp only [r, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hr_le : r ≤ 1 / 57600 := by
    rw [hr_eq]
    have hinv : (Real.exp (2 * Real.pi))⁻¹ ≤ 1 / 240 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp6
    calc (Real.exp (2 * Real.pi))⁻¹ ^ 2 ≤ (1 / 240 : ℝ) ^ 2 := by gcongr
      _ = 1 / 57600 := by norm_num
  have hterm (m : ℕ) :
      Real.exp (-2 * Real.pi * (2 * (m : ℝ) + 1)) = Real.exp (-2 * Real.pi) * r ^ m := by
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg (by linarith)]
  have ha_le : Real.exp (-2 * Real.pi) ≤ 1 / 240 := by
    rw [show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp6
  calc Real.exp (-2 * Real.pi) * (1 - r)⁻¹
    _ ≤ (1 / 240) * (57599 / 57600)⁻¹ :=
        mul_le_mul ha_le (inv_anti₀ (by norm_num) (by linarith))
          (inv_nonneg.mpr (by linarith)) (by norm_num)
    _ ≤ 1 / 239 := by norm_num

private noncomputable def oddExpFactor (s : ℝ) (m : ℕ) : ℝ :=
  1 + Real.exp (-2 * Real.pi * (2 * (m : ℝ) + 1)) * Real.exp (4 * Real.pi * s)

private lemma one_le_oddExpFactor (s : ℝ) (m : ℕ) : 1 ≤ oddExpFactor s m :=
  le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

private lemma pos_oddExpFactor (s : ℝ) (m : ℕ) : 0 < oddExpFactor s m :=
  by linarith [one_le_oddExpFactor s m]

private lemma summable_log_oddExpFactor (s : ℝ) :
    Summable (fun m : ℕ ↦ Real.log (oddExpFactor s m)) := by
  refine (summable_exp_odd_two_pi.mul_right (Real.exp (4 * Real.pi * s))).of_nonneg_of_le
    (fun m ↦ Real.log_nonneg (one_le_oddExpFactor s m)) fun m ↦ ?_
  have hle := Real.log_le_sub_one_of_pos (pos_oddExpFactor s m)
  simp only [oddExpFactor] at hle ⊢
  linarith

private lemma jacobiTheta1_div_eta_eq_qTheta (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ) =
      -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
        TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))
          (Complex.exp (-2 * Real.pi * Complex.I * ζ)) := by
  let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  let w := Complex.exp (2 * Real.pi * Complex.I * ζ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hmA : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hmB := TauCeti.multipliable_one_sub_pow_mul hq w
  have hmC := TauCeti.multipliable_one_sub_pow_mul hq w⁻¹
  have hprod_ne : (∏' k : ℕ, (1 - q ^ (k + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq
  have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hw_inv : Complex.exp (-2 * Real.pi * Complex.I * ζ) = w⁻¹ := by
    simp only [w, ← Complex.exp_neg]; congr 1; ring
  have hsplit : (∏' k : ℕ,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ))) =
      (∏' k : ℕ, (1 - q ^ (k + 1))) *
        ∏' k : ℕ, (1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w) := by
    have hterm : (fun k : ℕ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ))) =
        fun k : ℕ ↦ (1 - q ^ (k + 1)) * ((1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w)) := by
      ext k
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ)) = q ^ (k + 1) := by
        simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w := by rw [Complex.exp_add, h1]
      have h3 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w⁻¹ := by
        rw [sub_eq_add_neg, Complex.exp_add, h1, ← hw_inv]; congr 2; ring
      rw [h1, h2, h3]; ring
    rw [hterm, hmA.tprod_mul (hmC.mul hmB)]
  rw [jacobiTheta1_eq_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hsplit,
    TauCeti.qTheta_def, hw_inv, inv_inv]
  change (-Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) * (1 - w⁻¹) *
      ((∏' k : ℕ, (1 - q ^ (k + 1))) *
        ∏' k : ℕ, (1 - q ^ (k + 1) * w⁻¹) * (1 - q ^ (k + 1) * w))) /
    (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) * ∏' k : ℕ, (1 - q ^ (k + 1))) =
    -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
      ((1 - w⁻¹) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w))
  have hexp_split : Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) =
      Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 6 + ζ)) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]
  field_simp [hprod_ne, hexp_ne]

private noncomputable def oddExpProd (s : ℝ) : ℂ :=
  ((Real.exp (∑' m : ℕ, Real.log (oddExpFactor s m)) : ℝ) : ℂ)

private lemma qTheta_twoI_curve_eq (t : ℝ) :
    TauCeti.qTheta (Real.exp (-4 * Real.pi) : ℂ)
        (-((Real.exp (-2 * Real.pi - 4 * Real.pi * t) : ℝ) : ℂ)) =
      oddExpProd (-t) * oddExpProd t := by
  let q : ℂ := (Real.exp (-4 * Real.pi) : ℂ)
  let w : ℂ := -((Real.exp (-2 * Real.pi - 4 * Real.pi * t) : ℝ) : ℂ)
  have hw_inv : w⁻¹ = -((Real.exp (2 * Real.pi + 4 * Real.pi * t) : ℝ) : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    simp only [w, neg_mul_neg, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -2 * Real.pi - 4 * Real.pi * t + (2 * Real.pi + 4 * Real.pi * t) = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  have h0 : 1 - w = ((oddExpFactor (-t) 0 : ℝ) : ℂ) := by
    simp only [w, oddExpFactor, Nat.cast_zero, mul_zero, zero_add, mul_one, ← Real.exp_add,
      sub_eq_add_neg, neg_neg, ← Complex.ofReal_one, ← Complex.ofReal_add]
    congr 3; ring
  have h1 : ∀ k : ℕ, 1 - q ^ (k + 1) * w = ((oddExpFactor (-t) (k + 1) : ℝ) : ℂ) := by
    intro k
    have hreal : (Real.exp (-4 * Real.pi)) ^ (k + 1) * Real.exp (-2 * Real.pi - 4 * Real.pi * t) =
        Real.exp (-2 * Real.pi * (2 * ((k + 1 : ℕ) : ℝ) + 1)) * Real.exp (4 * Real.pi * -t) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [Nat.cast_add, Nat.cast_one]; ring
    calc 1 - q ^ (k + 1) * w
      _ = ((1 + (Real.exp (-4 * Real.pi)) ^ (k + 1) *
            Real.exp (-2 * Real.pi - 4 * Real.pi * t) : ℝ) : ℂ) := by
          simp only [q, w, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_pow]; ring
      _ = ((oddExpFactor (-t) (k + 1) : ℝ) : ℂ) := by simp only [oddExpFactor, hreal]
  have h2 : ∀ k : ℕ, 1 - q ^ (k + 1) * w⁻¹ = ((oddExpFactor t k : ℝ) : ℂ) := by
    intro k
    rw [hw_inv]
    have hreal : (Real.exp (-4 * Real.pi)) ^ (k + 1) * Real.exp (2 * Real.pi + 4 * Real.pi * t) =
        Real.exp (-2 * Real.pi * (2 * (k : ℝ) + 1)) * Real.exp (4 * Real.pi * t) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [Nat.cast_add, Nat.cast_one]; ring
    calc 1 - q ^ (k + 1) * -((Real.exp (2 * Real.pi + 4 * Real.pi * t) : ℝ) : ℂ)
      _ = ((1 + (Real.exp (-4 * Real.pi)) ^ (k + 1) *
            Real.exp (2 * Real.pi + 4 * Real.pi * t) : ℝ) : ℂ) := by
          simp only [q, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_pow]; ring
      _ = ((oddExpFactor t k : ℝ) : ℂ) := by simp only [oddExpFactor, hreal]
  let f : ℕ → ℝ := fun k ↦ oddExpFactor (-t) (k + 1) * oddExpFactor t k
  have hterm :
      (fun k : ℕ ↦ (1 - q ^ (k + 1) * w) * (1 - q ^ (k + 1) * w⁻¹)) =
        fun k : ℕ ↦ ((f k : ℝ) : ℂ) := by
    ext k; simp only [f, h1 k, h2 k, Complex.ofReal_mul]
  have hs_neg : Summable (fun m : ℕ ↦ Real.log (oddExpFactor (-t) m)) :=
    summable_log_oddExpFactor (-t)
  have hs_neg1 : Summable (fun k : ℕ ↦ Real.log (oddExpFactor (-t) (k + 1))) :=
    (summable_nat_add_iff 1).mpr hs_neg
  have hs_pos : Summable (fun k : ℕ ↦ Real.log (oddExpFactor t k)) :=
    summable_log_oddExpFactor t
  have hf_log : ∀ k : ℕ,
      Real.log (f k) = Real.log (oddExpFactor (-t) (k + 1)) + Real.log (oddExpFactor t k) :=
    fun k ↦ Real.log_mul (pos_oddExpFactor (-t) (k + 1)).ne' (pos_oddExpFactor t k).ne'
  have hf_sum : Summable (fun k : ℕ ↦ Real.log (f k)) :=
    (hs_neg1.add hs_pos).congr fun k ↦ (hf_log k).symm
  have hexp_tendsto :
      Tendsto (fun s : Finset ℕ ↦ Real.exp (∑ k ∈ s, Real.log (f k))) atTop
        (𝓝 (Real.exp (∑' k : ℕ, Real.log (f k)))) :=
    (Real.continuous_exp.tendsto _).comp hf_sum.hasSum
  have hexp_prod :
      (fun s : Finset ℕ ↦ Real.exp (∑ k ∈ s, Real.log (f k))) =
        fun s : Finset ℕ ↦ ∏ k ∈ s, f k := by
    ext s; rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (mul_pos (pos_oddExpFactor (-t) (k + 1))
      (pos_oddExpFactor t k))
  rw [hexp_prod] at hexp_tendsto
  have hcomplex_tendsto :
      HasProd (fun k : ℕ ↦ ((f k : ℝ) : ℂ))
        ((Real.exp (∑' k : ℕ, Real.log (f k)) : ℝ) : ℂ) := by
    rw [HasProd]
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hexp_tendsto
    have h2 : (Complex.ofReal ∘ fun s : Finset ℕ ↦ ∏ k ∈ s, f k) =
        fun s : Finset ℕ ↦ ∏ k ∈ s, ((f k : ℝ) : ℂ) := by
      ext s; exact Complex.ofReal_prod s (fun k ↦ f k)
    rwa [h2] at h1
  rw [TauCeti.qTheta_def, h0, hterm, hcomplex_tendsto.tprod_eq]
  have htsum_f :
      ∑' k : ℕ, Real.log (f k) =
        (∑' k : ℕ, Real.log (oddExpFactor (-t) (k + 1))) +
          ∑' k : ℕ, Real.log (oddExpFactor t k) := by
    have hcongr : (fun k : ℕ ↦ Real.log (f k)) =
        fun k : ℕ ↦ Real.log (oddExpFactor (-t) (k + 1)) + Real.log (oddExpFactor t k) :=
      funext hf_log
    rw [hcongr, hs_neg1.tsum_add hs_pos]
  have h0_exp : ((oddExpFactor (-t) 0 : ℝ) : ℂ) =
      ((Real.exp (Real.log (oddExpFactor (-t) 0)) : ℝ) : ℂ) := by
    rw [Real.exp_log (pos_oddExpFactor (-t) 0)]
  rw [h0_exp, htsum_f]
  simp only [oddExpProd, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rw [← add_assoc, ← hs_neg.tsum_eq_zero_add]

private lemma logZetaDet_twoI_curve_eq (t : ℝ) :
    logZetaDet twoIModulus ![1 / 2 + t, 1 / 2] =
      -Real.pi * (1 + 2 * t) ^ 2 + (4 * Real.pi / 3 + 4 * Real.pi * t) +
        2 * ∑' m : ℕ, Real.log (oddExpFactor t m) +
        2 * ∑' m : ℕ, Real.log (oddExpFactor (-t) m) := by
  let ζ : ℂ := holonomyZeta twoIModulus (1 / 2 + t) (1 / 2)
  have hζ_eq : ζ = 1 / 2 - Complex.I * (1 + 2 * t) := by
    apply Complex.ext
    · simp [ζ, holonomyZeta_re, UpperHalfPlane.coe_re, twoIModulus_re]
    · simp [ζ, holonomyZeta_im, twoIModulus_im]; ring
  have hζ_im : ζ.im = -(1 + 2 * t) := by simp [ζ, holonomyZeta_im, twoIModulus_im]; ring
  have hq_eq : Complex.exp (2 * Real.pi * Complex.I * (twoIModulus : ℂ)) =
      (Real.exp (-4 * Real.pi) : ℂ) := by
    simp only [twoIModulus_def, imaginaryModulus_def, UpperHalfPlane.coe_mk]
    have harg : 2 * Real.pi * Complex.I * (Complex.I * (2 : ℝ)) = (-4 * Real.pi : ℝ) := by
      push_cast; rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * 2) =
        4 * (Real.pi : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring
    rw [harg, Complex.ofReal_exp]
  have hw_eq : Complex.exp (-2 * Real.pi * Complex.I * ζ) =
      -((Real.exp (-2 * Real.pi - 4 * Real.pi * t) : ℝ) : ℂ) := by
    have harg : -2 * Real.pi * Complex.I * ζ =
        ((-2 * Real.pi - 4 * Real.pi * t : ℝ) : ℂ) - Real.pi * Complex.I := by
      rw [hζ_eq]; push_cast
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 2 - Complex.I * (1 + 2 * (t : ℂ))) =
        -(Real.pi : ℂ) * Complex.I +
          (2 * (Real.pi : ℂ) + 4 * (Real.pi : ℂ) * (t : ℂ)) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]; ring
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.ofReal_exp]; ring
  rw [logZetaDet_def, zetaDet_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change Real.log (Real.exp (-2 * Real.pi * ζ.im ^ 2 / twoIModulus.im) *
    ‖jacobiTheta1 ζ twoIModulus / ModularForm.eta (twoIModulus : ℂ)‖ ^ 2) =
    -Real.pi * (1 + 2 * t) ^ 2 + (4 * Real.pi / 3 + 4 * Real.pi * t) +
      2 * ∑' m : ℕ, Real.log (oddExpFactor t m) +
      2 * ∑' m : ℕ, Real.log (oddExpFactor (-t) m)
  rw [jacobiTheta1_div_eta_eq_qTheta, hq_eq, hw_eq, qTheta_twoI_curve_eq t]
  have hnorm_div :
      ‖-Complex.I * Complex.exp (Complex.I * Real.pi * ((twoIModulus : ℂ) / 6 + ζ)) *
          (oddExpProd (-t) * oddExpProd t)‖ ^ 2 =
        Real.exp (4 * Real.pi / 3 + 4 * Real.pi * t) *
          Real.exp (2 * ∑' m : ℕ, Real.log (oddExpFactor t m)) *
          Real.exp (2 * ∑' m : ℕ, Real.log (oddExpFactor (-t) m)) := by
    simp only [oddExpProd, norm_mul, norm_neg, norm_I, one_mul, mul_pow,
      Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← Real.exp_nat_mul]
    have hpre_re :
        (2 : ℕ) * (Complex.I * Real.pi * ((twoIModulus : ℂ) / 6 + ζ)).re =
          4 * Real.pi / 3 + 4 * Real.pi * t := by
      simp [ζ, holonomyZeta_def, UpperHalfPlane.coe_im, twoIModulus_im]; ring
    rw [hpre_re]; push_cast; ring
  rw [hnorm_div]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp]
  have hgauss : -2 * Real.pi * ζ.im ^ 2 / twoIModulus.im = -Real.pi * (1 + 2 * t) ^ 2 := by
    rw [hζ_im, twoIModulus_im]; ring
  rw [hgauss]; ring

private lemma symm_diff_logZetaDet_twoI_le {t : ℝ} (ht : |t| ≤ 1 / 16) :
    logZetaDet twoIModulus ![1 / 2 + t, 1 / 2] +
      logZetaDet twoIModulus ![1 / 2 + (-t), 1 / 2] -
      2 * logZetaDet twoIModulus ![1 / 2, 1 / 2] ≤ -5 * Real.pi * t ^ 2 := by
  let x : ℕ → ℝ := fun m ↦ Real.exp (-2 * Real.pi * (2 * (m : ℝ) + 1))
  have hgt := logZetaDet_twoI_curve_eq t
  have hgnt := logZetaDet_twoI_curve_eq (-t)
  rw [neg_neg] at hgnt
  have hg0 := logZetaDet_twoI_curve_eq 0
  simp only [add_zero, neg_zero, mul_zero, one_pow] at hg0
  have hlog_sum (s : ℝ) : Summable (fun m : ℕ ↦ Real.log (oddExpFactor s m)) := by
    refine (summable_exp_odd_two_pi.mul_right (Real.exp (4 * Real.pi * s))).of_nonneg_of_le
      (fun m ↦ Real.log_nonneg (by
        simp only [oddExpFactor]
        have h0 : 0 ≤ x m * Real.exp (4 * Real.pi * s) := by positivity
        linarith))
      fun m ↦ ?_
    have hle := Real.log_le_sub_one_of_pos (x := oddExpFactor s m) (by
      simp only [oddExpFactor]; positivity)
    simp only [oddExpFactor] at hle ⊢
    linarith
  have hs1 := hlog_sum t
  have hs2 := hlog_sum (-t)
  have hs0 := hlog_sum 0
  have hlog_id (m : ℕ) :
      Real.log ((1 + x m * Real.exp (4 * Real.pi * t)) *
        (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2) =
      Real.log (oddExpFactor t m) + Real.log (oddExpFactor (-t) m) -
        2 * Real.log (oddExpFactor 0 m) := by
    have hp1 : 0 < 1 + x m * Real.exp (4 * Real.pi * t) := by positivity
    have hp2 : 0 < 1 + x m * Real.exp (-4 * Real.pi * t) := by positivity
    have hp0 : 0 < 1 + x m := by positivity
    rw [Real.log_div (mul_pos hp1 hp2).ne' (pow_ne_zero 2 hp0.ne'), Real.log_mul hp1.ne' hp2.ne',
      Real.log_pow]
    simp only [oddExpFactor, x, mul_zero, Real.exp_zero, mul_one]
    have hneg_arg : 4 * Real.pi * -t = -4 * Real.pi * t := by ring
    rw [hneg_arg]; push_cast; ring
  have hcomb :
      logZetaDet twoIModulus ![1 / 2 + t, 1 / 2] +
        logZetaDet twoIModulus ![1 / 2 + (-t), 1 / 2] -
        2 * logZetaDet twoIModulus ![1 / 2, 1 / 2] =
      -8 * Real.pi * t ^ 2 +
        4 * ∑' m : ℕ, Real.log
          ((1 + x m * Real.exp (4 * Real.pi * t)) *
           (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2) := by
    rw [hgt, hgnt, hg0]
    have htsum_eq :
        (∑' m : ℕ, Real.log (oddExpFactor t m)) +
          (∑' m : ℕ, Real.log (oddExpFactor (-t) m)) -
          2 * (∑' m : ℕ, Real.log (oddExpFactor 0 m)) =
        ∑' m : ℕ, Real.log
          ((1 + x m * Real.exp (4 * Real.pi * t)) *
           (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2) := by
      rw [← hs1.tsum_add hs2, ← tsum_mul_left, ← (hs1.add hs2).tsum_sub (hs0.mul_left 2)]
      exact tsum_congr fun m ↦ (hlog_id m).symm
    have hpoly : (-Real.pi * (1 + 2 * t) ^ 2 + (Real.pi + 4 * Real.pi * t)) +
        (-Real.pi * (1 + 2 * -t) ^ 2 + (Real.pi + 4 * Real.pi * -t)) -
        2 * (-Real.pi + Real.pi) = -8 * Real.pi * t ^ 2 := by ring
    linarith [htsum_eq, hpoly]
  have hu_le : |4 * Real.pi * t| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_four, abs_nonneg t]
  have hterm_le (m : ℕ) :
      Real.log ((1 + x m * Real.exp (4 * Real.pi * t)) *
        (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2) ≤
      2 * (4 * Real.pi * t) ^ 2 * x m := by
    have h := log_symm_ratio_le (x := x m) (u := 4 * Real.pi * t) (Real.exp_nonneg _) hu_le
    rw [show -(4 * Real.pi * t) = -4 * Real.pi * t by ring] at h
    linarith [show 2 * x m * (4 * Real.pi * t) ^ 2 = 2 * (4 * Real.pi * t) ^ 2 * x m by ring]
  have htsum_bound :
      (∑' m : ℕ, Real.log ((1 + x m * Real.exp (4 * Real.pi * t)) *
        (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2)) ≤
      2 * (4 * Real.pi * t) ^ 2 * (1 / 239) := by
    have hs_lhs : Summable (fun m : ℕ ↦ Real.log ((1 + x m * Real.exp (4 * Real.pi * t)) *
        (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2)) :=
      ((hs1.add hs2).sub (hs0.mul_left 2)).congr fun m ↦ (hlog_id m).symm
    calc (∑' m : ℕ, Real.log ((1 + x m * Real.exp (4 * Real.pi * t)) *
            (1 + x m * Real.exp (-4 * Real.pi * t)) / (1 + x m) ^ 2))
      _ ≤ ∑' m : ℕ, 2 * (4 * Real.pi * t) ^ 2 * x m :=
          hs_lhs.tsum_le_tsum hterm_le (summable_exp_odd_two_pi.mul_left _)
      _ = 2 * (4 * Real.pi * t) ^ 2 * ∑' m : ℕ, x m := tsum_mul_left
      _ ≤ 2 * (4 * Real.pi * t) ^ 2 * (1 / 239) :=
          mul_le_mul_of_nonneg_left tsum_exp_odd_two_pi_le (by positivity)
  have hpi_bound : 4 * (2 * (4 * Real.pi * t) ^ 2 * (1 / 239)) ≤ 3 * Real.pi * t ^ 2 := by
    have hpi_sq : Real.pi ^ 2 ≤ 4 * Real.pi := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  linarith

private lemma contDiffAt_logZetaDet_of_not_mem_int (τ : ℍ) {a : Fin 2 → ℝ}
    (ha : ¬ ∃ m n : ℤ, a 0 = m ∧ a 1 = n) : ContDiffAt ℝ 2 (logZetaDet τ) a := by
  let f : ℂ → ℂ := fun ζ ↦ jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_jacobiTheta1 τ).div_const (ModularForm.eta (τ : ℂ))
  have hf₀ : f (holonomyZeta τ (a 0) (a 1)) ≠ 0 :=
    div_ne_zero (jacobiTheta1_ne_zero_of_not_mem_lattice
      ((holonomyZeta_not_mem_lattice_iff τ (a 0) (a 1)).mpr ha)) (ModularForm.eta_ne_zero τ.2)
  have hζ_c2 : ContDiff ℝ 2 (fun b : Fin 2 → ℝ ↦ holonomyZeta τ (b 0) (b 1)) := by
    have h0 : ContDiff ℝ 2 (fun b : Fin 2 → ℝ ↦ b 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun b : Fin 2 → ℝ ↦ b 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
    exact (Complex.ofRealCLM.contDiff.comp h1).sub
      ((Complex.ofRealCLM.contDiff.comp h0).mul contDiff_const)
  have hg_c2 : ContDiffAt ℝ 2
      (fun b : Fin 2 → ℝ ↦ (-2 * Real.pi * (holonomyZeta τ (b 0) (b 1)).im ^ 2 / τ.im) +
        2 * Real.log ‖f (holonomyZeta τ (b 0) (b 1))‖) a := by
    have him_c2 := Complex.imCLM.contDiff.comp hζ_c2
    have hlog_c2 := ContDiffAt.comp (g := fun ζ : ℂ ↦ Real.log ‖f ζ‖)
      (f := fun b : Fin 2 → ℝ ↦ holonomyZeta τ (b 0) (b 1)) a
      (contDiffAt_log_norm_of_differentiable hf_diff hf₀) hζ_c2.contDiffAt
    exact ((contDiffAt_const.mul (him_c2.contDiffAt.pow 2)).div_const τ.im).add
      (contDiffAt_const.mul hlog_c2)
  refine hg_c2.congr_of_eventuallyEq ?_
  have hcont := hf_diff.continuous.comp hζ_c2.continuous
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hf₀)] with b hb
  have hnorm_pos : 0 < ‖f (holonomyZeta τ (b 0) (b 1))‖ := norm_pos_iff.mpr hb
  simp only [logZetaDet_def, zetaDet_def, f]
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hnorm_pos.ne'), Real.log_exp, Real.log_pow]
  push_cast; ring

private lemma contDiffAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have hfd_c1 : ContDiffAt ℝ 1 (fun y : ℝ ↦ fderiv ℝ f y 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x (hf.fderiv_right le_rfl)
  have hev_fd : (fun y : ℝ ↦ fderiv ℝ f y 1) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hf.eventually (by decide)] with y hy2
    exact (hy2.differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv.symm
  exact hfd_c1.congr_of_eventuallyEq hev_fd

private lemma second_symm_diff_eq_second_deriv {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioo (-1 / 4 : ℝ) (1 / 4))) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    ∃ ξ ∈ Set.Ioo (-t) t, g t + g (-t) - 2 * g 0 = t ^ 2 * deriv (deriv g) ξ := by
  have hc2_at {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    hg.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hg_diff {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    (hc2_at hs).differentiableAt (by decide)
  have hg'_diff {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    (contDiffAt_deriv_of_two (hc2_at hs)).differentiableAt one_ne_zero
  let ψ : ℝ → ℝ := fun s ↦ g s + g (-s) - 2 * g 0
  let ψ' : ℝ → ℝ := fun s ↦ deriv g s - deriv g (-s)
  have hψ_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
    have hd1 := (hg_diff (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt
    have hd2 : HasDerivAt (g ∘ Neg.neg) (-deriv g (-s)) s := by
      simpa using
        (hg_diff (s := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivAt.comp s
          (hasDerivAt_neg s)
    simpa [ψ, ψ', Function.comp_def, sub_eq_add_neg] using (hd1.add hd2).sub_const (2 * g 0)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := fun s hs ↦ by
    have hd1 := (hg_diff (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt
    have hd2 := (hg_diff (s := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).continuousAt
    exact
      ((hd1.add (hd2.comp continuous_neg.continuousAt)).sub continuousAt_const).continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' ht0 hψ_cont hψ_deriv
      (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x)
      (continuous_pow 2).continuousOn (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
  have hc_pos : 0 < c := hc_mem.1
  have hdg_cont : ContinuousOn (deriv g) (Set.Icc (-c) c) := fun s hs ↦
    (hg'_diff (s := s) ⟨by linarith [hs.1, hc_mem.2],
      by linarith [hs.2, hc_mem.2]⟩).continuousAt.continuousWithinAt
  have hdg_deriv : ∀ s ∈ Set.Ioo (-c) c, HasDerivAt (deriv g) (deriv (deriv g) s) s := fun s hs ↦
    (hg'_diff (s := s) ⟨by linarith [hs.1, hc_mem.2], by linarith [hs.2, hc_mem.2]⟩).hasDerivAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g)) (by linarith : -c < c) hdg_cont hdg_deriv
  refine ⟨ξ, ⟨by linarith [hξ_mem.1, hc_mem.2], by linarith [hξ_mem.2, hc_mem.2]⟩, ?_⟩
  have h2c_ne : 2 * c ≠ 0 := by linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]; ring
  rw [hψ0, sub_zero, zero_pow two_ne_zero, sub_zero] at hc_eq
  have hdiff1 : deriv g c - deriv g (-c) = (2 * c) * deriv (deriv g) ξ := by
    rw [show c - -c = 2 * c by ring] at hξ_eq; rw [mul_comm (2 * c)]
    exact (div_eq_iff h2c_ne).mp hξ_eq.symm
  have hmul_eq : (g t + g (-t) - 2 * g 0) * (2 * c) = (t ^ 2 * deriv (deriv g) ξ) * (2 * c) := by
    change ψ t * (2 * c) = _; rw [← hc_eq]
    change t ^ 2 * (deriv g c - deriv g (-c)) = _; rw [hdiff1]; ring
  exact mul_right_cancel₀ h2c_ne hmul_eq

/-- **Remark 3.7 (, failure of isotropy without extra units)**:
At $\tau = 2\mathrm{i}$ and $a = (1/2, 1/2)$, where only $a \mapsto -a$ fixes the holonomy, the
isotropic Hessian identity $-\mathrm{Hess}_a \log D_\tau = 2\pi(\Im\tau)\,G_\tau^{-1}$ fails. -/
theorem hessian_logZetaDet_twoI_half_ne :
    ¬ ∀ u v : Fin 2 → ℝ,
      -fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet twoIModulus) x u) ![1 / 2, 1 / 2] v =
        2 * Real.pi * twoIModulus.im * (u ⬝ᵥ (invGramMatrix twoIModulus *ᵥ v)) := by
  intro hall
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let a₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hhess_val :
      fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet twoIModulus) x e₀) a₀ e₀ = -4 * Real.pi := by
    have h0 := hall e₀ e₀
    rw [twoIModulus_im, quad_twoIModulus_e0] at h0; linarith
  have hnot_int {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :
      ¬ ∃ m n : ℤ, (a₀ + s • e₀) 0 = m ∧ (a₀ + s • e₀) 1 = n := by
    rintro ⟨m, n, h0, _⟩
    simp only [a₀, e₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      mul_one] at h0
    have hm1 : (1 : ℤ) < 4 * m := by exact_mod_cast (by linarith [hs.1] : (1 : ℝ) < 4 * (m : ℝ))
    have hm2 : 4 * m < 3 := by exact_mod_cast (by linarith [hs.2] : 4 * (m : ℝ) < 3)
    omega
  have hF_c2 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :
      ContDiffAt ℝ 2 (logZetaDet twoIModulus) (a₀ + s • e₀) :=
    contDiffAt_logZetaDet_of_not_mem_int twoIModulus (hnot_int hs)
  let g : ℝ → ℝ := fun s ↦ logZetaDet twoIModulus ![1 / 2 + s, 1 / 2]
  have hg_eq : g = fun s ↦ logZetaDet twoIModulus (a₀ + s • e₀) := by ext s; simp [g, a₀, e₀]
  have hline_c2 : ContDiff ℝ 2 (fun s : ℝ ↦ a₀ + s • e₀) :=
    contDiff_const.add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀).contDiff)
  have hg_c2 : ContDiffOn ℝ 2 g (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := by
    rw [hg_eq]
    exact fun s hs ↦ (ContDiffAt.comp (g := logZetaDet twoIModulus) (f := fun r : ℝ ↦ a₀ + r • e₀)
      s (hF_c2 hs) hline_c2.contDiffAt).contDiffWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  have h1st : (fun s : ℝ ↦ deriv g s) =ᶠ[𝓝 0]
      fun s : ℝ ↦ fderiv ℝ (logZetaDet twoIModulus) (a₀ + s • e₀) e₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with s hs
    have hline : HasDerivAt (fun r : ℝ ↦ a₀ + r • e₀) e₀ s := by
      simpa using ((hasDerivAt_id s).smul_const e₀).const_add a₀
    have hc : HasDerivAt g ((fderiv ℝ (logZetaDet twoIModulus) (a₀ + s • e₀)) e₀) s := by
      simpa [Function.comp_def, hg_eq] using
        ((hF_c2 hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hline
    exact hc.deriv
  have hd2_eq : deriv (deriv g) 0 = -4 * Real.pi := by
    have hdiff_grad : DifferentiableAt ℝ (fun a ↦ fderiv ℝ (logZetaDet twoIModulus) a e₀) a₀ := by
      have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (logZetaDet twoIModulus)) a₀ := by
        simpa using (hF_c2 h0_mem).fderiv_right le_rfl
      exact (hfd_c1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have hline : HasDerivAt (fun s : ℝ ↦ a₀ + s • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add a₀
    have hdg0 : HasFDerivAt (fun a ↦ fderiv ℝ (logZetaDet twoIModulus) a e₀)
        (fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet twoIModulus) a e₀) a₀) (a₀ + (0 : ℝ) • e₀) := by
      simpa using hdiff_grad.hasFDerivAt
    have hc : deriv (fun s : ℝ ↦ fderiv ℝ (logZetaDet twoIModulus) (a₀ + s • e₀) e₀) (0 : ℝ) =
        fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet twoIModulus) a e₀) a₀ e₀ := by
      simpa [Function.comp_def] using (hdg0.comp_hasDerivAt (0 : ℝ) hline).deriv
    rw [h1st.deriv_eq, hc, hhess_val]
  have hd2_cont : ContinuousAt (deriv (deriv g)) 0 := by
    have hc2_0 : ContDiffAt ℝ 2 g 0 := hg_c2.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
    have hdg_c1 := contDiffAt_deriv_of_two hc2_0
    have hfd2 : ContDiffAt ℝ 0 (fun y : ℝ ↦ fderiv ℝ (deriv g) y 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hdg_c1.fderiv_right le_rfl)
    have hev2 : (fun y : ℝ ↦ fderiv ℝ (deriv g) y 1) =ᶠ[𝓝 0] deriv (deriv g) := by
      filter_upwards [hdg_c1.eventually (by decide)] with y hy1
      exact (hy1.differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv.symm
    exact (hfd2.congr_of_eventuallyEq hev2).continuousAt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hd2_cont.eventually (lt_mem_nhds (by linarith : -4 * Real.pi - 1 < deriv (deriv g) 0)))
  let t : ℝ := min (1 / 16) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ :=
    second_symm_diff_eq_second_deriv hg_c2 ht_pos (by linarith [min_le_left (1 / 16) (δ / 2)])
  have hξ_dist : dist ξ 0 < δ := by
    have ht_ltδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hξ_Ioo.1], by linarith [hξ_Ioo.2]⟩
  have hlower : (-4 * Real.pi - 1) * t ^ 2 < g t + g (-t) - 2 * g 0 := by
    rw [hξ_eq, mul_comm (t ^ 2)]
    exact mul_lt_mul_of_pos_right (hδ_ball hξ_dist) (sq_pos_of_pos ht_pos)
  have hupper : g t + g (-t) - 2 * g 0 ≤ -5 * Real.pi * t ^ 2 := by
    have ht_le16 : t ≤ 1 / 16 := min_le_left _ _
    simpa [g] using
      symm_diff_logZetaDet_twoI_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |t| ≤ 1 / 16)
  have hcomb_ineq : (-4 * Real.pi - 1) * t ^ 2 < (-5 * Real.pi) * t ^ 2 := by linarith
  have hpi_lt : Real.pi < 1 := by
    have h1 := lt_of_mul_lt_mul_right hcomb_ineq (sq_nonneg t); linarith
  linarith [Real.pi_gt_three]

end Papers.arxiv_2608_16501
