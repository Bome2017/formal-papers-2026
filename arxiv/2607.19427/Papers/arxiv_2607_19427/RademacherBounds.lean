module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Dissection
public import Papers.arxiv_2607_19427.RademacherKernel
public import Papers.arxiv_2607_19427.VectorForms

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Rademacher Bounds, Farey Dissection, and Ford-Circle Contour Shift

Analytic prerequisites for the Rademacher–Kloosterman coefficient expansion of weight-$-3/2$
vector-valued mock modular forms for $\rho_2$ in Section 6 of Alex Shvets, *Integral magneticity
of the level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction*
(`arXiv:2607.19427v1`), proved under standard Lean axioms:

1. Uniform vertical-strip bounds after subtracting the principal part (`uniform_bound_Psub`).
2. Periodicity and exact Fourier extraction (`integral_mock_fourier`).
3. Shifted symmetric Farey dissection (`fareyDissect_intervalIntegral`, `fareyTheta_bounds`,
   `sum_fareyTheta`).
4. Ford-circle bounds and Cauchy contour shift to the vertical line $\mathrm{Re}(w) = 1/2$
   (`rademacherKernel_contour_shift`).

## Source correspondence

* `arXiv:2607.19427v1`, Section 6 (analytic bounds and contour shifting underlying
  `\label{prop:lift-formula}` and `\label{eq:F-first-from-P}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open UpperHalfPlane hiding I
open scoped FourierTransform Manifold MatrixGroups

public section

/-! ### 1. Upper Half-Plane Coordinates, `q8` Identities, and Uniform Bounds -/

/-- Upper half-plane point `x + y * i` for `x : ℝ` and `0 < y`. -/
noncomputable def uhpPt (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy]⟩

@[simp] theorem uhpPt_coe (x y : ℝ) (hy : 0 < y) :
    ((uhpPt x y hy : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by rw [uhpPt]

@[simp] theorem uhpPt_re (x y : ℝ) (hy : 0 < y) : (uhpPt x y hy).re = x := by
  simp [uhpPt]

@[simp] theorem uhpPt_im (x y : ℝ) (hy : 0 < y) : (uhpPt x y hy).im = y := by
  simp [uhpPt]

theorem q8_pow_eq (m : ℕ) (τ : ℍ) :
    q8 τ ^ m = Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ : ℂ) / 4) := by
  simp only [q8_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; simp only [Complex.ofReal_ofNat]; ring

theorem q8_pow_inv_eq (m : ℕ) (τ : ℍ) :
    (q8 τ ^ m)⁻¹ = Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ) * (τ : ℂ) / 4) := by
  rw [q8_pow_eq, ← Complex.exp_neg]; congr 1; ring

theorem norm_q8 (τ : ℍ) : ‖q8 τ‖ = Real.exp (-Real.pi * τ.im / 4) := by
  rw [← pow_one (q8 τ), q8_pow_eq, Complex.norm_exp]; congr 1
  simp [UpperHalfPlane.coe_im]

theorem q8_vadd_eight (τ : ℍ) : q8 ((8 : ℝ) +ᵥ τ) = q8 τ := by
  simp only [q8_def, Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_ofNat]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((8 : ℂ) + (τ : ℂ)) / 8 =
      2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / 8 + 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem P_T_smul (P : ZMod 4 → ℍ → ℂ)
    (hP_trans : ∀ (γ : SL(2, ℤ)) r τ, P r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ t : ZMod 4, weilMatrix γ r t * P t τ)
    (r : ZMod 4) (τ : ℍ) :
    P r (ModularGroup.T • τ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4) * P r τ := by
  rw [hP_trans ModularGroup.T r τ,
    show denom ModularGroup.T τ = 1 by rw [ModularGroup.denom_apply]; simp [ModularGroup.T],
    one_zpow, Complex.sqrt_one, one_mul, one_mul,
    Finset.sum_eq_single r (fun t _ ht ↦ by simp [ht.symm]) (by simp)]
  simp

theorem P_periodic_eight (P : ZMod 4 → ℍ → ℂ)
    (hP_trans : ∀ (γ : SL(2, ℤ)) r τ, P r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ t : ZMod 4, weilMatrix γ r t * P t τ)
    (r : ZMod 4) (τ : ℍ) :
    P r ((8 : ℝ) +ᵥ τ) = P r τ := by
  have hnat : ∀ n : ℕ, P r ((n : ℝ) +ᵥ τ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (r.val : ℂ) ^ 2 / 4) * P r τ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℝ) 1, add_vadd, ← UpperHalfPlane.modular_T_smul,
        P_T_smul P hP_trans, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have h8 := hnat 8; push_cast at h8
  rwa [show (Real.pi : ℂ) * Complex.I * (8 : ℂ) * (r.val : ℂ) ^ 2 / 4 =
      (((r.val ^ 2 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul] at h8

theorem uniform_bound_Psub (m₀ : ℕ) (r₀ : ZMod 4) (P : ZMod 4 → ℍ → ℂ)
    (hP_mdiff : ∀ r, MDiff (P r))
    (hP_trans : ∀ (γ : SL(2, ℤ)) r τ, P r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ t : ZMod 4, weilMatrix γ r t * P t τ)
    (hP_bdd : ∀ t, IsBoundedAtImInfty (fun τ ↦
      P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (t : ZMod 4) (τ : ℍ), 1 / 2 ≤ τ.im →
      ‖P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0‖ ≤ C₀ := by
  have ht_bd : ∀ t : ZMod 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0‖ ≤ C := fun t ↦ by
    let g : ℍ → ℂ := fun τ ↦ P t τ - if t = r₀ then 2 * (q8 τ ^ m₀)⁻¹ else 0
    have hg_step : ∀ τ : ℍ, g ((8 : ℝ) +ᵥ τ) = g τ := fun τ ↦ by
      simp only [g, P_periodic_eight P hP_trans, q8_vadd_eight]
    have hg_per : ∀ (k : ℤ) (τ : ℍ), g ((8 * (k : ℝ)) +ᵥ τ) = g τ := fun k ↦ by
      induction k using Int.induction_on with
      | zero => intro τ; simp
      | succ k ih =>
        intro τ; rw [Int.cast_add, Int.cast_one, mul_add, mul_one, add_comm _ 8, add_vadd,
          hg_step, ih]
      | pred k ih =>
        intro τ; rw [Int.cast_sub, Int.cast_one, mul_sub, mul_one, sub_eq_add_neg, add_comm _ (-8),
          add_vadd, (hg_step ((-8 : ℝ) +ᵥ _)).symm.trans
            (by rw [← add_vadd, add_neg_cancel, zero_vadd]), ih]
    obtain ⟨C₁, Y, hY⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (hP_bdd t)
    let Y₀ : ℝ := max Y (1 / 2); let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 8 ×ˢ Set.Icc (1 / 2 : ℝ) Y₀
    let φ : ℝ × ℝ → ℂ := fun p ↦
      if hp : 0 < p.2 then g ⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by simp [hp]⟩ else 0
    have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        (P t ∘ UpperHalfPlane.ofComplex) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) -
          if t = r₀ then 2 * Complex.exp (-(Real.pi : ℂ) * Complex.I * (m₀ : ℂ) *
            ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 4) else 0) K := by
      refine (((UpperHalfPlane.mdifferentiable_iff.mp (hP_mdiff t)).continuousOn).comp
        (by fun_prop) fun p hp ↦ ?_).sub ?_
      · change 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im
        have hp2 : (1 / 2 : ℝ) ≤ p.2 := hp.2.1
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]; linarith
      · by_cases ht : t = r₀ <;> simp only [ht, ↓reduceIte]
        · fun_prop
        · exact continuousOn_const
    have hφ_cont : ContinuousOn φ K := hψ_cont.congr fun p hp ↦ by
      have hp2 : 0 < p.2 := by linarith [hp.2.1]
      have him : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simp [hp2]
      dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hp2)]
      simp [g, UpperHalfPlane.ofComplex_apply_of_im_pos him, q8_pow_inv_eq]
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ_cont
    refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun τ hτ ↦ ?_⟩
    by_cases hY_le : Y ≤ τ.im
    · exact (hY τ hY_le).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hτ_le : τ.im ≤ Y₀ := le_trans (not_le.mp hY_le).le (le_max_left _ _)
      let k : ℤ := ⌊τ.re / 8⌋; let τ' : ℍ := (-8 * (k : ℝ)) +ᵥ τ
      have hτ'_re : τ'.re ∈ Set.Icc (0 : ℝ) 8 := by
        have hfl := (Int.floor_add_fract (τ.re / 8)).symm
        have hre : τ'.re = 8 * Int.fract (τ.re / 8) := by
          have : τ'.re = -8 * (k : ℝ) + τ.re := rfl
          dsimp [k] at this; linarith
        rw [hre]; constructor <;>
          linarith [Int.fract_nonneg (τ.re / 8), Int.fract_lt_one (τ.re / 8)]
      have hτ'_im : τ'.im ∈ Set.Icc (1 / 2 : ℝ) Y₀ := by
        have him : τ'.im = τ.im := by simp [τ']
        exact ⟨him ▸ hτ, him ▸ hτ_le⟩
      have hτ_eq : τ = (8 * (k : ℝ)) +ᵥ τ' := by apply UpperHalfPlane.ext; simp [τ']
      have hτ'_mk : (⟨(τ'.re : ℂ) + (τ'.im : ℂ) * Complex.I, by simp [τ'.im_pos]⟩ : ℍ) = τ' := by
        apply UpperHalfPlane.ext; exact Complex.re_add_im (τ' : ℂ)
      have hbd := hC₂ (τ'.re, τ'.im) ⟨hτ'_re, hτ'_im⟩
      dsimp only [φ] at hbd
      rw [dite_eq_left_of_eq_true (eq_true τ'.im_pos), hτ'_mk, ← hg_per k τ', ← hτ_eq] at hbd
      exact hbd.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  choose C hC_nonneg hC_le using ht_bd
  exact ⟨∑ i : ZMod 4, C i, Finset.sum_nonneg fun i _ ↦ hC_nonneg i, fun t τ hτ ↦
    (hC_le t τ hτ).trans (Finset.single_le_sum (fun i _ ↦ hC_nonneg i) (Finset.mem_univ t))⟩

/-! ### 2. Fourier Coefficient Extraction -/

theorem zmod4_val_sq_mod8 (s : ℕ) :
    (((s : ZMod 4).val ^ 2 : ℕ) : ZMod 8) = ((s ^ 2 : ℕ) : ZMod 8) := by
  have hs : s = (s : ZMod 4).val + 4 * (s / 4) := by
    rw [ZMod.val_natCast]; exact (Nat.mod_add_div s 4).symm
  have h1 : s ^ 2 = (s : ZMod 4).val ^ 2 + 8 * ((s : ZMod 4).val * (s / 4) + 2 * (s / 4) ^ 2) := by
    (conv_lhs => rw [hs]); ring
  rw [h1]; push_cast; rw [show (8 : ZMod 8) = 0 by decide, zero_mul, add_zero]

theorem fourier_integrand_periodic (P : ZMod 4 → ℍ → ℂ)
    (hP_trans : ∀ (γ : SL(2, ℤ)) r τ, P r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ t : ZMod 4, weilMatrix γ r t * P t τ)
    (s : ℕ) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x : ℝ ↦
      P (s : ZMod 4) (uhpPt x y hy) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4)) 1 := by
  intro x; dsimp only
  have hpt : uhpPt (x + 1) y hy = ModularGroup.T • uhpPt x y hy := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    simp only [uhpPt_coe, Complex.ofReal_add, Complex.ofReal_one]; ring
  rw [hpt, P_T_smul P hP_trans]
  have he : ∃ k : ℤ, (((s : ZMod 4).val : ℤ) ^ 2 - (s : ℤ) ^ 2) = 8 * k := by
    suffices hd : ((8 : ℕ) : ℤ) ∣ (((s : ZMod 4).val : ℤ) ^ 2 - (s : ℤ) ^ 2) from hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [show ((s : ZMod 4).val : ZMod 8) ^ 2 = (((s : ZMod 4).val ^ 2 : ℕ) : ZMod 8) by
        push_cast; rfl, zmod4_val_sq_mod8 s]
    push_cast; simp
  obtain ⟨k, hk⟩ := he
  have hkC : (((s : ZMod 4).val : ℂ) ^ 2 - (s : ℂ) ^ 2) = 8 * (k : ℂ) := by exact_mod_cast hk
  have hTcoe : ((ModularGroup.T • uhpPt x y hy : ℍ) : ℂ) = (uhpPt x y hy : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  rw [hTcoe, mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 1
  rw [show (Real.pi : ℂ) * Complex.I * ((s : ZMod 4).val : ℂ) ^ 2 / 4 +
      -(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * ((uhpPt x y hy : ℂ) + 1) / 4 =
      -(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4 +
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      linear_combination (Real.pi : ℂ) * Complex.I / 4 * hkC,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma intervalIntegral_exp_two_pi_I_mul_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have h0 := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, hexp1,
      sub_self, zero_div] at h0
    simpa only [mul_assoc] using h0

theorem integral_mock_fourier (P : ZMod 4 → ℍ → ℂ) (a : ℤ → ZMod 4 → ℚ)
    (hP_hasSum : ∀ r τ, HasSum (fun m : ℕ ↦ (a ((m : ℤ) - 8) r : ℂ) * q8 τ ^ m)
      (Function.Periodic.qParam 1 τ * P r τ))
    (ha_mod : ∀ (n : ℤ) (r : ZMod 4),
      (n : ZMod 8) ≠ ((r.val ^ 2 : ℕ) : ZMod 8) → a n r = 0)
    (s : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1,
      P (s : ZMod 4) (uhpPt x y hy) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4) =
      (a ((s : ℤ) ^ 2) (s : ZMod 4) : ℂ) := by
  let r : ZMod 4 := (s : ZMod 4)
  let F : ℕ → ℝ → ℂ := fun m x ↦
    (a ((m : ℤ) - 8) r : ℂ) * q8 (uhpPt x y hy) ^ m * (q8 (uhpPt x y hy) ^ (s ^ 2 + 8))⁻¹
  let τ₀ : ℍ := uhpPt 0 (y / 2) (half_pos hy)
  have hq0_lt : Real.exp (-Real.pi * y / 8) < 1 :=
    Real.exp_lt_one_iff.mpr (by have := Real.pi_pos; nlinarith)
  have hq0_norm : ‖q8 τ₀‖ = Real.exp (-Real.pi * y / 8) := by
    rw [norm_q8]; congr 1; simp [τ₀]; ring
  have hq_norm : ∀ x : ℝ, ‖q8 (uhpPt x y hy)‖ = Real.exp (-Real.pi * y / 4) := fun x ↦ by
    rw [norm_q8]; congr 1; simp
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa using (hP_hasSum r τ₀).summable.tendsto_atTop_zero.norm) 1 zero_lt_one
  let M : ℝ := 1 + ∑ i ∈ Finset.range N₀, ‖(a ((i : ℤ) - 8) r : ℂ) * q8 τ₀ ^ i‖
  have hbd0 : ∀ m : ℕ, ‖(a ((m : ℤ) - 8) r : ℂ) * q8 τ₀ ^ m‖ ≤ M := fun m ↦ by
    by_cases hm : m < N₀
    · linarith [Finset.single_le_sum (f := fun i : ℕ ↦ ‖(a ((i : ℤ) - 8) r : ℂ) * q8 τ₀ ^ i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)]
    · have hlt := hN₀ m (not_lt.mp hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [norm_mul, norm_pow, Complex.norm_ratCast]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range N₀) ↦
        norm_nonneg ((a ((i : ℤ) - 8) r : ℂ) * q8 τ₀ ^ i)]
  let Cfac : ℝ := Real.exp (Real.pi * ((s : ℝ) ^ 2 + 8) * y / 4)
  have hCfac_norm : ∀ x : ℝ, ‖(q8 (uhpPt x y hy) ^ (s ^ 2 + 8))⁻¹‖ = Cfac := fun x ↦ by
    rw [norm_inv, norm_pow, hq_norm x, ← Real.exp_nat_mul, ← Real.exp_neg]
    dsimp [Cfac]; congr 1; push_cast; ring
  have hF_bd : ∀ m : ℕ, ∀ x : ℝ,
      ‖F m x‖ ≤ (M * Cfac) * (Real.exp (-Real.pi * y / 8)) ^ m := fun m x ↦ by
    dsimp only [F]
    rw [norm_mul, norm_mul, hCfac_norm x, norm_pow, hq_norm x,
      show Real.exp (-Real.pi * y / 4) = Real.exp (-Real.pi * y / 8) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; ring,
      ← pow_mul, show 2 * m = m + m by omega, pow_add, ← mul_assoc]
    have hm1 := hbd0 m; rw [norm_mul, norm_pow, hq0_norm] at hm1
    calc ‖(a ((m : ℤ) - 8) r : ℂ)‖ * Real.exp (-Real.pi * y / 8) ^ m *
          Real.exp (-Real.pi * y / 8) ^ m * Cfac
        ≤ M * Real.exp (-Real.pi * y / 8) ^ m * Cfac := by gcongr
      _ = (M * Cfac) * Real.exp (-Real.pi * y / 8) ^ m := by ring
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ by
    have hq_cont : Continuous (fun x : ℝ ↦ q8 (uhpPt x y hy)) := by
      rw [show (fun x : ℝ ↦ q8 (uhpPt x y hy)) = fun x : ℝ ↦
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) / 8) from
          funext fun x ↦ by simp [q8_def, Function.Periodic.qParam]]
      fun_prop
    exact ((continuous_const.mul (hq_cont.pow m)).mul ((hq_cont.pow (s ^ 2 + 8)).inv₀ fun x ↦
      pow_ne_zero _ (by simp only [q8_def]; exact Function.Periodic.qParam_ne_zero _))).continuousOn
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun m : ℕ ↦ ∫ x : ℝ, ‖F m x‖ ∂μ) := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hq0_lt).mul_left
      (M * Cfac)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simpa [μ, Real.volume_real_Ioc_of_le zero_le_one] using
      integral_mono (hF_int m).norm (integrable_const _) (hF_bd m)
  have h_hasSum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ x : ℝ, ∑' m : ℕ, F m x = P r (uhpPt x y hy) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4) := fun x ↦ by
    have hq1 : Function.Periodic.qParam 1 (uhpPt x y hy : ℂ) *
        (q8 (uhpPt x y hy) ^ (s ^ 2 + 8))⁻¹ =
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4) := by
      have hq8_ne : q8 (uhpPt x y hy) ^ 8 ≠ 0 :=
        pow_ne_zero 8 (by simp only [q8_def]; exact Function.Periodic.qParam_ne_zero _)
      rw [← q8_pow_eight, pow_add, mul_inv, mul_comm (q8 (uhpPt x y hy) ^ 8),
        mul_assoc (q8 (uhpPt x y hy) ^ (s ^ 2))⁻¹, inv_mul_cancel₀ hq8_ne, mul_one, q8_pow_inv_eq]
      simp [Nat.cast_pow]
    have hs_x := (hP_hasSum r (uhpPt x y hy)).mul_right (q8 (uhpPt x y hy) ^ (s ^ 2 + 8))⁻¹
    rw [mul_assoc, mul_left_comm (Function.Periodic.qParam _ _), hq1] at hs_x
    exact hs_x.tsum_eq
  simp_rw [hpt] at h_hasSum_int
  have h_eval : ∀ m : ℕ, ∫ x : ℝ, F m x ∂μ =
      if m = s ^ 2 + 8 then (a ((s : ℤ) ^ 2) r : ℂ) else 0 := fun m ↦ by
    dsimp only [μ]; rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hm : m = s ^ 2 + 8
    · subst hm
      have heq : (fun x : ℝ ↦ F (s ^ 2 + 8) x) = fun _ : ℝ ↦ (a ((s : ℤ) ^ 2) r : ℂ) := by
        ext x
        have hq8_ne : q8 (uhpPt x y hy) ^ (s ^ 2 + 8) ≠ 0 :=
          pow_ne_zero _ (by simp only [q8_def]; exact Function.Periodic.qParam_ne_zero _)
        dsimp only [F]
        rw [show ((s ^ 2 + 8 : ℕ) : ℤ) - 8 = (s : ℤ) ^ 2 by push_cast; ring, mul_assoc,
          mul_inv_cancel₀ hq8_ne, mul_one]
      rw [heq]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      by_cases hmod : (((m : ℤ) - 8 : ℤ) : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8)
      · have hmod_diff : (((m : ℤ) - ((s : ℤ) ^ 2 + 8) : ℤ) : ZMod 8) = 0 := by
          have h1 : (((s : ℤ) ^ 2 : ℤ) : ZMod 8) = ((r.val ^ 2 : ℕ) : ZMod 8) := by
            simpa [r] using (zmod4_val_sq_mod8 s).symm
          rw [show (m : ℤ) - ((s : ℤ) ^ 2 + 8) = ((m : ℤ) - 8) - (s : ℤ) ^ 2 by ring,
            Int.cast_sub, hmod, h1, sub_self]
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hmod_diff
        have hk_ne : k ≠ 0 := fun hk0 ↦ by
          rw [hk0, mul_zero] at hk
          exact hm (Int.ofNat.inj (by push_cast; linarith : (m : ℤ) = ((s ^ 2 + 8 : ℕ) : ℤ)))
        have hF_eq : (fun x : ℝ ↦ F m x) = fun x : ℝ ↦
            ((a ((m : ℤ) - 8) r : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by
          ext x
          have hkC : (m : ℂ) - ((s : ℂ) ^ 2 + 8) = 8 * (k : ℂ) := by exact_mod_cast hk
          have hqpow : q8 (uhpPt x y hy) ^ m * (q8 (uhpPt x y hy) ^ (s ^ 2 + 8))⁻¹ =
              Complex.exp ((Real.pi : ℂ) * Complex.I * ((m : ℂ) - ((s : ℂ) ^ 2 + 8)) *
                (uhpPt x y hy : ℂ) / 4) := by
            rw [q8_pow_eq, q8_pow_inv_eq, ← Complex.exp_add]; congr 1; push_cast; ring
          dsimp only [F]
          rw [mul_assoc, hqpow, hkC, mul_assoc _ (Complex.exp _), ← Complex.exp_add]
          congr 2; apply Complex.ext <;> simp [uhpPt_coe] <;> ring
        rw [hF_eq, intervalIntegral.integral_const_mul, intervalIntegral_exp_two_pi_I_mul_int k,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne, mul_zero]
      · simp [F, ha_mod ((m : ℤ) - 8) r hmod]
  rw [show (∫ x in (0 : ℝ)..1, P r (uhpPt x y hy) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4)) =
      ∫ x : ℝ, P r (uhpPt x y hy) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (s : ℂ) ^ 2 * (uhpPt x y hy : ℂ) / 4) ∂μ from
    intervalIntegral.integral_of_le zero_le_one]
  exact (h_hasSum_int.congr_fun fun m ↦ (h_eval m).symm).unique
    (hasSum_ite_eq (s ^ 2 + 8) (a ((s : ℤ) ^ 2) r : ℂ))

/-! ### 3. Symmetric Farey Dissection -/

/-- Left Farey arc half-width around `q ∈ Rat.fareyHalfOpenFinset N`. -/
noncomputable def fareyThetaLeft (N : ℕ) (q : ℚ) : ℝ :=
  if q = 0 then 1 / ((N : ℝ) + 1) else (q : ℝ) - (Rat.fareyLeftCut N q : ℝ)

theorem fareyThetaLeft_def (N : ℕ) (q : ℚ) :
    fareyThetaLeft N q =
      if q = 0 then 1 / ((N : ℝ) + 1) else (q : ℝ) - (Rat.fareyLeftCut N q : ℝ) := by
  rw [fareyThetaLeft]

/-- Right Farey arc half-width around `q ∈ Rat.fareyHalfOpenFinset N`. -/
noncomputable def fareyThetaRight (N : ℕ) (q : ℚ) : ℝ :=
  (Rat.fareyRightCut N q : ℝ) - (q : ℝ)

theorem fareyThetaRight_def (N : ℕ) (q : ℚ) :
    fareyThetaRight N q = (Rat.fareyRightCut N q : ℝ) - (q : ℝ) := by
  rw [fareyThetaRight]

theorem fareyTheta_bounds {N : ℕ} (_hN : 1 ≤ N) {q : ℚ}
    (hq : q ∈ Rat.fareyHalfOpenFinset N) :
    1 / ((q.den : ℝ) * ((q.den : ℝ) + (N : ℝ))) ≤ fareyThetaLeft N q ∧
    fareyThetaLeft N q ≤ 1 / ((q.den : ℝ) * ((N : ℝ) + 1)) ∧
    1 / ((q.den : ℝ) * ((q.den : ℝ) + (N : ℝ))) ≤ fareyThetaRight N q ∧
    fareyThetaRight N q ≤ 1 / ((q.den : ℝ) * ((N : ℝ) + 1)) := by
  have hmem := Rat.mem_fareyHalfOpenFinset.mp hq
  have hfin := Rat.fareyHalfOpenFinset_subset_fareyFinset N hq
  have hr1 : 1 / ((q.den : ℝ) * ((q.den : ℝ) + (N : ℝ))) ≤ fareyThetaRight N q := by
    have h := Rat.cast_le (K := ℝ).mpr (Rat.le_fareyRightCut_sub hfin hmem.1.2)
    push_cast at h; exact h
  have hr2 : fareyThetaRight N q ≤ 1 / ((q.den : ℝ) * ((N : ℝ) + 1)) := by
    have h := Rat.cast_le (K := ℝ).mpr (Rat.fareyRightCut_sub_le hfin hmem.1.2)
    push_cast at h; exact h
  by_cases hq0 : q = 0
  · subst hq0; exact ⟨by simp [fareyThetaLeft, add_comm], by simp [fareyThetaLeft], hr1, hr2⟩
  · have hq_pos : 0 < q := lt_of_le_of_ne hmem.1.1 (Ne.symm hq0)
    have hl1 : 1 / ((q.den : ℝ) * ((q.den : ℝ) + (N : ℝ))) ≤
        (q : ℝ) - (Rat.fareyLeftCut N q : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (Rat.le_sub_fareyLeftCut hfin hq_pos)
      push_cast at h; exact h
    have hl2 : (q : ℝ) - (Rat.fareyLeftCut N q : ℝ) ≤ 1 / ((q.den : ℝ) * ((N : ℝ) + 1)) := by
      have h := Rat.cast_le (K := ℝ).mpr (Rat.sub_fareyLeftCut_le hfin hq_pos)
      push_cast at h; exact h
    simp only [fareyThetaLeft, hq0, ↓reduceIte]; exact ⟨hl1, hl2, hr1, hr2⟩

theorem fareyDissect_intervalIntegral {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    ∫ x in (0 : ℝ)..1, f x =
      ∑ q ∈ Rat.fareyHalfOpenFinset N,
        ∫ u in (-fareyThetaLeft N q)..(fareyThetaRight N q), f ((q : ℝ) + u) := by
  rw [Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut hN (hf_cont.intervalIntegrable 0 1),
    ← Finset.add_sum_erase _ _ (Rat.one_mem_fareyFinset hN), Rat.fareyFinset_erase_one,
    ← Finset.add_sum_erase _ _ (Rat.zero_mem_fareyHalfOpenFinset hN),
    ← Finset.add_sum_erase _ _ (Rat.zero_mem_fareyHalfOpenFinset hN)]
  have hL0 : (Rat.fareyLeftCut N 0 : ℝ) = 0 := by simp [Rat.fareyLeftCut_zero]
  have hR0 : (Rat.fareyRightCut N 0 : ℝ) = 1 / ((N : ℝ) + 1) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.fareyRightCut_zero_right hN); push_cast at h; exact h
  have hL1 : (Rat.fareyLeftCut N 1 : ℝ) = (N : ℝ) / ((N : ℝ) + 1) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.fareyLeftCut_one_right hN); push_cast at h; exact h
  have hR1 : (Rat.fareyRightCut N 1 : ℝ) = 1 := by simp [Rat.fareyRightCut_one]
  have h1_shift : ∫ x in (Rat.fareyLeftCut N 1 : ℝ)..(Rat.fareyRightCut N 1 : ℝ), f x =
      ∫ u in (-1 / ((N : ℝ) + 1))..0, f u := by
    have h_sh := (intervalIntegral.integral_comp_add_right f 1
      (a := -1 / ((N : ℝ) + 1)) (b := 0)).symm
    rw [zero_add] at h_sh
    have hsub : (N : ℝ) / ((N : ℝ) + 1) = -1 / ((N : ℝ) + 1) + 1 := by
      field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]; ring
    rw [hL1, hR1, hsub, h_sh]; exact intervalIntegral.integral_congr fun u _ ↦ hf_per u
  have h0_splice :
      (∫ x in (Rat.fareyLeftCut N 1 : ℝ)..(Rat.fareyRightCut N 1 : ℝ), f x) +
        (∫ x in (Rat.fareyLeftCut N 0 : ℝ)..(Rat.fareyRightCut N 0 : ℝ), f x) =
      ∫ u in (-fareyThetaLeft N 0)..(fareyThetaRight N 0), f ((0 : ℚ) + u) := by
    rw [h1_shift, hL0, hR0, intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-1 / ((N : ℝ) + 1)) 0)
      (hf_cont.intervalIntegrable 0 (1 / ((N : ℝ) + 1)))]
    simp [fareyThetaLeft, fareyThetaRight, hR0, neg_div]
  rw [← add_assoc, h0_splice]
  congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
  have h_sh := (intervalIntegral.integral_comp_add_right f (q : ℝ)
    (a := -fareyThetaLeft N q) (b := fareyThetaRight N q)).symm
  rw [show (Rat.fareyLeftCut N q : ℝ) = -fareyThetaLeft N q + (q : ℝ) by
      simp [fareyThetaLeft, hq0],
    show (Rat.fareyRightCut N q : ℝ) = fareyThetaRight N q + (q : ℝ) by
      simp [fareyThetaRight], h_sh]
  simp_rw [add_comm _ (q : ℝ)]

theorem sum_fareyTheta {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Rat.fareyHalfOpenFinset N, (fareyThetaLeft N q + fareyThetaRight N q) = 1 := by
  have h := fareyDissect_intervalIntegral hN (f := fun _ : ℝ ↦ (1 : ℂ)) continuous_const
    (fun _ ↦ rfl)
  simp only [intervalIntegral.integral_const, sub_zero, sub_neg_eq_add, add_comm,
    Complex.real_smul, mul_one] at h
  norm_cast at h; exact h.symm

/-! ### 4. Ford Circles and Vertical Contour Shift -/

theorem sqrt_neg_I_mul_of_re_pos {t : ℂ} (ht : 0 < t.re) :
    Complex.sqrt (-Complex.I * t) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) * t ^ (1 / 2 : ℂ) := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  obtain ⟨harg1, harg2⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ht))
  have hlog_eq : Complex.log (-Complex.I * t) =
      Complex.log t - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hexp : Complex.exp (Complex.log t - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        -Complex.I * t := by
      rw [Complex.exp_sub, Complex.exp_log ht0, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, inv_I]; ring
    rw [← hexp]; refine Complex.log_exp ?_ ?_ <;>
      simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] <;>
      linarith [Real.pi_pos]
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = 1 / 2 by norm_num,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ht0),
    Complex.cpow_def_of_ne_zero ht0, hlog_eq, sub_mul, Complex.exp_sub, div_eq_mul_inv,
    ← Complex.exp_neg, mul_comm]
  congr 1; congr 1; push_cast; ring

private lemma sq_norm_add_mul_I (σ u : ℝ) :
    ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private lemma integrable_inv_sq_add_mul_sq {σ c : ℝ} (hσ : 0 < σ) (hc : c ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (σ ^ 2 + (c * ξ) ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' (div_ne_zero hc hσ.ne')).const_mul
    (σ ^ 2)⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [← mul_inv]; congr 1; field_simp [pow_ne_zero 2 hσ.ne']

private lemma rademacherKernel_differentiableOn_re_pos (A B : ℝ) :
    DifferentiableOn ℂ (rademacherKernel A B) {z : ℂ | 0 < z.re} := fun z hz ↦ by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hcp : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (-(7 / 2 : ℂ))) z :=
    ((hasDerivAt_id z).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).differentiableAt
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp ((A : ℂ) * w + (B : ℂ) / w)) z :=
    (((hasDerivAt_id z).const_mul (A : ℂ)).add
      (((hasDerivAt_id z).inv hz0).const_mul (B : ℂ))).congr_deriv rfl |>.cexp.differentiableAt
  exact (hcp.mul hexp).differentiableWithinAt

private lemma norm_rademacherKernel_le {A B : ℝ} {z : ℂ} (hz : 0 < z.re) :
    ‖rademacherKernel A B z‖ ≤ ‖z‖ ^ (-7 / 2 : ℝ) *
      Real.exp (A * z.re + B * z.re / ‖z‖ ^ 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hre : (-(7 / 2 : ℂ)).re = (-7 / 2 : ℝ) := by norm_num
  have him : (-(7 / 2 : ℂ)).im = 0 := by norm_num
  have hexp_re : ((A : ℂ) * z + (B : ℂ) / z).re = A * z.re + B * z.re / ‖z‖ ^ 2 := by
    rw [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.normSq_eq_norm_sq]; simp
  rw [rademacherKernel_def, norm_mul, Complex.norm_cpow_of_ne_zero hz0, Complex.norm_exp,
    hre, him, mul_zero, Real.exp_zero, div_one, hexp_re]

theorem rademacherKernel_vertical_integrable {A B : ℝ} (hB : 0 < B) :
    Integrable (fun v : ℝ ↦ rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) := by
  have h0 : Integrable (fun v : ℝ ↦ ((1 / 2 : ℝ) ^ 2 + v ^ 2)⁻¹) := by
    simpa using integrable_inv_sq_add_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) one_ne_zero
  have h_cont : Continuous (fun v : ℝ ↦
      rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun v ↦
      (((rademacherKernel_differentiableOn_re_pos A B) _ (by simp)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))).continuousAt.comp
        (by fun_prop)
  refine (h0.const_mul (Real.exp (A / 2 + 2 * B) * (1 / 4 : ℝ) ^ (-3 / 4 : ℝ))).mono'
    h_cont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  set z : ℂ := (1 / 2 : ℂ) + (v : ℂ) * Complex.I
  have hns : ‖z‖ ^ 2 = 1 / 4 + v ^ 2 := by
    dsimp only [z]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, sq_norm_add_mul_I]
    norm_num
  have h_ge : 1 / 4 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg v]
  have hpow : ‖z‖ ^ (-7 / 2 : ℝ) = (‖z‖ ^ 2) ^ (-7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; norm_num
  have hpow_le : (‖z‖ ^ 2) ^ (-7 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (-3 / 4 : ℝ) * (‖z‖ ^ 2)⁻¹ := by
    rw [show (-7 / 4 : ℝ) = (-3 / 4 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_neg_one]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) h_ge (by norm_num))
  have hexp : Real.exp (A * z.re + B * z.re / ‖z‖ ^ 2) ≤ Real.exp (A / 2 + 2 * B) := by
    refine Real.exp_le_exp.mpr ?_; rw [show z.re = 1 / 2 by simp [z]]
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ B * (1 / 2)) (by norm_num) h_ge]
  calc ‖rademacherKernel A B z‖
      ≤ ‖z‖ ^ (-7 / 2 : ℝ) * Real.exp (A * z.re + B * z.re / ‖z‖ ^ 2) :=
        norm_rademacherKernel_le (by simp [z])
    _ ≤ (1 / 4 : ℝ) ^ (-3 / 4 : ℝ) * (‖z‖ ^ 2)⁻¹ * Real.exp (A / 2 + 2 * B) := by
        rw [hpow]; gcongr
    _ = (Real.exp (A / 2 + 2 * B) * (1 / 4 : ℝ) ^ (-3 / 4 : ℝ)) *
          ((1 / 2 : ℝ) ^ 2 + v ^ 2)⁻¹ := by rw [hns]; ring_nf

private lemma rpow_neg_div_five {x M p : ℝ} (hM : 0 < M) (hx : M / 5 ≤ x) (hp : 0 ≤ p) :
    x ^ (-p) ≤ 5 ^ p * M ^ (-p) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hM.le]
  calc (x ^ p)⁻¹ ≤ ((M / 5) ^ p)⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hx hp)
    _ = 5 ^ p * (M ^ p)⁻¹ := by
        rw [Real.div_rpow hM.le (by norm_num), inv_div, div_eq_mul_inv, mul_comm]

private lemma rademacherKernel_horiz_bound {m₀ s c N : ℕ} (hc : 1 ≤ c)
    {A B x v : ℝ} (hA : A = Real.pi * (m₀ : ℝ) / (4 * (c : ℝ)))
    (hB : B = Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ)))
    (hx_lo : 1 / 2 ≤ x) (hx_hi : x ≤ 4 * (c : ℝ)) (hv_lo : ((N : ℝ) + 1) / 5 ≤ |v|) :
    ‖(1 / (c : ℂ)) * ∫ σ in (1 / 2)..x, rademacherKernel A B ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (4 * Real.exp (Real.pi * (m₀ : ℝ) + 25 * Real.pi * (s : ℝ) ^ 2) * 5 ^ (7 / 2 : ℝ)) *
        ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have h_pt : ∀ σ ∈ Set.uIoc (1 / 2) x,
      ‖rademacherKernel A B ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (Real.pi * (m₀ : ℝ) + 25 * Real.pi * (s : ℝ) ^ 2) *
          5 ^ (7 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) := fun σ hσ ↦ by
    rw [Set.uIoc_of_le hx_lo] at hσ
    set z : ℂ := (σ : ℂ) + (v : ℂ) * Complex.I
    have hz_re : z.re = σ := by simp [z]
    have hz_ge : ((N : ℝ) + 1) / 5 ≤ ‖z‖ :=
      hv_lo.trans (by simpa [z] using Complex.abs_im_le_norm z)
    have hpow_le : ‖z‖ ^ (-7 / 2 : ℝ) ≤ 5 ^ (7 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) := by
      simpa only [neg_div] using rpow_neg_div_five (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        hz_ge (by norm_num : (0 : ℝ) ≤ 7 / 2)
    have hA_le : A * z.re ≤ Real.pi * (m₀ : ℝ) := by
      rw [hz_re, hA]
      exact (mul_le_mul_of_nonneg_left (hσ.2.trans hx_hi) (by positivity)).trans_eq
        (by field_simp [hc_pos.ne'])
    have hB_le : B * z.re / ‖z‖ ^ 2 ≤ 25 * Real.pi * (s : ℝ) ^ 2 := by
      rw [hz_re, hB]
      have hz_sq : (1 / 25 : ℝ) ≤ ‖z‖ ^ 2 := by
        have : 1 / 5 ≤ ‖z‖ := by linarith [show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith]
        nlinarith
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hσ.2.trans hx_hi)
        (by positivity)) (by norm_num) hz_sq).trans_eq (by field_simp [hc_pos.ne'])
    exact ((norm_rademacherKernel_le (by rw [hz_re]; linarith [hσ.1])).trans
      (mul_le_mul hpow_le (Real.exp_le_exp.mpr (add_le_add hA_le hB_le))
        (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
  have hlen : |x - 1 / 2| ≤ 4 * (c : ℝ) := by rw [abs_of_nonneg (by linarith)]; linarith
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (c : ℝ)) * ‖∫ σ in (1 / 2)..x, rademacherKernel A B ((σ : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ (1 / (c : ℝ)) * ((Real.exp (Real.pi * (m₀ : ℝ) + 25 * Real.pi * (s : ℝ) ^ 2) *
          5 ^ (7 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-7 / 2 : ℝ)) * (4 * (c : ℝ))) := by
        gcongr; exact hint.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ = _ := by field_simp [hc_pos.ne']

private lemma rademacherKernel_tail_bound {m₀ s c N : ℕ} (_hs : 1 ≤ s) (hc : 1 ≤ c)
    {A B M : ℝ} (hA : A = Real.pi * (m₀ : ℝ) / (4 * (c : ℝ)))
    (hB : B = Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ)))
    (hM : ((N : ℝ) + 1) / 5 ≤ M) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ‖(1 / (c : ℂ)) * ∫ v in Set.Ioi M,
        rademacherKernel A B ((1 / 2 : ℂ) + ((sg * v : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / (c : ℝ)) * (2 / 5 * Real.exp (Real.pi * (m₀ : ℝ) / 8 + Real.pi * (s : ℝ) ^ 2 / 2) *
        5 ^ (5 / 2 : ℝ)) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hB_pos : 0 < B := by rw [hB]; positivity
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let K : ℝ := Real.exp (Real.pi * (m₀ : ℝ) / 8 + Real.pi * (s : ℝ) ^ 2 / 2)
  have h_pt : ∀ v ∈ Set.Ioi M,
      ‖rademacherKernel A B ((1 / 2 : ℂ) + ((sg * v : ℝ) : ℂ) * Complex.I)‖ ≤
        K * v ^ (-7 / 2 : ℝ) := fun v hv ↦ by
    have hv_pos : 0 < v := lt_trans hM_pos hv
    set z : ℂ := (1 / 2 : ℂ) + ((sg * v : ℝ) : ℂ) * Complex.I
    have hz_ge : v ≤ ‖z‖ := by
      have h2 : |sg * v| = v := by rcases hsg with rfl | rfl <;> simp [abs_of_pos hv_pos]
      linarith [show |sg * v| ≤ ‖z‖ by simpa [z] using Complex.abs_im_le_norm z]
    have hpow_le : ‖z‖ ^ (-7 / 2 : ℝ) ≤ v ^ (-7 / 2 : ℝ) := by
      rw [show (-7 / 2 : ℝ) = -(7 / 2 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg z),
        Real.rpow_neg hv_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hv_pos.le hz_ge (by norm_num))
    have h_ge : 1 / 4 ≤ ‖z‖ ^ 2 := by
      dsimp only [z]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, sq_norm_add_mul_I]
      linarith [sq_nonneg (sg * v)]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hA_le : A * z.re ≤ Real.pi * (m₀ : ℝ) / 8 := by
      rw [show z.re = 1 / 2 by simp [z], hA, div_mul_div_comm, mul_one,
        show 4 * (c : ℝ) * 2 = 8 * (c : ℝ) by ring]
      exact div_le_div_of_nonneg_left (a := Real.pi * (m₀ : ℝ))
        (by positivity : 0 ≤ Real.pi * (m₀ : ℝ)) (by norm_num) (by linarith)
    have hB_le : B * z.re / ‖z‖ ^ 2 ≤ Real.pi * (s : ℝ) ^ 2 / 2 := by
      rw [show z.re = 1 / 2 by simp [z], hB]
      have hB1 : Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ)) ≤ Real.pi * (s : ℝ) ^ 2 / 4 :=
        div_le_div_of_nonneg_left (a := Real.pi * (s : ℝ) ^ 2)
          (by positivity) (by norm_num) (by linarith)
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hB1 (by norm_num))
        (by norm_num) h_ge).trans_eq (by ring)
    exact ((norm_rademacherKernel_le (by simp [z])).trans
      (mul_le_mul hpow_le (Real.exp_le_exp.mpr (add_le_add hA_le hB_le))
        (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have hint_le : ‖∫ v in Set.Ioi M,
        rademacherKernel A B ((1 / 2 : ℂ) + ((sg * v : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ v in Set.Ioi M, K * v ^ (-7 / 2 : ℝ) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on ?_
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 / 2 : ℝ) < -1) hM_pos).const_mul K)
        measurableSet_Ioi h_pt)
    rcases hsg with rfl | rfl
    · simpa using (rademacherKernel_vertical_integrable hB_pos).norm.integrableOn
    · simpa using (rademacherKernel_vertical_integrable hB_pos).comp_neg.norm.integrableOn
  have h_eval : ∫ v in Set.Ioi M, K * v ^ (-7 / 2 : ℝ) = 2 / 5 * K * M ^ (-5 / 2 : ℝ) := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-7 / 2 : ℝ) < -1) hM_pos]; norm_num; ring
  have hM_pow : M ^ (-5 / 2 : ℝ) ≤ 5 ^ (5 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
    simpa only [neg_div] using rpow_neg_div_five (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      hM (by norm_num : (0 : ℝ) ≤ 5 / 2)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (c : ℝ)) * ‖∫ v in Set.Ioi M,
        rademacherKernel A B ((1 / 2 : ℂ) + ((sg * v : ℝ) : ℂ) * Complex.I)‖
      ≤ (1 / (c : ℝ)) * (2 / 5 * K * (5 ^ (5 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (h_eval ▸ by gcongr)) (by positivity)
    _ = _ := by ring

/-- Ford-circle parameter `(c * (1/N^2 - i u))⁻¹`. -/
noncomputable def fordT (c N : ℕ) (u : ℝ) : ℂ :=
  ((c : ℂ) * (((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) - Complex.I * (u : ℂ)))⁻¹

theorem fordT_def (c N : ℕ) (u : ℝ) :
    fordT c N u = ((c : ℂ) * (((1 / (N : ℝ) ^ 2 : ℝ) : ℂ) - Complex.I * (u : ℂ)))⁻¹ := by
  rw [fordT]

theorem fordT_re_im (c N : ℕ) (u : ℝ) :
    let y : ℝ := 1 / (N : ℝ) ^ 2
    (fordT c N u).re = y / ((c : ℝ) * (y ^ 2 + u ^ 2)) ∧
    (fordT c N u).im = u / ((c : ℝ) * (y ^ 2 + u ^ 2)) ∧
    ‖fordT c N u‖ ^ 2 = 1 / ((c : ℝ) ^ 2 * (y ^ 2 + u ^ 2)) := by
  intro y
  have hns : Complex.normSq ((c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))) =
      (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_natCast, Complex.normSq_apply]; simp; ring
  rcases eq_or_ne (c : ℝ) 0 with hc0 | hc0
  · simp [fordT, hc0]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [fordT]; rw [Complex.inv_re, hns]
    have hre : ((c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))).re = (c : ℝ) * y := by simp
    rw [hre]; field_simp [hc0]
  · dsimp only [fordT]; rw [Complex.inv_im, hns]
    have him : ((c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))).im = -((c : ℝ) * u) := by simp
    rw [him, neg_neg]; field_simp [hc0]
  · dsimp only [fordT]; rw [norm_inv, inv_pow, Complex.sq_norm, hns, one_div]

theorem fordT_small_u {c N : ℕ} (hc : 1 ≤ c) (hcN : c ≤ N) {u : ℝ}
    (hu : |u| ≤ 1 / ((c : ℝ) * ((N : ℝ) + 1))) :
    let y : ℝ := 1 / (N : ℝ) ^ 2
    ‖(c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))‖ ^ 2 ≤ 2 / (N : ℝ) ^ 2 ∧
    1 / 2 ≤ (fordT c N u).re / (c : ℝ) ∧ 1 / 2 ≤ (fordT c N u).re := by
  intro y
  have hN : 1 ≤ N := le_trans hc hcN
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcN' : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcN
  have hu2 : u ^ 2 ≤ 1 / ((c : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    have h1 : |u| ≤ 1 / ((c : ℝ) * (N : ℝ)) :=
      hu.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (1 / ((c : ℝ) * (N : ℝ))) ^ 2 := by gcongr
      _ = 1 / ((c : ℝ) ^ 2 * (N : ℝ) ^ 2) := by ring
  have hy2 : y ^ 2 ≤ 1 / ((c : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    dsimp [y]; rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      one_mul]; nlinarith [sq_le_sq' (by linarith) hcN', sq_nonneg (N : ℝ)]
  have hsum2 : y ^ 2 + u ^ 2 ≤ 2 / ((c : ℝ) ^ 2 * (N : ℝ) ^ 2) :=
    (add_le_add hy2 hu2).trans_eq (by ring)
  have hnorm_sq : ‖(c : ℂ) * ((y : ℂ) - Complex.I * (u : ℂ))‖ ^ 2 =
      (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_mul, Complex.normSq_natCast, Complex.normSq_apply]
    simp; ring
  have hden : (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) ≤ 2 * y :=
    (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq
      (by dsimp [y]; field_simp [hc_pos.ne'])
  have hre_div : 1 / 2 ≤ (fordT c N u).re / (c : ℝ) := by
    rw [(fordT_re_im c N u).1, div_div, show (c : ℝ) * (y ^ 2 + u ^ 2) * (c : ℝ) =
        (c : ℝ) ^ 2 * (y ^ 2 + u ^ 2) by ring, div_le_div_iff₀ zero_lt_two (by positivity), one_mul]
    linarith
  have hre : 1 / 2 ≤ (fordT c N u).re := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    calc (1 / 2 : ℝ) = (1 / 2) * 1 := (mul_one _).symm
      _ ≤ ((fordT c N u).re / (c : ℝ)) * (c : ℝ) :=
          mul_le_mul hre_div hc1 zero_le_one (by positivity)
      _ = (fordT c N u).re := div_mul_cancel₀ _ hc_pos.ne'
  refine ⟨?_, hre_div, hre⟩
  rw [hnorm_sq]; exact hden.trans_eq (by dsimp [y]; ring)

theorem fordT_arc_bounds {c N : ℕ} (hc : 1 ≤ c) (hcN : c ≤ N) {u : ℝ}
    (hu_lo : 1 / ((c : ℝ) * ((c : ℝ) + (N : ℝ))) ≤ |u|)
    (hu_hi : |u| ≤ 1 / ((c : ℝ) * ((N : ℝ) + 1))) :
    1 / 2 ≤ (fordT c N u).re ∧ (fordT c N u).re ≤ 4 * (c : ℝ) ∧
    ((N : ℝ) + 1) / 5 ≤ |(fordT c N u).im| := by
  let y : ℝ := 1 / (N : ℝ) ^ 2
  have hN : 1 ≤ N := le_trans hc hcN
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcN' : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcN
  have hu_ge : 1 / (2 * (c : ℝ) * (N : ℝ)) ≤ |u| := le_trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]; nlinarith) hu_lo
  have hre_hi : (fordT c N u).re ≤ 4 * (c : ℝ) := by
    have hu_sq : 1 / (4 * (c : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ u ^ 2 := by
      calc 1 / (4 * (c : ℝ) ^ 2 * (N : ℝ) ^ 2) = (1 / (2 * (c : ℝ) * (N : ℝ))) ^ 2 := by ring
        _ ≤ |u| ^ 2 := by gcongr
        _ = u ^ 2 := sq_abs u
    rw [(fordT_re_im c N u).1, div_le_iff₀ (by positivity)]
    calc y = 4 * (c : ℝ) * ((c : ℝ) * (1 / (4 * (c : ℝ) ^ 2 * (N : ℝ) ^ 2))) := by
          dsimp [y]; field_simp [hc_pos.ne', hN_pos.ne']
      _ ≤ 4 * (c : ℝ) * ((c : ℝ) * (y ^ 2 + u ^ 2)) := by gcongr; linarith [sq_nonneg y]
  have him_lo : ((N : ℝ) + 1) / 5 ≤ |(fordT c N u).im| := by
    have hy_le : y ≤ 2 * |u| := by
      calc y = 2 * (1 / (2 * (c : ℝ) * (N : ℝ))) * ((c : ℝ) / (N : ℝ)) := by
            dsimp [y]; field_simp [hc_pos.ne', hN_pos.ne']
        _ ≤ 2 * |u| * 1 := by gcongr; exact (div_le_one hN_pos).mpr hcN'
        _ = 2 * |u| := mul_one _
    have hy_sq : y ^ 2 ≤ 4 * |u| ^ 2 := by
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      nlinarith
    have h_den : y ^ 2 + u ^ 2 ≤ 5 * |u| ^ 2 := by
      have hu_eq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      linarith
    rw [(fordT_re_im c N u).2.1, abs_div,
      abs_of_pos (by positivity : 0 < (c : ℝ) * (y ^ 2 + u ^ 2)),
      div_le_div_iff₀ (by norm_num) (by positivity)]
    calc ((N : ℝ) + 1) * ((c : ℝ) * (y ^ 2 + u ^ 2))
        ≤ ((N : ℝ) + 1) * ((c : ℝ) * (5 * |u| ^ 2)) := by gcongr
      _ = 5 * |u| * ((c : ℝ) * ((N : ℝ) + 1) * |u|) := by ring
      _ ≤ 5 * |u| * 1 := by
          gcongr; rw [mul_comm, ← le_div_iff₀ (by positivity)]; simpa [one_div] using hu_hi
      _ = |u| * 5 := by ring
  exact ⟨(fordT_small_u hc hcN hu_hi).2.2, hre_hi, him_lo⟩

theorem rademacherKernel_contour_shift {m₀ s c N : ℕ} (hs : 1 ≤ s)
    (hc : 1 ≤ c) (hcN : c ≤ N) {θ₁ θ₂ : ℝ}
    (hθ₁_lo : 1 / ((c : ℝ) * ((c : ℝ) + (N : ℝ))) ≤ θ₁)
    (hθ₁_hi : θ₁ ≤ 1 / ((c : ℝ) * ((N : ℝ) + 1)))
    (hθ₂_lo : 1 / ((c : ℝ) * ((c : ℝ) + (N : ℝ))) ≤ θ₂)
    (hθ₂_hi : θ₂ ≤ 1 / ((c : ℝ) * ((N : ℝ) + 1))) :
    let A : ℝ := Real.pi * (m₀ : ℝ) / (4 * (c : ℝ))
    let B : ℝ := Real.pi * (s : ℝ) ^ 2 / (4 * (c : ℝ))
    ‖(1 / (c : ℂ)) * (∫ u in (-θ₁)..θ₂,
        rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
      (Complex.I / (c : ℂ)) *
        ∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (8 * Real.exp (Real.pi * (m₀ : ℝ) + 25 * Real.pi * (s : ℝ) ^ 2) * 5 ^ (7 / 2 : ℝ)) *
        ((N : ℝ) + 1) ^ (-7 / 2 : ℝ) +
      (1 / (c : ℝ)) * (4 / 5 * Real.exp (Real.pi * (m₀ : ℝ) / 8 + Real.pi * (s : ℝ) ^ 2 / 2) *
        5 ^ (5 / 2 : ℝ)) * ((N : ℝ) + 1) ^ (-5 / 2 : ℝ) := by
  intro A B
  let y : ℝ := 1 / (N : ℝ) ^ 2
  have hN : 1 ≤ N := le_trans hc hcN
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hθ₁_pos : 0 < θ₁ := lt_of_lt_of_le (by positivity) hθ₁_lo
  have hθ₂_pos : 0 < θ₂ := lt_of_lt_of_le (by positivity) hθ₂_lo
  obtain ⟨hx₁_lo, hx₁_hi, hv₁_lo⟩ := fordT_arc_bounds hc hcN
    (u := -θ₁) (by rw [abs_neg, abs_of_pos hθ₁_pos]; exact hθ₁_lo)
    (by rw [abs_neg, abs_of_pos hθ₁_pos]; exact hθ₁_hi)
  obtain ⟨hx₂_lo, hx₂_hi, hv₂_lo⟩ := fordT_arc_bounds hc hcN
    (u := θ₂) (by rw [abs_of_pos hθ₂_pos]; exact hθ₂_lo)
    (by rw [abs_of_pos hθ₂_pos]; exact hθ₂_hi)
  let x₁ : ℝ := (fordT c N (-θ₁)).re; let v₁ : ℝ := (fordT c N (-θ₁)).im
  let x₂ : ℝ := (fordT c N θ₂).re; let v₂ : ℝ := (fordT c N θ₂).im
  have hv₁_neg : v₁ < 0 := by
    have h1 := (fordT_re_im c N (-θ₁)).2.1
    change v₁ = -θ₁ / ((c : ℝ) * (y ^ 2 + (-θ₁) ^ 2)) at h1
    rw [h1, neg_div]
    linarith [show 0 < θ₁ / ((c : ℝ) * (y ^ 2 + (-θ₁) ^ 2)) by positivity]
  have hv₂_pos : 0 < v₂ := by
    have h2 := (fordT_re_im c N θ₂).2.1
    change v₂ = θ₂ / ((c : ℝ) * (y ^ 2 + θ₂ ^ 2)) at h2
    rw [h2]; positivity
  let R₀ : ℝ := 1 / (2 * (c : ℝ) * y)
  let R : ℝ := max (R₀ + 1) (1 / 4 + (1 / ((c : ℝ) * y)) ^ 2 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hR₀_lt : R₀ < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR_inv : 1 / 4 + (1 / ((c : ℝ) * y)) ^ 2 < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hball_re : ∀ z ∈ Metric.ball (R : ℂ) R, 0 < z.re := fun z hz ↦ by
    have hd : |z.re - R| ≤ ‖z - (R : ℂ)‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (R : ℂ))
    linarith [(abs_lt.mp (lt_of_le_of_lt hd
      (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz))).1]
  have hball_iff : ∀ z : ℂ, ‖z‖ ^ 2 < 2 * R * z.re → z ∈ Metric.ball (R : ℂ) R := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hR_pos.le,
      Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, ← Complex.sq_norm]
    have hre : (z * starRingEnd ℂ (R : ℂ)).re = z.re * R := by simp [Complex.mul_re]
    rw [hre]; linarith
  have ht_pos : ∀ u : ℝ, 0 < (fordT c N u).re := fun u ↦ by
    rw [(fordT_re_im c N u).1]; positivity
  have ht_ball : ∀ u : ℝ, fordT c N u ∈ Metric.ball (R : ℂ) R := fun u ↦ by
    refine hball_iff _ ?_
    have h1 := (fordT_re_im c N u).2.2
    have h2 := (fordT_re_im c N u).1
    change ‖fordT c N u‖ ^ 2 = 1 / ((c : ℝ) ^ 2 * (y ^ 2 + u ^ 2)) at h1
    change (fordT c N u).re = y / ((c : ℝ) * (y ^ 2 + u ^ 2)) at h2
    rw [show ‖fordT c N u‖ ^ 2 = 2 * R₀ * (fordT c N u).re by
      rw [h1, h2]; dsimp [R₀]; field_simp [hc_pos.ne', hy_pos.ne']]
    exact mul_lt_mul_of_pos_right (by linarith [hR₀_lt]) (ht_pos u)
  have ht_norm_le : ∀ u : ℝ, ‖fordT c N u‖ ^ 2 ≤ (1 / ((c : ℝ) * y)) ^ 2 := fun u ↦ by
    have h1 := (fordT_re_im c N u).2.2
    change ‖fordT c N u‖ ^ 2 = 1 / ((c : ℝ) ^ 2 * (y ^ 2 + u ^ 2)) at h1
    rw [h1]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (c : ℝ) ^ 2 * y ^ 2)
      (by nlinarith [sq_nonneg u])).trans_eq (by ring)
  have hdiff_ball := (rademacherKernel_differentiableOn_re_pos A B).mono hball_re
  obtain ⟨F, hF⟩ := hdiff_ball.isExactOn_ball
  have ht_deriv : ∀ u : ℝ, HasDerivAt (fordT c N) (Complex.I * (c : ℂ) * (fordT c N u) ^ 2) u :=
    fun u ↦ by
    let g : ℝ → ℂ := fun r ↦ (c : ℂ) * ((y : ℂ) - Complex.I * (r : ℂ))
    have hg0 : g u ≠ 0 := fun h ↦ by
      have hre : (c : ℝ) * y = 0 := by simpa [g] using congrArg Complex.re h
      linarith [mul_pos hc_pos hy_pos]
    have hg_d : HasDerivAt g (-Complex.I * (c : ℂ)) u := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (y : ℂ) - Complex.I * (r : ℂ)) (0 - Complex.I * 1) u :=
        (hasDerivAt_const u (y : ℂ)).sub (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I)
      rw [zero_sub, mul_one] at h1
      exact (h1.const_mul (c : ℂ)).congr_deriv (by ring)
    exact (hg_d.inv hg0).congr_deriv (by
      change -(-Complex.I * (c : ℂ)) / g u ^ 2 = Complex.I * (c : ℂ) * (fordT c N u) ^ 2
      have hfg : fordT c N u = (g u)⁻¹ := rfl
      rw [hfg]; field_simp [hg0])
  have h_arc_cont : Continuous (fun u : ℝ ↦
      rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) :=
    (continuous_iff_continuousAt.mpr fun u ↦
      ((hdiff_ball _ (ht_ball u)).differentiableAt (Metric.isOpen_ball.mem_nhds
        (ht_ball u))).continuousAt.comp (ht_deriv u).continuousAt).mul
      (continuous_const.mul ((continuous_iff_continuousAt.mpr fun u ↦
        (ht_deriv u).continuousAt).pow 2))
  have h_arc_int : ∫ u in (-θ₁)..θ₂,
      rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2) =
      F (fordT c N θ₂) - F (fordT c N (-θ₁)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ F (fordT c N u))
      (fun u _ ↦ ?_) (h_arc_cont.intervalIntegrable _ _)
    exact ((hF (fordT c N u) (ht_ball u)).scomp u (ht_deriv u)).congr_deriv
      ((smul_eq_mul _ _).trans (mul_comm _ _))
  have hv_mem : ∀ v ∈ Set.uIcc v₁ v₂,
      ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) ∈ Metric.ball (R : ℂ) R := fun v hv ↦ by
    refine hball_iff _ ?_
    have hv_bd : |v| ≤ max |v₁| |v₂| := by
      have hM1 : |v₁| ≤ max |v₁| |v₂| := le_max_left _ _
      have hM2 : |v₂| ≤ max |v₁| |v₂| := le_max_right _ _
      rcases Set.mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le v₁], by linarith [le_abs_self v₂]⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le v₂], by linarith [le_abs_self v₁]⟩
    have hv_sq : ∀ u : ℝ, (fordT c N u).im ^ 2 ≤ (1 / ((c : ℝ) * y)) ^ 2 := fun u ↦
      (le_add_of_nonneg_left (sq_nonneg (fordT c N u).re)).trans <|
        (show (fordT c N u).re ^ 2 + (fordT c N u).im ^ 2 = ‖fordT c N u‖ ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]).symm ▸ ht_norm_le u
    have hv_abs : v ^ 2 ≤ (1 / ((c : ℝ) * y)) ^ 2 := by
      calc v ^ 2 = |v| ^ 2 := (sq_abs v).symm
        _ ≤ (max |v₁| |v₂|) ^ 2 := by gcongr
        _ = max (v₁ ^ 2) (v₂ ^ 2) := by
            rcases le_total |v₁| |v₂| with h | h
            · simp [max_eq_right h, sq_abs, max_eq_right (sq_le_sq.mpr h)]
            · simp [max_eq_left h, sq_abs, max_eq_left (sq_le_sq.mpr h)]
        _ ≤ (1 / ((c : ℝ) * y)) ^ 2 := max_le (hv_sq (-θ₁)) (hv_sq θ₂)
    have hns : ‖(1 / 2 : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = 1 / 4 + v ^ 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, sq_norm_add_mul_I]; norm_num
    rw [hns, show ((1 / 2 : ℂ) + (v : ℂ) * Complex.I).re = 1 / 2 by simp]
    linarith [hR_inv]
  have h_vert_int : ∫ v in v₁..v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.I = F ((1 / 2 : ℂ) + (v₂ : ℂ) * Complex.I) -
        F ((1 / 2 : ℂ) + (v₁ : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v ↦ F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) (fun v hv ↦ ?_)
      ((rademacherKernel_vertical_integrable hB_pos).mul_const Complex.I).intervalIntegrable
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℂ) + (r : ℂ) * Complex.I) Complex.I v :=
      ((hasDerivAt_const v (1 / 2 : ℂ)).add
        (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)).congr_deriv (by simp)
    exact ((hF _ (hv_mem v hv)).scomp v hd).congr_deriv ((smul_eq_mul _ _).trans (mul_comm _ _))
  have h_horiz_eq : ∀ {u : ℝ}, 1 / 2 ≤ (fordT c N u).re →
      ∫ σ in (1 / 2)..(fordT c N u).re,
        rademacherKernel A B ((σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I) =
        F (fordT c N u) - F ((1 / 2 : ℂ) + ((fordT c N u).im : ℂ) * Complex.I) :=
    fun {u} hx_lo ↦ by
    have hmem : ∀ σ ∈ Set.uIcc (1 / 2) (fordT c N u).re,
        ((σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I) ∈ Metric.ball (R : ℂ) R := fun σ hσ ↦ by
      rw [Set.uIcc_of_le hx_lo] at hσ
      refine hball_iff _ ?_
      have hσ2 : σ ^ 2 ≤ (fordT c N u).re ^ 2 := sq_le_sq' (by linarith [hσ.1]) hσ.2
      have htu : (fordT c N u).re ^ 2 + (fordT c N u).im ^ 2 ≤ (1 / ((c : ℝ) * y)) ^ 2 := by
        rw [show (fordT c N u).re ^ 2 + (fordT c N u).im ^ 2 = ‖fordT c N u‖ ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]]
        exact ht_norm_le u
      rw [sq_norm_add_mul_I, show ((σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I).re = σ by simp]
      calc σ ^ 2 + (fordT c N u).im ^ 2 ≤ (1 / ((c : ℝ) * y)) ^ 2 := by linarith
        _ < R := lt_trans (by linarith) hR_inv
        _ = 2 * R * (1 / 2) := by ring
        _ ≤ 2 * R * σ := by gcongr; exact hσ.1
    have hcont : ContinuousOn (fun σ : ℝ ↦
        rademacherKernel A B ((σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I))
        (Set.uIcc (1 / 2) (fordT c N u).re) :=
      hdiff_ball.continuousOn.comp
        (by fun_prop : Continuous fun σ : ℝ ↦
          (σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I).continuousOn hmem
    have htx : (((fordT c N u).re : ℂ) + ((fordT c N u).im : ℂ) * Complex.I) = fordT c N u := by
      apply Complex.ext <;> simp
    have hint_raw := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun σ ↦ F ((σ : ℂ) + ((fordT c N u).im : ℂ) * Complex.I)) (fun σ hσ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + ((fordT c N u).im : ℂ) * Complex.I) 1 σ := by
          simpa using (Complex.ofRealCLM.hasDerivAt).add_const (((fordT c N u).im : ℂ) * Complex.I)
        exact ((hF _ (hmem σ hσ)).scomp σ hd).congr_deriv (by simp [smul_eq_mul]))
      hcont.intervalIntegrable
    push_cast at hint_raw; rwa [htx] at hint_raw
  have h_top := h_horiz_eq hx₂_lo
  have h_bot := h_horiz_eq hx₁_lo
  have h_top_bd := rademacherKernel_horiz_bound (m₀ := m₀) (s := s) (N := N) hc rfl rfl
    hx₂_lo hx₂_hi hv₂_lo
  have h_bot_bd := rademacherKernel_horiz_bound (m₀ := m₀) (s := s) (N := N) hc rfl rfl
    hx₁_lo hx₁_hi hv₁_lo
  have h_vert_split :
      (∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v in v₁..v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) =
      (∫ v in Set.Iic v₁, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) +
        (∫ v in Set.Ioi v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) := by
    let g : ℝ → ℂ := fun v ↦ rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)
    have hg_int := rademacherKernel_vertical_integrable (A := A) hB_pos
    have hv12 : v₁ ≤ v₂ := le_trans hv₁_neg.le hv₂_pos.le
    have h_all : (∫ v in Set.Iic v₂, g v) + (∫ v in Set.Ioi v₂, g v) = ∫ v : ℝ, g v := by
      have h := MeasureTheory.integral_add_compl
        (measurableSet_Iic : MeasurableSet (Set.Iic v₂)) hg_int
      rwa [Set.compl_Iic] at h
    have h_union : ∫ v in Set.Iic v₂, g v =
        (∫ v in Set.Iic v₁, g v) + ∫ v in Set.Ioc v₁ v₂, g v := by
      rw [← Set.Iic_union_Ioc_eq_Iic hv12]
      exact MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc (le_refl _)) measurableSet_Ioc
        hg_int.integrableOn hg_int.integrableOn
    rw [← intervalIntegral.integral_of_le hv12] at h_union; rw [← h_all, h_union]; ring
  have h_pos_tail := rademacherKernel_tail_bound (m₀ := m₀) hs hc (A := A) (B := B) rfl rfl
    (show ((N : ℝ) + 1) / 5 ≤ v₂ by simpa [v₂, abs_of_pos hv₂_pos] using hv₂_lo) (Or.inl rfl)
  simp only [one_mul] at h_pos_tail
  have h_neg_tail := rademacherKernel_tail_bound (m₀ := m₀) hs hc (A := A) (B := B) rfl rfl
    (show ((N : ℝ) + 1) / 5 ≤ -v₁ by simpa [v₁, abs_of_neg hv₁_neg] using hv₁_lo) (Or.inr rfl)
  have h_neg_eq : ∫ v in Set.Ioi (-v₁),
        rademacherKernel A B ((1 / 2 : ℂ) + ((-1 * v : ℝ) : ℂ) * Complex.I) =
      ∫ v in Set.Iic v₁, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) := by
    have h := integral_comp_neg_Ioi (-v₁)
      (fun v ↦ rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I))
    rw [neg_neg] at h; simpa only [neg_one_mul] using h
  rw [h_neg_eq] at h_neg_tail
  let I_top := (1 / (c : ℂ)) * ∫ σ in (1 / 2)..x₂,
    rademacherKernel A B ((σ : ℂ) + (v₂ : ℂ) * Complex.I)
  let I_bot := (1 / (c : ℂ)) * ∫ σ in (1 / 2)..x₁,
    rademacherKernel A B ((σ : ℂ) + (v₁ : ℂ) * Complex.I)
  let I_neg := (1 / (c : ℂ)) * ∫ v in Set.Iic v₁,
    rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)
  let I_pos := (1 / (c : ℂ)) * ∫ v in Set.Ioi v₂,
    rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)
  have h_comb :
      (1 / (c : ℂ)) * (∫ u in (-θ₁)..θ₂,
        rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
      (Complex.I / (c : ℂ)) *
        ∫ v : ℝ, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) =
      I_top - I_bot - Complex.I * I_neg - Complex.I * I_pos := by
    rw [intervalIntegral.integral_mul_const, mul_comm _ Complex.I] at h_vert_int
    have hdiff : (∫ u in (-θ₁)..θ₂,
          rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
        Complex.I * ∫ v in v₁..v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) =
        (∫ σ in (1 / 2)..x₂, rademacherKernel A B ((σ : ℂ) + (v₂ : ℂ) * Complex.I)) -
        (∫ σ in (1 / 2)..x₁, rademacherKernel A B ((σ : ℂ) + (v₁ : ℂ) * Complex.I)) := by
      rw [h_arc_int, h_top, h_bot, h_vert_int]; ring
    have hs1 : (1 / (c : ℂ)) * ((∫ u in (-θ₁)..θ₂,
          rademacherKernel A B (fordT c N u) * (Complex.I * (c : ℂ) * (fordT c N u) ^ 2)) -
        Complex.I * ∫ v in v₁..v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) =
        I_top - I_bot := by rw [hdiff]; dsimp [I_top, I_bot]; ring
    have hs2 : (1 / (c : ℂ)) * Complex.I * ((∫ v : ℝ,
          rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) -
        ∫ v in v₁..v₂, rademacherKernel A B ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)) =
        Complex.I * I_neg + Complex.I * I_pos := by
      rw [h_vert_split]; dsimp [I_neg, I_pos]; ring
    linear_combination hs1 - hs2
  rw [h_comb]
  have htri : ‖I_top - I_bot - Complex.I * I_neg - Complex.I * I_pos‖ ≤
      ‖I_top‖ + ‖I_bot‖ + ‖I_neg‖ + ‖I_pos‖ := by
    have h1 := norm_sub_le (I_top - I_bot - Complex.I * I_neg) (Complex.I * I_pos)
    have h2 := norm_sub_le (I_top - I_bot) (Complex.I * I_neg)
    have h3 := norm_sub_le I_top I_bot
    simp only [norm_mul, Complex.norm_I, one_mul] at h1 h2; linarith
  linarith [htri, h_top_bd, h_bot_bd, h_neg_tail, h_pos_tail]

end

end Papers.arxiv_2607_19427
