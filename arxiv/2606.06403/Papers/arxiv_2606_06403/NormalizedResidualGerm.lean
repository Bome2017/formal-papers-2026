module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.CotangentSum
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2606_06403.SquareFamilyMoments

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Normalized Residual-Circle Eta Germs and Square-Family Reduction (`arXiv:2606.06403`)

This module formalizes the trigonometric and analytic residual-circle germ theory from
Sections 4.2–4.3 and Sections 5.2–5.5 of the paper:

* `Papers.arxiv_2606_06403.trigEtaSum`, `Papers.arxiv_2606_06403.cotangent_sum_identity`,
  `Papers.arxiv_2606_06403.sum_csc_sq_Ico`,
  `Papers.arxiv_2606_06403.trigEtaSum_square_family`,
  `Papers.arxiv_2606_06403.trigEtaSum_square_family_eq`,
  `Papers.arxiv_2606_06403.trigEtaSum_25_4_eq_9`:
  the unnormalized trigonometric ordinary `η` sum `E(P, q)`, the cotangent root-of-unity sum
  identity, and exact ordinary `η` equality in the square family `P = ℓ^2` (`q₁ = ℓ - 1`,
  `q₂ = 2ℓ - 1`, odd `ℓ ≥ 5`) including `(25, 4)` vs `(25, 9)`.
* `Papers.arxiv_2606_06403.oddSpinLift`, `Papers.arxiv_2606_06403.csc_oddSpinLift`,
  `Papers.arxiv_2606_06403.normResEtaGerm`, `Papers.arxiv_2606_06403.relResEtaGerm`,
  `Papers.arxiv_2606_06403.normResEtaGerm_zero_eq_trigEtaSum`,
  `Papers.arxiv_2606_06403.analyticOnNhd_normResEtaGerm`:
  the odd spin-lift representative `Q(q)`, the normalized residual-circle `η` germ
  `E^{norm}_{P,q}` and relative germ `Φ_{q₁,q₂}`, agreement with `E(P, q)` at `δ = 0`, and real
  analyticity on `{δ : ℝ | |δ| < π / P}`.
* `Papers.arxiv_2606_06403.square_family_fixed_denominators_ne_zero`,
  `Papers.arxiv_2606_06403.square_family_pairing_symmetry_and_even`,
  `Papers.arxiv_2606_06403.square_family_ordinary_shadow`,
  `Papers.arxiv_2606_06403.square_family_rho_germ_reduction`,
  `Papers.arxiv_2606_06403.square_family_second_deriv_lt_zero`,
  `Papers.arxiv_2606_06403.square_family_finite_order_germ_ne_zero`:
  pairing symmetry, evenness, vanishing of zeroth and first derivatives at `δ = 0`, exact
  second-derivative reduction `Φ_ℓ''(0) = S_P(α₁) - S_P(α₂) = C_ℓ < 0`, and finite-order
  separation for every odd `ℓ ≥ 5`.
* `Papers.arxiv_2606_06403.L25_pairing_symmetry`,
  `Papers.arxiv_2606_06403.L25_ordinary_eta_cancellation`,
  `Papers.arxiv_2606_06403.L25_first_order_blindness`,
  `Papers.arxiv_2606_06403.L25_exact_second_derivative`,
  `Papers.arxiv_2606_06403.L25_finite_order_germ_ne_zero`:
  the `L(25, 4)` vs `L(25, 9)` specialization (`Φ''(0) = -6080`); the Appendix B `Cyclotomic 50`
  verification lives in `Papers.arxiv_2606_06403.L25CyclotomicCheck`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06403

open Finset

/-! ### 1. Trigonometric ordinary `η` sum and cotangent identities -/

/-- Unnormalized trigonometric ordinary `η` sum
`E(P, q) = ∑_{r=1}^{P-1} csc((P + 1) r π / P) csc((P + 1) q r π / P)`. -/
noncomputable def trigEtaSum (P q : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 P,
    (Real.sin (((P : ℝ) + 1) * (r : ℝ) * Real.pi / (P : ℝ)))⁻¹ *
      (Real.sin (((P : ℝ) + 1) * (q : ℝ) * (r : ℝ) * Real.pi / (P : ℝ)))⁻¹

/-- Definitional unfolding of `trigEtaSum`. -/
theorem trigEtaSum_def (P q : ℕ) :
    trigEtaSum P q =
      ∑ r ∈ Finset.Ico 1 P,
        (Real.sin (((P : ℝ) + 1) * (r : ℝ) * Real.pi / (P : ℝ)))⁻¹ *
          (Real.sin (((P : ℝ) + 1) * (q : ℝ) * (r : ℝ) * Real.pi / (P : ℝ)))⁻¹ := by rfl

private lemma exp_two_I_mul_ne_one {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Complex.exp (2 * (θ : ℂ) * Complex.I) ≠ 1 := by
  intro h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have hC : (θ : ℂ) = (m : ℂ) * (Real.pi : ℂ) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact mul_left_cancel₀ h2I (by rw [show (2 : ℂ) * Complex.I * (θ : ℂ) =
      2 * (θ : ℂ) * Complex.I by ring, hm]; ring)
  have hR : θ = (m : ℝ) * Real.pi := by exact_mod_cast hC
  apply hθ
  rw [hR, Real.sin_int_mul_pi]

/-- **Lemma (`lem:cotangent-sum-identity`).** For every integer `ℓ ≥ 2` and real `x` away from
the poles, `∑_{m=0}^{ℓ-1} cot(x + m π / ℓ) = ℓ cot(ℓ x)`. -/
theorem cotangent_sum_identity {l : ℕ} (hl : 2 ≤ l) {x : ℝ}
    (hx_m : ∀ m ∈ Finset.range l, Real.sin (x + (m : ℝ) * Real.pi / (l : ℝ)) ≠ 0)
    (hx_l : Real.sin ((l : ℝ) * x) ≠ 0) :
    ∑ m ∈ Finset.range l, Real.cot (x + (m : ℝ) * Real.pi / (l : ℝ)) =
      (l : ℝ) * Real.cot ((l : ℝ) * x) := by
  apply Complex.ofReal_injective
  have hl0 : 0 < l := by omega
  have hlC : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl0.ne'
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (l : ℂ))
  let w : ℂ := Complex.exp (2 * (x : ℂ) * Complex.I)
  have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l hl0.ne'
  have hwl : w ^ l = Complex.exp (2 * (((l : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw : w ^ l ≠ 1 := by rw [hwl]; exact exp_two_I_mul_ne_one hx_l
  have hsum := GaussSum.sum_cayley_primitiveRoot hl0 hζ hw
  have hLHS : (∑ m ∈ Finset.range l, (ζ ^ m * w + 1) / (ζ ^ m * w - 1)) =
      -Complex.I * ((∑ m ∈ Finset.range l,
        Real.cot (x + (m : ℝ) * Real.pi / (l : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hzm : ζ ^ m * w =
        Complex.exp (((2 * (x + (m : ℝ) * Real.pi / (l : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ, w]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hlC]; ring
    have hsin_m : Real.sin (2 * (x + (m : ℝ) * Real.pi / (l : ℝ)) / 2) ≠ 0 := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hx_m m hm
    rw [hzm, GaussSum.exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hsin_m,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hRHS : (w ^ l + 1) / (w ^ l - 1) = -Complex.I * (Real.cot ((l : ℝ) * x) : ℂ) := by
    rw [hwl]
    have harg : (2 * (((l : ℝ) * x : ℝ) : ℂ) * Complex.I) =
        (((2 * ((l : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have hsin_l : Real.sin (2 * ((l : ℝ) * x) / 2) ≠ 0 := by
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact hx_l
    rw [harg, GaussSum.exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hsin_l,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mul_div_assoc, hLHS, hRHS] at hsum
  have hI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hres : ((∑ m ∈ Finset.range l, Real.cot (x + (m : ℝ) * Real.pi / (l : ℝ)) : ℝ) : ℂ) =
      (l : ℂ) * (Real.cot ((l : ℝ) * x) : ℂ) :=
    mul_left_cancel₀ hI (by rw [hsum]; ring)
  simpa [Complex.ofReal_mul] using hres

/-- Exact cosecant-square sum `∑_{m=1}^{ℓ-1} csc^2(m π / ℓ) = (ℓ^2 - 1) / 3` for `1 ≤ ℓ`. -/
theorem sum_csc_sq_Ico {l : ℕ} (hl : 1 ≤ l) :
    ∑ m ∈ Finset.Ico 1 l, (Real.sin ((m : ℝ) * Real.pi / (l : ℝ)))⁻¹ ^ 2 =
      ((l : ℝ) ^ 2 - 1) / 3 := by
  have hl0 : 0 < l := by omega
  have hIco : Finset.Ico 1 l = Finset.Ioo 0 l := by ext; simp; omega
  rw [hIco]
  have hterm : ∀ m ∈ Finset.Ioo 0 l,
      (Real.sin ((m : ℝ) * Real.pi / (l : ℝ)))⁻¹ ^ 2 =
        1 + Real.cot (Real.pi * (m : ℝ) / (l : ℝ)) ^ 2 := fun m hm ↦ by
    rcases Finset.mem_Ioo.mp hm with ⟨hm0, hml⟩
    have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl0
    have harg_pos : 0 < Real.pi * (m : ℝ) / (l : ℝ) := by positivity
    have harg_lt : Real.pi * (m : ℝ) / (l : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hlR]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hml) Real.pi_pos
    have hsin : Real.sin (Real.pi * (m : ℝ) / (l : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
    rw [mul_comm (m : ℝ) Real.pi, Real.cot_eq_cos_div_sin]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) / (l : ℝ))
    field_simp [hsin]
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioo,
    Nat.sub_zero, nsmul_eq_mul, mul_one, GaussSum.sum_cot_sq_Ioo hl0, Nat.cast_sub hl,
    Nat.cast_one]
  ring

private lemma neg_one_pow_mul_odd {a k : ℕ} (hk : Odd k) : (-1 : ℝ) ^ (a * k) = (-1 : ℝ) ^ a := by
  rcases hk with ⟨t, rfl⟩
  rw [mul_add, mul_one, pow_add, show a * (2 * t) = 2 * (a * t) by ring, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma inv_neg_one_pow (k : ℕ) : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
  rcases Nat.even_or_odd k with hk | hk <;> simp [hk.neg_one_pow]

private lemma csc_mul_csc_sub_eq_cot_add {x Y : ℝ} (hY : Real.sin Y ≠ 0) (hx : Real.sin x ≠ 0)
    (hYx : Real.sin (Y - x) ≠ 0) :
    (Real.sin x * Real.sin (Y - x))⁻¹ = (Real.cot x + Real.cot (Y - x)) / Real.sin Y := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hsum := Real.sin_add x (Y - x)
  rw [add_sub_cancel] at hsum
  field_simp [hY, hx, hYx]
  rw [hsum]
  ring

private lemma cot_neg_self (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma cot_sub_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.cot (x - (n : ℕ) * Real.pi) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_sub_nat_mul_pi,
    Real.sin_sub_nat_mul_pi]
  rcases Nat.even_or_odd n with hn | hn <;> simp [hn.neg_one_pow]

private lemma sin_pi_mul_div_ne_zero_of_not_dvd {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : ¬ (n : ℤ) ∣ k) : Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 := congrArg (· * (n : ℝ)) hm
  field_simp [hnR] at h1
  have hR : (k : ℝ) * Real.pi = (m : ℝ) * (n : ℝ) * Real.pi := by rw [h1]
  have hR' : (k : ℝ) = (m : ℝ) * (n : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hR
  have hZ : k = m * (n : ℤ) := by exact_mod_cast hR'
  exact hk ⟨m, by linarith⟩

private lemma not_dvd_sq_of_not_dvd {l : ℕ} {k : ℤ} (hl : ¬ (l : ℤ) ∣ k) :
    ¬ ((l ^ 2 : ℕ) : ℤ) ∣ k := by
  intro hd
  exact hl (dvd_trans (by push_cast; exact dvd_pow_self (l : ℤ) (by decide : 2 ≠ 0)) hd)

/-- **Theorem (Ordinary `η` equality in the square family).** For every odd `ℓ ≥ 5` and
`a ∈ {1, 2}`, `E(ℓ^2, a ℓ - 1) = -(ℓ^2 - 1) / 3`. -/
theorem trigEtaSum_square_family {l a : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l)
    (ha : a = 1 ∨ a = 2) :
    trigEtaSum (l ^ 2) (a * l - 1) = -(((l : ℝ) ^ 2 - 1) / 3) := by
  have hl0 : 0 < l := by omega
  have hl2 : 2 ≤ l := by omega
  have hP0 : 0 < l ^ 2 := by positivity
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0.ne'
  have hPR : ((l ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  have ha1 : 1 ≤ a * l := by rcases ha with rfl | rfl <;> omega
  have hq_cast : ((a * l - 1 : ℕ) : ℝ) = (a : ℝ) * (l : ℝ) - 1 := by
    rw [Nat.cast_sub ha1, Nat.cast_mul, Nat.cast_one]
  let F : ℕ → ℝ := fun r ↦
    if r = 0 then 0
    else (-1 : ℝ) ^ (a * r) /
      (Real.sin ((r : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ)) *
        Real.sin (((a * l - 1 : ℕ) : ℝ) * (r : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ)))
  have hsum_F : trigEtaSum (l ^ 2) (a * l - 1) = ∑ r ∈ Finset.range (l ^ 2), F r := by
    rw [trigEtaSum_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hP0]
    have hF0 : F 0 = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hF0, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hr).1
    dsimp only [F]
    rw [ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim]
    have harg1 : (((l ^ 2 : ℕ) : ℝ) + 1) * (r : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) =
        (r : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) + (r : ℕ) * Real.pi := by
      field_simp [hPR]; ring
    have harg2 : (((l ^ 2 : ℕ) : ℝ) + 1) * ((a * l - 1 : ℕ) : ℝ) * (r : ℝ) * Real.pi /
        ((l ^ 2 : ℕ) : ℝ) =
        ((a * l - 1 : ℕ) : ℝ) * (r : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) +
          ((a * l - 1) * r : ℕ) * Real.pi := by
      push_cast; field_simp [hPR]; ring
    rw [harg1, Real.sin_add_nat_mul_pi, harg2, Real.sin_add_nat_mul_pi, mul_inv, mul_inv,
      inv_neg_one_pow, inv_neg_one_pow]
    have hpow : (-1 : ℝ) ^ r * (-1 : ℝ) ^ ((a * l - 1) * r) = (-1 : ℝ) ^ (a * r) := by
      rw [← pow_add, show r + (a * l - 1) * r = (a * r) * l by
        calc r + (a * l - 1) * r = (1 + (a * l - 1)) * r := by ring
          _ = (a * l) * r := by rw [add_comm 1, Nat.sub_add_cancel ha1]
          _ = (a * r) * l := by ring]
      exact neg_one_pow_mul_odd hl_odd
    rw [← hpow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hdecomp : ∑ r ∈ Finset.range (l ^ 2), F r =
      ∑ s ∈ Finset.range l, ∑ m ∈ Finset.range l, F (m * l + s) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun r ↦ (r % l, r / l)) (fun p ↦ p.2 * l + p.1)
      (fun r hr ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hl0),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [← sq]; exact Finset.mem_range.mp hr))⟩)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢; rw [sq]; nlinarith)
      (fun r _ ↦ by dsimp only; rw [mul_comm (r / l) l, Nat.div_add_mod])
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        ext <;> dsimp only
        · rw [Nat.add_comm (p.2 * l) p.1, Nat.mul_comm p.2 l, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp1]
        · rw [Nat.add_comm (p.2 * l) p.1, Nat.mul_comm p.2 l, Nat.add_mul_div_left _ _ hl0,
            Nat.div_eq_of_lt hp1, zero_add])
      (fun r _ ↦ by dsimp only; rw [mul_comm (r / l) l, Nat.div_add_mod])
  rw [hsum_F, hdecomp]
  nth_rw 1 [Finset.range_eq_Ico]
  rw [Finset.sum_eq_sum_Ico_succ_bot hl0, Nat.zero_add]
  have hs_ne0 : ∑ s ∈ Finset.Ico 1 l, ∑ m ∈ Finset.range l, F (m * l + s) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rcases Finset.mem_Ico.mp hs with ⟨hs1, hsl⟩
    let α : ℝ := (s : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ)
    let Y : ℝ := (a : ℝ) * (s : ℝ) * Real.pi / (l : ℝ)
    have hl_ndvd_s : ¬ (l : ℤ) ∣ (s : ℤ) := fun hd ↦ by
      have := Int.le_of_dvd (by positivity) hd; omega
    have hY_ne : Real.sin Y ≠ 0 := by
      have hnd : ¬ (l : ℤ) ∣ ((a * s : ℕ) : ℤ) := by
        have hcop : IsCoprime (a : ℤ) (l : ℤ) := by
          rcases ha with rfl | rfl
          · exact isCoprime_one_left
          · exact (Nat.coprime_two_left.mpr hl_odd).isCoprime
        intro hd
        exact hl_ndvd_s (hcop.symm.dvd_of_dvd_mul_left (by push_cast at hd; exact hd))
      simpa [Y, Nat.cast_mul, mul_assoc] using sin_pi_mul_div_ne_zero_of_not_dvd hl0 hnd
    have hm_sin : ∀ m ∈ Finset.range l, Real.sin (α + (m : ℝ) * Real.pi / (l : ℝ)) ≠ 0 := by
      intro m _
      have hnd : ¬ ((l ^ 2 : ℕ) : ℤ) ∣ ((m * l + s : ℕ) : ℤ) := by
        refine not_dvd_sq_of_not_dvd fun hd ↦ hl_ndvd_s ?_
        rw [show (s : ℤ) = ((m * l + s : ℕ) : ℤ) - (m : ℤ) * (l : ℤ) by push_cast; ring]
        exact dvd_sub hd (dvd_mul_left _ _)
      rw [show α + (m : ℝ) * Real.pi / (l : ℝ) =
        (((m * l + s : ℕ) : ℤ) : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) by
        dsimp [α]; push_cast; field_simp [hPR]; ring]
      exact sin_pi_mul_div_ne_zero_of_not_dvd hP0 hnd
    have hYm_sin : ∀ m ∈ Finset.range l,
        Real.sin ((α - Y) + (m : ℝ) * Real.pi / (l : ℝ)) ≠ 0 := by
      intro m _
      have hnd_l : ¬ (l : ℤ) ∣ ((m * l + s : ℕ) : ℤ) - (a : ℤ) * (s : ℤ) * (l : ℤ) := fun hd ↦
        hl_ndvd_s (by
          rw [show (s : ℤ) = (((m * l + s : ℕ) : ℤ) - (a : ℤ) * (s : ℤ) * (l : ℤ)) +
            ((a : ℤ) * (s : ℤ) - (m : ℤ)) * (l : ℤ) by push_cast; ring]
          exact dvd_add hd (dvd_mul_left _ _))
      rw [show (α - Y) + (m : ℝ) * Real.pi / (l : ℝ) =
        ((((m * l + s : ℕ) : ℤ) - (a : ℤ) * (s : ℤ) * (l : ℤ) : ℤ) : ℝ) * Real.pi /
          ((l ^ 2 : ℕ) : ℝ) by dsimp [α, Y]; push_cast; field_simp [hPR, hlR]; ring]
      exact sin_pi_mul_div_ne_zero_of_not_dvd hP0 (not_dvd_sq_of_not_dvd hnd_l)
    have hterm_m : ∀ m ∈ Finset.range l,
        F (m * l + s) = ((-1 : ℝ) ^ (a * s) / Real.sin Y) *
          (Real.cot (α + (m : ℝ) * Real.pi / (l : ℝ)) -
            Real.cot ((α - Y) + (m : ℝ) * Real.pi / (l : ℝ))) := fun m hm ↦ by
      have hne0 : m * l + s ≠ 0 := by omega
      dsimp only [F]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
      have harg1 : ((m * l + s : ℕ) : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) =
          α + (m : ℝ) * Real.pi / (l : ℝ) := by dsimp [α]; push_cast; field_simp [hPR]; ring
      have harg2 : ((a * l - 1 : ℕ) : ℝ) * ((m * l + s : ℕ) : ℝ) * Real.pi /
          ((l ^ 2 : ℕ) : ℝ) =
          (Y - (α + (m : ℝ) * Real.pi / (l : ℝ))) + (a * m : ℕ) * Real.pi := by
        rw [hq_cast]; dsimp [α, Y]; push_cast; field_simp [hPR, hlR]; ring
      have hpow : (-1 : ℝ) ^ (a * (m * l + s)) * ((-1 : ℝ) ^ (a * m))⁻¹ =
          (-1 : ℝ) ^ (a * s) := by
        rw [inv_neg_one_pow, ← pow_add,
          show a * (m * l + s) + a * m = a * s + (l + 1) * (a * m) by ring,
          pow_add, pow_mul (-1 : ℝ) (l + 1) (a * m), (hl_odd.add_odd odd_one).neg_one_pow,
          one_pow, mul_one]
      have hYxm : Real.sin (Y - (α + (m : ℝ) * Real.pi / (l : ℝ))) ≠ 0 := by
        have h := hYm_sin m hm
        rwa [show (α - Y) + (m : ℝ) * Real.pi / (l : ℝ) =
          -(Y - (α + (m : ℝ) * Real.pi / (l : ℝ))) by ring, Real.sin_neg, neg_ne_zero] at h
      rw [harg1, harg2, Real.sin_add_nat_mul_pi]
      rw [show (-1 : ℝ) ^ (a * (m * l + s)) /
          (Real.sin (α + (m : ℝ) * Real.pi / (l : ℝ)) *
            ((-1 : ℝ) ^ (a * m) * Real.sin (Y - (α + (m : ℝ) * Real.pi / (l : ℝ))))) =
          ((-1 : ℝ) ^ (a * (m * l + s)) * ((-1 : ℝ) ^ (a * m))⁻¹) *
            (Real.sin (α + (m : ℝ) * Real.pi / (l : ℝ)) *
              Real.sin (Y - (α + (m : ℝ) * Real.pi / (l : ℝ))))⁻¹ by
          simp only [div_eq_mul_inv, mul_inv]; ring,
        hpow, csc_mul_csc_sub_eq_cot_add hY_ne (hm_sin m hm) hYxm,
        show Y - (α + (m : ℝ) * Real.pi / (l : ℝ)) =
          -((α - Y) + (m : ℝ) * Real.pi / (l : ℝ)) by ring, cot_neg_self]
      ring
    rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hlα' : Real.sin ((s : ℝ) * Real.pi / (l : ℝ)) ≠ 0 :=
      sin_pi_mul_div_ne_zero_of_not_dvd hl0 hl_ndvd_s
    have hlα : Real.sin ((l : ℝ) * α) ≠ 0 := by
      rwa [show (l : ℝ) * α = (s : ℝ) * Real.pi / (l : ℝ) by
        dsimp [α]; push_cast; field_simp [hlR]]
    have hlαY : Real.sin ((l : ℝ) * (α - Y)) ≠ 0 := by
      rw [show (l : ℝ) * (α - Y) = (s : ℝ) * Real.pi / (l : ℝ) - (a * s : ℕ) * Real.pi by
        dsimp [α, Y]; push_cast; field_simp [hlR], Real.sin_sub_nat_mul_pi]
      rcases Nat.even_or_odd (a * s) with he | ho
      · rw [he.neg_one_pow, one_mul]; exact hlα'
      · rw [ho.neg_one_pow, neg_one_mul, neg_ne_zero]; exact hlα'
    rw [cotangent_sum_identity hl2 hm_sin hlα, cotangent_sum_identity hl2 hYm_sin hlαY,
      show (l : ℝ) * (α - Y) = (l : ℝ) * α - (a * s : ℕ) * Real.pi by
        dsimp [α, Y]; push_cast; field_simp [hlR, hPR], cot_sub_nat_mul_pi, sub_self, mul_zero]
  rw [hs_ne0, add_zero, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hl0]
  rw [show F (0 * l + 0) = 0 by simp [F], zero_add]
  have hs0_term : ∀ m ∈ Finset.Ico 1 l,
      F (m * l + 0) = -((Real.sin ((m : ℝ) * Real.pi / (l : ℝ)))⁻¹ ^ 2) := fun m hm ↦ by
    have hne : m * l + 0 ≠ 0 := Nat.ne_of_gt (mul_pos (Finset.mem_Ico.mp hm).1 hl0)
    dsimp only [F]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero,
      show ((m * l : ℕ) : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) = (m : ℝ) * Real.pi / (l : ℝ) by
        push_cast; field_simp [hlR],
      show ((a * l - 1 : ℕ) : ℝ) * ((m * l : ℕ) : ℝ) * Real.pi / ((l ^ 2 : ℕ) : ℝ) =
        (a * m : ℕ) * Real.pi - (m : ℝ) * Real.pi / (l : ℝ) by
        rw [hq_cast]; push_cast; field_simp [hlR],
      Real.sin_nat_mul_pi_sub, ← mul_assoc, neg_one_pow_mul_odd hl_odd]
    have hsq_pow : (-1 : ℝ) ^ (a * m) * (-1 : ℝ) ^ (a * m) = 1 := by
      rcases Nat.even_or_odd (a * m) with hk | hk <;> simp [hk.neg_one_pow]
    calc (-1 : ℝ) ^ (a * m) / (Real.sin ((m : ℝ) * Real.pi / (l : ℝ)) *
          -((-1 : ℝ) ^ (a * m) * Real.sin ((m : ℝ) * Real.pi / (l : ℝ))))
        = -((-1 : ℝ) ^ (a * m) * ((-1 : ℝ) ^ (a * m))⁻¹ *
            (Real.sin ((m : ℝ) * Real.pi / (l : ℝ)))⁻¹ ^ 2) := by
          simp only [div_eq_mul_inv, mul_inv, inv_neg, sq]; ring
      _ = _ := by rw [inv_neg_one_pow, hsq_pow, one_mul]
  rw [Finset.sum_congr rfl hs0_term, Finset.sum_neg_distrib, sum_csc_sq_Ico hl0]

/-- Equality of ordinary trigonometric `η` sums in the square family `L(ℓ^2, ℓ - 1)` vs
`L(ℓ^2, 2ℓ - 1)` for every odd `ℓ ≥ 5`. -/
theorem trigEtaSum_square_family_eq {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    trigEtaSum (l ^ 2) (l - 1) = trigEtaSum (l ^ 2) (2 * l - 1) := by
  have h1 := trigEtaSum_square_family (a := 1) hl_odd hl (Or.inl rfl)
  have h2 := trigEtaSum_square_family (a := 2) hl_odd hl (Or.inr rfl)
  rw [one_mul] at h1
  exact h1.trans h2.symm

/-- Ordinary trigonometric `η` equality for `L(25, 4)` and `L(25, 9)`. -/
theorem trigEtaSum_25_4_eq_9 : trigEtaSum 25 4 = trigEtaSum 25 9 := by
  simpa using trigEtaSum_square_family_eq (l := 5) (by decide) (by decide)

/-! ### 2. Odd spin-lift representative and normalized residual-circle `η` germ -/

/-- Unique odd spin-lift representative `Q(q)` modulo `2P` congruent to `q` modulo `P`
for odd `P`. -/
def oddSpinLift (P q : ℕ) : ℕ :=
  if (q % P) % 2 = 1 then q % P else q % P + P

/-- Definitional unfolding of `oddSpinLift`. -/
theorem oddSpinLift_def (P q : ℕ) :
    oddSpinLift P q = if (q % P) % 2 = 1 then q % P else q % P + P := by rfl
/-- When `q < P`, `oddSpinLift P q = if q % 2 = 1 then q else q + P`. -/
theorem oddSpinLift_eq_of_lt {P q : ℕ} (hq : q < P) :
    oddSpinLift P q = if q % 2 = 1 then q else q + P := by
  rw [oddSpinLift_def, Nat.mod_eq_of_lt hq]
/-- `oddSpinLift P q` is always odd whenever `P` is odd. -/
theorem oddSpinLift_odd {P : ℕ} (hP : Odd P) (q : ℕ) : Odd (oddSpinLift P q) := by
  rw [oddSpinLift_def]
  split_ifs with h
  · exact Nat.odd_iff.mpr h
  · have hev : Even (q % P) := Nat.even_iff.mpr (by omega)
    exact hev.add_odd hP
/-- `oddSpinLift P q ≡ q [MOD P]`. -/
theorem oddSpinLift_modEq (P q : ℕ) : oddSpinLift P q ≡ q [MOD P] := by
  rw [oddSpinLift_def, Nat.ModEq]
  split_ifs
  · exact Nat.mod_mod q P
  · simp
/-- Bounds `1 ≤ oddSpinLift P q ≤ 2 * P - 1` whenever `0 < P` and `¬ P ∣ q`. -/
theorem oddSpinLift_bounds {P q : ℕ} (hP : 0 < P) (hq : ¬ P ∣ q) :
    1 ≤ oddSpinLift P q ∧ oddSpinLift P q ≤ 2 * P - 1 := by
  have hmod_lt : q % P < P := Nat.mod_lt q hP
  have hmod_pos : 0 < q % P := Nat.pos_of_ne_zero fun h ↦ hq (Nat.dvd_of_mod_eq_zero h)
  rw [oddSpinLift_def]
  split_ifs <;> omega

/-- Uniqueness of the odd representative in `[1, 2P - 1]` congruent to `q` modulo `P`. -/
theorem oddSpinLift_unique {P q Q : ℕ} (hP : Odd P) (hQ_odd : Odd Q)
    (hQ_mod : Q ≡ q [MOD P]) (hQ_bd : 1 ≤ Q ∧ Q ≤ 2 * P - 1) :
    Q = oddSpinLift P q := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_odd_zero hP
  have h2P_mod : Q ≡ oddSpinLift P q [MOD (2 * P)] := by
    have hmP : Q ≡ oddSpinLift P q [MOD P] := hQ_mod.trans (oddSpinLift_modEq P q).symm
    have hm2 : Q ≡ oddSpinLift P q [MOD 2] := by
      rw [Nat.ModEq, Nat.odd_iff.mp hQ_odd, Nat.odd_iff.mp (oddSpinLift_odd hP q)]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hP)).mp ⟨hm2, hmP⟩
  have hQ_lt : Q < 2 * P := by omega
  have hL_lt : oddSpinLift P q < 2 * P := by
    have hm : q % P < P := Nat.mod_lt q hP0
    rw [oddSpinLift_def]; split_ifs <;> omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hQ_lt, Nat.mod_eq_of_lt hL_lt] at h2P_mod
  exact h2P_mod

/-- Witness `oddSpinLift 25 4 = 29`. -/
theorem oddSpinLift_4_25 : oddSpinLift 25 4 = 29 := by decide

/-- Witness `oddSpinLift 25 9 = 9`. -/
theorem oddSpinLift_9_25 : oddSpinLift 25 9 = 9 := by decide

/-- **Lemma (`lem:spin-lift-representative-identity`).** For odd `P`, `q < P` coprime to `P`, and
`1 ≤ j < P`, `csc(Q(q) x_j) = csc(q x_j)` when `q` is odd and `(-1)^j csc(q x_j)` when `q` is
even. -/
theorem csc_oddSpinLift {P q j : ℕ} (hP : Odd P) (hcop : Nat.Coprime q P) (hq : q < P)
    (hj1 : 1 ≤ j) (hjP : j < P) :
    (Real.sin ((oddSpinLift P q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ =
      if q % 2 = 1 then (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹
      else (-1 : ℝ) ^ j * (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ := by
  have hP0 : P ≠ 0 := fun h ↦ by subst h; exact Nat.not_odd_zero hP
  have hPR : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP0
  have hqj_nz : Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))) ≠ 0 := by
    have hnd : ¬ (P : ℤ) ∣ ((q * j : ℕ) : ℤ) := fun hd ↦ by
      have hj_dvd := hcop.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hd)
      have hle : P ≤ j := Nat.le_of_dvd (by omega) hj_dvd
      omega
    simpa [mul_assoc, mul_div_assoc', mul_comm Real.pi (j : ℝ)] using
      sin_pi_mul_div_ne_zero_of_not_dvd (by omega) hnd
  rw [oddSpinLift_eq_of_lt hq]
  split_ifs with hq2
  · rfl
  · have harg : ((q + P : ℕ) : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ)) =
        (q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ)) + (j : ℕ) * Real.pi := by
      push_cast; field_simp [hPR]
    have hsin_ne := mul_ne_zero (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)) hqj_nz
    rw [harg, Real.sin_add_nat_mul_pi, mul_inv, inv_neg_one_pow, mul_comm]

/-- Normalized residual-circle `η` germ
`E^{norm}_{P,q}(δ) = ∑_{j=1}^{P-1} csc(Q(q) x_j) csc(x_j + δ)` where `x_j = π j / P`. -/
noncomputable def normResEtaGerm (P q : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 P,
    (Real.sin ((oddSpinLift P q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ *
      (Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ))⁻¹

/-- Definitional unfolding of `normResEtaGerm`. -/
theorem normResEtaGerm_def (P q : ℕ) (δ : ℝ) :
    normResEtaGerm P q δ =
      ∑ j ∈ Finset.Ico 1 P,
        (Real.sin ((oddSpinLift P q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ *
          (Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ))⁻¹ := by rfl

/-- Normalized relative residual-circle `η` germ `Φ_{q₁,q₂}(δ)`. -/
noncomputable def relResEtaGerm (P q₁ q₂ : ℕ) (δ : ℝ) : ℝ :=
  normResEtaGerm P q₁ δ - normResEtaGerm P q₂ δ

/-- Definitional unfolding of `relResEtaGerm`. -/
theorem relResEtaGerm_def (P q₁ q₂ : ℕ) (δ : ℝ) :
    relResEtaGerm P q₁ q₂ δ = normResEtaGerm P q₁ δ - normResEtaGerm P q₂ δ := by rfl

/-- Termwise subtraction form of `relResEtaGerm`. -/
theorem relResEtaGerm_eq_sum_sub (P q₁ q₂ : ℕ) (δ : ℝ) :
    relResEtaGerm P q₁ q₂ δ =
      ∑ j ∈ Finset.Ico 1 P,
        ((Real.sin ((oddSpinLift P q₁ : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ -
          (Real.sin ((oddSpinLift P q₂ : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹) *
            (Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ))⁻¹ := by
  rw [relResEtaGerm_def, normResEtaGerm_def, normResEtaGerm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- At `δ = 0`, `normResEtaGerm P q 0 = trigEtaSum P q` whenever `Odd P`, `Nat.Coprime q P`,
and `q < P`. -/
theorem normResEtaGerm_zero_eq_trigEtaSum {P q : ℕ} (hP : Odd P) (hcop : Nat.Coprime q P)
    (hq : q < P) :
    normResEtaGerm P q 0 = trigEtaSum P q := by
  have hP0 : P ≠ 0 := fun h ↦ by subst h; exact Nat.not_odd_zero hP
  have hPR : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP0
  rw [normResEtaGerm_def, trigEtaSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
  rw [add_zero, csc_oddSpinLift hP hcop hq hj1 hjP]
  have harg1 : ((P : ℝ) + 1) * (j : ℝ) * Real.pi / (P : ℝ) =
      Real.pi * (j : ℝ) / (P : ℝ) + (j : ℕ) * Real.pi := by field_simp [hPR]; ring
  have harg2 : ((P : ℝ) + 1) * (q : ℝ) * (j : ℝ) * Real.pi / (P : ℝ) =
      (q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ)) + (q * j : ℕ) * Real.pi := by
    push_cast; field_simp [hPR]; ring
  rw [harg1, harg2, Real.sin_add_nat_mul_pi, Real.sin_add_nat_mul_pi, mul_inv, mul_inv,
    inv_neg_one_pow, inv_neg_one_pow]
  by_cases hq2 : q % 2 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hq2).elim]
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (q * j) = 1 := by
      rw [← pow_add, show j + q * j = (1 + q) * j by ring, pow_mul,
        (by rw [Nat.even_iff]; omega : Even (1 + q)).neg_one_pow, one_pow]
    calc (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ *
          (Real.sin (Real.pi * (j : ℝ) / (P : ℝ)))⁻¹
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (q * j)) *
            ((Real.sin (Real.pi * (j : ℝ) / (P : ℝ)))⁻¹ *
              (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹) := by
          rw [hpow, one_mul, mul_comm]
      _ = _ := by ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hq2 h).elim]
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (q * j) = (-1 : ℝ) ^ j := by
      rw [← pow_add, show j + q * j = (1 + q) * j by ring, pow_mul,
        (by rw [Nat.odd_iff]; omega : Odd (1 + q)).neg_one_pow]
    calc (-1 : ℝ) ^ j * (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ *
          (Real.sin (Real.pi * (j : ℝ) / (P : ℝ)))⁻¹
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (q * j)) *
            ((Real.sin (Real.pi * (j : ℝ) / (P : ℝ)))⁻¹ *
              (Real.sin ((q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹) := by rw [hpow]; ring
      _ = _ := by ring

/-- At `δ = 0`, `relResEtaGerm P q₁ q₂ 0 = trigEtaSum P q₁ - trigEtaSum P q₂`. -/
theorem relResEtaGerm_zero_eq_trigEtaSum_sub {P q₁ q₂ : ℕ} (hP : Odd P)
    (hcop₁ : Nat.Coprime q₁ P) (hcop₂ : Nat.Coprime q₂ P) (hq₁ : q₁ < P) (hq₂ : q₂ < P) :
    relResEtaGerm P q₁ q₂ 0 = trigEtaSum P q₁ - trigEtaSum P q₂ := by
  rw [relResEtaGerm_def, normResEtaGerm_zero_eq_trigEtaSum hP hcop₁ hq₁,
    normResEtaGerm_zero_eq_trigEtaSum hP hcop₂ hq₂]

private lemma sin_shift_ne_zero_of_abs_lt {P j : ℕ} (hj1 : 1 ≤ j) (hjP : j < P)
    {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0 := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases abs_lt.mp hδ with ⟨hδ1, hδ2⟩
  have h1 : Real.pi / (P : ℝ) ≤ Real.pi * (j : ℝ) / (P : ℝ) := by
    rw [div_le_div_iff_of_pos_right hP0]
    exact le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast hj1)
  have hj_le : (j : ℝ) ≤ (P : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ P)]
    exact_mod_cast (by omega : j ≤ P - 1)
  have h2 : Real.pi * (j : ℝ) / (P : ℝ) ≤ Real.pi * ((P : ℝ) - 1) / (P : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le Real.pi_pos.le) hP0.le
  have h3 : Real.pi * ((P : ℝ) - 1) / (P : ℝ) = Real.pi - Real.pi / (P : ℝ) := by
    field_simp [hP0.ne']
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- **Lemma (`lem:normalized-residual-germ-analytic`).** For `1 < P`, `normResEtaGerm P q` is
real-analytic on the nonempty open interval `{δ : ℝ | |δ| < π / P}`. -/
theorem analyticOnNhd_normResEtaGerm {P : ℕ} (hP : 1 < P) (q : ℕ) :
    AnalyticOnNhd ℝ (normResEtaGerm P q) {δ : ℝ | |δ| < Real.pi / (P : ℝ)} := by
  have hP_pos : 0 < P := lt_trans Nat.zero_lt_one hP
  intro δ hδ
  change |δ| < Real.pi / (P : ℝ) at hδ
  have hfn : normResEtaGerm P q = fun t : ℝ ↦ ∑ j ∈ Finset.Ico 1 P,
      (Real.sin ((oddSpinLift P q : ℝ) * (Real.pi * (j : ℝ) / (P : ℝ))))⁻¹ *
        (Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + t))⁻¹ :=
    funext (normResEtaGerm_def P q)
  rw [hfn]
  refine Finset.analyticAt_fun_sum (Finset.Ico 1 P) fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
  have hsin_an : AnalyticAt ℝ (fun t : ℝ ↦ Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + t)) δ :=
    (Real.analyticOnNhd_sin _ (Set.mem_univ _)).comp (analyticAt_const.add analyticAt_id)
  exact analyticAt_const.mul (hsin_an.inv (sin_shift_ne_zero_of_abs_lt hj1 hjP hδ))

/-- `AnalyticOn` version of `analyticOnNhd_normResEtaGerm`. -/
theorem analyticOn_normResEtaGerm {P : ℕ} (hP : 1 < P) (q : ℕ) :
    AnalyticOn ℝ (normResEtaGerm P q) {δ : ℝ | |δ| < Real.pi / (P : ℝ)} :=
  (analyticOnNhd_normResEtaGerm hP q).analyticOn

/-- Real analyticity of the relative residual germ `relResEtaGerm P q₁ q₂` on
`{δ : ℝ | |δ| < π / P}` (`1 < P`). -/
theorem analyticOnNhd_relResEtaGerm {P : ℕ} (hP : 1 < P) (q₁ q₂ : ℕ) :
    AnalyticOnNhd ℝ (relResEtaGerm P q₁ q₂) {δ : ℝ | |δ| < Real.pi / (P : ℝ)} := by
  rw [show relResEtaGerm P q₁ q₂ = fun t ↦ normResEtaGerm P q₁ t - normResEtaGerm P q₂ t from
    funext (relResEtaGerm_def P q₁ q₂)]
  exact (analyticOnNhd_normResEtaGerm hP q₁).sub (analyticOnNhd_normResEtaGerm hP q₂)

/-- `AnalyticOn` version of `analyticOnNhd_relResEtaGerm`. -/
theorem analyticOn_relResEtaGerm {P : ℕ} (hP : 1 < P) (q₁ q₂ : ℕ) :
    AnalyticOn ℝ (relResEtaGerm P q₁ q₂) {δ : ℝ | |δ| < Real.pi / (P : ℝ)} :=
  (analyticOnNhd_relResEtaGerm hP q₁ q₂).analyticOn

/-! ### 3. Square-family denominators, pairing symmetry, and second-derivative reduction -/

/-- **Lemma (`lem:square-family-fixed-denominators`).** For odd `ℓ ≥ 5`, `P = ℓ^2`, `1 ≤ j < P`,
and `|δ| < π / P`, none of `sin((ℓ - 1) x_j)`, `sin((2ℓ - 1) x_j)`, or `sin(x_j + δ)`
vanishes. -/
theorem square_family_fixed_denominators_ne_zero {l j : ℕ} (hl : 5 ≤ l)
    (hj1 : 1 ≤ j) (hjP : j < l ^ 2) {δ : ℝ} (hδ : |δ| < Real.pi / ((l ^ 2 : ℕ) : ℝ)) :
    Real.sin (((l - 1 : ℕ) : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))) ≠ 0 ∧
      Real.sin (((2 * l - 1 : ℕ) : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))) ≠ 0 ∧
      Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ) ≠ 0 := by
  have hl0 : 0 < l := by omega
  have hP0 : 0 < l ^ 2 := by positivity
  have hnd1 : ¬ ((l ^ 2 : ℕ) : ℤ) ∣ (((l - 1) * j : ℕ) : ℤ) := by
    have hcop : Nat.Coprime (l - 1) (l ^ 2) := by
      rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
      rw [← Nat.sub_add_cancel hl0] at hpl
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hpl)
    intro hd
    have hj_dvd := hcop.symm.dvd_of_dvd_mul_left (by exact_mod_cast hd : l ^ 2 ∣ (l - 1) * j)
    exact absurd (Nat.le_of_dvd (by omega) hj_dvd) (by omega)
  have hnd2 : ¬ ((l ^ 2 : ℕ) : ℤ) ∣ (((2 * l - 1) * j : ℕ) : ℤ) := by
    have hcop : Nat.Coprime (2 * l - 1) (l ^ 2) := by
      rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
      refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
      have h2l : p ∣ 2 * l := dvd_mul_of_dvd_right hpl 2
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)] at h2l
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr h2l)
    intro hd
    have hj_dvd := hcop.symm.dvd_of_dvd_mul_left (by exact_mod_cast hd : l ^ 2 ∣ (2 * l - 1) * j)
    exact absurd (Nat.le_of_dvd (by omega) hj_dvd) (by omega)
  refine ⟨?_, ?_, sin_shift_ne_zero_of_abs_lt hj1 hjP hδ⟩
  · convert sin_pi_mul_div_ne_zero_of_not_dvd hP0 hnd1 using 2; push_cast; ring
  · convert sin_pi_mul_div_ne_zero_of_not_dvd hP0 hnd2 using 2; push_cast; ring

/-- Square-family paired coefficient `B_{ℓ,j} = csc((ℓ^2 + ℓ - 1) x_j) - csc((2ℓ - 1) x_j)`. -/
noncomputable def sqCoeffTerm (l j : ℕ) : ℝ :=
  (Real.sin ((sqAlpha1 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹ -
    (Real.sin ((sqAlpha2 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹

/-- Definitional unfolding of `sqCoeffTerm`. -/
theorem sqCoeffTerm_def (l j : ℕ) :
    sqCoeffTerm l j =
      (Real.sin ((sqAlpha1 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹ -
        (Real.sin ((sqAlpha2 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹ := by rfl

private lemma oddSpinLift_sq_one {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    oddSpinLift (l ^ 2) (l - 1) = sqAlpha1 l := by
  have hlt : l - 1 < l ^ 2 := by have := Nat.sub_le l 1; nlinarith
  have hev : (l - 1) % 2 ≠ 1 := by obtain ⟨k, rfl⟩ := hl_odd; omega
  rw [oddSpinLift_eq_of_lt hlt, ite_eq_right_iff.mpr fun h ↦ (hev h).elim, sqAlpha1_def]; omega

private lemma oddSpinLift_sq_two {l : ℕ} (hl : 5 ≤ l) :
    oddSpinLift (l ^ 2) (2 * l - 1) = sqAlpha2 l := by
  have hlt : 2 * l - 1 < l ^ 2 := by have := Nat.sub_le (2 * l) 1; nlinarith
  rw [oddSpinLift_eq_of_lt hlt, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, sqAlpha2_def]

private lemma sqAlpha1_odd_nat {l : ℕ} (hl_odd : Odd l) : Odd (sqAlpha1 l) := by
  rcases hl_odd with ⟨k, rfl⟩
  rw [sqAlpha1_def]; refine ⟨2 * k ^ 2 + 3 * k, ?_⟩
  rw [show (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 by ring]; omega

private lemma sqAlpha2_odd_nat {l : ℕ} (hl : 1 ≤ l) : Odd (sqAlpha2 l) := by
  rw [sqAlpha2_def]; exact ⟨l - 1, by omega⟩

private lemma sin_odd_mul_pi_sub {k : ℕ} (hk : Odd k) (x : ℝ) :
    Real.sin ((k : ℝ) * (Real.pi - x)) = Real.sin ((k : ℝ) * x) := by
  rw [mul_sub, Real.sin_nat_mul_pi_sub, hk.neg_one_pow, neg_one_mul, neg_neg]

private lemma sqCoeffTerm_reflect {l j : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l)
    (hjP : j < l ^ 2) : sqCoeffTerm l (l ^ 2 - j) = sqCoeffTerm l j := by
  have hP0 : ((l ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hxj : Real.pi * ((l ^ 2 - j : ℕ) : ℝ) / ((l ^ 2 : ℕ) : ℝ) =
      Real.pi - Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjP.le]; field_simp [hP0]
  rw [sqCoeffTerm_def, sqCoeffTerm_def, hxj, sin_odd_mul_pi_sub (sqAlpha1_odd_nat hl_odd),
    sin_odd_mul_pi_sub (sqAlpha2_odd_nat (by omega))]

private lemma relResEtaGerm_sq_eq_sum_sqCoeffTerm {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l)
    (δ : ℝ) :
    relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) δ =
      ∑ j ∈ Finset.Ico 1 (l ^ 2),
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹ := by
  rw [relResEtaGerm_eq_sum_sub, oddSpinLift_sq_one hl_odd hl, oddSpinLift_sq_two hl]; rfl

/-- **Lemma (`lem:square-family-pairing-symmetry`).** For odd `ℓ ≥ 5` (`P = ℓ^2`),
`B_{ℓ, P-j} = B_{ℓ, j}`, `Φ_ℓ` pairs into
`∑_{j=1}^{(P-1)/2} B_{ℓ,j} (csc(x_j + δ) + csc(x_j - δ))`, is even in `δ`, and satisfies
`Φ_ℓ'(0) = 0`. -/
theorem square_family_pairing_symmetry_and_even {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    (∀ j ∈ Finset.Ico 1 (l ^ 2), sqCoeffTerm l (l ^ 2 - j) = sqCoeffTerm l j) ∧
      (∀ δ : ℝ, relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) δ =
        ∑ j ∈ Finset.Ico 1 ((l ^ 2 + 1) / 2),
          sqCoeffTerm l j *
            ((Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹ +
             (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) - δ))⁻¹)) ∧
      (∀ δ : ℝ, relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (-δ) =
        relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) δ) ∧
      deriv (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 = 0 := by
  have hP_odd : Odd (l ^ 2) := hl_odd.pow
  obtain ⟨K, hPK⟩ := hP_odd
  have hK : (l ^ 2 + 1) / 2 = K + 1 := by rw [hPK]; omega
  have hP0 : ((l ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hrefl : ∀ j ∈ Finset.Ico 1 (l ^ 2), sqCoeffTerm l (l ^ 2 - j) = sqCoeffTerm l j :=
    fun j hj ↦ sqCoeffTerm_reflect hl_odd hl (Finset.mem_Ico.mp hj).2
  have hpair : ∀ δ : ℝ, relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) δ =
      ∑ j ∈ Finset.Ico 1 ((l ^ 2 + 1) / 2),
        sqCoeffTerm l j *
          ((Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹ +
           (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) - δ))⁻¹) := by
    intro δ
    rw [relResEtaGerm_sq_eq_sum_sqCoeffTerm hl_odd hl δ, hK,
      ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ K + 1)
        (by rw [hPK]; omega : K + 1 ≤ l ^ 2),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (K + 1) (l ^ 2))]
    have hbij : ∑ j ∈ Finset.Ico (K + 1) (l ^ 2),
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹ =
        ∑ j ∈ Finset.Ico 1 (K + 1),
          sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) - δ))⁻¹ := by
      refine Finset.sum_nbij' (fun j ↦ l ^ 2 - j) (fun j ↦ l ^ 2 - j)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; rw [hPK] at *; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; rw [hPK] at *; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [hPK] at *; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [hPK] at *; omega) (fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      have hsin_ref : Real.sin (Real.pi * ((l ^ 2 - j : ℕ) : ℝ) / ((l ^ 2 : ℕ) : ℝ) - δ) =
          Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ) := by
        rw [Nat.cast_sub (by omega : j ≤ l ^ 2), show Real.pi * (((l ^ 2 : ℕ) : ℝ) - (j : ℝ)) /
          ((l ^ 2 : ℕ) : ℝ) - δ = Real.pi - (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ) by
          field_simp [hP0]; ring, Real.sin_pi_sub]
      rw [hsin_ref, sqCoeffTerm_reflect hl_odd hl (by omega)]
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have heven : ∀ δ : ℝ, relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (-δ) =
      relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) δ := fun δ ↦ by
    rw [hpair (-δ), hpair δ]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [show Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + -δ =
        Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) - δ by ring,
        show Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) - -δ =
        Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ by ring, add_comm]
  have hderiv0 : deriv (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 = 0 := by
    have hd := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 1 g 0) (funext heven)
    rw [iteratedDeriv_comp_neg, iteratedDeriv_one, neg_zero, pow_one, neg_one_smul] at hd
    linarith
  exact ⟨hrefl, hpair, heven, hderiv0⟩

/-- **Lemma (`lem:square-family-ordinary-shadow`).** For every odd `ℓ ≥ 5`, `Φ_ℓ(0) = 0`. -/
theorem square_family_ordinary_shadow {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) 0 = 0 := by
  have hcop1 : Nat.Coprime (l - 1) (l ^ 2) := by
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ l)] at hpl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hpl)
  have hcop2 : Nat.Coprime (2 * l - 1) (l ^ 2) := by
    rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
    have h2 : p ∣ 2 * l - 1 + 1 :=
      (Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)).symm ▸ dvd_mul_of_dvd_right hpl 2
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr h2)
  have h1l : l - 1 < l ^ 2 := by have := Nat.sub_le l 1; nlinarith
  have h2l : 2 * l - 1 < l ^ 2 := by have := Nat.sub_le (2 * l) 1; nlinarith
  rw [relResEtaGerm_zero_eq_trigEtaSum_sub hl_odd.pow hcop1 hcop2 h1l h2l,
    trigEtaSum_square_family_eq hl_odd hl, sub_self]

private lemma iteratedDeriv_two_csc_add {x : ℝ} (hx : Real.sin x ≠ 0) :
    iteratedDeriv 2 (fun δ : ℝ ↦ (Real.sin (x + δ))⁻¹) 0 =
      2 * (Real.sin x)⁻¹ ^ 3 - (Real.sin x)⁻¹ := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Real.sin (x + t)) 0 :=
    (Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt
  have hev_ne : ∀ᶠ t in nhds (0 : ℝ), Real.sin (x + t) ≠ 0 := by
    refine hcont.eventually_ne (by simpa using hx)
  have h_lin : ∀ t : ℝ, HasDerivAt (fun δ : ℝ ↦ x + δ) 1 t :=
    fun t ↦ (hasDerivAt_const_add_iff x).mpr (hasDerivAt_id t)
  have hev_deriv : deriv (fun δ : ℝ ↦ (Real.sin (x + δ))⁻¹) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ ↦ -(Real.cos (x + t)) / Real.sin (x + t) ^ 2 := by
    filter_upwards [hev_ne] with t ht
    have hsin : HasDerivAt (fun δ : ℝ ↦ Real.sin (x + δ)) (Real.cos (x + t)) t := by
      simpa using (h_lin t).sin
    simpa [div_eq_mul_inv] using (hsin.fun_inv ht).deriv
  have hd_num : HasDerivAt (fun t : ℝ ↦ -Real.cos (x + t)) (Real.sin x) 0 := by
    simpa [add_zero] using (h_lin 0).cos.fun_neg
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.sin (x + t) ^ 2)
      (2 * Real.sin x * Real.cos x) 0 := by
    simpa [add_zero, pow_one, mul_assoc] using (h_lin 0).sin.fun_pow 2
  have hd_quot := hd_num.fun_div hd_den (pow_ne_zero 2 (by simpa [add_zero] using hx))
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq,
    hd_quot.deriv]
  simp only [add_zero]
  have hsc := Real.sin_sq_add_cos_sq x
  field_simp [hx]
  linarith

/-- Second-derivative identity `Φ_ℓ''(0) = S_P(α₁) - S_P(α₂)` for every odd `ℓ ≥ 5`. -/
theorem square_family_second_deriv_eq_trigTraceSum {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    iteratedDeriv 2 (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 =
      trigTraceSum (l ^ 2) (sqAlpha1 l) - trigTraceSum (l ^ 2) (sqAlpha2 l) := by
  have hfn : relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) = fun δ : ℝ ↦
      ∑ j ∈ Finset.Ico 1 (l ^ 2),
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹ :=
    funext (relResEtaGerm_sq_eq_sum_sqCoeffTerm hl_odd hl)
  have hP0 : 0 < l ^ 2 := by positivity
  have hxj_ne : ∀ j ∈ Finset.Ico 1 (l ^ 2),
      Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ)) ≠ 0 := fun j hj ↦ by
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
    have h := (square_family_fixed_denominators_ne_zero hl hj1 hjP (δ := 0)
      (by rw [abs_zero]; positivity)).2.2
    simpa using h
  have hcd : ∀ j ∈ Finset.Ico 1 (l ^ 2),
      ContDiffAt ℝ 2 (fun δ : ℝ ↦
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹) 0 := by
    intro j hj
    have hsin_an : AnalyticAt ℝ
        (fun δ : ℝ ↦ Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ)) 0 :=
      (Real.analyticOnNhd_sin _ (Set.mem_univ _)).comp (analyticAt_const.add analyticAt_id)
    have hterm_an : AnalyticAt ℝ (fun δ : ℝ ↦
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹) 0 :=
      analyticAt_const.mul (hsin_an.inv (by simpa using hxj_ne j hj))
    exact hterm_an.contDiffAt.of_le le_top
  rw [hfn, iteratedDeriv_fun_sum hcd]
  have hterm : ∀ j ∈ Finset.Ico 1 (l ^ 2),
      iteratedDeriv 2 (fun δ : ℝ ↦
        sqCoeffTerm l j * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ) + δ))⁻¹) 0 =
        (Real.sin ((sqAlpha1 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹ *
          (2 * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ)))⁻¹ ^ 3 -
            (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ)))⁻¹) -
        (Real.sin ((sqAlpha2 l : ℝ) * (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ))))⁻¹ *
          (2 * (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ)))⁻¹ ^ 3 -
            (Real.sin (Real.pi * (j : ℝ) / ((l ^ 2 : ℕ) : ℝ)))⁻¹) := fun j hj ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_csc_add (hxj_ne j hj), sqCoeffTerm_def,
      sub_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, trigTraceSum_def, trigTraceSum_def]
  simp only [Int.cast_natCast]

/-- **Theorem (`thm:square-family-rho-germ-reduction`).** For every odd `ℓ ≥ 5`,
`Φ_ℓ(0) = 0`, `Φ_ℓ'(0) = 0`, and `Φ_ℓ''(0) = (sqCoeffFormula ℓ : ℝ)`. -/
theorem square_family_rho_germ_reduction {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) 0 = 0 ∧
      deriv (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 = 0 ∧
      iteratedDeriv 2 (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 =
        (sqCoeffFormula l : ℝ) := by
  refine ⟨square_family_ordinary_shadow hl_odd hl,
    (square_family_pairing_symmetry_and_even hl_odd hl).2.2.2, ?_⟩
  rw [square_family_second_deriv_eq_trigTraceSum hl_odd hl,
    (Cell_closed_form_and_ne_zero hl_odd hl).1]

/-- Strict negativity and nonvanishing of `Φ_ℓ''(0)` for every odd `ℓ ≥ 5`. -/
theorem square_family_second_deriv_lt_zero {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    iteratedDeriv 2 (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 < 0 ∧
      iteratedDeriv 2 (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 ≠ 0 := by
  have heq := (square_family_rho_germ_reduction hl_odd hl).2.2
  have hlt : (sqCoeffFormula l : ℝ) < 0 := by
    exact_mod_cast (Cell_closed_form_and_ne_zero hl_odd hl).2
  exact ⟨heq ▸ hlt, (heq ▸ hlt).ne⟩

private lemma exists_ne_zero_of_iteratedDeriv_two_lt_zero {f : ℝ → ℝ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (han : AnalyticOnNhd ℝ f {δ : ℝ | |δ| < r})
    (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0) (hdd0 : iteratedDeriv 2 f 0 < 0) :
    ∃ M : ℕ, 0 < M ∧ |Real.pi / (M : ℝ)| < ε ∧ f (Real.pi / (M : ℝ)) ≠ 0 := by
  have hslope : Filter.Tendsto (slope (deriv f) 0) (nhdsWithin 0 {0}ᶜ)
      (nhds (iteratedDeriv 2 f 0)) := by
    have hdf : DifferentiableAt ℝ (deriv f) 0 :=
      (han 0 (by simpa [abs_zero] using hr)).deriv.differentiableAt
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt
  have hneg_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv f t < 0 := by
    have hlt0 := hslope.eventually (Iio_mem_nhds hdd0)
    have hIoi : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
      nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    filter_upwards [hlt0.filter_mono hIoi, self_mem_nhdsWithin] with t hst ht0
    rwa [slope_def_field, hd0, sub_zero, sub_zero, div_lt_iff₀ (ht0 : 0 < t), zero_mul] at hst
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
  obtain ⟨η, hη_pos, hη⟩ := hneg_ev
  let ρ : ℝ := min η (min r ε)
  have hρ_pos : 0 < ρ := lt_min hη_pos (lt_min hr hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / ρ)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp only [Nat.cast_zero] at hM
    exact absurd hM (not_lt.mpr (div_nonneg Real.pi_pos.le hρ_pos.le))
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδ_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMR
  have hδ_lt_ρ : Real.pi / (M : ℝ) < ρ := by
    rw [div_lt_iff₀ hMR]; linarith [(div_lt_iff₀ hρ_pos).mp hM]
  have hδ_lt_η : Real.pi / (M : ℝ) < η := hδ_lt_ρ.trans_le (min_le_left _ _)
  have hδ_lt_r : Real.pi / (M : ℝ) < r :=
    hδ_lt_ρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_ε : Real.pi / (M : ℝ) < ε :=
    hδ_lt_ρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcont : ContinuousOn f (Set.Icc 0 (Real.pi / (M : ℝ))) := fun y hy ↦
    (han y (show |y| < r by
      rw [abs_of_nonneg hy.1]; exact hy.2.trans_lt hδ_lt_r)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 (Real.pi / (M : ℝ))) := fun y hy ↦
    (han y (show |y| < r by rw [abs_of_nonneg hy.1.le]; exact hy.2.trans hδ_lt_r)
      |>.differentiableAt).differentiableWithinAt
  obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope f hδ_pos hcont hdiff
  have hc_neg : deriv f c < 0 :=
    hη (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; exact hc.2.trans hδ_lt_η) hc.1
  have hf_neg : f (Real.pi / (M : ℝ)) < 0 := by
    rw [hf0, sub_zero, sub_zero] at hslope_c
    rw [show f (Real.pi / (M : ℝ)) = deriv f c * (Real.pi / (M : ℝ)) by
      rw [hslope_c]; field_simp [hδ_pos.ne']]
    exact mul_neg_of_neg_of_pos hc_neg hδ_pos
  exact ⟨M, hM_pos, by rwa [abs_of_pos hδ_pos], hf_neg.ne⟩

/-- Finite-order separation in the square family: for every odd `ℓ ≥ 5`, there exists `M > 0`
with `|π / M| < π / ℓ^2` such that `Φ_ℓ(π / M) ≠ 0`. -/
theorem square_family_finite_order_germ_ne_zero {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    ∃ M : ℕ, 0 < M ∧ |Real.pi / (M : ℝ)| < Real.pi / ((l ^ 2 : ℕ) : ℝ) ∧
      relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (Real.pi / (M : ℝ)) ≠ 0 := by
  have hP0 : (0 : ℝ) < ((l ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hrad : 0 < Real.pi / ((l ^ 2 : ℕ) : ℝ) := div_pos Real.pi_pos hP0
  have hred := square_family_rho_germ_reduction hl_odd hl
  exact exists_ne_zero_of_iteratedDeriv_two_lt_zero hrad hrad
    (analyticOnNhd_relResEtaGerm (by nlinarith) (l - 1) (2 * l - 1)) hred.1 hred.2.1
    (square_family_second_deriv_lt_zero hl_odd hl).1

/-! ### 4. `L(25, 4)` vs `L(25, 9)` specialization and Appendix B Cyclotomic-50 verification -/

/-- Pairing symmetry and evenness for `L(25, 4)` vs `L(25, 9)`. -/
theorem L25_pairing_symmetry :
    (∀ j ∈ Finset.Ico 1 25, sqCoeffTerm 5 (25 - j) = sqCoeffTerm 5 j) ∧
      (∀ δ : ℝ, relResEtaGerm 25 4 9 δ =
        ∑ j ∈ Finset.Ico 1 13,
          sqCoeffTerm 5 j *
            ((Real.sin (Real.pi * (j : ℝ) / 25 + δ))⁻¹ +
             (Real.sin (Real.pi * (j : ℝ) / 25 - δ))⁻¹)) ∧
      (∀ δ : ℝ, relResEtaGerm 25 4 9 (-δ) = relResEtaGerm 25 4 9 δ) := by
  have h := square_family_pairing_symmetry_and_even (l := 5) (by decide) (by decide)
  exact ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2.1⟩

/-- Ordinary `η` cancellation for `L(25, 4)` vs `L(25, 9)`. -/
theorem L25_ordinary_eta_cancellation : relResEtaGerm 25 4 9 0 = 0 := by
  simpa using square_family_ordinary_shadow (l := 5) (by decide) (by decide)

/-- First-order blindness `Φ'(0) = 0` for `L(25, 4)` vs `L(25, 9)`. -/
theorem L25_first_order_blindness : deriv (relResEtaGerm 25 4 9) 0 = 0 := by
  simpa using (square_family_pairing_symmetry_and_even (l := 5) (by decide) (by decide)).2.2.2

/-- Exact second derivative `Φ''(0) = -6080` for `L(25, 4)` vs `L(25, 9)`. -/
theorem L25_exact_second_derivative : iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 = -6080 := by
  have h := (square_family_rho_germ_reduction (l := 5) (by decide) (by decide)).2.2
  rw [sqCoeffFormula_five] at h; simpa using h

/-- Finite-order separation for `L(25, 4)` vs `L(25, 9)`. -/
theorem L25_finite_order_germ_ne_zero :
    ∃ M : ℕ, 0 < M ∧ |Real.pi / (M : ℝ)| < Real.pi / 25 ∧
      relResEtaGerm 25 4 9 (Real.pi / (M : ℝ)) ≠ 0 := by
  simpa using square_family_finite_order_germ_ne_zero (l := 5) (by decide) (by decide)

end Papers.arxiv_2606_06403
