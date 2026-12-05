module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Foundations for Exponential-Tail HRT Counterexamples (`arXiv:2608.13539`)

Core definitions and elementary properties for the formalization of *HRT counterexamples with
exponential tails* (`arXiv:2608.13539`, Section 1–2):

* `HRTConjecture`: the Heil–Ramanathan–Topiwala conjecture on finite time-frequency shifts in
  `L²(ℝ, ℂ)`.
* `IsGelfandShilovS11`: the Roumieu Gelfand–Shilov class `S_1^1(ℝ)` of smooth functions `ℝ → ℂ`
  satisfying uniform factorial growth bounds `‖t ^ m * iteratedDeriv n f t‖ ≤ C * A ^ (m + n) *
  m! * n!`.
* `IsDiophantinePair` and `isDiophantinePair_cbrtTwo_cbrtFour`: Diophantine pairs `(α, β) ∈ ℝ²`,
  the explicit example `(2^(1/3), 2^(2/3))` with exponent `s = 2`, and verification that no
  Diophantine pair lies in `ℤ × (1/2)ℤ`.
* `pauliZ`, `pauliX`, `omegaStrip`, `stripFundamental`, `stripBounded`, `stripNorm`: Pauli
  matrices and open complex strips `Ω_ρ ⊆ ℂ²` with guarded fundamental-domain supremum norms.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`):
* Introduction (Section 1): `HRTConjecture`, `IsGelfandShilovS11`, `IsDiophantinePair`,
  `isDiophantinePair_cbrtTwo_cbrtFour`, `not_mem_int_prod_halfInt_of_isDiophantinePair`.
* Section 2.1 (`\label{eq.ZnX}`, strip domains): `pauliZ`, `pauliX`, `omegaStrip`,
  `stripFundamental`, `stripBounded`, `stripNorm`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Nat

namespace Papers.arxiv_2608_13539

/-! ### The Heil–Ramanathan–Topiwala Conjecture -/

/-- The Heil–Ramanathan–Topiwala (HRT) conjecture: for every nonzero `f ∈ L²(ℝ, ℂ)` and every
finite injective family `z : Fin N → ℝ × ℝ`, the time-frequency shifts `π(z_i) f` are
`ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
def HRTConjecture : Prop :=
  ∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 →
    ∀ (N : ℕ) (z : Fin N → ℝ × ℝ), Function.Injective z →
      LinearIndependent ℂ (fun i : Fin N ↦ Gabor.timeFreqShiftLp (z i).1 (z i).2 f)

theorem hrtConjecture_def :
    HRTConjecture =
      (∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 →
        ∀ (N : ℕ) (z : Fin N → ℝ × ℝ), Function.Injective z →
          LinearIndependent ℂ (fun i : Fin N ↦ Gabor.timeFreqShiftLp (z i).1 (z i).2 f)) := by
  rfl

@[simp, grind =]
theorem hrtConjecture_iff :
    HRTConjecture ↔
      (∀ (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 →
        ∀ (N : ℕ) (z : Fin N → ℝ × ℝ), Function.Injective z →
          LinearIndependent ℂ (fun i : Fin N ↦ Gabor.timeFreqShiftLp (z i).1 (z i).2 f)) :=
  Iff.rfl

/-! ### The Roumieu Gelfand–Shilov Class `S_1^1(ℝ)` -/

/-- The Roumieu Gelfand–Shilov class `S_1^1(ℝ)`: smooth functions `f : ℝ → ℂ` for which there
exist constants `C > 0` and `A > 0` such that
`‖(t : ℂ) ^ m * iteratedDeriv n f t‖ ≤ C * A ^ (m + n) * (Nat.factorial m : ℝ) *
(Nat.factorial n : ℝ)` for all `t : ℝ` and `m, n : ℕ`. -/
def IsGelfandShilovS11 (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
    ∃ C > 0, ∃ A > 0, ∀ (m n : ℕ) (t : ℝ),
      ‖(t : ℂ) ^ m * iteratedDeriv n f t‖ ≤
        C * A ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)

theorem isGelfandShilovS11_def (f : ℝ → ℂ) :
    IsGelfandShilovS11 f =
      (ContDiff ℝ (⊤ : ℕ∞) f ∧
        ∃ C > 0, ∃ A > 0, ∀ (m n : ℕ) (t : ℝ),
          ‖(t : ℂ) ^ m * iteratedDeriv n f t‖ ≤
            C * A ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) := by
  rfl

@[simp, grind =]
theorem isGelfandShilovS11_iff {f : ℝ → ℂ} :
    IsGelfandShilovS11 f ↔
      (ContDiff ℝ (⊤ : ℕ∞) f ∧
        ∃ C > 0, ∃ A > 0, ∀ (m n : ℕ) (t : ℝ),
          ‖(t : ℂ) ^ m * iteratedDeriv n f t‖ ≤
            C * A ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) :=
  Iff.rfl

/-- Membership in `S_1^1(ℝ)` is preserved under scaling by a complex constant. -/
theorem IsGelfandShilovS11.const_mul {f : ℝ → ℂ} (hf : IsGelfandShilovS11 f) (c : ℂ) :
    IsGelfandShilovS11 (fun t ↦ c * f t) := by
  rcases hf with ⟨hsmooth, C, hC, A, hA, hbd⟩
  refine ⟨contDiff_const.mul hsmooth, (‖c‖ + 1) * C, by positivity, A, hA, fun m n t ↦ ?_⟩
  have heq : iteratedDeriv n (fun s ↦ c * f s) t = c * iteratedDeriv n f t :=
    iteratedDeriv_const_mul_field c f
  rw [heq, show (t : ℂ) ^ m * (c * iteratedDeriv n f t) = c * ((t : ℂ) ^ m * iteratedDeriv n f t)
    by ring, norm_mul]
  calc ‖c‖ * ‖(t : ℂ) ^ m * iteratedDeriv n f t‖
      ≤ (‖c‖ + 1) * (C * A ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) :=
        mul_le_mul (by linarith) (hbd m n t) (norm_nonneg _) (by positivity)
    _ = ((‖c‖ + 1) * C) * A ^ (m + n) * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by ring

/-- The zero function belongs to `S_1^1(ℝ)`. -/
theorem isGelfandShilovS11_zero : IsGelfandShilovS11 (0 : ℝ → ℂ) := by
  refine ⟨contDiff_zero_fun, 1, zero_lt_one, 1, zero_lt_one, fun m n t ↦ ?_⟩
  rw [iteratedDeriv_const_zero, mul_zero, norm_zero]
  positivity

private lemma iteratedDeriv_comp_ofReal_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ)
    (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ F (s : ℂ)) t = iteratedDeriv n F (t : ℂ) := by
  induction n generalizing F t with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hFn : Differentiable ℂ (iteratedDeriv n F) :=
      (hF.contDiff (n := ⊤)).differentiable_iteratedDeriv n (by simp)
    have hcomp : ∀ s : ℝ, iteratedDeriv n (fun u : ℝ ↦ F (u : ℂ)) s = iteratedDeriv n F (s : ℂ) :=
      fun s ↦ ih hF s
    rw [iteratedDeriv_succ, funext hcomp, iteratedDeriv_succ]
    have hderiv : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n F (s : ℂ))
        (deriv (iteratedDeriv n F) (t : ℂ)) t := by
      have hc := (hFn (t : ℂ)).hasDerivAt.comp_ofReal
      simpa using hc
    exact hderiv.deriv

/-- The standard Gaussian `t ↦ exp (-t ^ 2)` belongs to `S_1^1(ℝ)` (positive witness for
`IsGelfandShilovS11`). -/
theorem isGelfandShilovS11_gaussian :
    IsGelfandShilovS11 (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) : ℂ)) := by
  have hsmoothR : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.exp (-(t ^ 2))) :=
    (contDiff_id.pow 2).neg.exp
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (Real.exp (-(t ^ 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hsmoothR
  refine ⟨hsmooth, Real.exp (2 + 1 / 2), Real.exp_pos _, 4, by norm_num, fun m n t ↦ ?_⟩
  have hent : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-(z ^ 2))) :=
    (differentiable_id.pow 2).neg.cexp
  have hcauchy : ‖iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-(z ^ 2))) (t : ℂ)‖ ≤
      (Nat.factorial n : ℝ) * Real.exp (2 - t ^ 2 / 2) := by
    have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := fun z : ℂ ↦ Complex.exp (-(z ^ 2))) n (c := (t : ℂ)) (R := (1 : ℝ))
      one_pos hent.diffContOnCl (C := Real.exp (2 - t ^ 2 / 2)) fun w hw ↦ ?_
    · simpa only [one_pow, div_one] using hbd
    · rw [Metric.mem_sphere, dist_eq_norm] at hw
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-(w ^ 2)).re = w.im ^ 2 - w.re ^ 2 := by
        simp only [Complex.neg_re, sq, Complex.mul_re]; ring
      have hw_re : |w.re - t| ≤ 1 := by
        simpa [Complex.sub_re, Complex.ofReal_re] using
          (Complex.abs_re_le_norm (w - t)).trans hw.le
      have hw_im : |w.im| ≤ 1 := by
        simpa [Complex.sub_im, Complex.ofReal_im] using
          (Complex.abs_im_le_norm (w - t)).trans hw.le
      have h1 : t ^ 2 / 2 - 1 ≤ w.re ^ 2 := by
        have := abs_le.mp hw_re
        nlinarith [sq_nonneg (w.re - t / 2)]
      have h2 : w.im ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw_im]
      linarith
  have heq : iteratedDeriv n (fun s : ℝ ↦ (Real.exp (-(s ^ 2)) : ℂ)) t =
      iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-(z ^ 2))) (t : ℂ) := by
    have hfn : (fun s : ℝ ↦ (Real.exp (-(s ^ 2)) : ℂ)) =
        fun s : ℝ ↦ Complex.exp (-((s : ℂ) ^ 2)) := by
      ext s; simp [Complex.ofReal_exp]
    rw [hfn]
    exact iteratedDeriv_comp_ofReal_eq hent n t
  have hgauss := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (a := 1 / 2) (r := |t|)
    (by norm_num) m
  rw [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num,
    show (m ! : ℝ) / (1 / 4 : ℝ) ^ m = (m ! : ℝ) * 4 ^ m by
      rw [one_div, inv_pow, div_inv_eq_mul]] at hgauss
  have hpow : |t| ^ m * Real.exp (-(1 / 2) * |t| ^ 2) ≤
      (Nat.factorial m : ℝ) * 4 ^ m * Real.exp (1 / 2) := by
    calc |t| ^ m * Real.exp (-(1 / 2) * |t| ^ 2)
        ≤ (1 + |t|) ^ m * Real.exp (-(1 / 2) * |t| ^ 2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg t) (by linarith) m) (Real.exp_pos _).le
      _ ≤ (Nat.factorial m : ℝ) * 4 ^ m * Real.exp (1 / 2) := hgauss
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hexp_split : Real.exp (2 - t ^ 2 / 2) = Real.exp 2 * Real.exp (-(1 / 2) * |t| ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [sq_abs]; ring
  have h4pow : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  calc |t| ^ m * ‖iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-(z ^ 2))) (t : ℂ)‖
      ≤ |t| ^ m * ((Nat.factorial n : ℝ) * (Real.exp 2 * Real.exp (-(1 / 2) * |t| ^ 2))) := by
        rw [← hexp_split]; exact mul_le_mul_of_nonneg_left hcauchy (pow_nonneg (abs_nonneg t) m)
    _ = Real.exp 2 * (Nat.factorial n : ℝ) * (|t| ^ m * Real.exp (-(1 / 2) * |t| ^ 2)) := by ring
    _ ≤ Real.exp 2 * (Nat.factorial n : ℝ) * ((Nat.factorial m : ℝ) * 4 ^ m * Real.exp (1 / 2)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp (2 + 1 / 2) * (4 : ℝ) ^ m * 1 * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp (2 + 1 / 2) * (4 : ℝ) ^ m * (4 : ℝ) ^ n *
          (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        gcongr
    _ = Real.exp (2 + 1 / 2) * (4 : ℝ) ^ (m + n) *
          (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ) := by
        rw [pow_add]; ring

/-- The constant function `1` does not belong to `S_1^1(ℝ)` (negative witness for
`IsGelfandShilovS11`). -/
theorem not_isGelfandShilovS11_const_one : ¬ IsGelfandShilovS11 (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨_, C, hC, A, hA, hbd⟩
  have h1 := hbd 1 0 (C * A + 1)
  simp only [pow_one, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one,
    add_zero, iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs] at h1
  have hpos : 0 < C * A + 1 := by positivity
  rw [abs_of_pos hpos] at h1
  linarith

/-! ### Diophantine Pairs -/

/-- A pair `(α, β) ∈ ℝ × ℝ` is *Diophantine* if there exist constants `C > 0` and `s > 0` such that
`|(m : ℝ) * α + (n : ℝ) * β - (ℓ : ℝ)| ≥ C * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s)` for all
`(m, n) ∈ ℤ × ℤ \ {(0, 0)}` and all `ℓ ∈ ℤ`. -/
def IsDiophantinePair (p : ℝ × ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, 0 < s ∧ ∀ m n ℓ : ℤ, (m, n) ≠ (0, 0) →
    C * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s) ≤ |(m : ℝ) * p.1 + (n : ℝ) * p.2 - (ℓ : ℝ)|

theorem isDiophantinePair_def (p : ℝ × ℝ) :
    IsDiophantinePair p =
      (∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, 0 < s ∧ ∀ m n ℓ : ℤ, (m, n) ≠ (0, 0) →
        C * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s) ≤ |(m : ℝ) * p.1 + (n : ℝ) * p.2 - (ℓ : ℝ)|) := by
  rfl

@[simp, grind =]
theorem isDiophantinePair_iff {p : ℝ × ℝ} :
    IsDiophantinePair p ↔
      ∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, 0 < s ∧ ∀ m n ℓ : ℤ, (m, n) ≠ (0, 0) →
        C * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-s) ≤ |(m : ℝ) * p.1 + (n : ℝ) * p.2 - (ℓ : ℝ)| :=
  Iff.rfl

/-- Every Diophantine pair avoids `ℤ × (1 / 2) ℤ`: there are no integers `m, n : ℤ` such that
`p = ((m : ℝ), (n : ℝ) / 2)`. -/
theorem not_mem_int_prod_halfInt_of_isDiophantinePair {p : ℝ × ℝ} (hp : IsDiophantinePair p) :
    ¬ ∃ m n : ℤ, p = ((m : ℝ), (n : ℝ) / 2) := by
  rintro ⟨m, n, rfl⟩
  rcases hp with ⟨C, hC, s, _, hbd⟩
  have hpos : 0 < C * (1 + |(0 : ℝ)| + |(2 : ℝ)|) ^ (-s) := by positivity
  have hle := hbd 0 2 n (by decide)
  simp only [Int.cast_zero, zero_mul, Int.cast_ofNat, zero_add] at hle
  rw [show (2 : ℝ) * ((n : ℝ) / 2) - (n : ℝ) = 0 by ring, abs_zero] at hle
  simp only [abs_zero] at hpos
  linarith

/-- Any rational-slope pair `(q, 0)` with `q ∈ ℚ` fails to be Diophantine (negative witness for
`IsDiophantinePair`). -/
theorem not_isDiophantinePair_rat_zero (q : ℚ) : ¬ IsDiophantinePair ((q : ℝ), 0) := by
  intro hp
  rcases hp with ⟨C, hC, s, _, hbd⟩
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hle := hbd (q.den : ℤ) 0 q.num (fun h ↦ hden (congrArg Prod.fst h))
  have hq : ((q.den : ℤ) : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    push_cast
    exact_mod_cast (mul_comm (q : ℚ) (q.den : ℚ) ▸ Rat.mul_den_eq_num (q := q))
  rw [hq, Int.cast_zero, zero_mul, add_zero, sub_self, abs_zero] at hle
  have hpos : 0 < C * (1 + |((q.den : ℤ) : ℝ)| + |(0 : ℝ)|) ^ (-s) := by positivity
  simp only [abs_zero] at hpos
  linarith

private lemma cbrt_two_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  have h : (0 : ℝ) ≤ 2 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

private lemma cbrt_four_eq_sq : (2 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
  have h : (0 : ℝ) ≤ 2 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

private lemma cubic_norm_factor_identity (a b c θ : ℝ) (hθ : θ ^ 3 = 2) :
    (c + a * θ + b * θ ^ 2) *
      ((c - a * θ / 2 - b * θ ^ 2 / 2) ^ 2 +
        3 / 4 * (a * θ - b * θ ^ 2) ^ 2) =
      c ^ 3 + 2 * a ^ 3 + 4 * b ^ 3 - 6 * a * b * c := by
  let u : ℝ := a * θ
  let v : ℝ := b * θ ^ 2
  have h1 : (c + u + v) * ((c - u / 2 - v / 2) ^ 2 + 3 / 4 * (u - v) ^ 2) =
      c ^ 3 + u ^ 3 + v ^ 3 - 3 * c * u * v := by ring
  have hu3 : u ^ 3 = 2 * a ^ 3 := by
    calc u ^ 3 = a ^ 3 * θ ^ 3 := by dsimp [u]; ring
      _ = 2 * a ^ 3 := by rw [hθ]; ring
  have hv3 : v ^ 3 = 4 * b ^ 3 := by
    calc v ^ 3 = b ^ 3 * (θ ^ 3) ^ 2 := by dsimp [v]; ring
      _ = 4 * b ^ 3 := by rw [hθ]; ring
  have huv : 3 * c * u * v = 6 * a * b * c := by
    calc 3 * c * u * v = 3 * a * b * c * θ ^ 3 := by dsimp [u, v]; ring
      _ = 6 * a * b * c := by rw [hθ]; ring
  change (c + u + v) * ((c - u / 2 - v / 2) ^ 2 + 3 / 4 * (u - v) ^ 2) = _
  rw [h1, hu3, hv3, huv]

private lemma cubic_norm_ne_zero_of_int {a b c : ℤ} (h : (a, b, c) ≠ (0, 0, 0)) :
    c ^ 3 + 2 * a ^ 3 + 4 * b ^ 3 - 6 * a * b * c ≠ 0 := by
  intro heq
  have hpow : ∀ n : ℕ, ∀ x y z : ℤ,
      z ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 - 6 * x * y * z = 0 →
      (2 : ℤ) ^ n ∣ x ∧ (2 : ℤ) ^ n ∣ y ∧ (2 : ℤ) ^ n ∣ z := by
    intro n
    induction n with
    | zero => intro x y z _; simp
    | succ n ih =>
      intro x y z h0
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := ih x y z h0
      have h0' : (2 : ℤ) ^ (3 * n) * (z' ^ 3 + 2 * x' ^ 3 + 4 * y' ^ 3 - 6 * x' * y' * z') = 0 := by
        linear_combination h0
      have hdiv_step : ∀ u v w : ℤ,
          w ^ 3 + 2 * u ^ 3 + 4 * v ^ 3 - 6 * u * v * w = 0 →
          (2 ∣ u ∧ 2 ∣ v ∧ 2 ∣ w) := by
        intro u v w hstep
        have hw2 : (2 : ℤ) ∣ w ^ 3 :=
          ⟨3 * u * v * w - u ^ 3 - 2 * v ^ 3, by linear_combination hstep⟩
        have hw : (2 : ℤ) ∣ w := Int.prime_two.dvd_of_dvd_pow hw2
        rcases hw with ⟨w₁, rfl⟩
        have hu2 : (2 : ℤ) ∣ u ^ 3 := by
          refine ⟨3 * u * v * w₁ - v ^ 3 - 2 * w₁ ^ 3, ?_⟩
          apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
          linear_combination hstep
        have hu : (2 : ℤ) ∣ u := Int.prime_two.dvd_of_dvd_pow hu2
        rcases hu with ⟨u₁, rfl⟩
        have hv2 : (2 : ℤ) ∣ v ^ 3 := by
          refine ⟨3 * u₁ * v * w₁ - 2 * u₁ ^ 3 - w₁ ^ 3, ?_⟩
          apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
          linear_combination hstep
        have hv : (2 : ℤ) ∣ v := Int.prime_two.dvd_of_dvd_pow hv2
        exact ⟨⟨u₁, rfl⟩, hv, ⟨w₁, rfl⟩⟩
      have hrec : z' ^ 3 + 2 * x' ^ 3 + 4 * y' ^ 3 - 6 * x' * y' * z' = 0 :=
        (mul_eq_zero.mp h0').resolve_left (by positivity)
      obtain ⟨⟨x'', hx''⟩, ⟨y'', hy''⟩, ⟨z'', hz''⟩⟩ := hdiv_step x' y' z' hrec
      refine ⟨⟨x'', ?_⟩, ⟨y'', ?_⟩, ⟨z'', ?_⟩⟩ <;> [rw [hx'']; rw [hy'']; rw [hz'']] <;>
        [rw [pow_succ, mul_assoc]; rw [pow_succ, mul_assoc]; rw [pow_succ, mul_assoc]]
  have hm : ∀ k : ℤ, k ≠ 0 → ∃ n : ℕ, ¬ (2 : ℤ) ^ n ∣ k := fun k hk ↦ by
    refine ⟨k.natAbs + 1, fun hdvd ↦ ?_⟩
    have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hk
    have hlt : (k.natAbs : ℕ) < 2 ^ (k.natAbs + 1) := by
      have : k.natAbs + 1 < 2 ^ (k.natAbs + 1) := Nat.lt_two_pow_self
      omega
    have hpowabs : ((2 : ℤ) ^ (k.natAbs + 1)).natAbs = 2 ^ (k.natAbs + 1) := by norm_cast
    omega
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc0 ↦ h (by simp [ha, hb, hc0])
      obtain ⟨n, hn⟩ := hm c hc
      exact hn (hpow n a b c heq).2.2
    · obtain ⟨n, hn⟩ := hm b hb
      exact hn (hpow n a b c heq).2.1
  · obtain ⟨n, hn⟩ := hm a ha
    exact hn (hpow n a b c heq).1

/-- The algebraic pair `(2^(1/3), 2^(2/3))` is Diophantine with exponent `s = 2`. -/
theorem isDiophantinePair_cbrtTwo_cbrtFour :
    IsDiophantinePair ((2 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
  let θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hθ3 : θ ^ 3 = 2 := cbrt_two_cube
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hθ3]; norm_num)
  refine ⟨1 / 48, by norm_num, 2, by norm_num, fun m n ℓ hmn ↦ ?_⟩
  rw [cbrt_four_eq_sq]
  change (1 / 48 : ℝ) * (1 + |(m : ℝ)| + |(n : ℝ)|) ^ (-(2 : ℝ)) ≤
    |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)|
  let L : ℝ := |(m : ℝ)| + |(n : ℝ)|
  have h1L : (1 + |(m : ℝ)| + |(n : ℝ)|) = 1 + L := by dsimp [L]; ring
  have hL_ge : (1 : ℝ) ≤ L := by
    have hmn0 : m ≠ 0 ∨ n ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hmn (Prod.ext h0.1 h0.2)
    rcases hmn0 with hm | hn
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      dsimp [L]; linarith [abs_nonneg (n : ℝ)]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      dsimp [L]; linarith [abs_nonneg (m : ℝ)]
  have hmθ : |(m : ℝ) * θ| ≤ 2 * |(m : ℝ)| := by
    rw [abs_mul, abs_of_pos hθ_pos, mul_comm _ θ]
    exact mul_le_mul_of_nonneg_right hθ_lt.le (abs_nonneg _)
  have hnθ : |(n : ℝ) * θ ^ 2| ≤ 4 * |(n : ℝ)| := by
    rw [abs_mul, abs_of_pos (pow_pos hθ_pos 2), mul_comm _ (θ ^ 2)]
    have hθ2 : θ ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hθ2 (abs_nonneg _)
  rw [h1L]
  by_cases hbig : 1 ≤ |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)|
  · have hr : (1 / 48 : ℝ) * (1 + L) ^ (-(2 : ℝ)) ≤ 1 := by
      have h1 : 1 ≤ 1 + L := by linarith
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      have hinv : ((1 + L) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
      linarith
    exact hr.trans hbig
  · push Not at hbig
    have hℓ_bound : |(ℓ : ℝ)| ≤ 1 + 4 * L := by
      have htri : |(ℓ : ℝ)| ≤ |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| +
          |(m : ℝ) * θ + (n : ℝ) * θ ^ 2| := by
        simpa only [sub_zero, abs_sub_comm (ℓ : ℝ)] using
          abs_sub_le (ℓ : ℝ) ((m : ℝ) * θ + (n : ℝ) * θ ^ 2) 0
      have htri2 := abs_add_le ((m : ℝ) * θ) ((n : ℝ) * θ ^ 2)
      dsimp [L]
      linarith [abs_nonneg (m : ℝ)]
    have hnz : (-ℓ) ^ 3 + 2 * m ^ 3 + 4 * n ^ 3 - 6 * m * n * (-ℓ) ≠ 0 :=
      cubic_norm_ne_zero_of_int fun h0 ↦
        hmn (Prod.ext (by simp only [Prod.mk.injEq] at h0; exact h0.1)
          (by simp only [Prod.mk.injEq] at h0; exact h0.2.1))
    have hnorm_ge : (1 : ℝ) ≤ |(-(ℓ : ℝ)) ^ 3 + 2 * (m : ℝ) ^ 3 + 4 * (n : ℝ) ^ 3 -
        6 * (m : ℝ) * (n : ℝ) * (-(ℓ : ℝ))| := by
      exact_mod_cast Int.one_le_abs hnz
    have hid := cubic_norm_factor_identity (m : ℝ) (n : ℝ) (-(ℓ : ℝ)) θ hθ3
    have hfac1 : |(-(ℓ : ℝ)) + (m : ℝ) * θ + (n : ℝ) * θ ^ 2| =
        |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| := by
      congr 1; ring
    have hconj : ((-(ℓ : ℝ)) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2) ^ 2 +
        3 / 4 * ((m : ℝ) * θ - (n : ℝ) * θ ^ 2) ^ 2 ≤ 48 * (1 + L) ^ 2 := by
      have hA : |(-(ℓ : ℝ)) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2| ≤ 6 * (1 + L) := by
        have htri1' : |(-(ℓ : ℝ)) - (m : ℝ) * θ / 2| ≤ |(ℓ : ℝ)| + |(m : ℝ) * θ / 2| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (-(ℓ : ℝ)) (-((m : ℝ) * θ / 2))
        have htri2' : |(-(ℓ : ℝ)) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2| ≤
            |(-(ℓ : ℝ)) - (m : ℝ) * θ / 2| + |(n : ℝ) * θ ^ 2 / 2| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (-(ℓ : ℝ) - (m : ℝ) * θ / 2) (-((n : ℝ) * θ ^ 2 / 2))
        have hm1 : |(m : ℝ) * θ / 2| ≤ |(m : ℝ)| := by
          rw [show (m : ℝ) * θ / 2 = ((m : ℝ) * θ) / 2 by ring, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith
        have hn1 : |(n : ℝ) * θ ^ 2 / 2| ≤ 2 * |(n : ℝ)| := by
          rw [show (n : ℝ) * θ ^ 2 / 2 = ((n : ℝ) * θ ^ 2) / 2 by ring, abs_div,
            abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith
        dsimp [L] at hℓ_bound ⊢
        linarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
      have hB : |(m : ℝ) * θ - (n : ℝ) * θ ^ 2| ≤ 4 * (1 + L) := by
        have htri := abs_add_le ((m : ℝ) * θ) (-((n : ℝ) * θ ^ 2))
        rw [abs_neg, ← sub_eq_add_neg] at htri
        dsimp [L]
        linarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
      have hAsq : (-(ℓ : ℝ) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2) ^ 2 ≤
          (6 * (1 + L)) ^ 2 := by
        rw [← sq_abs]
        have hneg : -(6 * (1 + L)) ≤ |(-(ℓ : ℝ) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2)| := by
          linarith [abs_nonneg (-(ℓ : ℝ) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2)]
        exact sq_le_sq' hneg hA
      have hBsq : ((m : ℝ) * θ - (n : ℝ) * θ ^ 2) ^ 2 ≤ 16 * (1 + L) ^ 2 := by
        rw [← sq_abs]
        have hsq := sq_le_sq' (by linarith [abs_nonneg ((m : ℝ) * θ - (n : ℝ) * θ ^ 2)]) hB
        linarith
      linarith
    have hprod_le : (1 : ℝ) ≤ (48 * (1 + L) ^ 2) * |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| := by
      have hnn : 0 ≤ (-(ℓ : ℝ) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2) ^ 2 +
          3 / 4 * ((m : ℝ) * θ - (n : ℝ) * θ ^ 2) ^ 2 := by positivity
      calc (1 : ℝ) ≤ |(-(ℓ : ℝ)) ^ 3 + 2 * (m : ℝ) ^ 3 + 4 * (n : ℝ) ^ 3 -
            6 * (m : ℝ) * (n : ℝ) * (-(ℓ : ℝ))| := hnorm_ge
        _ = |-(ℓ : ℝ) + (m : ℝ) * θ + (n : ℝ) * θ ^ 2| *
            |((-(ℓ : ℝ)) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2) ^ 2 +
              3 / 4 * ((m : ℝ) * θ - (n : ℝ) * θ ^ 2) ^ 2| := by
            rw [← abs_mul, hid]
        _ = |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| *
            (((-(ℓ : ℝ)) - (m : ℝ) * θ / 2 - (n : ℝ) * θ ^ 2 / 2) ^ 2 +
              3 / 4 * ((m : ℝ) * θ - (n : ℝ) * θ ^ 2) ^ 2) := by
            rw [hfac1, abs_of_nonneg hnn]
        _ ≤ |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| * (48 * (1 + L) ^ 2) :=
            mul_le_mul_of_nonneg_left hconj (abs_nonneg _)
        _ = (48 * (1 + L) ^ 2) * |(m : ℝ) * θ + (n : ℝ) * θ ^ 2 - (ℓ : ℝ)| := by ring
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    have hrec : (1 / 48 : ℝ) * ((1 + L) ^ 2)⁻¹ = (48 * (1 + L) ^ 2)⁻¹ := by
      rw [one_div, ← mul_inv]
    rw [hrec, inv_le_iff_one_le_mul₀' (by positivity)]
    exact hprod_le

/-! ### Pauli Matrices and Complex Strip Domains -/

/-- The Pauli phase matrix `Z = diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else 0

theorem pauliZ_def :
    pauliZ =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 1 ∧ j = 1 then -1
        else 0 := by
  rfl

@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then -1
      else 0 := by
  rfl

/-- The Pauli swap matrix `X = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem pauliX_def :
    pauliX = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

@[simp, grind =]
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by rfl

@[simp]
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ]

@[simp]
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliX]

@[simp]
theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, pauliZ]

@[simp]
theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, pauliX]

theorem pauliZ_mul_pauliX_anticomm : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ, pauliX]

@[simp]
theorem l2_opNorm_pauliZ : ‖pauliZ‖ = 1 := by
  have heq : pauliZ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.diagonal]
  rw [heq, Matrix.l2_opNorm_diagonal]
  rw [Pi.norm_def]
  simp only [Fin.univ_succ]
  norm_num

@[simp]
theorem l2_opNorm_pauliX : ‖pauliX‖ = 1 := by
  have h1 : ‖pauliX‖ ^ 2 = ‖pauliX‖ * ‖pauliX‖ := sq _
  have hunit : pauliXᴴ * pauliX = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliX_conjTranspose, pauliX_mul_self]
  have hn : ‖pauliX‖ * ‖pauliX‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hunit]
    have h1' : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [h1', Matrix.l2_opNorm_diagonal]
    rw [Pi.norm_def]
    simp only [Fin.univ_succ]
    norm_num
  nlinarith [norm_nonneg pauliX]

/-- The open complex strip `Ω_ρ = {(z₁, z₂) ∈ ℂ² : |Im z₁| < ρ ∧ |Im z₂| < ρ}`. -/
def omegaStrip (ρ : ℝ) : Set (Fin 2 → ℂ) :=
  {z : Fin 2 → ℂ | |(z 0).im| < ρ ∧ |(z 1).im| < ρ}

theorem omegaStrip_def (ρ : ℝ) :
    omegaStrip ρ = {z : Fin 2 → ℂ | |(z 0).im| < ρ ∧ |(z 1).im| < ρ} := by
  rfl

@[simp, grind =]
theorem mem_omegaStrip_iff {ρ : ℝ} {z : Fin 2 → ℂ} :
    z ∈ omegaStrip ρ ↔ |(z 0).im| < ρ ∧ |(z 1).im| < ρ :=
  Iff.rfl

theorem isOpen_omegaStrip (ρ : ℝ) : IsOpen (omegaStrip ρ) :=
  (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0)))
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 1)))
      continuous_const)

theorem convex_omegaStrip (ρ : ℝ) : Convex ℝ (omegaStrip ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_omegaStrip_iff] at hx hy ⊢
  have hcoord : ∀ u v : ℝ, |u| < ρ → |v| < ρ → |a * u + b * v| < ρ := fun u v hu hv ↦ by
    have hρ : 0 < ρ := (abs_nonneg u).trans_lt hu
    calc |a * u + b * v|
        ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ρ + b * ρ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢
          rw [hab]
          simpa only [one_mul] using hv
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha')
            (mul_le_mul_of_nonneg_left hv.le hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]
  constructor
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hcoord _ _ hx.1 hy.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hcoord _ _ hx.2 hy.2

theorem isPreconnected_omegaStrip (ρ : ℝ) : IsPreconnected (omegaStrip ρ) :=
  (convex_omegaStrip ρ).isPreconnected

theorem omegaStrip_nonempty {ρ : ℝ} (hρ : 0 < ρ) : (omegaStrip ρ).Nonempty :=
  ⟨0, by simp [mem_omegaStrip_iff, hρ]⟩

theorem real_mem_omegaStrip {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ × ℝ) :
    (fun i : Fin 2 ↦ ((if i = 0 then x.1 else x.2 : ℝ) : ℂ)) ∈ omegaStrip ρ := by
  simp [mem_omegaStrip_iff, hρ]

theorem omegaStrip_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : omegaStrip ρ₁ ⊆ omegaStrip ρ₂ :=
  fun _ hz ↦ ⟨hz.1.trans_le h, hz.2.trans_le h⟩

theorem star_mem_omegaStrip {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    star z ∈ omegaStrip ρ := by
  rw [mem_omegaStrip_iff] at hz ⊢
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_im, abs_neg]
  exact hz

/-- Fundamental-domain slice of the open complex strip `Ω_ρ`:
`{(z₁, z₂) ∈ Ω_ρ : Re z₁ ∈ [0, 1] ∧ Re z₂ ∈ [0, 1]}`. -/
def stripFundamental (ρ : ℝ) : Set (Fin 2 → ℂ) :=
  {z ∈ omegaStrip ρ | (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1}

theorem stripFundamental_def (ρ : ℝ) :
    stripFundamental ρ =
      {z ∈ omegaStrip ρ | (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1} := by
  rfl

@[simp, grind =]
theorem mem_stripFundamental_iff {ρ : ℝ} {z : Fin 2 → ℂ} :
    z ∈ stripFundamental ρ ↔
      z ∈ omegaStrip ρ ∧ (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1 :=
  Iff.rfl

theorem stripFundamental_subset_omegaStrip (ρ : ℝ) :
    stripFundamental ρ ⊆ omegaStrip ρ :=
  fun _ hz ↦ hz.1

theorem stripFundamental_nonempty {ρ : ℝ} (hρ : 0 < ρ) :
    (stripFundamental ρ).Nonempty :=
  ⟨0, ⟨by simp [hρ], ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Boundedness predicate on `stripFundamental ρ`: `‖f z‖` is bounded above on
`stripFundamental ρ`. -/
def stripBounded {E : Type*} [NormedAddCommGroup E] (ρ : ℝ)
    (f : (Fin 2 → ℂ) → E) : Prop :=
  BddAbove ((fun z ↦ ‖f z‖) '' stripFundamental ρ)

theorem stripBounded_def {E : Type*} [NormedAddCommGroup E] (ρ : ℝ)
    (f : (Fin 2 → ℂ) → E) :
    stripBounded ρ f = BddAbove ((fun z ↦ ‖f z‖) '' stripFundamental ρ) := by
  rfl

@[simp, grind =]
theorem stripBounded_iff {E : Type*} [NormedAddCommGroup E] {ρ : ℝ}
    {f : (Fin 2 → ℂ) → E} :
    stripBounded ρ f ↔ BddAbove ((fun z ↦ ‖f z‖) '' stripFundamental ρ) :=
  Iff.rfl

/-- Guarded fundamental-domain supremum norm `‖f‖_ρ = sSup ((fun z ↦ ‖f z‖) '' stripFundamental ρ)`.
When `ρ > 0` and `stripBounded ρ f`, `norm_le_stripNorm` recovers pointwise bounds on
`stripFundamental ρ`. -/
def stripNorm {E : Type*} [NormedAddCommGroup E] (ρ : ℝ)
    (f : (Fin 2 → ℂ) → E) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' stripFundamental ρ)

theorem stripNorm_def {E : Type*} [NormedAddCommGroup E] (ρ : ℝ)
    (f : (Fin 2 → ℂ) → E) :
    stripNorm ρ f = sSup ((fun z ↦ ‖f z‖) '' stripFundamental ρ) := by
  rfl

theorem stripNorm_nonneg {E : Type*} [NormedAddCommGroup E] {ρ : ℝ}
    {f : (Fin 2 → ℂ) → E} (hρ : 0 < ρ) (hf : stripBounded ρ f) :
    0 ≤ stripNorm ρ f :=
  (norm_nonneg (f 0)).trans
    (le_csSup hf ⟨0, ⟨by simp [hρ], ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)

theorem norm_le_stripNorm {E : Type*} [NormedAddCommGroup E] {ρ : ℝ}
    {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ f) {z : Fin 2 → ℂ}
    (hz : z ∈ stripFundamental ρ) :
    ‖f z‖ ≤ stripNorm ρ f :=
  le_csSup hf ⟨z, hz, rfl⟩

theorem stripNorm_le {E : Type*} [NormedAddCommGroup E] {ρ : ℝ}
    {f : (Fin 2 → ℂ) → E} (hρ : 0 < ρ) {M : ℝ}
    (hM : ∀ z ∈ stripFundamental ρ, ‖f z‖ ≤ M) :
    stripNorm ρ f ≤ M :=
  csSup_le ((stripFundamental_nonempty hρ).image _) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hM z hz)

theorem stripBounded_of_bound {E : Type*} [NormedAddCommGroup E] {ρ : ℝ}
    {f : (Fin 2 → ℂ) → E} {M : ℝ}
    (hM : ∀ z ∈ stripFundamental ρ, ‖f z‖ ≤ M) :
    stripBounded ρ f :=
  ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩

theorem stripBounded_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    {ρ η : ℝ} (hη : ρ < η) {f : (Fin 2 → ℂ) → E}
    (hf : ContinuousOn f (omegaStrip η)) :
    stripBounded ρ f := by
  let K : Set (Fin 2 → ℂ) :=
    {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1 ∧
      |(z 0).im| ≤ ρ ∧ |(z 1).im| ≤ ρ}
  have hK_sub : K ⊆ omegaStrip η := fun z hz ↦
    ⟨hz.2.2.1.trans_lt hη, hz.2.2.2.trans_lt hη⟩
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℂ)]
    refine ⟨max 1 ρ + 1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    have hre0 : |(z 0).re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
    have hre1 : |(z 1).re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.2.1.1], hz.2.1.2⟩
    have him0 : |(z 0).im| ≤ ρ := hz.2.2.1
    have him1 : |(z 1).im| ≤ ρ := hz.2.2.2
    intro i
    have hre : |(z i).re| ≤ 1 := by
      fin_cases i
      · exact hre0
      · exact hre1
    have him : |(z i).im| ≤ ρ := by
      fin_cases i
      · exact him0
      · exact him1
    calc ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
      _ ≤ max 1 ρ + 1 := by linarith [le_max_left 1 ρ, le_max_right 1 ρ]
  have hK_closed : IsClosed K := by
    have hre0 : IsClosed {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc 0 1} :=
      isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 0))
    have hre1 : IsClosed {z : Fin 2 → ℂ | (z 1).re ∈ Set.Icc 0 1} :=
      isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 1))
    have him0 : IsClosed {z : Fin 2 → ℂ | |(z 0).im| ≤ ρ} :=
      isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 0)))
    have him1 : IsClosed {z : Fin 2 → ℂ | |(z 1).im| ≤ ρ} :=
      isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 1)))
    exact hre0.inter (hre1.inter (him0.inter him1))
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hf.mono hK_sub)
  refine stripBounded_of_bound fun z hz ↦ hM z ⟨hz.2.1, hz.2.2, hz.1.1.le, hz.1.2.le⟩

end Papers.arxiv_2608_13539
