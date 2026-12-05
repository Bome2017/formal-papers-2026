module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "${}_5F_4$
   evaluations and a family of $\pi^2+\log^2$ identities", arXiv:2608.19276v1,
   https://arxiv.org/abs/2608.19276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19276.BetaSeries
public import Papers.arxiv_2608_19276.Defs
public import Papers.arxiv_2608_19276.MatchingAndMain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Explicit Algebraic Evaluations: Pentagon, Octagon, Heptagon, and Nonagon

This module formalizes the four explicit admissible members of Table 1 and Section 4 of
`arXiv:2608.19276v1` under standard Lean axioms:

* Closed-form matching parameter `matchingZ θ r = -(r * s ^ 3)⁻¹` along the modulus branch;
* Pentagon ($\theta = \pi / 5$, $r = 1$, $z = -(2 + \sqrt{5}) \in \mathbb{Q}(\sqrt{5})$,
  three-term identity);
* Octagon ($\theta = \pi / 4$, degenerate quadratic matching cubic, inadmissibility of the smaller
  root, $z = \tfrac{9}{4}(1 - \sqrt{3}) \in \mathbb{Q}(\sqrt{3})$, six-term identity);
* Heptagon ($\theta = 2\pi / 7$, minimal cubic of $\kappa$, $r = \kappa$, $z = -1/r$, $a|b|r = 1$,
  and two-generator reduction);
* Nonagon ($\theta = 2\pi / 9$, sine-ratio admissibility verification via $|z| < 256 / 27$, and
  closed-form evaluation with $c = -25 / 243$).

## Main declarations

* `matchingZ_modulus_formula`
* `pentagon_kappa`, `pentagon_modulus_formula`, `pentagon_admissibleMember`, `pentagon_factors`,
  `pentagon_evaluation`
* `octagon_kappa`, `octagon_matchingCubic_eq`, `octagon_modulus_eq`,
  `octagon_inadmissible_small_root`, `octagon_admissibleMember`, `octagon_factors`,
  `octagon_evaluation`
* `heptagon_kappa_cubic`, `heptagon_modulus_eq_kappa`, `heptagon_admissibleMember`,
  `heptagon_evaluation`
* `nonagon_admissibleMember`, `nonagon_evaluation`

## Source correspondence

* Section 4 (`sec:examples`): Table `tab:main`, pentagon (`main.tex:494-512`),
  octagon (`main.tex:514-544`), heptagon and nonagon (`main.tex:473-490`)

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_19276

open Polynomial
open scoped Real

section ModulusFormulaZ

/-- Exact value of `matchingZ θ r` along the modulus branch of Lemma `\ref{lem:modulus}`:
for $\theta \in (0, \pi / 2)$, $\varphi = (\pi + \theta) / 3$, $\psi = (\pi + 4\theta) / 3$,
$r = \sin\varphi / \sin\psi$, and $s = \sin\theta / \sin\psi$, one has
`matchingZ θ r = -(r * s ^ 3)⁻¹`. -/
theorem matchingZ_modulus_formula {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    let φ := (Real.pi + θ) / 3
    let ψ := (Real.pi + 4 * θ) / 3
    let r := Real.sin φ / Real.sin ψ
    let s := Real.sin θ / Real.sin ψ
    matchingZ θ r = -(r * s ^ 3)⁻¹ := by
  dsimp only
  set φ : ℝ := (Real.pi + θ) / 3
  set ψ : ℝ := (Real.pi + 4 * θ) / 3
  set r : ℝ := Real.sin φ / Real.sin ψ
  set s : ℝ := Real.sin θ / Real.sin ψ
  have hsinψ : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [ψ]; linarith [Real.pi_pos])
      (by dsimp [ψ]; linarith [Real.pi_pos])
  set ρ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have h1ρ : 1 - ρ = (s : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · dsimp [ρ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hadd : Real.sin ψ = Real.sin φ * Real.cos θ + Real.cos φ * Real.sin θ := by
        rw [show ψ = φ + θ by dsimp [φ, ψ]; ring, Real.sin_add]
      dsimp [r, s]
      field_simp [hsinψ.ne']
      linarith
    · dsimp [ρ]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      dsimp [r, s]
      ring
  have hρ_fiber : ρ * (1 - ρ) ^ 3 = ((-(r * s ^ 3) : ℝ) : ℂ) := by
    rw [h1ρ, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I)) = -1 := by
      rw [← Complex.exp_add]
      have harg : (θ : ℂ) * Complex.I + (3 : ℕ) * (-(φ : ℂ) * Complex.I) =
          -((Real.pi : ℂ) * Complex.I) := by
        dsimp [φ]
        push_cast
        ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ((s : ℂ) ^ 3 * Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I)))
        = (r : ℂ) * (s : ℂ) ^ 3 * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((3 : ℕ) * (-(φ : ℂ) * Complex.I))) := by ring
      _ = (r : ℂ) * (s : ℂ) ^ 3 * (-1) := by rw [hexp]
      _ = ((-(r * s ^ 3) : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨_, hroot, _, _, _⟩ := matchingCubic_isRoot_modulus_formula hθ0 hθ2
  have hprod := congrArg (fun p : ℝ[X] ↦ (p.map Complex.ofRealHom).eval ρ)
    (forcedFactorPoly_mul_cofactorPoly hroot (rfl : matchingZ θ r = matchingZ θ r))
  have hfor_eval : ((forcedFactorPoly θ r).map Complex.ofRealHom).eval ρ = 0 := by
    rw [forcedFactorPoly_map_ofReal, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  rw [Polynomial.map_mul, eval_mul, hfor_eval, zero_mul, fiberPoly_map_ofReal,
    fiberPolyC_eval] at hprod
  have hz_inv : ((matchingZ θ r)⁻¹ : ℂ) = ρ * (1 - ρ) ^ 3 := by
    linear_combination hprod.symm
  rw [hρ_fiber, ← Complex.ofReal_inv] at hz_inv
  have hinv_real : (matchingZ θ r)⁻¹ = -(r * s ^ 3) := Complex.ofReal_inj.mp hz_inv
  have h2 := congrArg Inv.inv hinv_real
  rw [inv_inv, inv_neg] at h2
  exact h2

end ModulusFormulaZ

section Pentagon

/-- Trace parameter for the pentagon $\theta = \pi / 5$: $\kappa(\pi / 5) = (1 + \sqrt{5}) / 2$. -/
theorem pentagon_kappa : kappa (Real.pi / 5) = (1 + Real.sqrt 5) / 2 := by
  rw [kappa_def, Real.cos_pi_div_five]
  ring

/-- Modulus formula at $\theta = \pi / 5$ yields $r = 1$. -/
theorem pentagon_modulus_formula :
    Real.sin ((Real.pi + Real.pi / 5) / 3) /
      Real.sin ((Real.pi + 4 * (Real.pi / 5)) / 3) = 1 := by
  have h1 : (Real.pi + Real.pi / 5) / 3 = 2 * Real.pi / 5 := by ring
  have h2 : (Real.pi + 4 * (Real.pi / 5)) / 3 = 3 * Real.pi / 5 := by ring
  have hsub : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have hpos : Real.sin (2 * Real.pi / 5) ≠ 0 := by
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  rw [h1, h2, hsub, div_self hpos]

/-- Admissibility, exact matched parameter $z = -(2 + \sqrt{5})$, minimal quadratic
$z^2 + 4z - 1 = 0$, and irrationality of $z$ for the pentagon $\theta = \pi / 5$. -/
theorem pentagon_admissibleMember :
    let z : ℝ := -(2 + Real.sqrt 5)
    matchingZ (Real.pi / 5) 1 = z ∧
      z ^ 2 + 4 * z - 1 = 0 ∧
      Irrational z ∧
      AdmissibleMember (Real.pi / 5) 1 z := by
  dsimp only
  have hκ : kappa (Real.pi / 5) = (1 + Real.sqrt 5) / 2 := pentagon_kappa
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hκ_sq : kappa (Real.pi / 5) ^ 2 = kappa (Real.pi / 5) + 1 := by
    rw [hκ]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hroot : (matchingCubic (kappa (Real.pi / 5))).IsRoot 1 := by
    rw [IsRoot.def, matchingCubic_eval]
    linear_combination (kappa (Real.pi / 5) - 2) * hκ_sq
  have hP : cofactorProd (Real.pi / 5) 1 = 2 - Real.sqrt 5 := by
    rw [cofactorProd_def, hκ]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hz_eq : matchingZ (Real.pi / 5) 1 = -(2 + Real.sqrt 5) := by
    rw [matchingZ_def, hP]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination hsq5
  have hmin : (-(2 + Real.sqrt 5)) ^ 2 + 4 * (-(2 + Real.sqrt 5)) - 1 = 0 := by
    linear_combination hsq5
  have hirr5 : Irrational (Real.sqrt 5) :=
    (by decide : Nat.Prime 5).irrational_sqrt
  have hirr_z : Irrational (-(2 + Real.sqrt 5)) := by
    simpa [add_comm] using (hirr5.natCast_add 2).neg
  have hdisc : 0 < cofactorDisc (Real.pi / 5) 1 := by
    have hD : cofactorDisc (Real.pi / 5) 1 = (3 * Real.sqrt 5 - 1) / 2 := by
      rw [cofactorDisc_def, cofactorSum_def, hP, hκ]
      linear_combination (1 / 4 : ℝ) * hsq5
    rw [hD]
    have h1 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hzc : |-(2 + Real.sqrt 5)| < 256 / 27 := by
    have hlt : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hneg : -(2 + Real.sqrt 5) < 0 := by linarith [Real.sqrt_nonneg 5]
    rw [abs_of_neg hneg]
    linarith
  have hadm : AdmissibleMember (Real.pi / 5) 1 (-(2 + Real.sqrt 5)) :=
    (admissibleMember_iff _ _ _).mpr
      ⟨by positivity, by linarith [Real.pi_pos], zero_lt_one, hroot, hz_eq.symm, hdisc, hzc⟩
  exact ⟨hz_eq, hmin, hirr_z, hadm⟩

/-- Explicit quadratic cofactor $2x^2 - (5 - \sqrt{5})x + 2(2 - \sqrt{5})$ and quartic fiber
polynomial $x^4 - 3x^3 + 3x^2 - x + (2 - \sqrt{5})$ for the pentagon (`main.tex:509-511`). -/
theorem pentagon_factors :
    C 2 * cofactorPoly (Real.pi / 5) 1 =
      2 * X ^ 2 - C (5 - Real.sqrt 5) * X + C (2 * (2 - Real.sqrt 5)) ∧
      fiberPoly (-(2 + Real.sqrt 5)) =
        X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X + C (2 - Real.sqrt 5) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hS : 2 * cofactorSum (Real.pi / 5) 1 = 5 - Real.sqrt 5 := by
    rw [cofactorSum_def, pentagon_kappa]
    ring
  have hP : cofactorProd (Real.pi / 5) 1 = 2 - Real.sqrt 5 := by
    rw [cofactorProd_def, pentagon_kappa]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hzinv : (-(2 + Real.sqrt 5))⁻¹ = 2 - Real.sqrt 5 := by
    refine inv_eq_of_mul_eq_one_left ?_
    linear_combination hsq5
  constructor
  · rw [cofactorPoly_def, mul_add, mul_sub, ← mul_assoc, ← C_mul, hS, ← C_mul, hP]
    simp only [map_ofNat]
  · rw [fiberPoly_def, hzinv]

/-- Pentagon evaluation (`main.tex:494-512`): at $z = -(2 + \sqrt{5})$ ($\theta = \pi / 5$,
$r = 1$), $\frac{27z}{256} = -\frac{27(2 + \sqrt{5})}{256}$ and `hypergeom5F4 z` equals
$-\frac{3}{25}\pi^2 + \frac{1}{2}\ln^2 a + \frac{1}{2}\ln^2 |b| - \frac{1}{3}\ln a \ln |b|$. -/
theorem pentagon_evaluation :
    let z : ℝ := -(2 + Real.sqrt 5)
    let a : ℝ := cofactorRootLarge (Real.pi / 5) 1
    let b : ℝ := cofactorRootSmall (Real.pi / 5) 1
    27 * z / 256 = -(27 * (2 + Real.sqrt 5)) / 256 ∧
      b < 0 ∧ 0 < a ∧ a * |b| = -z⁻¹ ∧
      hypergeom5F4 z = -(3 / 25 : ℝ) * Real.pi ^ 2 +
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 -
        (1 / 3 : ℝ) * Real.log a * Real.log |b| ∧
      quarticIntegral z = hypergeom5F4 z := by
  dsimp only
  have hadm := pentagon_admissibleMember.2.2.2
  have hθ : (1 : ℝ) * Real.pi / (5 : ℕ) = Real.pi / 5 := by norm_num
  have hadm' : AdmissibleMember ((1 : ℕ) * Real.pi / (5 : ℕ)) 1 (-(2 + Real.sqrt 5)) := by
    simpa [hθ] using hadm
  have heval := main_evaluation hadm'
  have hsigns := admissibleMember_signs hadm
  dsimp only at heval hsigns
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at heval
  have heval_rhs := heval.2.2.2.2.2.2.1
  have hvieta : cofactorRootLarge (Real.pi / 5) 1 * |cofactorRootSmall (Real.pi / 5) 1| =
      -(-(2 + Real.sqrt 5))⁻¹ := by
    linarith [hsigns.2.2.2.2.2]
  have hpi_coeff : -(1 / 3 : ℝ) * (1 - 2 * 1 / 5) ^ 2 = -(3 / 25 : ℝ) := by norm_num
  refine ⟨by ring, hsigns.2.1, by linarith [hsigns.2.2.1], hvieta, ?_, heval.2.2.2.2.2.2.2⟩
  rw [heval_rhs, Real.log_one]
  linear_combination (Real.pi ^ 2) * hpi_coeff

end Pentagon

section Octagon

/-- Trace parameter for the octagon $\theta = \pi / 4$: $\kappa(\pi / 4) = \sqrt{2}$. -/
theorem octagon_kappa : kappa (Real.pi / 4) = Real.sqrt 2 := by
  rw [kappa_def, Real.cos_pi_div_four]
  ring

/-- At $\theta = \pi / 4$, the leading cubic coefficient $\kappa^3 - 2\kappa$ vanishes and the
matching cubic degenerates to $-(3x^2 - 3\sqrt{2}\,x + 1)$ (`main.tex:515-516`). -/
theorem octagon_matchingCubic_eq :
    matchingCubic (kappa (Real.pi / 4)) = -(3 * X ^ 2 - C (3 * Real.sqrt 2) * X + 1) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlead : kappa (Real.pi / 4) ^ 3 - 2 * kappa (Real.pi / 4) = 0 := by
    rw [octagon_kappa]
    linear_combination Real.sqrt 2 * hsq2
  have hquad : 3 * (1 - kappa (Real.pi / 4) ^ 2) = -3 := by
    rw [octagon_kappa]
    linear_combination -3 * hsq2
  rw [matchingCubic_def, hlead, hquad, octagon_kappa]
  simp only [map_zero, zero_mul, zero_add, map_neg, map_ofNat]
  ring

/-- Equality $\frac{\sqrt{2}}{2} + \frac{\sqrt{6}}{6} = \sqrt{\frac{2}{3} + \frac{\sqrt{3}}{3}}$
and verification of the closed-form modulus at $\theta = \pi / 4$ (`main.tex:519`). -/
theorem octagon_modulus_eq :
    Real.sqrt 2 / 2 + Real.sqrt 6 / 6 = Real.sqrt (2 / 3 + Real.sqrt 3 / 3) ∧
      Real.sin ((Real.pi + Real.pi / 4) / 3) /
        Real.sin ((Real.pi + 4 * (Real.pi / 4)) / 3) =
          Real.sqrt 2 / 2 + Real.sqrt 6 / 6 := by
  have hsqrt12 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq : (Real.sqrt 2 / 2 + Real.sqrt 6 / 6) ^ 2 = 2 / 3 + Real.sqrt 3 / 3 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq2 + (1 / 36 : ℝ) * hsq6 + (1 / 6 : ℝ) * hsqrt12
  have hr_eq : Real.sqrt 2 / 2 + Real.sqrt 6 / 6 = Real.sqrt (2 / 3 + Real.sqrt 3 / 3) := by
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hsin_num : Real.sin ((Real.pi + Real.pi / 4) / 3) = (Real.sqrt 6 + Real.sqrt 2) / 4 := by
    rw [show (Real.pi + Real.pi / 4) / 3 = Real.pi / 4 + Real.pi / 6 by ring, Real.sin_add,
      Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]
    have hsqrt6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 3 = 6 by norm_num]
    linear_combination (1 / 4 : ℝ) * hsqrt6
  have hsin_den : Real.sin ((Real.pi + 4 * (Real.pi / 4)) / 3) = Real.sqrt 3 / 2 := by
    rw [show (Real.pi + 4 * (Real.pi / 4)) / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsqrt63 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 3 = 6 by norm_num]
  have hsqrt18 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hdiv : ((Real.sqrt 6 + Real.sqrt 2) / 4) / (Real.sqrt 3 / 2) =
      Real.sqrt 2 / 2 + Real.sqrt 6 / 6 := by
    rw [div_eq_iff (by positivity)]
    linear_combination -(1 / 4 : ℝ) * hsqrt63 - (1 / 12 : ℝ) * hsqrt18
  rw [hsin_num, hsin_den]
  exact ⟨hr_eq, hdiv⟩

private lemma octagon_sqrt_identities :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 3 ^ 2 = 3 ∧ Real.sqrt 6 ^ 2 = 6 ∧
      Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 ∧
      (Real.sqrt 2 / 2 + Real.sqrt 6 / 6) ^ 2 = 2 / 3 + Real.sqrt 3 / 3 ∧
      Real.sqrt 2 * (Real.sqrt 2 / 2 + Real.sqrt 6 / 6) = 1 + Real.sqrt 3 / 3 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt12 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hr2 : (Real.sqrt 2 / 2 + Real.sqrt 6 / 6) ^ 2 = 2 / 3 + Real.sqrt 3 / 3 := by
    linear_combination (1 / 4 : ℝ) * hsq2 + (1 / 36 : ℝ) * hsq6 + (1 / 6 : ℝ) * hsqrt12
  have hκr : Real.sqrt 2 * (Real.sqrt 2 / 2 + Real.sqrt 6 / 6) = 1 + Real.sqrt 3 / 3 := by
    linear_combination (1 / 2 : ℝ) * hsq2 + (1 / 6 : ℝ) * hsqrt12
  exact ⟨hsq2, hsq3, hsq6, hsqrt12, hr2, hκr⟩

/-- The smaller positive root $r_- = \frac{\sqrt{2}}{2} - \frac{\sqrt{6}}{6}$ of the octagon
matching quadratic gives $S^2 - 4P = (5 - 4\sqrt{3}) / 3 < 0$ and is therefore inadmissible
(`main.tex:521`). -/
theorem octagon_inadmissible_small_root :
    let r_minus : ℝ := Real.sqrt 2 / 2 - Real.sqrt 6 / 6
    0 < r_minus ∧
      (matchingCubic (kappa (Real.pi / 4))).IsRoot r_minus ∧
      cofactorDisc (Real.pi / 4) r_minus = (5 - 4 * Real.sqrt 3) / 3 ∧
      cofactorDisc (Real.pi / 4) r_minus < 0 ∧
      ¬ AdmissibleMember (Real.pi / 4) r_minus (matchingZ (Real.pi / 4) r_minus) := by
  dsimp only
  set r_minus : ℝ := Real.sqrt 2 / 2 - Real.sqrt 6 / 6
  have hpos : 0 < r_minus := by
    have hlt : Real.sqrt 6 < 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [r_minus]
    linarith
  obtain ⟨hsq2, hsq3, hsq6, hsqrt12, -, -⟩ := octagon_sqrt_identities
  have hr_sq : r_minus ^ 2 = 2 / 3 - Real.sqrt 3 / 3 := by
    dsimp [r_minus]
    linear_combination (1 / 4 : ℝ) * hsq2 + (1 / 36 : ℝ) * hsq6 - (1 / 6 : ℝ) * hsqrt12
  have hκr : Real.sqrt 2 * r_minus = 1 - Real.sqrt 3 / 3 := by
    dsimp [r_minus]
    linear_combination (1 / 2 : ℝ) * hsq2 - (1 / 6 : ℝ) * hsqrt12
  have hroot : (matchingCubic (kappa (Real.pi / 4))).IsRoot r_minus := by
    rw [IsRoot.def, octagon_matchingCubic_eq]
    simp only [eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      eval_one]
    linear_combination -3 * hr_sq + 3 * hκr
  have hdisc : cofactorDisc (Real.pi / 4) r_minus = (5 - 4 * Real.sqrt 3) / 3 := by
    rw [cofactorDisc_def, cofactorSum_def, cofactorProd_def, octagon_kappa,
      mul_assoc 3 (Real.sqrt 2) r_minus, hκr, hsq2, hr_sq]
    linear_combination (1 / 9 : ℝ) * hsq3
  have hdisc_neg : cofactorDisc (Real.pi / 4) r_minus < 0 := by
    rw [hdisc]
    have hlt : 5 < 4 * Real.sqrt 3 := by
      have h5 : (5 : ℝ) < Real.sqrt 48 := Real.lt_sqrt_of_sq_lt (by norm_num : (5 : ℝ) ^ 2 < 48)
      have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
        rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have hnot : ¬ AdmissibleMember (Real.pi / 4) r_minus (matchingZ (Real.pi / 4) r_minus) := by
    intro hadm
    rw [admissibleMember_iff] at hadm
    linarith [hadm.2.2.2.2.2.1]
  exact ⟨hpos, hroot, hdisc, hdisc_neg, hnot⟩

/-- Admissibility, exact matched parameter $z = \frac{9}{4}(1 - \sqrt{3})$, minimal quadratic
$8z^2 - 36z - 81 = 0$, and irrationality of $z$ for the octagon $\theta = \pi / 4$
(`main.tex:517-527`). -/
theorem octagon_admissibleMember :
    let r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
    let z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
    matchingZ (Real.pi / 4) r = z ∧
      8 * z ^ 2 - 36 * z - 81 = 0 ∧
      Irrational z ∧
      AdmissibleMember (Real.pi / 4) r z := by
  dsimp only
  set r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
  set z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
  obtain ⟨hsq2, hsq3, -, -, hr2, hκr⟩ := octagon_sqrt_identities
  have hroot : (matchingCubic (kappa (Real.pi / 4))).IsRoot r := by
    rw [IsRoot.def, octagon_matchingCubic_eq]
    simp only [eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
      eval_one]
    linear_combination -3 * hr2 + 3 * hκr
  have hP : cofactorProd (Real.pi / 4) r = 2 * (1 - Real.sqrt 3) / 3 := by
    rw [cofactorProd_def, octagon_kappa, mul_assoc 3 (Real.sqrt 2) r, hκr, hsq2, hr2]
    ring
  have hPr2 : cofactorProd (Real.pi / 4) r * r ^ 2 = -(2 / 9 : ℝ) * (1 + Real.sqrt 3) := by
    rw [hP, hr2]
    linear_combination -(2 / 9 : ℝ) * hsq3
  have hz_eq : matchingZ (Real.pi / 4) r = z := by
    rw [matchingZ_def, hPr2]
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [z]
    linear_combination (1 / 2 : ℝ) * hsq3
  have hmin : 8 * z ^ 2 - 36 * z - 81 = 0 := by
    dsimp [z]
    linear_combination (81 / 2 : ℝ) * hsq3
  have hirr3 : Irrational (Real.sqrt 3) := (by decide : Nat.Prime 3).irrational_sqrt
  have hirr_sub : Irrational (1 - Real.sqrt 3) := by
    simpa using hirr3.natCast_sub 1
  have hirr_z : Irrational z := by
    simpa [z] using hirr_sub.ratCast_mul (q := (9 / 4 : ℚ)) (by norm_num)
  have hdisc : 0 < cofactorDisc (Real.pi / 4) r := by
    have hD : cofactorDisc (Real.pi / 4) r = (5 + 4 * Real.sqrt 3) / 3 := by
      rw [cofactorDisc_def, cofactorSum_def, hP, octagon_kappa, hκr]
      linear_combination (1 / 9 : ℝ) * hsq3
    rw [hD]
    positivity
  have hzc : |z| < 256 / 27 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hz_neg : z < 0 := by dsimp [z]; linarith
    rw [abs_of_neg hz_neg]
    dsimp [z]
    linarith
  have hadm : AdmissibleMember (Real.pi / 4) r z :=
    (admissibleMember_iff _ _ _).mpr
      ⟨by positivity, by linarith [Real.pi_pos], by positivity, hroot, hz_eq.symm, hdisc, hzc⟩
  exact ⟨hz_eq, hmin, hirr_z, hadm⟩

/-- Explicit quadratic cofactor $3x^2 - (6 - \sqrt{3})x + 2(1 - \sqrt{3})$ and quartic fiber
polynomial $x^4 - 3x^3 + 3x^2 - x - \frac{2}{9}(1 + \sqrt{3})$ for the octagon
(`main.tex:540-543`). -/
theorem octagon_factors :
    let r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
    let z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
    C 3 * cofactorPoly (Real.pi / 4) r =
      3 * X ^ 2 - C (6 - Real.sqrt 3) * X + C (2 * (1 - Real.sqrt 3)) ∧
      fiberPoly z =
        X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - X - C ((2 / 9 : ℝ) * (1 + Real.sqrt 3)) := by
  dsimp only
  set r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
  set z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
  obtain ⟨hsq2, hsq3, -, -, hr2, hκr⟩ := octagon_sqrt_identities
  have hS : 3 * cofactorSum (Real.pi / 4) r = 6 - Real.sqrt 3 := by
    rw [cofactorSum_def, octagon_kappa, hκr]
    ring
  have hP : 3 * cofactorProd (Real.pi / 4) r = 2 * (1 - Real.sqrt 3) := by
    rw [cofactorProd_def, octagon_kappa, mul_assoc 3 (Real.sqrt 2) r, hκr, hsq2, hr2]
    ring
  have hzinv : z⁻¹ = -((2 / 9 : ℝ) * (1 + Real.sqrt 3)) := by
    refine inv_eq_of_mul_eq_one_left ?_
    dsimp [z]
    linear_combination (1 / 2 : ℝ) * hsq3
  constructor
  · rw [cofactorPoly_def, mul_add, mul_sub, ← mul_assoc, ← C_mul, hS, ← C_mul, hP]
    simp only [map_ofNat]
  · rw [fiberPoly_def, hzinv, map_neg, ← sub_eq_add_neg]

/-- Octagon six-term evaluation (`main.tex:523-536`): at $r = \frac{\sqrt{2}}{2} +
\frac{\sqrt{6}}{6}$ and $z = \frac{9}{4}(1 - \sqrt{3})$, $\frac{27z}{256} =
\frac{243(1 - \sqrt{3})}{1024}$ and `hypergeom5F4 z` equals the six-term quadratic form plus
$-\pi^2 / 12$. -/
theorem octagon_evaluation :
    let r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
    let z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
    let a : ℝ := cofactorRootLarge (Real.pi / 4) r
    let b : ℝ := cofactorRootSmall (Real.pi / 4) r
    27 * z / 256 = 243 * (1 - Real.sqrt 3) / 1024 ∧
      b < 0 ∧ 0 < a ∧ a * |b| * r ^ 2 = -z⁻¹ ∧
      hypergeom5F4 z = -(1 / 12 : ℝ) * Real.pi ^ 2 +
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 +
        (2 / 3 : ℝ) * Real.log r ^ 2 - (1 / 3 : ℝ) * Real.log a * Real.log |b| -
        (2 / 3 : ℝ) * Real.log r * (Real.log a + Real.log |b|) ∧
      quarticIntegral z = hypergeom5F4 z := by
  dsimp only
  set r : ℝ := Real.sqrt 2 / 2 + Real.sqrt 6 / 6
  set z : ℝ := (9 / 4 : ℝ) * (1 - Real.sqrt 3)
  have hadm := octagon_admissibleMember.2.2.2
  have hθ : ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
  have hadm' : AdmissibleMember ((1 : ℕ) * Real.pi / (4 : ℕ)) r z := by rwa [hθ]
  have heval := main_evaluation hadm'
  have hsigns := admissibleMember_signs hadm
  dsimp only at heval hsigns
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at heval
  have heval_rhs := heval.2.2.2.2.2.2.1
  have hpi_coeff : -(1 / 3 : ℝ) * (1 - 2 * 1 / 4) ^ 2 = -(1 / 12 : ℝ) := by norm_num
  refine ⟨by dsimp [z]; ring, hsigns.2.1, by linarith [hsigns.2.2.1],
    hsigns.2.2.2.2.2, ?_, heval.2.2.2.2.2.2.2⟩
  rw [heval_rhs]
  linear_combination (Real.pi ^ 2) * hpi_coeff

end Octagon

section Heptagon

/-- Minimal cubic and bounds for $\kappa = 2 \cos(2\pi / 7)$: $\kappa^3 + \kappa^2 - 2\kappa - 1
= 0$ and $1 < \kappa < \sqrt{3}$. -/
theorem heptagon_kappa_cubic :
    let κ := kappa (2 * Real.pi / 7)
    κ ^ 3 + κ ^ 2 - 2 * κ - 1 = 0 ∧ 1 < κ ∧ κ < Real.sqrt 3 := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / 7
  set κ : ℝ := kappa θ
  have hcos_bnd1 : Real.cos (Real.pi / 3) < Real.cos θ :=
    Real.strictAntiOn_cos ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by dsimp [θ]; linarith [Real.pi_pos])
  have hcos_bnd2 : Real.cos θ < Real.cos (Real.pi / 6) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos]⟩
      (by dsimp [θ]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hcos_bnd1
  rw [Real.cos_pi_div_six] at hcos_bnd2
  have hκ_lo : 1 < κ := by dsimp [κ]; rw [kappa_def]; linarith
  have hκ_hi : κ < Real.sqrt 3 := by dsimp [κ]; rw [kappa_def]; linarith
  have hcos_eq : Real.cos (4 * θ) = Real.cos (3 * θ) := by
    rw [show 4 * θ = 2 * Real.pi - 3 * θ by dsimp [θ]; ring, Real.cos_two_pi_sub]
  have hcos4 : Real.cos (4 * θ) = (κ ^ 4 - 4 * κ ^ 2 + 2) / 2 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    have hc : Real.cos θ = κ / 2 := by dsimp [κ]; rw [kappa_def]; ring
    rw [hc]
    ring
  have hcos3 : Real.cos (3 * θ) = (κ ^ 3 - 3 * κ) / 2 := by
    rw [Real.cos_three_mul]
    have hc : Real.cos θ = κ / 2 := by dsimp [κ]; rw [kappa_def]; ring
    rw [hc]
    ring
  have hfac : (κ - 2) * (κ ^ 3 + κ ^ 2 - 2 * κ - 1) = 0 := by
    linear_combination 2 * (hcos4.symm.trans (hcos_eq.trans hcos3))
  have hlt2 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hne : κ - 2 ≠ 0 := by linarith
  exact ⟨(mul_eq_zero.mp hfac).resolve_left hne, hκ_lo, hκ_hi⟩

/-- At $\theta = 2\pi / 7$, the closed-form modulus equals $\kappa(2\pi / 7) = 2\cos(2\pi / 7)$. -/
theorem heptagon_modulus_eq_kappa :
    Real.sin ((Real.pi + 2 * Real.pi / 7) / 3) /
      Real.sin ((Real.pi + 4 * (2 * Real.pi / 7)) / 3) = kappa (2 * Real.pi / 7) := by
  have hnum : Real.sin ((Real.pi + 2 * Real.pi / 7) / 3) =
      2 * Real.sin (2 * Real.pi / 7) * Real.cos (2 * Real.pi / 7) := by
    rw [show (Real.pi + 2 * Real.pi / 7) / 3 = Real.pi - 2 * (2 * Real.pi / 7) by ring,
      Real.sin_pi_sub, Real.sin_two_mul]
  have hden : Real.sin ((Real.pi + 4 * (2 * Real.pi / 7)) / 3) = Real.sin (2 * Real.pi / 7) := by
    rw [show (Real.pi + 4 * (2 * Real.pi / 7)) / 3 = Real.pi - 2 * Real.pi / 7 by ring,
      Real.sin_pi_sub]
  have hsin_pos : Real.sin (2 * Real.pi / 7) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  rw [hnum, hden, kappa_def]
  field_simp [hsin_pos]

/-- Admissibility and exact relation $z = -1 / r$ for the heptagon $\theta = 2\pi / 7$ with
$r = \kappa(2\pi / 7)$ (Table `tab:main`). -/
theorem heptagon_admissibleMember :
    let θ := 2 * Real.pi / 7
    let r := kappa θ
    let z := -r⁻¹
    matchingZ θ r = z ∧
      cofactorDisc θ r = (3 * r ^ 2 - 1) * (3 - r ^ 2) ∧
      AdmissibleMember θ r z := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / 7
  set r : ℝ := kappa θ
  obtain ⟨hmin, hr_lo, hr_hi⟩ := heptagon_kappa_cubic
  have hroot : (matchingCubic r).IsRoot r := by
    rw [IsRoot.def, matchingCubic_eval]
    linear_combination (r ^ 3 - r ^ 2 - 2 * r + 1) * hmin
  have hPr : cofactorProd θ r * r = -1 := by
    rw [cofactorProd_def]
    change (3 - r ^ 2 - 3 * r * r + r ^ 2 * r ^ 2) * r = -1
    linear_combination (r ^ 2 - r - 1) * hmin
  have hz_eq : matchingZ θ r = -r⁻¹ := by
    rw [matchingZ_def]
    refine inv_eq_of_mul_eq_one_right ?_
    have hmul : cofactorProd θ r * r ^ 2 * (-r⁻¹) = -(cofactorProd θ r * r) * (r * r⁻¹) := by
      ring
    rw [hmul, hPr, mul_inv_cancel₀ (by linarith)]
    ring
  have hdisc_eq : cofactorDisc θ r = (3 * r ^ 2 - 1) * (3 - r ^ 2) := by
    rw [cofactorDisc_def, cofactorSum_def, cofactorProd_def]
    change (3 - r * r) ^ 2 - 4 * (3 - r ^ 2 - 3 * r * r + r ^ 2 * r ^ 2) =
      (3 * r ^ 2 - 1) * (3 - r ^ 2)
    ring
  have hr2_lo : 1 < r ^ 2 := by nlinarith
  have hr2_hi : r ^ 2 < 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdisc_pos : 0 < cofactorDisc θ r := by
    rw [hdisc_eq]
    exact mul_pos (by linarith) (by linarith)
  have hzc : |-r⁻¹| < 256 / 27 := by
    have hinv_pos : 0 < r⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_lo
    rw [abs_neg, abs_of_pos hinv_pos]
    linarith
  have hadm : AdmissibleMember θ r (-r⁻¹) :=
    (admissibleMember_iff _ _ _).mpr
      ⟨by positivity, by dsimp [θ]; linarith [Real.pi_pos], by linarith, hroot, hz_eq.symm,
        hdisc_pos, hzc⟩
  exact ⟨hz_eq, hdisc_eq, hadm⟩

/-- Heptagon evaluation (`main.tex:473-490`): at $\theta = 2\pi / 7$, $r = \kappa(2\pi / 7)$,
and $z = -r^{-1}$, one has $a|b|r = 1$, $c = -3 / 49$, the three-generator form from
Theorem `thm:main`, and the collapsed two-generator form in $\ln a$ and $\ln r$. -/
theorem heptagon_evaluation :
    let θ := 2 * Real.pi / 7
    let r := kappa θ
    let z := -r⁻¹
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    b < 0 ∧ 0 < a ∧ a * |b| * r = 1 ∧ Real.log |b| = -(Real.log a + Real.log r) ∧
      hypergeom5F4 z = -(3 / 49 : ℝ) * Real.pi ^ 2 +
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 +
        (2 / 3 : ℝ) * Real.log r ^ 2 - (1 / 3 : ℝ) * Real.log a * Real.log |b| -
        (2 / 3 : ℝ) * Real.log r * (Real.log a + Real.log |b|) ∧
      hypergeom5F4 z = -(3 / 49 : ℝ) * Real.pi ^ 2 +
        (4 / 3 : ℝ) * Real.log a ^ 2 + (4 / 3 : ℝ) * Real.log a * Real.log r +
        (11 / 6 : ℝ) * Real.log r ^ 2 ∧
      quarticIntegral z = hypergeom5F4 z := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / 7
  set r : ℝ := kappa θ
  set z : ℝ := -r⁻¹
  have hadm := heptagon_admissibleMember.2.2
  have hθ : ((2 : ℕ) : ℝ) * Real.pi / ((7 : ℕ) : ℝ) = θ := by simp [θ]
  have hadm' : AdmissibleMember ((2 : ℕ) * Real.pi / (7 : ℕ)) r z := by rwa [hθ]
  have heval := main_evaluation hadm'
  have hsigns := admissibleMember_signs hadm
  dsimp only at heval hsigns
  simp only [Nat.cast_ofNat] at heval
  have hr_pos : 0 < r := (admissibleMember_iff _ _ _).mp hadm |>.2.2.1
  have habr : cofactorRootLarge θ r * |cofactorRootSmall θ r| * r = 1 := by
    have hv := hsigns.2.2.2.2.2
    have hinv : -z⁻¹ = r := by dsimp [z]; rw [inv_neg, inv_inv, neg_neg]
    rw [hinv] at hv
    have hmul : (cofactorRootLarge θ r * |cofactorRootSmall θ r| * r) * r = 1 * r := by
      linarith
    exact mul_right_cancel₀ hr_pos.ne' hmul
  have ha_pos : 0 < cofactorRootLarge θ r := by linarith [hsigns.2.2.1]
  have hb_pos : 0 < |cofactorRootSmall θ r| := abs_pos.mpr hsigns.2.1.ne
  have hlog_b : Real.log |cofactorRootSmall θ r| =
      -(Real.log (cofactorRootLarge θ r) + Real.log r) := by
    have h1 : |cofactorRootSmall θ r| = (cofactorRootLarge θ r * r)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      linarith
    rw [h1, Real.log_inv, Real.log_mul ha_pos.ne' hr_pos.ne']
  have heval_rhs : hypergeom5F4 z = -(3 / 49 : ℝ) * Real.pi ^ 2 +
      (1 / 2 : ℝ) * Real.log (cofactorRootLarge θ r) ^ 2 +
      (1 / 2 : ℝ) * Real.log |cofactorRootSmall θ r| ^ 2 +
      (2 / 3 : ℝ) * Real.log r ^ 2 -
      (1 / 3 : ℝ) * Real.log (cofactorRootLarge θ r) * Real.log |cofactorRootSmall θ r| -
      (2 / 3 : ℝ) * Real.log r *
        (Real.log (cofactorRootLarge θ r) + Real.log |cofactorRootSmall θ r|) := by
    have hpi : -(1 / 3 : ℝ) * (1 - 2 * 2 / 7) ^ 2 = -(3 / 49 : ℝ) := by norm_num
    rw [heval.2.2.2.2.2.2.1]
    linear_combination (Real.pi ^ 2) * hpi
  have htwo_gen : hypergeom5F4 z = -(3 / 49 : ℝ) * Real.pi ^ 2 +
      (4 / 3 : ℝ) * Real.log (cofactorRootLarge θ r) ^ 2 +
      (4 / 3 : ℝ) * Real.log (cofactorRootLarge θ r) * Real.log r +
      (11 / 6 : ℝ) * Real.log r ^ 2 := by
    rw [heval_rhs, hlog_b]
    ring
  exact ⟨hsigns.2.1, ha_pos, habr, hlog_b, heval_rhs, htwo_gen, heval.2.2.2.2.2.2.2⟩

end Heptagon

section Nonagon

/-- Admissibility of the nonagon member at $\theta = 2\pi / 9$ (`main.tex:473-490`): using the
sine-ratio bounds $\sin(11\pi / 27) > \sqrt{3} / 2$, $\sin(2\pi / 9) > 1 / 2$, and
$0 < \sin(17\pi / 27) \le 1$, one obtains $r s^3 > \sqrt{3} / 16 > 27 / 256$, hence
$|z| < 256 / 27$. -/
theorem nonagon_admissibleMember :
    let θ := 2 * Real.pi / 9
    let r := Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3)
    AdmissibleMember θ r (matchingZ θ r) := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / 9
  set φ : ℝ := (Real.pi + θ) / 3
  set ψ : ℝ := (Real.pi + 4 * θ) / 3
  set r : ℝ := Real.sin φ / Real.sin ψ
  set s : ℝ := Real.sin θ / Real.sin ψ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hz_eq := matchingZ_modulus_formula hθ0 hθ2
  dsimp only at hz_eq
  have hsinψ_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [ψ, θ]; linarith [Real.pi_pos])
      (by dsimp [ψ, θ]; linarith [Real.pi_pos])
  have hsinψ_le : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
  have hsinφ_gt : Real.sqrt 3 / 2 < Real.sin φ := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by dsimp [φ, θ]; linarith [Real.pi_pos], by dsimp [φ, θ]; linarith [Real.pi_pos]⟩
      (by dsimp [φ, θ]; linarith [Real.pi_pos])
  have hsinθ_gt : 1 / 2 < Real.sin θ := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
      (by dsimp [θ]; linarith [Real.pi_pos])
  have hr_gt : Real.sqrt 3 / 2 < r := by
    dsimp [r]
    rw [lt_div_iff₀ hsinψ_pos]
    nlinarith [Real.sqrt_nonneg 3]
  have hs_gt : 1 / 2 < s := by
    dsimp [s]
    rw [lt_div_iff₀ hsinψ_pos]
    linarith
  have hr_pos : 0 < r := by linarith [hr_gt, Real.sqrt_nonneg 3]
  have hs_pos : 0 < s := by linarith [hs_gt]
  have hrs_gt : Real.sqrt 3 / 16 < r * s ^ 3 := by
    have hs3 : (1 / 2 : ℝ) ^ 3 < s ^ 3 := pow_lt_pow_left₀ hs_gt (by norm_num) (by norm_num)
    have hmul : (Real.sqrt 3 / 2) * (1 / 2 : ℝ) ^ 3 < r * s ^ 3 :=
      mul_lt_mul hr_gt hs3.le (by positivity) hr_pos.le
    linarith
  have hcrit_lt : (27 / 256 : ℝ) < Real.sqrt 3 / 16 := by
    have hsqrt : 27 / 16 < Real.sqrt 3 :=
      Real.lt_sqrt_of_sq_lt (by norm_num : ((27 / 16 : ℝ) ^ 2) < 3)
    linarith
  have hrs_crit : (27 / 256 : ℝ) < r * s ^ 3 := hcrit_lt.trans hrs_gt
  have hrs_pos : 0 < r * s ^ 3 := by positivity
  have hzc : |matchingZ θ r| < 256 / 27 := by
    rw [hz_eq, abs_neg, abs_of_pos (inv_pos.mpr hrs_pos)]
    calc
      (r * s ^ 3)⁻¹ < (27 / 256 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hrs_crit
      _ = 256 / 27 := by norm_num
  exact admissibleMember_of_angle_lt hθ0 hθ2 hzc

/-- Nonagon evaluation (`main.tex:473-490`): at $\theta = 2\pi / 9$ with $r$ given by
Lemma `lem:modulus`, `hypergeom5F4 z` and `quarticIntegral z` equal
$-\frac{25}{243}\pi^2 + Q(\ln a, \ln|b|, \ln r)$. -/
theorem nonagon_evaluation :
    let θ := 2 * Real.pi / 9
    let r := Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3)
    let z := matchingZ θ r
    let a := cofactorRootLarge θ r
    let b := cofactorRootSmall θ r
    z < 0 ∧ b < 0 ∧ 0 < a ∧ a * |b| * r ^ 2 = -z⁻¹ ∧
      hypergeom5F4 z = -(25 / 243 : ℝ) * Real.pi ^ 2 +
        (1 / 2 : ℝ) * Real.log a ^ 2 + (1 / 2 : ℝ) * Real.log |b| ^ 2 +
        (2 / 3 : ℝ) * Real.log r ^ 2 - (1 / 3 : ℝ) * Real.log a * Real.log |b| -
        (2 / 3 : ℝ) * Real.log r * (Real.log a + Real.log |b|) ∧
      quarticIntegral z = hypergeom5F4 z := by
  dsimp only
  set θ : ℝ := 2 * Real.pi / 9
  set r : ℝ := Real.sin ((Real.pi + θ) / 3) / Real.sin ((Real.pi + 4 * θ) / 3)
  set z : ℝ := matchingZ θ r
  have hadm : AdmissibleMember θ r z := nonagon_admissibleMember
  have hθ : ((2 : ℕ) : ℝ) * Real.pi / ((9 : ℕ) : ℝ) = θ := by simp [θ]
  have hadm' : AdmissibleMember ((2 : ℕ) * Real.pi / (9 : ℕ)) r z := by rwa [hθ]
  have heval := main_evaluation hadm'
  have hsigns := admissibleMember_signs hadm
  dsimp only at heval hsigns
  simp only [Nat.cast_ofNat] at heval
  have hpi : -(1 / 3 : ℝ) * (1 - 2 * 2 / 9) ^ 2 = -(25 / 243 : ℝ) := by norm_num
  refine ⟨hsigns.1, hsigns.2.1, by linarith [hsigns.2.2.1], hsigns.2.2.2.2.2, ?_,
    heval.2.2.2.2.2.2.2⟩
  rw [heval.2.2.2.2.2.2.1]
  linear_combination (Real.pi ^ 2) * hpi

end Nonagon

end Papers.arxiv_2608_19276
