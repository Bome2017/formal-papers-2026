module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_01404/README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.Polynomial.EulerRayleigh
public import Papers.arxiv_2608_01404.AngularPrufer

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Quadratic Transformation, Contiguous Shifts, and Spherical Extremum Reduction

Develops the algebraic and extremal infrastructure for the spherical distance-graph consequence of
the Szegő extremum inequality:

1. **Normalized quadratic transformation**: identifies
   `(normalizedJacobiPoly γ (-1 / 2) n).comp (C 2 * X ^ 2 - 1) = normalizedJacobiPoly γ γ (2 * n)`,
   locates the middle ultraspherical extremum `jacobiExtremum γ γ (2 * n) n = 0`, and proves
   `jacobiExtremum γ (-1 / 2) n k = 2 * (jacobiExtremum γ γ (2 * n) k) ^ 2 - 1`.
2. **Spherical Legendre bridge**: identifies `MvPolynomial.sphericalLegendrePoly d k` for `3 ≤ d`
   with `normalizedJacobiPoly (((d : ℝ) - 3) / 2) (((d : ℝ) - 3) / 2) k`.
3. **Contiguous normalized Jacobi identities**: expresses `normalizedJacobiPoly γ (γ - 1) m`,
   `normalizedJacobiPoly γ γ m - normalizedJacobiPoly γ γ (m - 1)`, and
   `(1 + X) * (normalizedJacobiPoly γ γ m).derivative - C m * normalizedJacobiPoly γ γ m` in terms
   of normalized ultraspherical and `(γ + 1, γ)` Jacobi polynomials.
4. **Euler–Rayleigh bound on largest Jacobi zeros**: proves
   `1 - jacobiLargestZero α β n ≤ 2 * (α + 1) * (α + 2) / n ^ 2` for `-1 < α, β` with
   `0 ≤ α + β + 1` and `1 ≤ n`, whence `jacobiLargestZero α β n → 1` as `n → ∞`.
5. **De Oliveira Filho crossing and quasiconvexity lemmas**: proves strict root interlacing of
   consecutive Jacobi polynomials, locates `z(γ, m) := jacobiExtremum γ (γ - 1) m 1` strictly
   between consecutive roots of `jacobiPoly ℝ γ γ m` with `z(γ, m) < z(γ, m + 1)`, establishes the
   common negative value `-|(normalizedJacobiPoly γ (γ - 1) m).eval (z(γ, m))|` and the ODE
   quasiconvexity bound on `[z(γ, m), z(γ, m + 1)]`, compares `z(γ, m)` with
   `jacobiExtremum γ γ m 1`, and covers `[-1 / (2 * γ + 3), 1)` by `[z(γ, m), z(γ, m + 1)]`.

## Main declarations

* Normalized quadratic transformation:
  `Polynomial.normalizedJacobiPoly_comp_two_mul_sq_sub_one`,
  `Polynomial.eval_normalizedJacobiPoly_two_mul_sq_sub_one`,
  `Polynomial.jacobiExtremum_ultraspherical_even_mid`,
  `Polynomial.jacobiExtremum_ultraspherical_even_pos`,
  `Polynomial.jacobiExtremum_ultraspherical_even_nonneg`,
  `Polynomial.jacobiExtremum_neg_half_eq`,
  `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq`.
* Spherical Legendre bridge:
  `Polynomial.sphericalLegendrePoly_eq_normalizedJacobiPoly`,
  `Polynomial.eval_sphericalLegendrePoly_eq_normalizedJacobiPoly`.
* Contiguous normalized Jacobi identities:
  `Polynomial.normalizedJacobiPoly_ultraspherical_one`,
  `Polynomial.normalizedJacobiPoly_param_shift_beta`,
  `Polynomial.normalizedJacobiPoly_ultraspherical_sub_pred`,
  `Polynomial.one_add_X_mul_derivative_normalizedJacobiPoly_ultraspherical`.
* Euler–Rayleigh bound on `1 - jacobiLargestZero`:
  `Polynomial.maxRealRoot_jacobiReciprocalPoly`,
  `Polynomial.one_sub_jacobiLargestZero_le`,
  `Polynomial.tendsto_jacobiLargestZero_one`.
* De Oliveira Filho crossing and quasiconvexity:
  `Polynomial.jacobiZero_interlace_succ`, `Polynomial.jacobiLargestZero_lt_succ`,
  `Polynomial.jacobiExtremum_two_one_sub_one`,
  `Polynomial.eval_normalizedJacobiPoly_ultraspherical_eq_pred_at_extremum`,
  `Polynomial.eval_normalizedJacobiPoly_sub_one_eq_ultraspherical_at_extremum`,
  `Polynomial.jacobiExtremum_sub_one_mem_Ioo_ultraspherical_zeros`,
  `Polynomial.jacobiExtremum_sub_one_lt_succ_and_largestZero`,
  `Polynomial.eval_normalizedJacobiPoly_ultraspherical_neg_on_Icc`,
  `Polynomial.eval_normalizedJacobiPoly_sub_one_extremum_neg`,
  `Polynomial.eval_normalizedJacobiPoly_sub_one_extremum_eq_neg_abs`,
  `Polynomial.eval_normalizedJacobiPoly_ultraspherical_le_max_endpoints`,
  `Polynomial.jacobiExtremum_sub_one_lt_ultraspherical`,
  `Polynomial.tendsto_jacobiExtremum_sub_one_one`,
  `Polynomial.exists_mem_Icc_jacobiExtremum_sub_one`.

## Source correspondence

* `SzegoConj.tex`:
  - `\label{prop:quadratic-boundary}`:
    `Polynomial.normalizedJacobiPoly_comp_two_mul_sq_sub_one` through
    `Polynomial.abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq`.
  - `\label{cor:spherical-theta}`:
    `Polynomial.sphericalLegendrePoly_eq_normalizedJacobiPoly` through
    `Polynomial.exists_mem_Icc_jacobiExtremum_sub_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter Topology _root_.Polynomial

namespace Polynomial

/-! ### 1. Normalized Quadratic Transformation -/

section QuadraticTransformation

/-- Normalized quadratic transformation `p_n^{(γ, -1 / 2)}(2 X^2 - 1) = p_{2n}^{(γ, γ)}(X)` for
`-1 < γ` and `n : ℕ`. -/
theorem normalizedJacobiPoly_comp_two_mul_sq_sub_one {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    (normalizedJacobiPoly γ (-1 / 2) n).comp (C 2 * X ^ 2 - 1) =
      normalizedJacobiPoly γ γ (2 * n) := by
  let P := normalizedJacobiPoly γ (-1 / 2) n
  let g : ℝ[X] := C 2 * X ^ 2 - 1
  let Q : ℝ[X] := P.comp g
  have hβ : (-1 : ℝ) < -1 / 2 := by norm_num
  have hg_deriv : g.derivative = C 4 * X := by
    dsimp only [g]
    rw [derivative_sub, derivative_one, sub_zero, derivative_C_mul, derivative_X_pow]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, ← mul_assoc]
    rw [← map_mul]; congr 2; norm_num
  have hQ1 : Q.derivative = C 4 * X * P.derivative.comp g := by
    dsimp only [Q]; rw [derivative_comp, hg_deriv]
  have hQ2 : Q.derivative.derivative =
      C 4 * C 4 * X ^ 2 * P.derivative.derivative.comp g + C 4 * P.derivative.comp g := by
    rw [hQ1, derivative_mul, derivative_C_mul, derivative_X, mul_one, derivative_comp, hg_deriv]
    ring
  have h1g2 : 1 - g ^ 2 = C 4 * X ^ 2 * (1 - X ^ 2) := by
    dsimp only [g]; rw [C_ofNat, C_ofNat]; ring
  have hlin : C 4 * (1 - X ^ 2) - C (γ + γ + 2) * X * (C 4 * X) =
      C 4 * (C (-1 / 2 - γ) - C (γ + -1 / 2 + 2) * g) := by
    dsimp only [g]
    have hL : C (4 : ℝ) * (1 - X ^ 2) - C (γ + γ + 2) * X * (C 4 * X) =
        C 4 - C (4 + (γ + γ + 2) * 4) * X ^ 2 := by
      simp only [map_add, map_mul]; ring
    have hR : C (4 : ℝ) * (C (-1 / 2 - γ) - C (γ + -1 / 2 + 2) * (C 2 * X ^ 2 - 1)) =
        C (4 * (-1 / 2 - γ + (γ + -1 / 2 + 2))) - C (4 * ((γ + -1 / 2 + 2) * 2)) * X ^ 2 := by
      simp only [map_mul, map_add]; ring
    rw [hL, hR]; congr 1
    · congr 1; ring
    · congr 2; ring
  have heig : C (((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + γ + γ + 1)) =
      C 4 * C ((n : ℝ) * ((n : ℝ) + γ + -1 / 2 + 1)) := by
    rw [← map_mul]; congr 1; push_cast; ring
  have hodeQ : (1 - X ^ 2) * Q.derivative.derivative +
      (C (γ - γ) - C (γ + γ + 2) * X) * Q.derivative +
      C (((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + γ + γ + 1)) * Q = 0 := by
    have hodeP := congrArg (fun R : ℝ[X] ↦ C 4 * R.comp g)
      (normalizedJacobiPoly_ode hγ (-1 / 2) n)
    simp only [zero_comp, mul_zero, add_comp, mul_comp, sub_comp, pow_comp, X_comp, one_comp,
      C_comp] at hodeP
    change C 4 * ((1 - g ^ 2) * P.derivative.derivative.comp g +
      (C (-1 / 2 - γ) - C (γ + -1 / 2 + 2) * g) * P.derivative.comp g +
      C ((n : ℝ) * ((n : ℝ) + γ + -1 / 2 + 1)) * Q) = 0 at hodeP
    rw [sub_self, map_zero, zero_sub, hQ2, hQ1, heig]
    linear_combination hodeP - C 4 * P.derivative.derivative.comp g * h1g2 +
      P.derivative.comp g * hlin
  have hg_deg : g.natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hQ_deg : Q.natDegree ≤ 2 * n := by
    dsimp only [Q]
    rw [natDegree_comp, natDegree_normalizedJacobiPoly hγ hβ n, mul_comm]
    exact Nat.mul_le_mul_right n hg_deg
  have hreg : ∀ k < 2 * n, (k : ℝ) + ((2 * n : ℕ) : ℝ) + γ + γ + 1 ≠ 0 := fun k hk ↦ by
    have : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have huniq := eq_C_mul_jacobiPoly_of_ode γ γ (2 * n) hreg hQ_deg hodeQ
  set c := Q.coeff (2 * n) / (jacobiPoly ℝ γ γ (2 * n)).coeff (2 * n)
  have hev1 := congrArg (eval 1) huniq
  have hQ_ev1 : Q.eval 1 = 1 := by
    have hg1 : g.eval 1 = 1 := by dsimp [g]; norm_num
    dsimp only [Q, P]
    rw [eval_comp, hg1, eval_one_normalizedJacobiPoly hγ (-1 / 2) n]
  rw [hQ_ev1, eval_mul, eval_C] at hev1
  rwa [eq_inv_of_mul_eq_one_left hev1.symm, ← normalizedJacobiPoly_def] at huniq

/-- Pointwise normalized quadratic transformation
`p_n^{(γ, -1 / 2)}(2 u^2 - 1) = p_{2n}^{(γ, γ)}(u)` for `-1 < γ`. -/
theorem eval_normalizedJacobiPoly_two_mul_sq_sub_one {γ : ℝ} (hγ : -1 < γ) (n : ℕ) (u : ℝ) :
    (normalizedJacobiPoly γ (-1 / 2) n).eval (2 * u ^ 2 - 1) =
      (normalizedJacobiPoly γ γ (2 * n)).eval u := by
  simpa [eval_comp] using congrArg (eval u) (normalizedJacobiPoly_comp_two_mul_sq_sub_one hγ n)

/-- Middle relative maximum `jacobiExtremum γ γ (2 * n) n = 0` of `|P_{2n}^{(γ, γ)}|` for `-1 < γ`
and `1 ≤ n`. -/
theorem jacobiExtremum_ultraspherical_even_mid {γ : ℝ} (hγ : -1 < γ) {n : ℕ} (hn : 1 ≤ n) :
    jacobiExtremum γ γ (2 * n) n = 0 := by
  rw [jacobiExtremum_of_lt γ γ hn (by omega)]
  let idx : Fin (2 * n - 1) := ⟨2 * n - 1 - n, by omega⟩
  change jacobiZero (γ + 1) (γ + 1) (2 * n - 1) idx = 0
  have hrev : idx.rev = idx := by ext; dsimp [idx, Fin.rev]; omega
  have hsym := jacobiZero_eq_neg_jacobiZero_rev (α := γ + 1) (β := γ + 1)
    (by linarith) (by linarith) (2 * n - 1) idx
  rw [hrev] at hsym; linarith

/-- Strict positivity `0 < jacobiExtremum γ γ (2 * n) k` for `-1 < γ` and `k < n`. -/
theorem jacobiExtremum_ultraspherical_even_pos {γ : ℝ} (hγ : -1 < γ) {n k : ℕ} (hkn : k < n) :
    0 < jacobiExtremum γ γ (2 * n) k := by
  rw [← jacobiExtremum_ultraspherical_even_mid hγ (by omega : 1 ≤ n)]
  exact strictAntiOn_jacobiExtremum hγ hγ (2 * n) (Set.mem_Iic.mpr (by omega))
    (Set.mem_Iic.mpr (by omega)) hkn

/-- Nonnegativity `0 ≤ jacobiExtremum γ γ (2 * n) k` for `-1 < γ` and `k ≤ n`. -/
theorem jacobiExtremum_ultraspherical_even_nonneg {γ : ℝ} (hγ : -1 < γ) {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ jacobiExtremum γ γ (2 * n) k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := by omega
    simp
  · rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact (jacobiExtremum_ultraspherical_even_pos hγ hlt).le
    · rw [jacobiExtremum_ultraspherical_even_mid hγ (by omega)]

/-- Extremum correspondence under the quadratic map `u ↦ 2 u^2 - 1`: for `-1 / 2 < γ`, `1 ≤ n`, and
`k ≤ n`, `jacobiExtremum γ (-1 / 2) n k = 2 * (jacobiExtremum γ γ (2 * n) k) ^ 2 - 1`. -/
theorem jacobiExtremum_neg_half_eq {γ : ℝ} (hγ : -1 / 2 < γ) {n k : ℕ} (hn : 1 ≤ n)
    (hkn : k ≤ n) :
    jacobiExtremum γ (-1 / 2) n k = 2 * (jacobiExtremum γ γ (2 * n) k) ^ 2 - 1 := by
  have hγ1 : -1 < γ := by linarith
  have hβ : (-1 : ℝ) < -1 / 2 := by norm_num
  let x : ℕ → ℝ := fun j ↦ 2 * (jacobiExtremum γ γ (2 * n) j) ^ 2 - 1
  have hanti : StrictAntiOn x (Set.Iic n) := fun i hi j hj hij ↦ by
    rw [Set.mem_Iic] at hi hj
    have hlt := strictAntiOn_jacobiExtremum hγ1 hγ1 (2 * n)
      (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
    have hnn := jacobiExtremum_ultraspherical_even_nonneg hγ1 hj
    dsimp only [x]; nlinarith
  have hmem : ∀ j ≤ n, x j ∈ jacobiLocalMaxSet γ (-1 / 2) n := by
    intro j hj
    rw [mem_jacobiLocalMaxSet_iff hγ1 hβ hn]
    rcases eq_or_ne j 0 with rfl | hj0
    · left; dsimp only [x]; rw [jacobiExtremum_zero]; norm_num
    · rcases eq_or_lt_of_le hj with rfl | hjlt
      · right; left; dsimp only [x]
        rw [jacobiExtremum_ultraspherical_even_mid hγ1 hn]; norm_num
      · right; right
        set u := jacobiExtremum γ γ (2 * n) j
        have hu_pos : 0 < u := jacobiExtremum_ultraspherical_even_pos hγ1 hjlt
        have hd_even : (normalizedJacobiPoly γ γ (2 * n)).derivative.eval u = 0 :=
          eval_derivative_normalizedJacobiPoly_jacobiExtremum hγ1 hγ1 (by omega) (by omega)
        have hcomp := congrArg (fun R : ℝ[X] ↦ R.derivative.eval u)
          (normalizedJacobiPoly_comp_two_mul_sq_sub_one hγ1 n)
        have hg_d : (C (2 : ℝ) * X ^ 2 - 1 : ℝ[X]).derivative.eval u = 4 * u := by
          rw [derivative_sub, derivative_one, sub_zero, derivative_C_mul, derivative_X_pow]
          simp; ring
        have hg_ev : (C (2 : ℝ) * X ^ 2 - 1 : ℝ[X]).eval u = x j := by simp [x, u]
        rw [derivative_comp, eval_mul, eval_comp, hg_d, hg_ev, hd_even] at hcomp
        have hd_x : (normalizedJacobiPoly γ (-1 / 2) n).derivative.eval (x j) = 0 :=
          (mul_eq_zero.mp hcomp).resolve_left (by positivity)
        have hshift : (normalizedJacobiPoly γ (-1 / 2) n).derivative =
            C ((((n - 1 : ℕ) : ℝ) + 1) * (((n - 1 : ℕ) : ℝ) + γ + -1 / 2 + 2) / (2 * (γ + 1))) *
              normalizedJacobiPoly (γ + 1) (-1 / 2 + 1) (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          exact derivative_normalizedJacobiPoly_succ hγ1 (-1 / 2) (n - 1)
        rw [hshift, eval_mul, eval_C, eval_normalizedJacobiPoly] at hd_x
        have hc_pos : 0 < (((n - 1 : ℕ) : ℝ) + 1) *
            (((n - 1 : ℕ) : ℝ) + γ + -1 / 2 + 2) / (2 * (γ + 1)) := by
          have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        have h0 := (mul_eq_zero.mp hd_x).resolve_left hc_pos.ne'
        have hp1 := (eval_one_jacobiPoly_pos (α := γ + 1) (by linarith) (-1 / 2 + 1) (n - 1)).ne'
        exact (div_eq_zero_iff.mp h0).resolve_right hp1
  have him : x '' Set.Iic n = jacobiLocalMaxSet γ (-1 / 2) n := by
    classical
    let S₁ : Finset ℝ := (Finset.Iic n).image x
    let S₂ : Finset ℝ := (Finset.Iic n).image (jacobiExtremum γ (-1 / 2) n)
    have hcoe₁ : (S₁ : Set ℝ) = x '' Set.Iic n := by simp [S₁, Finset.coe_image]
    have hcoe₂ : (S₂ : Set ℝ) = jacobiLocalMaxSet γ (-1 / 2) n := by
      rw [Finset.coe_image, Finset.coe_Iic, image_jacobiExtremum_Iic hγ1 hβ hn]
    have hsub : S₁ ⊆ S₂ := fun y hy ↦ by
      rw [← Finset.mem_coe, hcoe₂]; rw [← Finset.mem_coe, hcoe₁] at hy
      rcases hy with ⟨j, hj, rfl⟩; exact hmem j hj
    have hcard₁ : S₁.card = (Finset.Iic n).card :=
      Finset.card_image_of_injOn (by simpa using hanti.injOn)
    have hcard₂ : S₂.card = (Finset.Iic n).card :=
      Finset.card_image_of_injOn (by simpa using (strictAntiOn_jacobiExtremum hγ1 hβ n).injOn)
    rw [← hcoe₁, Finset.eq_of_subset_of_card_le hsub (by omega), hcoe₂]
  exact (eq_jacobiExtremum_of_strictAntiOn hγ1 hβ hn hanti him k hkn).symm

/-- Equality of normalized relative maxima under the quadratic transformation: for `-1 / 2 < γ`,
`1 ≤ n`, and `k ≤ n`,
`|p_n^{(γ, -1 / 2)}(ξ_{k, n})| = |p_{2n}^{(γ, γ)}(x_{k, 2n})|`. -/
theorem abs_eval_normalizedJacobiPoly_neg_half_jacobiExtremum_eq {γ : ℝ} (hγ : -1 / 2 < γ)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    |(normalizedJacobiPoly γ (-1 / 2) n).eval (jacobiExtremum γ (-1 / 2) n k)| =
      |(normalizedJacobiPoly γ γ (2 * n)).eval (jacobiExtremum γ γ (2 * n) k)| := by
  rw [jacobiExtremum_neg_half_eq hγ hn hkn,
    eval_normalizedJacobiPoly_two_mul_sq_sub_one (by linarith)]

end QuadraticTransformation

/-! ### 2. Bridge Between Spherical Legendre and Normalized Jacobi Polynomials -/

section SphericalLegendreBridge

/-- Identification of the `d`-dimensional normalized spherical Legendre polynomial (`3 ≤ d`) with
the normalized ultraspherical Jacobi polynomial at parameter `(d - 3) / 2`. -/
theorem sphericalLegendrePoly_eq_normalizedJacobiPoly {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    MvPolynomial.sphericalLegendrePoly d k =
      normalizedJacobiPoly (((d : ℝ) - 3) / 2) (((d : ℝ) - 3) / 2) k := by
  set lam : ℝ := ((d : ℝ) - 2) / 2
  set γ : ℝ := ((d : ℝ) - 3) / 2
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hγ : -1 < γ := by dsimp only [γ]; linarith
  have hgeg := gegenbauerPoly_eq_C_mul_jacobiPoly hlam k
  rw [show lam - 1 / 2 = γ by dsimp only [lam, γ]; ring] at hgeg
  set c := Ring.choose ((k : ℝ) + 2 * lam - 1) k / Ring.choose ((k : ℝ) + lam - 1 / 2) k
  have hg1 : (gegenbauerPoly ℝ lam k).eval 1 = c * (jacobiPoly ℝ γ γ k).eval 1 := by
    rw [hgeg, eval_mul, eval_C]
  have hg1_ne := (eval_one_gegenbauerPoly_pos hlam k).ne'
  have hj1_ne := (eval_one_jacobiPoly_pos hγ γ k).ne'
  have hc_ne : c ≠ 0 := fun hc0 ↦ hg1_ne (by rw [hg1, hc0, zero_mul])
  rw [MvPolynomial.sphericalLegendrePoly_def, normalizedJacobiPoly_def]
  change C ((gegenbauerPoly ℝ lam k).eval 1)⁻¹ * gegenbauerPoly ℝ lam k =
    C ((jacobiPoly ℝ γ γ k).eval 1)⁻¹ * jacobiPoly ℝ γ γ k
  rw [hg1, hgeg, ← mul_assoc, ← map_mul]
  congr 2; field_simp [hc_ne, hj1_ne]

/-- Pointwise evaluation bridge between `MvPolynomial.sphericalLegendrePoly` and
`Polynomial.normalizedJacobiPoly` for `3 ≤ d`. -/
theorem eval_sphericalLegendrePoly_eq_normalizedJacobiPoly {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (u : ℝ) :
    (MvPolynomial.sphericalLegendrePoly d k).eval u =
      (normalizedJacobiPoly (((d : ℝ) - 3) / 2) (((d : ℝ) - 3) / 2) k).eval u := by
  rw [sphericalLegendrePoly_eq_normalizedJacobiPoly hd k]

end SphericalLegendreBridge

/-! ### 3. Contiguous Normalized Jacobi Identities -/

section ContiguousIdentities

/-- Degree-one normalized ultraspherical Jacobi polynomial `p_1^{(γ, γ)}(X) = X` for `-1 < γ`. -/
@[simp, grind =]
theorem normalizedJacobiPoly_ultraspherical_one {γ : ℝ} (hγ : -1 < γ) :
    normalizedJacobiPoly γ γ 1 = X := by
  rw [normalizedJacobiPoly_def, eval_one_jacobiPoly, jacobiPoly_one, Ring.choose_one_right,
    sub_self, zero_div, map_zero, add_zero, ← mul_assoc, ← map_mul]
  have h1 : (γ + (1 : ℕ) : ℝ)⁻¹ * ((γ + γ + 2) / 2) = 1 := by
    push_cast; field_simp [(by linarith : γ + 1 ≠ 0)]; ring
  rw [h1, map_one, one_mul]

/-- Normalized `β`-parameter shift identity: for `-1 < γ` and `1 ≤ m`,
`p_m^{(γ, γ - 1)} = ((m + 2γ) / (2(m + γ))) p_m^{(γ, γ)} + (m / (2(m + γ))) p_{m - 1}^{(γ, γ)}`. -/
theorem normalizedJacobiPoly_param_shift_beta {γ : ℝ} (hγ : -1 < γ) {m : ℕ} (hm : 1 ≤ m) :
    normalizedJacobiPoly γ (γ - 1) m =
      C (((m : ℝ) + 2 * γ) / (2 * ((m : ℝ) + γ))) * normalizedJacobiPoly γ γ m +
        C ((m : ℝ) / (2 * ((m : ℝ) + γ))) * normalizedJacobiPoly γ γ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hden0 : (n : ℝ) + 1 + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden : ((n + 1 : ℕ) : ℝ) + γ ≠ 0 := by push_cast; exact hden0
  have hp1_m := (eval_one_jacobiPoly_pos hγ γ (n + 1)).ne'
  have hp1_prev := (eval_one_jacobiPoly_pos hγ γ n).ne'
  have hev_eq : (jacobiPoly ℝ γ (γ - 1) (n + 1)).eval 1 = (jacobiPoly ℝ γ γ (n + 1)).eval 1 := by
    rw [eval_one_jacobiPoly, eval_one_jacobiPoly]
  set κ : ℝ := (((n : ℝ) + 1 + γ) / (2 * (((n + 1 : ℕ) : ℝ) + γ))) *
    ((jacobiPoly ℝ γ γ n).eval 1 / (jacobiPoly ℝ γ γ (n + 1)).eval 1)
  have hrel : normalizedJacobiPoly γ (γ - 1) (n + 1) =
      C ((((n + 1 : ℕ) : ℝ) + 2 * γ) / (2 * (((n + 1 : ℕ) : ℝ) + γ))) *
        normalizedJacobiPoly γ γ (n + 1) +
      C κ * normalizedJacobiPoly γ γ n := by
    rw [normalizedJacobiPoly_def, hev_eq, normalizedJacobiPoly_def, normalizedJacobiPoly_def]
    have hmul := congrArg
      (fun R : ℝ[X] ↦ C ((2 * (((n + 1 : ℕ) : ℝ) + γ))⁻¹ *
        ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹) * R)
      (jacobiPoly_param_shift_beta_cleared ℝ γ γ n)
    rw [← mul_assoc, ← map_mul,
      show (2 * (((n + 1 : ℕ) : ℝ) + γ))⁻¹ * ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ *
          (2 * ((n : ℝ) + 1) + γ + γ) = ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ by
        push_cast; field_simp [hden0]; ring] at hmul
    rw [hmul, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 1
    · rw [← mul_assoc, ← map_mul]; congr 2; push_cast; field_simp [hden0, hp1_m]; ring
    · rw [← mul_assoc, ← map_mul]; congr 2
      dsimp only [κ]; push_cast; field_simp [hden0, hp1_m, hp1_prev]
  have hev := congrArg (eval 1) hrel
  simp only [eval_add, eval_mul, eval_C, eval_one_normalizedJacobiPoly hγ] at hev
  have hκ : κ = ((n + 1 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) + γ)) := by
    have hκ' : κ = 1 - (((n + 1 : ℕ) : ℝ) + 2 * γ) / (2 * (((n + 1 : ℕ) : ℝ) + γ)) := by linarith
    rw [hκ']; field_simp [hden]; ring
  rw [hrel, hκ, Nat.add_sub_cancel]

/-- Consecutive ultraspherical difference identity: for `-1 < γ` and `1 ≤ m`,
`p_m^{(γ, γ)} - p_{m - 1}^{(γ, γ)} = -((m + γ) / (γ + 1)) (1 - X) p_{m - 1}^{(γ + 1, γ)}`. -/
theorem normalizedJacobiPoly_ultraspherical_sub_pred {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 1 ≤ m) :
    normalizedJacobiPoly γ γ m - normalizedJacobiPoly γ γ (m - 1) =
      -C (((m : ℝ) + γ) / (γ + 1)) * (1 - X) * normalizedJacobiPoly (γ + 1) γ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hγ1 : -1 < γ + 1 := by linarith
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hp_succ := (eval_one_jacobiPoly_pos hγ γ (n + 1)).ne'
  have hp_n := (eval_one_jacobiPoly_pos hγ γ n).ne'
  have hp_shift := (eval_one_jacobiPoly_pos hγ1 γ n).ne'
  have hcomp := congrArg (fun R : ℝ[X] ↦ R.comp (-X)) (one_add_X_mul_jacobiPoly_cleared ℝ γ γ n)
  simp only [mul_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at hcomp
  have hsgn_ne : (C ((-1 : ℝ) ^ n) : ℝ[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact pow_ne_zero n (by norm_num)
  have hclear : C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1) -
      C ((n : ℝ) + γ + 1) * jacobiPoly ℝ γ γ n =
      -C ((n : ℝ) + γ + 1) * (1 - X) * jacobiPoly ℝ (γ + 1) γ n := by
    apply mul_left_cancel₀ hsgn_ne
    have hL : C (2 * (n : ℝ) + γ + γ + 2) * (C (2 : ℝ)⁻¹ * (-X + 1)) *
        (C ((-1 : ℝ) ^ n) * jacobiPoly ℝ (γ + 1) γ n) =
        C ((-1 : ℝ) ^ n) * (C ((n : ℝ) + γ + 1) * (1 - X) * jacobiPoly ℝ (γ + 1) γ n) := by
      have h2i : C (2 * (n : ℝ) + γ + γ + 2) * C (2 : ℝ)⁻¹ = C ((n : ℝ) + γ + 1) := by
        rw [← map_mul]; congr 1; ring
      calc C (2 * (n : ℝ) + γ + γ + 2) * (C (2 : ℝ)⁻¹ * (-X + 1)) *
            (C ((-1 : ℝ) ^ n) * jacobiPoly ℝ (γ + 1) γ n)
          = C ((-1 : ℝ) ^ n) * ((C (2 * (n : ℝ) + γ + γ + 2) * C (2 : ℝ)⁻¹) *
              (1 - X) * jacobiPoly ℝ (γ + 1) γ n) := by ring
        _ = _ := by rw [h2i]
    have hR : C ((n : ℝ) + 1) * (C ((-1 : ℝ) ^ (n + 1)) * jacobiPoly ℝ γ γ (n + 1)) +
        C ((n : ℝ) + γ + 1) * (C ((-1 : ℝ) ^ n) * jacobiPoly ℝ γ γ n) =
        C ((-1 : ℝ) ^ n) * (-C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1) +
          C ((n : ℝ) + γ + 1) * jacobiPoly ℝ γ γ n) := by
      rw [pow_succ, map_mul, map_neg, map_one]; ring
    rw [hL, hR] at hcomp
    linear_combination hcomp
  set κ₁ : ℝ := (((n : ℝ) + γ + 1) / ((n : ℝ) + 1)) *
    ((jacobiPoly ℝ γ γ n).eval 1 / (jacobiPoly ℝ γ γ (n + 1)).eval 1)
  set κ₂ : ℝ := (((n : ℝ) + γ + 1) / ((n : ℝ) + 1)) *
    ((jacobiPoly ℝ (γ + 1) γ n).eval 1 / (jacobiPoly ℝ γ γ (n + 1)).eval 1)
  have hrel : normalizedJacobiPoly γ γ (n + 1) - C κ₁ * normalizedJacobiPoly γ γ n =
      -C κ₂ * (1 - X) * normalizedJacobiPoly (γ + 1) γ n := by
    rw [normalizedJacobiPoly_def, normalizedJacobiPoly_def, normalizedJacobiPoly_def]
    have hmul := congrArg
      (fun R : ℝ[X] ↦ C ((((n : ℝ) + 1) * (jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹) * R) hclear
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      show (((n : ℝ) + 1) * (jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ * ((n : ℝ) + 1) =
        ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ by field_simp [hn1, hp_succ],
      show -C ((n : ℝ) + γ + 1) * (1 - X) * jacobiPoly ℝ (γ + 1) γ n =
        -(C ((n : ℝ) + γ + 1) * (1 - X) * jacobiPoly ℝ (γ + 1) γ n) by ring,
      mul_neg, ← mul_assoc, ← mul_assoc, ← map_mul] at hmul
    rw [← mul_assoc (C κ₁), ← map_mul, show -C κ₂ * (1 - X) *
        (C ((jacobiPoly ℝ (γ + 1) γ n).eval 1)⁻¹ * jacobiPoly ℝ (γ + 1) γ n) =
        -(C (κ₂ * ((jacobiPoly ℝ (γ + 1) γ n).eval 1)⁻¹) * (1 - X) *
          jacobiPoly ℝ (γ + 1) γ n) by
        rw [map_mul C κ₂ ((jacobiPoly ℝ (γ + 1) γ n).eval 1)⁻¹]; ring]
    convert hmul using 2
    · congr 2; dsimp only [κ₁]; field_simp [hn1, hp_succ, hp_n]
    · congr 3; dsimp only [κ₂]; field_simp [hn1, hp_succ, hp_shift]
  have hev1 := congrArg (eval 1) hrel
  simp only [eval_sub, eval_mul, eval_neg, eval_C, eval_one, eval_X, sub_self, mul_zero,
    zero_mul, eval_one_normalizedJacobiPoly hγ, mul_one] at hev1
  rw [show κ₁ = 1 by linarith, map_one, one_mul] at hrel
  have hder1 := congrArg (fun R : ℝ[X] ↦ R.derivative.eval 1) hrel
  rw [derivative_sub, eval_sub, eval_one_derivative_normalizedJacobiPoly hγ γ (n + 1),
    eval_one_derivative_normalizedJacobiPoly hγ γ n, derivative_mul, derivative_mul,
    derivative_neg, derivative_C, neg_zero, zero_mul, zero_add, derivative_sub, derivative_one,
    derivative_X, zero_sub] at hder1
  simp only [eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_one, eval_X, sub_self,
    mul_zero, zero_mul, eval_one_normalizedJacobiPoly hγ1 γ n, mul_one, neg_mul] at hder1
  have hκ₂ : κ₂ = (((n + 1 : ℕ) : ℝ) + γ) / (γ + 1) := by
    have hκ₂' : κ₂ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + γ + γ + 1) / (2 * (γ + 1)) -
        (n : ℝ) * ((n : ℝ) + γ + γ + 1) / (2 * (γ + 1)) := by linarith
    rw [hκ₂']; push_cast; field_simp [(by linarith : γ + 1 ≠ 0)]; ring
  rw [Nat.add_sub_cancel, hrel, hκ₂]

/-- Derivative-shift linear combination for normalized ultraspherical polynomials: for `-1 < γ` and
`1 ≤ m`, `(1 + X) (p_m^{(γ, γ)})' - m p_m^{(γ, γ)} = (m (m + γ) / (γ + 1)) p_{m - 1}^{(γ + 1, γ)}`.
-/
theorem one_add_X_mul_derivative_normalizedJacobiPoly_ultraspherical {γ : ℝ} (hγ : -1 < γ)
    {m : ℕ} (hm : 1 ≤ m) :
    (1 + X) * (normalizedJacobiPoly γ γ m).derivative -
      C (m : ℝ) * normalizedJacobiPoly γ γ m =
      C ((m : ℝ) * ((m : ℝ) + γ) / (γ + 1)) * normalizedJacobiPoly (γ + 1) γ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hγ1 : -1 < γ + 1 := by linarith
  have hs_ne : 2 * (n : ℝ) + 2 * γ + 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp_m := (eval_one_jacobiPoly_pos hγ γ (n + 1)).ne'
  have hp_s := (eval_one_jacobiPoly_pos hγ1 γ n).ne'
  have h1 := one_add_X_mul_jacobiPoly_cleared ℝ (γ + 1) γ n
  have h2 := jacobiPoly_param_shift_alpha_cleared ℝ (γ + 1) γ n
  rw [add_sub_cancel_right] at h2
  have hcomb : C (2 * (n : ℝ) + 2 * γ + 3) *
      ((1 + X) * (jacobiPoly ℝ γ γ (n + 1)).derivative -
        C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1)) =
      C ((2 * (n : ℝ) + 2 * γ + 3) * ((n : ℝ) + 1 + γ)) * jacobiPoly ℝ (γ + 1) γ n := by
    rw [derivative_jacobiPoly_succ ℝ γ γ n]
    have h1' : C (2 * (n : ℝ) + 2 * γ + 3) *
        ((1 + X) * (C (((n : ℝ) + γ + γ + 2) / 2) * jacobiPoly ℝ (γ + 1) (γ + 1) n)) =
        C ((n : ℝ) + 2 * γ + 2) *
          (C (2 * (n : ℝ) + (γ + 1) + γ + 2) * (C (2 : ℝ)⁻¹ * (X + 1)) *
            jacobiPoly ℝ (γ + 1) (γ + 1) n) := by
      have hc : C (2 * (n : ℝ) + 2 * γ + 3) * C (((n : ℝ) + γ + γ + 2) / 2) =
          C ((n : ℝ) + 2 * γ + 2) * (C (2 * (n : ℝ) + (γ + 1) + γ + 2) * C (2 : ℝ)⁻¹) := by
        rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      calc C (2 * (n : ℝ) + 2 * γ + 3) *
            ((1 + X) * (C (((n : ℝ) + γ + γ + 2) / 2) * jacobiPoly ℝ (γ + 1) (γ + 1) n))
          = (C (2 * (n : ℝ) + 2 * γ + 3) * C (((n : ℝ) + γ + γ + 2) / 2)) *
              ((1 + X) * jacobiPoly ℝ (γ + 1) (γ + 1) n) := by ring
        _ = (C ((n : ℝ) + 2 * γ + 2) * (C (2 * (n : ℝ) + (γ + 1) + γ + 2) * C (2 : ℝ)⁻¹)) *
              ((1 + X) * jacobiPoly ℝ (γ + 1) (γ + 1) n) := by rw [hc]
        _ = _ := by ring
    have h2' : C (2 * (n : ℝ) + 2 * γ + 3) * (C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1)) =
        C ((n : ℝ) + 1) * (C (2 * ((n : ℝ) + 1) + (γ + 1) + γ) * jacobiPoly ℝ γ γ (n + 1)) := by
      rw [show 2 * ((n : ℝ) + 1) + (γ + 1) + γ = 2 * (n : ℝ) + 2 * γ + 3 by ring]; ring
    rw [mul_sub, h1', h2', h1, h2]
    have hcA : C ((n : ℝ) + 2 * γ + 2) * C ((n : ℝ) + 1) -
        C ((n : ℝ) + 1) * C ((n : ℝ) + 1 + (γ + 1) + γ) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub,
        show ((n : ℝ) + 2 * γ + 2) * ((n : ℝ) + 1) -
          ((n : ℝ) + 1) * ((n : ℝ) + 1 + (γ + 1) + γ) = 0 by ring, map_zero]
    have hcB : C ((n : ℝ) + 2 * γ + 2) * C ((n : ℝ) + γ + 1) +
        C ((n : ℝ) + 1) * C ((n : ℝ) + 1 + γ) =
        C ((2 * (n : ℝ) + 2 * γ + 3) * ((n : ℝ) + 1 + γ)) := by
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
    linear_combination jacobiPoly ℝ (γ + 1) γ (n + 1) * hcA + jacobiPoly ℝ (γ + 1) γ n * hcB
  have hclear : (1 + X) * (jacobiPoly ℝ γ γ (n + 1)).derivative -
      C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1) =
      C ((n : ℝ) + 1 + γ) * jacobiPoly ℝ (γ + 1) γ n := by
    apply mul_left_cancel₀ (show C (2 * (n : ℝ) + 2 * γ + 3) ≠ 0 by rwa [Ne, C_eq_zero])
    rw [hcomb, ← mul_assoc, ← map_mul]
  set κ : ℝ := ((n : ℝ) + 1 + γ) *
    ((jacobiPoly ℝ (γ + 1) γ n).eval 1 / (jacobiPoly ℝ γ γ (n + 1)).eval 1)
  have hrel : (1 + X) * (normalizedJacobiPoly γ γ (n + 1)).derivative -
      C (((n + 1 : ℕ) : ℝ)) * normalizedJacobiPoly γ γ (n + 1) =
      C κ * normalizedJacobiPoly (γ + 1) γ n := by
    rw [normalizedJacobiPoly_def, normalizedJacobiPoly_def, derivative_C_mul]
    have hmul := congrArg (fun R : ℝ[X] ↦ C ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ * R) hclear
    rw [mul_sub] at hmul
    have hL : (1 + X) * (C ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ *
          (jacobiPoly ℝ γ γ (n + 1)).derivative) -
        C (((n + 1 : ℕ) : ℝ)) * (C ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ *
          jacobiPoly ℝ γ γ (n + 1)) =
        C ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ * ((1 + X) *
          (jacobiPoly ℝ γ γ (n + 1)).derivative) -
        C ((jacobiPoly ℝ γ γ (n + 1)).eval 1)⁻¹ *
          (C ((n : ℝ) + 1) * jacobiPoly ℝ γ γ (n + 1)) := by
      rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring]; ring
    rw [hL, hmul, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
    congr 2; dsimp only [κ]; field_simp [hp_m, hp_s]
  have hev1 := congrArg (eval 1) hrel
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C,
    eval_one_derivative_normalizedJacobiPoly hγ γ (n + 1),
    eval_one_normalizedJacobiPoly hγ γ (n + 1), eval_one_normalizedJacobiPoly hγ1 γ n,
    mul_one] at hev1
  have hκ : κ = (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + γ)) / (γ + 1) := by
    rw [← hev1]; push_cast; field_simp [(by linarith : γ + 1 ≠ 0)]; ring
  rw [Nat.add_sub_cancel, hrel, hκ]

end ContiguousIdentities

/-! ### 4. Euler–Rayleigh `O(1 / n^2)` Bound on `1 - jacobiLargestZero` -/

section EulerRayleighBound

private lemma two_mul_nat_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma altCoeff_jacobiReciprocalPoly (α β : ℝ) (n i : ℕ) :
    (jacobiReciprocalPoly α β n).altCoeff i = jacobiReciprocalCoeff α β n i := by
  by_cases hi : i ≤ n
  · have hdeg : i ≤ (jacobiReciprocalPoly α β n).natDegree := by
      rwa [natDegree_jacobiReciprocalPoly]
    rw [altCoeff_of_le hdeg, natDegree_jacobiReciprocalPoly,
      coeff_jacobiReciprocalPoly_sub α β hi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  · have hgt : (jacobiReciprocalPoly α β n).natDegree < i := by
      rw [natDegree_jacobiReciprocalPoly]; omega
    rw [altCoeff_of_gt hgt, jacobiReciprocalCoeff_def, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_mul, zero_div]

/-- Largest real root of `jacobiReciprocalPoly α β n` (`-1 < α, β`, `1 ≤ n`):
`maxRealRoot = 2 / (1 - jacobiLargestZero α β n)`. -/
theorem maxRealRoot_jacobiReciprocalPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    (jacobiReciprocalPoly α β n).maxRealRoot = 2 / (1 - jacobiLargestZero α β n) := by
  let P := jacobiReciprocalPoly α β n
  have hs : P.Splits := splits_jacobiReciprocalPoly hα hβ n
  have hdeg : 1 ≤ P.natDegree := by rw [natDegree_jacobiReciprocalPoly]; exact hn
  let kmax : Fin n := ⟨n - 1, by omega⟩
  have hle1 : jacobiReciprocalZero α β n kmax ≤ P.maxRealRoot :=
    le_maxRealRoot_of_mem_roots ((mem_roots_jacobiReciprocalPoly_iff hα hβ).mpr ⟨kmax, rfl⟩)
  obtain ⟨j, hj⟩ := (mem_roots_jacobiReciprocalPoly_iff hα hβ).mp (hs.maxRealRoot_mem_roots hdeg)
  have hle2 : P.maxRealRoot ≤ jacobiReciprocalZero α β n kmax := by
    rw [← hj]
    exact (strictMono_jacobiReciprocalZero hα hβ n).monotone (by change j.1 ≤ n - 1; omega)
  have hn0 : 0 < n := by omega
  rw [le_antisymm hle2 hle1, jacobiReciprocalZero_def, jacobiLargestZero_def]
  simp only [hn0, ↓reduceDIte, kmax]

/-- Second-order Euler–Rayleigh upper bound on `1 - jacobiLargestZero α β n` (`-1 < α, β`,
`0 ≤ α + β + 1`, `1 ≤ n`). -/
theorem one_sub_jacobiLargestZero_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hsum : 0 ≤ α + β + 1) {n : ℕ} (hn : 1 ≤ n) :
    1 - jacobiLargestZero α β n ≤ 2 * (α + 1) * (α + 2) / (n : ℝ) ^ 2 := by
  let P := jacobiReciprocalPoly α β n
  have hs : P.Splits := splits_jacobiReciprocalPoly hα hβ n
  have hm : P.Monic := jacobiReciprocalPoly_monic α β n
  have hdeg : 1 ≤ P.natDegree := by rw [natDegree_jacobiReciprocalPoly]; exact hn
  have hpos : ∀ x ∈ P.roots, 0 < x := fun x hx ↦ by
    obtain ⟨k, rfl⟩ := (mem_roots_jacobiReciprocalPoly_iff hα hβ).mp hx
    exact lt_trans zero_lt_one (one_lt_jacobiReciprocalZero hα hβ n k)
  have her := hs.eulerRayleighLower_le_maxRealRoot hdeg hpos (k := 2) (by omega)
  rw [maxRealRoot_jacobiReciprocalPoly hα hβ hn, eulerRayleighLower_def, show 2 - 1 = 1 by rfl,
    hs.rootPowerSum_one_eq_altCoeff hm, hs.rootPowerSum_two_eq_altCoeff hm,
    altCoeff_jacobiReciprocalPoly, altCoeff_jacobiReciprocalPoly] at her
  set t : ℝ := α + β + 1
  set N : ℝ := (n : ℝ)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have ha1 : 0 < α + 1 := by linarith
  have ha2 : 0 < α + 2 := by linarith
  have hb1 : jacobiReciprocalCoeff α β n 1 = N * (N + t) / (α + 1) := by
    rw [jacobiReciprocalCoeff_def, Nat.choose_one_right, ascPochhammer_one, eval_X, eval_X]
    dsimp only [N, t]; ring
  have hb2 : 2 * jacobiReciprocalCoeff α β n 2 =
      N * (N - 1) * (N + t) * (N + t + 1) / ((α + 1) * (α + 2)) := by
    rw [jacobiReciprocalCoeff_def, show (2 : ℕ) = 1 + 1 from rfl]
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
    rw [← mul_div_assoc, ← mul_assoc, two_mul_nat_choose_two]
    dsimp only [N, t]; ring
  have hb1_pos : 0 < jacobiReciprocalCoeff α β n 1 := by
    rw [hb1]; exact div_pos (mul_pos (by linarith) (by linarith)) ha1
  have hnum : (jacobiReciprocalCoeff α β n 1 ^ 2 - 2 * jacobiReciprocalCoeff α β n 2) /
      jacobiReciprocalCoeff α β n 1 =
      (N ^ 2 + N * t + (α + 1) * (t + 1)) / ((α + 1) * (α + 2)) := by
    rw [div_eq_iff hb1_pos.ne', hb1, hb2]; field_simp [ha1.ne', ha2.ne']; ring
  rw [hnum] at her
  have hlow : N ^ 2 / ((α + 1) * (α + 2)) ≤
      (N ^ 2 + N * t + (α + 1) * (t + 1)) / ((α + 1) * (α + 2)) := by
    refine div_le_div_of_nonneg_right ?_ (mul_pos ha1 ha2).le
    linarith [mul_nonneg (by linarith : 0 ≤ N) hsum, mul_nonneg ha1.le (by linarith : 0 ≤ t + 1)]
  have hmain : N ^ 2 / ((α + 1) * (α + 2)) ≤ 2 / (1 - jacobiLargestZero α β n) := hlow.trans her
  have h1x : 0 < 1 - jacobiLargestZero α β n := by
    linarith [(jacobiLargestZero_mem_Ioo hα hβ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)).2]
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_div_iff₀ (mul_pos ha1 ha2) h1x] at hmain
  rw [le_div_iff₀ hN2]; linarith

/-- Convergence `jacobiLargestZero α β n → 1` as `n → ∞` (`-1 < α, β`, `0 ≤ α + β + 1`). -/
theorem tendsto_jacobiLargestZero_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hsum : 0 ≤ α + β + 1) :
    Tendsto (jacobiLargestZero α β) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n : ℕ ↦ 2 * (α + 1) * (α + 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hzero) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [one_sub_jacobiLargestZero_le hα hβ hsum hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (jacobiLargestZero_mem_Ioo hα hβ (by omega)).2.le

end EulerRayleighBound

/-! ### 5. Jacobi Root Interlacing, De Oliveira Filho Crossing, and Quasiconvexity -/

section DeOliveiraFilhoReduction

private lemma strictMono_fin_eq_id {n : ℕ} {φ : Fin n → Fin n} (hφ : StrictMono φ)
    (k : Fin n) : φ k = k := by
  have hge : k ≤ φ k := hφ.id_le k
  have hrev_mono : StrictMono (fun j : Fin n ↦ (φ j.rev).rev) := fun a b hab ↦
    Fin.rev_lt_rev.mpr (hφ (Fin.rev_lt_rev.mpr hab))
  have hrev_ge : k.rev ≤ (φ k.rev.rev).rev := hrev_mono.id_le k.rev
  rw [Fin.rev_rev, Fin.le_rev_iff, Fin.rev_rev] at hrev_ge
  exact le_antisymm hrev_ge hge

private lemma jacobiPoly_eval_eq_leadingCoeff_mul_prod {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (x : ℝ) :
    (jacobiPoly ℝ α β n).eval x =
      (jacobiPoly ℝ α β n).leadingCoeff * ∏ k : Fin n, (x - jacobiZero α β n k) := by
  classical
  have hroots : (jacobiPoly ℝ α β n).roots = (Finset.univ.image (jacobiZero α β n)).val := by
    have heq : (jacobiPoly ℝ α β n).roots.toFinset = Finset.univ.image (jacobiZero α β n) := by
      ext r; simp [mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ]
    rw [← Multiset.dedup_eq_self.mpr (nodup_roots_jacobiPoly hα hβ n), ← Multiset.toFinset_val, heq]
  rw [(splits_jacobiPoly hα hβ n).eval_eq_prod_roots x, hroots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (strictMono_jacobiZero hα hβ n).injective.injOn]

private lemma leadingCoeff_jacobiPoly_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (jacobiPoly ℝ α β n).leadingCoeff := by
  have h1 := eval_one_jacobiPoly_pos hα β n
  rw [jacobiPoly_eval_eq_leadingCoeff_mul_prod hα hβ n 1] at h1
  have hprod : 0 < ∏ k : Fin n, (1 - jacobiZero α β n k) :=
    Finset.prod_pos fun k _ ↦ sub_pos.mpr (jacobiZero_mem_Ioo hα hβ n k).2
  exact pos_of_mul_pos_left h1 hprod.le

private lemma sign_eval_jacobiPoly_between_zeros {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n j : ℕ} (hjn : j ≤ n) {x : ℝ}
    (hgt : ∀ k : Fin n, k.1 < j → jacobiZero α β n k < x)
    (hlt : ∀ k : Fin n, j ≤ k.1 → x < jacobiZero α β n k) :
    0 < (-1 : ℝ) ^ (n - j) * (jacobiPoly ℝ α β n).eval x := by
  rw [jacobiPoly_eval_eq_leadingCoeff_mul_prod hα hβ n x, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ (n - j)), mul_assoc]
  refine mul_pos (leadingCoeff_jacobiPoly_pos hα hβ n) ?_
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < j)
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ ¬k.1 < j)
  have hsplit : (Finset.univ : Finset (Fin n)) = A ∪ B :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  let emb : Fin j → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun u v h ↦
    Fin.ext (show (emb u).1 = (emb v).1 from congrArg Fin.val h)
  have hcardA : A.card = j := by
    have hA : A = Finset.univ.image emb := by
      ext k; simp only [A, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [hA, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_univ, Fintype.card_fin]
  have hcardB : B.card = n - j := by
    have htot : (Finset.univ : Finset (Fin n)).card = A.card + B.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    rw [Finset.card_univ, Fintype.card_fin, hcardA] at htot; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (n - j)), mul_assoc]
  refine mul_pos (Finset.prod_pos fun k hk ↦ sub_pos.mpr (hgt k (Finset.mem_filter.mp hk).2)) ?_
  rw [← hcardB, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun k hk ↦ ?_
  linarith [hlt k (not_lt.mp (Finset.mem_filter.mp hk).2)]

private lemma sign_eval_normalizedJacobiPoly_between_zeros {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n j : ℕ} (hjn : j ≤ n) {x : ℝ}
    (hgt : ∀ k : Fin n, k.1 < j → jacobiZero α β n k < x)
    (hlt : ∀ k : Fin n, j ≤ k.1 → x < jacobiZero α β n k) :
    0 < (-1 : ℝ) ^ (n - j) * (normalizedJacobiPoly α β n).eval x := by
  rw [eval_normalizedJacobiPoly, ← mul_div_assoc]
  exact div_pos (sign_eval_jacobiPoly_between_zeros hα hβ hjn hgt hlt)
    (eval_one_jacobiPoly_pos hα β n)

private lemma eval_pos_normalizedJacobiPoly_of_gt_zeros {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {x : ℝ} (hgt : ∀ k : Fin n, jacobiZero α β n k < x) :
    0 < (normalizedJacobiPoly α β n).eval x := by
  simpa using sign_eval_normalizedJacobiPoly_between_zeros hα hβ le_rfl (fun k _ ↦ hgt k)
    (fun k hk ↦ absurd hk (not_le_of_gt k.isLt))

private lemma jacobiZero_mem_Ioo_of_alternating {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht_mono : StrictMono t)
    (hsign : ∀ m : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - m.1) * (jacobiPoly ℝ α β n).eval (t m))
    (k : Fin n) :
    t ⟨k.1, by omega⟩ < jacobiZero α β n k ∧ jacobiZero α β n k < t ⟨k.1 + 1, by omega⟩ := by
  let P := jacobiPoly ℝ α β n
  have hex : ∀ i : Fin n, ∃ z ∈ Set.Ioo (t ⟨i.1, by omega⟩) (t ⟨i.1 + 1, by omega⟩),
      P.eval z = 0 := by
    intro i
    let a := t ⟨i.1, by omega⟩
    let b := t ⟨i.1 + 1, by omega⟩
    have hab : a < b := ht_mono (by change i.1 < i.1 + 1; omega)
    have hsa := hsign ⟨i.1, by omega⟩
    have hsb := hsign ⟨i.1 + 1, by omega⟩
    change 0 < (-1 : ℝ) ^ (n - i.1) * P.eval a at hsa
    change 0 < (-1 : ℝ) ^ (n - (i.1 + 1)) * P.eval b at hsb
    rw [show n - i.1 = (n - (i.1 + 1)) + 1 by omega, pow_succ', neg_one_mul, neg_mul] at hsa
    have hprod_neg : P.eval a * P.eval b < 0 := by
      rcases Nat.even_or_odd (n - (i.1 + 1)) with hev | hodd
      · rw [hev.neg_one_pow, one_mul] at hsa hsb; nlinarith
      · rw [hodd.neg_one_pow, neg_one_mul] at hsa hsb; nlinarith
    have hne_a : P.eval a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    have hne_b : P.eval b ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
    rcases lt_or_gt_of_ne hne_a with ha_neg | ha_pos
    · obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hab.le P.continuous.continuousOn
        ⟨ha_neg.le, (by nlinarith : 0 < P.eval b).le⟩
      have hz0' : P.eval z = 0 := hz0
      dsimp only [a] at hne_a; dsimp only [b] at hne_b
      exact ⟨z, ⟨lt_of_le_of_ne hzIcc.1 (fun h ↦ hne_a (by rw [h]; exact hz0')),
        lt_of_le_of_ne hzIcc.2 (fun h ↦ hne_b (by rw [← h]; exact hz0'))⟩, hz0'⟩
    · obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' hab.le P.continuous.continuousOn
        ⟨(by nlinarith : P.eval b < 0).le, ha_pos.le⟩
      have hz0' : P.eval z = 0 := hz0
      dsimp only [a] at hne_a; dsimp only [b] at hne_b
      exact ⟨z, ⟨lt_of_le_of_ne hzIcc.1 (fun h ↦ hne_a (by rw [h]; exact hz0')),
        lt_of_le_of_ne hzIcc.2 (fun h ↦ hne_b (by rw [← h]; exact hz0'))⟩, hz0'⟩
  choose z hz_Ioo hz_eval using hex
  have hz_mono : StrictMono z := fun i j hij ↦ by
    have hle : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) ≤ ⟨j.1, by omega⟩ := by
      change i.1 + 1 ≤ j.1; omega
    exact lt_of_lt_of_le (hz_Ioo i).2 (lt_of_le_of_lt (ht_mono.monotone hle) (hz_Ioo j).1).le
  have hz_root : ∀ i : Fin n, ∃ j : Fin n, jacobiZero α β n j = z i := fun i ↦
    (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
      ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mpr (hz_eval i))
  choose φ hφ using hz_root
  have hφ_mono : StrictMono φ := fun i j hij ↦ by
    by_contra hle; push Not at hle
    have := (strictMono_jacobiZero hα hβ n).monotone hle
    rw [hφ i, hφ j] at this; exact not_lt_of_ge this (hz_mono hij)
  have heq : jacobiZero α β n k = z k := by simpa [strictMono_fin_eq_id hφ_mono k] using hφ k
  rw [heq]; exact hz_Ioo k

private lemma sign_alt_and_interlace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∀ n : ℕ,
      (∀ j : Fin (n + 1),
        0 < (-1 : ℝ) ^ (n - j.1) * (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) j)) ∧
      (∀ k : Fin n,
        jacobiZero α β (n + 1) ⟨k.1, by omega⟩ < jacobiZero α β n k ∧
        jacobiZero α β n k < jacobiZero α β (n + 1) ⟨k.1 + 1, by omega⟩)
  | 0 => ⟨fun j ↦ by simp, fun k ↦ Fin.elim0 k⟩
  | n + 1 => by
    obtain ⟨hsign_prev, _⟩ := sign_alt_and_interlace hα hβ n
    let t : Fin (n + 3) → ℝ := fun m ↦
      if hm0 : m.1 = 0 then -1
      else if hmn : m.1 ≤ n + 1 then jacobiZero α β (n + 1) ⟨m.1 - 1, by omega⟩
      else 1
    have ht_mono : StrictMono t := fun a b hab ↦ by
      change a.1 < b.1 at hab; dsimp only [t]
      split_ifs with ha0 han hb0 hbn hbn'
      · omega
      · exact (jacobiZero_mem_Ioo hα hβ (n + 1) ⟨b.1 - 1, by omega⟩).1
      · norm_num
      · omega
      · exact strictMono_jacobiZero hα hβ (n + 1) (by change a.1 - 1 < b.1 - 1; omega)
      · exact (jacobiZero_mem_Ioo hα hβ (n + 1) ⟨a.1 - 1, by omega⟩).2
      · omega
      · omega
      · omega
    have ht_sign : ∀ m : Fin (n + 3),
        0 < (-1 : ℝ) ^ (n + 2 - m.1) * (jacobiPoly ℝ α β (n + 2)).eval (t m) := fun m ↦ by
      dsimp only [t]; split_ifs with hm0 hmn
      · rw [hm0, Nat.sub_zero]; exact eval_neg_one_jacobiPoly_sign α hβ (n + 2)
      · let j : Fin (n + 1) := ⟨m.1 - 1, by omega⟩
        have hrec := congrArg (eval (jacobiZero α β (n + 1) j))
          (jacobiPoly_three_term_cleared ℝ α β n)
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X,
          eval_jacobiZero hα hβ (n + 1) j, mul_zero, zero_sub] at hrec
        have hc_lhs : 0 < 2 * ((n : ℝ) + 2) * ((n : ℝ) + α + β + 2) *
            (2 * (n : ℝ) + α + β + 2) :=
          mul_pos (mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hc_rhs : 0 < 2 * ((n : ℝ) + 1 + α) * ((n : ℝ) + 1 + β) *
            (2 * (n : ℝ) + α + β + 4) :=
          mul_pos (mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [show n + 2 - m.1 = (n - j.1) + 1 by dsimp [j]; omega, pow_succ', neg_one_mul, neg_mul]
        have hmul_rec := congrArg ((-1 : ℝ) ^ (n - j.1) * ·) hrec
        have hprod : (2 * ((n : ℝ) + 2) * ((n : ℝ) + α + β + 2) * (2 * (n : ℝ) + α + β + 2)) *
            (-((-1 : ℝ) ^ (n - j.1) *
              (jacobiPoly ℝ α β (n + 2)).eval (jacobiZero α β (n + 1) j))) =
            (2 * ((n : ℝ) + 1 + α) * ((n : ℝ) + 1 + β) * (2 * (n : ℝ) + α + β + 4)) *
            ((-1 : ℝ) ^ (n - j.1) * (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) j)) := by
          linear_combination -hmul_rec
        exact pos_of_mul_pos_right (hprod ▸ mul_pos hc_rhs (hsign_prev j)) hc_lhs.le
      · rw [show m.1 = n + 2 by omega, Nat.sub_self, pow_zero, one_mul]
        exact eval_one_jacobiPoly_pos hα β (n + 2)
    have hinter := jacobiZero_mem_Ioo_of_alternating hα hβ ht_mono ht_sign
    have hbounds : ∀ r : Fin (n + 1),
        jacobiZero α β (n + 2) ⟨r.1, by omega⟩ < jacobiZero α β (n + 1) r ∧
        jacobiZero α β (n + 1) r < jacobiZero α β (n + 2) ⟨r.1 + 1, by omega⟩ := fun r ↦ by
      have hR := (hinter ⟨r.1, by omega⟩).2
      have hL := (hinter ⟨r.1 + 1, by omega⟩).1
      have ht_eq : t ⟨r.1 + 1, by omega⟩ = jacobiZero α β (n + 1) r := by
        dsimp only [t]
        simp only [show r.1 + 1 ≠ 0 by omega, ↓reduceDIte, show r.1 + 1 ≤ n + 1 by omega]
        congr 1
      rw [ht_eq] at hR hL; exact ⟨hR, hL⟩
    refine ⟨fun j ↦ sign_eval_jacobiPoly_between_zeros hα hβ (by omega : j.1 ≤ n + 1)
      (fun k hkj ↦ lt_of_lt_of_le (hbounds k).2
        ((strictMono_jacobiZero hα hβ (n + 2)).monotone (by change k.1 + 1 ≤ j.1; omega)))
      (fun k hjk ↦ lt_of_le_of_lt
        ((strictMono_jacobiZero hα hβ (n + 2)).monotone (by change j.1 ≤ k.1; omega))
        (hbounds k).1), hbounds⟩

/-- Strict root interlacing between `jacobiPoly ℝ α β n` and `jacobiPoly ℝ α β (n + 1)` for
`-1 < α` and `-1 < β`. -/
theorem jacobiZero_interlace_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    jacobiZero α β (n + 1) ⟨k.1, by omega⟩ < jacobiZero α β n k ∧
      jacobiZero α β n k < jacobiZero α β (n + 1) ⟨k.1 + 1, by omega⟩ :=
  (sign_alt_and_interlace hα hβ n).2 k

/-- Strict increase `jacobiLargestZero α β n < jacobiLargestZero α β (n + 1)` for `-1 < α`,
`-1 < β`, and `1 ≤ n`. -/
theorem jacobiLargestZero_lt_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} (hn : 1 ≤ n) :
    jacobiLargestZero α β n < jacobiLargestZero α β (n + 1) := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n + 1 := by omega
  rw [jacobiLargestZero_def, jacobiLargestZero_def]
  simp only [hn0, hn1, ↓reduceDIte]
  convert (jacobiZero_interlace_succ hα hβ n ⟨n - 1, by omega⟩).2 using 2; ext; dsimp; omega

/-- Explicit degree-two interior extremum `jacobiExtremum γ (γ - 1) 2 1 = -1 / (2 * γ + 3)` for
`-1 < γ`. -/
theorem jacobiExtremum_two_one_sub_one {γ : ℝ} (hγ : -1 < γ) :
    jacobiExtremum γ (γ - 1) 2 1 = -1 / (2 * γ + 3) := by
  rw [jacobiExtremum_one_of_two_le γ (γ - 1) le_rfl, show 2 - 1 = 1 by rfl,
    jacobiLargestZero_one (by linarith) (by linarith)]
  congr 1 <;> ring

private lemma eval_normalizedJacobiPoly_shift_at_extremum_eq_zero {γ : ℝ} (hγ : -1 < γ)
    {m : ℕ} (hm : 2 ≤ m) :
    (normalizedJacobiPoly (γ + 1) γ (m - 1)).eval (jacobiExtremum γ (γ - 1) m 1) = 0 := by
  rw [jacobiExtremum_one_of_two_le γ (γ - 1) hm, show γ - 1 + 1 = γ by ring,
    eval_normalizedJacobiPoly, eval_jacobiLargestZero (by linarith) hγ (by omega), zero_div]

/-- At `z(γ, m) = jacobiExtremum γ (γ - 1) m 1` (`-1 < γ`, `2 ≤ m`), the consecutive normalized
ultraspherical polynomials `p_m^{(γ, γ)}` and `p_{m - 1}^{(γ, γ)}` agree. -/
theorem eval_normalizedJacobiPoly_ultraspherical_eq_pred_at_extremum {γ : ℝ} (hγ : -1 < γ)
    {m : ℕ} (hm : 2 ≤ m) :
    (normalizedJacobiPoly γ γ m).eval (jacobiExtremum γ (γ - 1) m 1) =
      (normalizedJacobiPoly γ γ (m - 1)).eval (jacobiExtremum γ (γ - 1) m 1) := by
  have h := congrArg (eval (jacobiExtremum γ (γ - 1) m 1))
    (normalizedJacobiPoly_ultraspherical_sub_pred hγ (by omega : 1 ≤ m))
  simp only [eval_sub, eval_mul, eval_neg, eval_C, eval_one, eval_X,
    eval_normalizedJacobiPoly_shift_at_extremum_eq_zero hγ hm, mul_zero] at h
  exact sub_eq_zero.mp h

/-- At `z(γ, m) = jacobiExtremum γ (γ - 1) m 1` (`-1 < γ`, `2 ≤ m`), `p_m^{(γ, γ - 1)}` equals
`p_m^{(γ, γ)}`. -/
theorem eval_normalizedJacobiPoly_sub_one_eq_ultraspherical_at_extremum {γ : ℝ} (hγ : -1 < γ)
    {m : ℕ} (hm : 2 ≤ m) :
    (normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1) =
      (normalizedJacobiPoly γ γ m).eval (jacobiExtremum γ (γ - 1) m 1) := by
  have h := congrArg (eval (jacobiExtremum γ (γ - 1) m 1))
    (normalizedJacobiPoly_param_shift_beta hγ (by omega : 1 ≤ m))
  simp only [eval_add, eval_mul, eval_C,
    ← eval_normalizedJacobiPoly_ultraspherical_eq_pred_at_extremum hγ hm] at h
  rw [h, ← add_mul]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : ((m : ℝ) + 2 * γ) / (2 * ((m : ℝ) + γ)) + (m : ℝ) / (2 * ((m : ℝ) + γ)) = 1 := by
    field_simp [(by linarith : (m : ℝ) + γ ≠ 0)]; ring
  rw [hc, one_mul]

private lemma sign_alt_jacobiPoly_shift_at_ultraspherical_zero {γ : ℝ} (hγ : -1 < γ) (n : ℕ)
    (j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - j.1) *
      (jacobiPoly ℝ (γ + 1) γ n).eval (jacobiZero γ γ (n + 1) j) := by
  have hγ1 : -1 < γ + 1 := by linarith
  have hd := congrArg (eval (jacobiZero γ γ (n + 1) j))
    (normalizedJacobiPoly_ultraspherical_sub_pred hγ (by omega : 1 ≤ n + 1))
  simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_neg, eval_C, eval_one, eval_X,
    eval_normalizedJacobiPoly γ γ (n + 1), eval_jacobiZero hγ hγ (n + 1) j, zero_div,
    zero_sub] at hd
  rw [neg_mul, neg_mul] at hd
  have heq := neg_inj.mp hd
  have hprev_norm : 0 < (-1 : ℝ) ^ (n - j.1) *
      (normalizedJacobiPoly γ γ n).eval (jacobiZero γ γ (n + 1) j) := by
    rw [eval_normalizedJacobiPoly, ← mul_div_assoc]
    exact div_pos ((sign_alt_and_interlace hγ hγ n).1 j) (eval_one_jacobiPoly_pos hγ γ n)
  have hc_pos : 0 < ((((n + 1 : ℕ) : ℝ) + γ) / (γ + 1)) * (1 - jacobiZero γ γ (n + 1) j) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_pos (div_pos (by push_cast; linarith) (by linarith))
      (sub_pos.mpr (jacobiZero_mem_Ioo hγ hγ (n + 1) j).2)
  have hprod_eq : ((((n + 1 : ℕ) : ℝ) + γ) / (γ + 1) * (1 - jacobiZero γ γ (n + 1) j)) *
      ((-1 : ℝ) ^ (n - j.1) *
        (normalizedJacobiPoly (γ + 1) γ n).eval (jacobiZero γ γ (n + 1) j)) =
      (-1 : ℝ) ^ (n - j.1) *
        (normalizedJacobiPoly γ γ n).eval (jacobiZero γ γ (n + 1) j) := by
    rw [heq]; ring
  have hnorm_pos := pos_of_mul_pos_right (hprod_eq.symm ▸ hprev_norm) hc_pos.le
  rw [eval_normalizedJacobiPoly, ← mul_div_assoc] at hnorm_pos
  have hp1 := eval_one_jacobiPoly_pos hγ1 γ n
  have hres := mul_pos hnorm_pos hp1
  rwa [div_mul_cancel₀ _ hp1.ne'] at hres

/-- For `-1 < γ` and `2 ≤ m`, `z(γ, m) = jacobiExtremum γ (γ - 1) m 1` lies strictly between the
second-largest zero `r_{m - 2}` and the largest zero `r_{m - 1}` of `jacobiPoly ℝ γ γ m`. -/
theorem jacobiExtremum_sub_one_mem_Ioo_ultraspherical_zeros {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) :
    jacobiZero γ γ m ⟨m - 2, by omega⟩ < jacobiExtremum γ (γ - 1) m 1 ∧
      jacobiExtremum γ (γ - 1) m 1 < jacobiLargestZero γ γ m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  have hγ1 : -1 < γ + 1 := by linarith
  have hloc := jacobiZero_mem_Ioo_of_alternating hγ1 hγ (strictMono_jacobiZero hγ hγ (n + 2))
    (sign_alt_jacobiPoly_shift_at_ultraspherical_zero hγ (n + 1)) ⟨n, by omega⟩
  rw [jacobiExtremum_one_of_two_le γ (γ - 1) (by omega), show γ - 1 + 1 = γ by ring,
    show n + 2 - 1 = n + 1 from rfl, jacobiLargestZero_def, jacobiLargestZero_def]
  simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  exact hloc

/-- Strict ordering `z(γ, m) < z(γ, m + 1) < jacobiLargestZero γ γ m` for `-1 < γ` and `2 ≤ m`. -/
theorem jacobiExtremum_sub_one_lt_succ_and_largestZero {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) :
    jacobiExtremum γ (γ - 1) m 1 < jacobiExtremum γ (γ - 1) (m + 1) 1 ∧
      jacobiExtremum γ (γ - 1) (m + 1) 1 < jacobiLargestZero γ γ m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  have hγ1 : -1 < γ + 1 := by linarith
  refine ⟨by
    rw [jacobiExtremum_one_of_two_le γ (γ - 1) (by omega),
      jacobiExtremum_one_of_two_le γ (γ - 1) (by omega),
      show γ - 1 + 1 = γ by ring, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
    exact jacobiLargestZero_lt_succ hγ1 hγ (by omega), ?_⟩
  let rmax := jacobiLargestZero γ γ (n + 2)
  have hrmax_eq : rmax = jacobiZero γ γ (n + 2) ⟨n + 1, by omega⟩ := by
    dsimp [rmax]; rw [jacobiLargestZero_def]; simp
  have hinter := jacobiZero_interlace_succ hγ hγ (n + 2) ⟨n + 1, by omega⟩
  rw [← hrmax_eq] at hinter
  have hp_succ_neg : (normalizedJacobiPoly γ γ (n + 3)).eval rmax < 0 := by
    have hs := sign_eval_normalizedJacobiPoly_between_zeros hγ hγ (by omega : n + 2 ≤ n + 3)
      (x := rmax)
      (fun k hk ↦ lt_of_le_of_lt
        ((strictMono_jacobiZero hγ hγ (n + 3)).monotone (by change k.1 ≤ n + 1; omega)) hinter.1)
      (fun k hk ↦ by
        have hkm : k = ⟨n + 2, by omega⟩ := by ext; dsimp; omega
        rw [hkm]; exact hinter.2)
    rw [show n + 3 - (n + 2) = 1 by omega, pow_one, neg_one_mul] at hs; linarith
  have hsub := congrArg (eval (jacobiLargestZero γ γ (n + 2)))
    (normalizedJacobiPoly_ultraspherical_sub_pred hγ (by omega : 1 ≤ n + 3))
  rw [show n + 3 - 1 = n + 2 from rfl] at hsub
  simp only [eval_sub, eval_mul, eval_neg, eval_C, eval_one, eval_X,
    eval_normalizedJacobiPoly γ γ (n + 2), eval_jacobiLargestZero hγ hγ (Nat.succ_pos _),
    zero_div, sub_zero] at hsub
  change (normalizedJacobiPoly γ γ (n + 3)).eval rmax = _ at hsub
  have hc_pos : 0 < ((((n + 3 : ℕ) : ℝ) + γ) / (γ + 1)) * (1 - rmax) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_pos (div_pos (by push_cast; linarith) (by linarith))
      (sub_pos.mpr (jacobiLargestZero_mem_Ioo hγ hγ (Nat.succ_pos _)).2)
  have hq_rmax_pos : 0 < (jacobiPoly ℝ (γ + 1) γ (n + 2)).eval rmax := by
    rw [neg_mul, neg_mul] at hsub
    have hmul : ((((n + 3 : ℕ) : ℝ) + γ) / (γ + 1) * (1 - rmax)) *
        (normalizedJacobiPoly (γ + 1) γ (n + 2)).eval rmax =
        -(normalizedJacobiPoly γ γ (n + 3)).eval rmax := by linarith
    have hnorm := pos_of_mul_pos_right (hmul.symm ▸ neg_pos.mpr hp_succ_neg) hc_pos.le
    rw [eval_normalizedJacobiPoly] at hnorm
    have hp1 := eval_one_jacobiPoly_pos hγ1 γ (n + 2)
    have hres := mul_pos hnorm hp1
    rwa [div_mul_cancel₀ _ hp1.ne'] at hres
  let t : Fin (n + 3) → ℝ := fun j ↦
    if hj : j.1 < n + 2 then jacobiZero γ γ (n + 3) ⟨j.1, by omega⟩ else rmax
  have ht_mono : StrictMono t := fun a b hab ↦ by
    change a.1 < b.1 at hab; dsimp only [t]
    split_ifs with ha hb hb'
    · exact strictMono_jacobiZero hγ hγ (n + 3) (by change a.1 < b.1; exact hab)
    · exact lt_of_le_of_lt
        ((strictMono_jacobiZero hγ hγ (n + 3)).monotone (by change a.1 ≤ n + 1; omega)) hinter.1
    · omega
    · omega
  have ht_sign : ∀ j : Fin (n + 3),
      0 < (-1 : ℝ) ^ (n + 2 - j.1) * (jacobiPoly ℝ (γ + 1) γ (n + 2)).eval (t j) := fun j ↦ by
    dsimp only [t]; split_ifs with hj
    · exact sign_alt_jacobiPoly_shift_at_ultraspherical_zero hγ (n + 2) ⟨j.1, by omega⟩
    · rw [show j.1 = n + 2 by omega, Nat.sub_self, pow_zero, one_mul]; exact hq_rmax_pos
  have hloc := (jacobiZero_mem_Ioo_of_alternating hγ1 hγ ht_mono ht_sign ⟨n + 1, by omega⟩).2
  have ht_end : t ⟨(n + 1) + 1, by omega⟩ = rmax := by simp [t]
  rw [ht_end] at hloc
  rw [jacobiExtremum_one_of_two_le γ (γ - 1) (by omega), show γ - 1 + 1 = γ by ring,
    Nat.add_sub_cancel, jacobiLargestZero_def]
  simp only [Nat.succ_pos, ↓reduceDIte]
  exact hloc

/-- Strict negativity `(normalizedJacobiPoly γ γ m).eval u < 0` on the entire interval
`[z(γ, m), z(γ, m + 1)]` for `-1 < γ` and `2 ≤ m`. -/
theorem eval_normalizedJacobiPoly_ultraspherical_neg_on_Icc {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Icc (jacobiExtremum γ (γ - 1) m 1) (jacobiExtremum γ (γ - 1) (m + 1) 1)) :
    (normalizedJacobiPoly γ γ m).eval u < 0 := by
  have hL : jacobiZero γ γ m ⟨m - 2, by omega⟩ < u :=
    lt_of_lt_of_le (jacobiExtremum_sub_one_mem_Ioo_ultraspherical_zeros hγ hm).1 hu.1
  have hR : u < jacobiLargestZero γ γ m :=
    lt_of_le_of_lt hu.2 (jacobiExtremum_sub_one_lt_succ_and_largestZero hγ hm).2
  have hm0 : 0 < m := by omega
  rw [jacobiLargestZero_def] at hR; simp only [hm0, ↓reduceDIte] at hR
  have hs := sign_eval_normalizedJacobiPoly_between_zeros hγ hγ (by omega : m - 1 ≤ m) (x := u)
    (fun k hk ↦ lt_of_le_of_lt
      ((strictMono_jacobiZero hγ hγ m).monotone (by change k.1 ≤ m - 2; omega)) hL)
    (fun k hk ↦ by have hkm : k = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
                   rwa [hkm])
  rw [show m - (m - 1) = 1 by omega, pow_one, neg_one_mul] at hs; linarith

/-- Strict negativity `(normalizedJacobiPoly γ (γ - 1) m).eval (z(γ, m)) < 0` (`-1 < γ`, `2 ≤ m`).
-/
theorem eval_normalizedJacobiPoly_sub_one_extremum_neg {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) :
    (normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1) < 0 := by
  rw [eval_normalizedJacobiPoly_sub_one_eq_ultraspherical_at_extremum hγ hm]
  exact eval_normalizedJacobiPoly_ultraspherical_neg_on_Icc hγ hm
    ⟨le_rfl, (jacobiExtremum_sub_one_lt_succ_and_largestZero hγ hm).1.le⟩

/-- Signed modulus identity
`p_m^{(γ, γ - 1)}(z(γ, m)) = -|p_m^{(γ, γ - 1)}(z(γ, m))|` for `-1 < γ` and `2 ≤ m`. -/
theorem eval_normalizedJacobiPoly_sub_one_extremum_eq_neg_abs {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) :
    (normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1) =
      -|(normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1)| := by
  rw [abs_of_neg (eval_normalizedJacobiPoly_sub_one_extremum_neg hγ hm), neg_neg]

/-- Quasiconvexity / maximum-principle bound on `[z(γ, m), z(γ, m + 1)]`: for `-1 < γ`, `2 ≤ m`,
and `u ∈ [z(γ, m), z(γ, m + 1)]`,
`p_m^{(γ, γ)}(u) ≤ max (p_m^{(γ, γ - 1)}(z(γ, m))) (p_{m + 1}^{(γ, γ - 1)}(z(γ, m + 1)))`. -/
theorem eval_normalizedJacobiPoly_ultraspherical_le_max_endpoints {γ : ℝ} (hγ : -1 < γ) {m : ℕ}
    (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Icc (jacobiExtremum γ (γ - 1) m 1) (jacobiExtremum γ (γ - 1) (m + 1) 1)) :
    (normalizedJacobiPoly γ γ m).eval u ≤
      max ((normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1))
        ((normalizedJacobiPoly γ (γ - 1) (m + 1)).eval (jacobiExtremum γ (γ - 1) (m + 1) 1)) := by
  let zm := jacobiExtremum γ (γ - 1) m 1
  let zm1 := jacobiExtremum γ (γ - 1) (m + 1) 1
  let P := normalizedJacobiPoly γ γ m
  let f : ℝ → ℝ := fun t ↦ P.eval t
  have hlt_z : zm < zm1 := (jacobiExtremum_sub_one_lt_succ_and_largestZero hγ hm).1
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hlt_z.le) P.continuous.continuousOn
  have hux₀ : f u ≤ f x₀ := isMaxOn_iff.mp hx₀_max u hu
  rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hgt
  · refine hux₀.trans (le_trans ?_ (le_max_left _ _))
    dsimp only [f, P, zm]
    rw [eval_normalizedJacobiPoly_sub_one_eq_ultraspherical_at_extremum hγ hm]
  · rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hlt
    · refine hux₀.trans (le_trans ?_ (le_max_right _ _))
      dsimp only [f, P, zm1]
      rw [eval_normalizedJacobiPoly_sub_one_eq_ultraspherical_at_extremum hγ (by omega : 2 ≤ m + 1),
        eval_normalizedJacobiPoly_ultraspherical_eq_pred_at_extremum hγ (by omega : 2 ≤ m + 1),
        Nat.add_sub_cancel]
    · exfalso
      have hloc : IsLocalMax f x₀ := hx₀_max.isLocalMax (Icc_mem_nhds hgt hlt)
      have hdf_eq : deriv f = fun t ↦ P.derivative.eval t :=
        _root_.funext fun t ↦ (P.hasDerivAt t).deriv
      have hddf_eq : deriv (deriv f) = fun t ↦ P.derivative.derivative.eval t := by
        rw [hdf_eq]; exact _root_.funext fun t ↦ (P.derivative.hasDerivAt t).deriv
      have hdf0 : P.derivative.eval x₀ = 0 := by
        rw [← congrFun hdf_eq x₀]; exact hloc.deriv_eq_zero
      have hddf_le : P.derivative.derivative.eval x₀ ≤ 0 := by
        rw [← congrFun hddf_eq x₀]
        exact TauCeti.deriv_deriv_nonpos_of_isLocalMax P.continuous.continuousAt hloc
      have hzm_Ioo : zm ∈ Set.Ioo (-1 : ℝ) 1 := by
        dsimp only [zm]
        rw [jacobiExtremum_one_of_two_le γ (γ - 1) hm, show γ - 1 + 1 = γ by ring]
        exact jacobiLargestZero_mem_Ioo (by linarith) hγ (by omega)
      have hzm1_Ioo : zm1 ∈ Set.Ioo (-1 : ℝ) 1 := by
        dsimp only [zm1]
        rw [jacobiExtremum_one_of_two_le γ (γ - 1) (by omega), show γ - 1 + 1 = γ by ring]
        exact jacobiLargestZero_mem_Ioo (by linarith) hγ (by omega)
      have h1x2 : 0 < 1 - x₀ ^ 2 := by
        nlinarith [lt_trans hzm_Ioo.1 hgt, lt_trans hlt hzm1_Ioo.2]
      have hfx₀_neg : P.eval x₀ < 0 :=
        eval_normalizedJacobiPoly_ultraspherical_neg_on_Icc hγ hm hx₀_mem
      have hode := congrArg (eval x₀) (normalizedJacobiPoly_ode hγ γ m)
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C,
        eval_zero] at hode
      change (1 - x₀ ^ 2) * P.derivative.derivative.eval x₀ +
        (γ - γ - (γ + γ + 2) * x₀) * P.derivative.eval x₀ +
        (m : ℝ) * ((m : ℝ) + γ + γ + 1) * P.eval x₀ = 0 at hode
      rw [hdf0, mul_zero, add_zero] at hode
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have heig_pos : 0 < (m : ℝ) * ((m : ℝ) + γ + γ + 1) := mul_pos (by linarith) (by linarith)
      linarith [mul_neg_of_pos_of_neg heig_pos hfx₀_neg,
        mul_nonpos_of_nonneg_of_nonpos h1x2.le hddf_le]

/-- Ordering and monotonicity comparison between `z(γ, m) = jacobiExtremum γ (γ - 1) m 1` and
`w_m = jacobiExtremum γ γ m 1` (`-1 < γ`, `2 ≤ m`). -/
theorem jacobiExtremum_sub_one_lt_ultraspherical {γ : ℝ} (hγ : -1 < γ) {m : ℕ} (hm : 2 ≤ m) :
    jacobiExtremum γ (γ - 1) m 1 < jacobiExtremum γ γ m 1 ∧
      (normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ (γ - 1) m 1) ≤
        (normalizedJacobiPoly γ (γ - 1) m).eval (jacobiExtremum γ γ m 1) := by
  let zm := jacobiExtremum γ (γ - 1) m 1
  let wm := jacobiExtremum γ γ m 1
  have hγ1 : -1 < γ + 1 := by linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hzm_Ioo : zm ∈ Set.Ioo (-1 : ℝ) 1 := by
    dsimp only [zm]
    rw [jacobiExtremum_one_of_two_le γ (γ - 1) hm, show γ - 1 + 1 = γ by ring]
    exact jacobiLargestZero_mem_Ioo hγ1 hγ (by omega)
  have hder_zm_rel := congrArg (eval (jacobiExtremum γ (γ - 1) m 1))
    (one_add_X_mul_derivative_normalizedJacobiPoly_ultraspherical hγ (by omega : 1 ≤ m))
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_C,
    eval_normalizedJacobiPoly_shift_at_extremum_eq_zero hγ hm, mul_zero] at hder_zm_rel
  have hp_zm_neg : (normalizedJacobiPoly γ γ m).eval zm < 0 :=
    eval_normalizedJacobiPoly_ultraspherical_neg_on_Icc hγ hm
      ⟨le_rfl, (jacobiExtremum_sub_one_lt_succ_and_largestZero hγ hm).1.le⟩
  have hder_zm_neg : (normalizedJacobiPoly γ γ m).derivative.eval zm < 0 := by
    have h1zm : 0 < 1 + zm := by linarith [hzm_Ioo.1]
    have hprod_neg : (1 + zm) * (normalizedJacobiPoly γ γ m).derivative.eval zm < 0 := by
      have : (1 + zm) * (normalizedJacobiPoly γ γ m).derivative.eval zm =
          (m : ℝ) * (normalizedJacobiPoly γ γ m).eval zm := sub_eq_zero.mp hder_zm_rel
      rw [this]; exact mul_neg_of_pos_of_neg (by linarith) hp_zm_neg
    exact neg_of_mul_neg_right hprod_neg h1zm.le
  have hlt_zw : zm < wm := by
    by_contra hge; push Not at hge
    have hwm_eq : wm = jacobiZero (γ + 1) (γ + 1) (m - 1) ⟨m - 1 - 1, by omega⟩ := by
      dsimp only [wm]
      rw [jacobiExtremum_one_of_two_le γ γ hm, jacobiLargestZero_def]
      have hm1 : 0 < m - 1 := by omega
      simp only [hm1, ↓reduceDIte]
    have hd_shift : (normalizedJacobiPoly γ γ m).derivative =
        C ((((m - 1 : ℕ) : ℝ) + 1) * (((m - 1 : ℕ) : ℝ) + γ + γ + 2) / (2 * (γ + 1))) *
          normalizedJacobiPoly (γ + 1) (γ + 1) (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact derivative_normalizedJacobiPoly_succ hγ γ (m - 1)
    have hc_pos : 0 < (((m - 1 : ℕ) : ℝ) + 1) *
        (((m - 1 : ℕ) : ℝ) + γ + γ + 2) / (2 * (γ + 1)) := by
      have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    rcases eq_or_lt_of_le hge with h_eq | h_gt
    · have hd0 : (normalizedJacobiPoly γ γ m).derivative.eval wm = 0 :=
        eval_derivative_normalizedJacobiPoly_jacobiExtremum hγ hγ le_rfl (by omega)
      change (normalizedJacobiPoly γ γ m).derivative.eval zm < 0 at hder_zm_neg
      rw [← h_eq, hd0] at hder_zm_neg; exact lt_irrefl 0 hder_zm_neg
    · have hpos_q := eval_pos_normalizedJacobiPoly_of_gt_zeros hγ1 hγ1 (m - 1) (x := zm)
        (fun k ↦ lt_of_le_of_lt ((strictMono_jacobiZero hγ1 hγ1 (m - 1)).monotone
          (by change k.1 ≤ m - 1 - 1; omega)) (hwm_eq ▸ h_gt))
      have hd_pos : 0 < (normalizedJacobiPoly γ γ m).derivative.eval zm := by
        rw [hd_shift, eval_mul, eval_C]; exact mul_pos hc_pos hpos_q
      linarith
  refine ⟨hlt_zw, ?_⟩
  let Q := normalizedJacobiPoly γ (γ - 1) m
  have hQ_shift : Q.derivative =
      C ((((m - 1 : ℕ) : ℝ) + 1) * (((m - 1 : ℕ) : ℝ) + γ + (γ - 1) + 2) / (2 * (γ + 1))) *
        normalizedJacobiPoly (γ + 1) γ (m - 1) := by
    dsimp only [Q]; conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [derivative_normalizedJacobiPoly_succ hγ (γ - 1) (m - 1), show γ - 1 + 1 = γ by ring]
  have hcQ_pos : 0 < (((m - 1 : ℕ) : ℝ) + 1) *
      (((m - 1 : ℕ) : ℝ) + γ + (γ - 1) + 2) / (2 * (γ + 1)) := by
    have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hzm_root : zm = jacobiZero (γ + 1) γ (m - 1) ⟨m - 1 - 1, by omega⟩ := by
    dsimp only [zm]
    rw [jacobiExtremum_one_of_two_le γ (γ - 1) hm, show γ - 1 + 1 = γ by ring,
      jacobiLargestZero_def]
    have hm1 : 0 < m - 1 := by omega
    simp only [hm1, ↓reduceDIte]
  have hmono : StrictMonoOn (fun t ↦ Q.eval t) (Set.Ici zm) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici zm) Q.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(Q.hasDerivAt x).deriv, hQ_shift, eval_mul, eval_C]
    exact mul_pos hcQ_pos (eval_pos_normalizedJacobiPoly_of_gt_zeros hγ1 hγ (m - 1) fun k ↦
      lt_of_le_of_lt ((strictMono_jacobiZero hγ1 hγ (m - 1)).monotone
        (by change k.1 ≤ m - 1 - 1; omega)) (hzm_root ▸ hx))
  exact (hmono (Set.mem_Ici.mpr le_rfl) hlt_zw.le hlt_zw).le

/-- Convergence `jacobiExtremum γ (γ - 1) m 1 → 1` as `m → ∞` for `-1 < γ`. -/
theorem tendsto_jacobiExtremum_sub_one_one {γ : ℝ} (hγ : -1 < γ) :
    Tendsto (fun m : ℕ ↦ jacobiExtremum γ (γ - 1) m 1) atTop (𝓝 1) := by
  have hsub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩
  refine ((tendsto_jacobiLargestZero_one (α := γ + 1) (β := γ)
    (by linarith) hγ (by linarith)).comp hsub).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  dsimp only [Function.comp_apply]
  rw [jacobiExtremum_one_of_two_le γ (γ - 1) hm, show γ - 1 + 1 = γ by ring]

/-- Every `u ∈ [-1 / (2 * γ + 3), 1)` lies in `[z(γ, m), z(γ, m + 1)]` for some `2 ≤ m` (`-1 < γ`).
-/
theorem exists_mem_Icc_jacobiExtremum_sub_one {γ : ℝ} (hγ : -1 < γ) {u : ℝ}
    (hu : u ∈ Set.Ico (-1 / (2 * γ + 3)) 1) :
    ∃ m ≥ 2,
      u ∈ Set.Icc (jacobiExtremum γ (γ - 1) m 1) (jacobiExtremum γ (γ - 1) (m + 1) 1) := by
  classical
  let z : ℕ → ℝ := fun m ↦ jacobiExtremum γ (γ - 1) m 1
  have hz2 : z 2 ≤ u := by dsimp only [z]; rw [jacobiExtremum_two_one_sub_one hγ]; exact hu.1
  obtain ⟨M, huM, hM_ge⟩ := (((tendsto_jacobiExtremum_sub_one_one hγ).eventually
    (eventually_gt_nhds hu.2)).and (eventually_ge_atTop 3)).exists
  have hex : ∃ k : ℕ, 3 ≤ k ∧ u < z k := ⟨M, hM_ge, huM⟩
  let k₀ := Nat.find hex
  have hk₀_spec : 3 ≤ k₀ ∧ u < z k₀ := Nat.find_spec hex
  have hm_ge : 2 ≤ k₀ - 1 := by omega
  have hle_prev : z (k₀ - 1) ≤ u := by
    rcases eq_or_lt_of_le hm_ge with heq | hgt
    · rwa [← heq]
    · by_contra hlt; push Not at hlt
      exact Nat.find_min hex (by omega : k₀ - 1 < k₀) ⟨by omega, hlt⟩
  refine ⟨k₀ - 1, hm_ge, hle_prev, ?_⟩
  rw [show k₀ - 1 + 1 = k₀ by omega]; exact hk₀_spec.2.le

end DeOliveiraFilhoReduction

end Polynomial

end Papers.arxiv_2608_01404
