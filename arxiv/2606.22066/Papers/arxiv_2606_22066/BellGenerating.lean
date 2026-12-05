module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "A Bessel-zero
   obstruction to hyperbolic complete monotonicity of noncentral chi-square densities",
   arXiv:2606.22066, https://arxiv.org/abs/2606.22066. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv


/-!
# Complete Exponential Bell Polynomials, Laguerre Coefficients, and Bessel-Zero Obstruction

This module develops the algebraic and analytic machinery governing the small-`u` hyperbolic
derivative obstruction:

1. **Complete exponential Bell polynomials** `completeBellPoly n x`: recursive definition over
   commutative semirings, the exponential derivative formula
   `(exp ∘ g)^{(n)} = (exp ∘ g) · ℬ_n(g', …, g^{(n)})`, weighted homogeneity, and uniform
   small-`u` perturbation estimates.
2. **Analytic logarithm expansion of `₀F₁(; a; z)`**: Taylor coefficients `q_m` of
   `log ₀F₁(; a; z)` near `0` with `q_1 = 1 / a`, and the obstruction sequence
   `d_1 = b (θ / a - 1)`, `d_m = m! q_m (b θ)^m` (`m ≥ 2`).
3. **Signed Bell generating function and generalized Laguerre bridge**
   (`\label{lem:bell-generating}`): entire Taylor identities
   `∑_{n=0}^∞ ℬ_n(d_1, …, d_n) z^n / n! = e^{-bz} ₀F₁(; a; bθz)` and
   `∑_{n=0}^∞ (-1)^n ℬ_n(d_1, …, d_n) t^n / n! = e^{bt} ₀F₁(; a; -bθt)`, together with the
   explicit generalized Laguerre formula
   `(-1)^n ℬ_n(d_1, …, d_n) = (n! b^n / (a)_n) L_n^{(a-1)}(θ)`.
4. **Positive real zero of the signed generator** (`\label{lem:positive-zero}`): using the Bessel
   representation `₀F₁(; a; -x^2 / 4) = Γ(a) (x / 2)^{1 - a} J_{a - 1}(x)` and the first positive
   zero `j_{a - 1, 1} > 0` of `J_{a - 1}`, the explicit point `t_0 = j_{a - 1, 1}^2 / (4 b θ) > 0`
   is a positive real zero of `t ↦ e^{bt} ₀F₁(; a; -bθt)`.

## Main declarations

* `Papers.«arxiv-2606.22066».completeBellPoly`,
  `Papers.«arxiv-2606.22066».completeBellPoly_pow_mul`,
  `Papers.«arxiv-2606.22066».exists_bound_completeBellPoly_sub`,
  `Papers.«arxiv-2606.22066».iteratedDeriv_realExp_comp`,
  `Papers.«arxiv-2606.22066».iteratedDeriv_complexExp_comp`: complete exponential Bell polynomials,
  weighted homogeneity, perturbation bounds, and exponential derivative formulas.
* `Papers.«arxiv-2606.22066».logHypergeometric0F1Coeff`,
  `Papers.«arxiv-2606.22066».logHypergeometric0F1Coeff_one`,
  `Papers.«arxiv-2606.22066».exists_ball_log_hypergeometric0F1`: analytic logarithm Taylor series
  of `₀F₁(; a; z)` near `0`.
* `Papers.«arxiv-2606.22066».bellObstructionSeq`,
  `Papers.«arxiv-2606.22066».hasSum_completeBellPoly_bellObstructionSeq_complex`,
  `Papers.«arxiv-2606.22066».hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq`,
  `Papers.«arxiv-2606.22066».neg_one_pow_completeBellPoly_eq_genLaguerre`,
  `Papers.«arxiv-2606.22066».hasSum_genLaguerre_bellGenerator`: signed Bell generating function and
  generalized Laguerre polynomial coefficient identities.
* `Papers.«arxiv-2606.22066».exists_pos_zero_signedBellGenerator`: existence of a positive real zero
  of `t ↦ e^{bt} ₀F₁(; a; -bθt)` for `a, b, θ > 0`.

## Source correspondence

* `article.tex` (`arXiv:2606.22066`):
  - `\label{eq:log-Fa}`: `logHypergeometric0F1Coeff`, `logHypergeometric0F1Coeff_one`,
    `exists_ball_log_hypergeometric0F1`.
  - `\label{eq:bell-def}`: `completeBellPoly`, `completeBellPoly_zero`, `completeBellPoly_succ`,
    `completeBellPoly_one`, `completeBellPoly_pow_mul`, `exists_bound_completeBellPoly_sub`,
    `iteratedDeriv_realExp_comp`, `iteratedDeriv_complexExp_comp`.
  - `\label{lem:bell-generating}`: `bellObstructionSeq`,
    `hasSum_completeBellPoly_bellObstructionSeq_complex`,
    `hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq`,
    `neg_one_pow_completeBellPoly_eq_genLaguerre`, `hasSum_genLaguerre_bellGenerator`.
  - `\label{lem:positive-zero}`: `exists_pos_zero_signedBellGenerator`.
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial Real Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2606_22066

/-! ### Complete exponential Bell polynomials -/

section BellPoly

variable {R : Type*} [CommSemiring R]

/-- The `n`-th complete exponential Bell polynomial `ℬ_n(x_1, …, x_n)` evaluated on a `1`-indexed
sequence `x : ℕ → R` (with `x 0` unused), defined recursively by `ℬ_0(x) = 1` and
`ℬ_{n + 1}(x) = ∑_{j = 0}^n \binom{n}{j} x_{j + 1} ℬ_{n - j}(x)`. -/
def completeBellPoly : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | n + 1, x =>
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x

/-- Base value `ℬ_0(x) = 1`. -/
@[simp, grind =]
theorem completeBellPoly_zero (x : ℕ → R) : completeBellPoly 0 x = 1 :=
  completeBellPoly.eq_1 x

/-- Recursive recurrence `ℬ_{n + 1}(x) = ∑_{j = 0}^n \binom{n}{j} x_{j + 1} ℬ_{n - j}(x)`. -/
theorem completeBellPoly_succ (n : ℕ) (x : ℕ → R) :
    completeBellPoly (n + 1) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x :=
  completeBellPoly.eq_2 x n

/-- First-order evaluation `ℬ_1(x) = x_1`. -/
@[simp, grind =]
theorem completeBellPoly_one (x : ℕ → R) : completeBellPoly 1 x = x 1 := by
  simp [completeBellPoly_succ]

/-- `completeBellPoly n x` depends only on `x 1, …, x n`. -/
theorem completeBellPoly_congr {n : ℕ} {x y : ℕ → R}
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n → x m = y m) :
    completeBellPoly n x = completeBellPoly n y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [completeBellPoly_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hkm : k - j < k + 1 := by omega
      rw [h (j + 1) (by omega) (by omega),
        ih (k - j) hkm (fun m hm1 hm2 ↦ h m hm1 (by omega))]

/-- Weighted homogeneity: `ℬ_n(u x_1, u^2 x_2, …, u^n x_n) = u^n ℬ_n(x_1, …, x_n)`. -/
theorem completeBellPoly_pow_mul (n : ℕ) (u : R) (x : ℕ → R) :
    completeBellPoly n (fun m ↦ u ^ m * x m) = u ^ n * completeBellPoly n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [completeBellPoly_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hkm : k - j < k + 1 := by omega
      rw [ih (k - j) hkm]
      have hexp : u ^ (j + 1) * u ^ (k - j) = u ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      calc (k.choose j : R) * (u ^ (j + 1) * x (j + 1)) * (u ^ (k - j) * completeBellPoly (k - j) x)
          = (u ^ (j + 1) * u ^ (k - j)) *
              ((k.choose j : R) * x (j + 1) * completeBellPoly (k - j) x) := by ring
        _ = u ^ (k + 1) * ((k.choose j : R) * x (j + 1) * completeBellPoly (k - j) x) := by
              rw [hexp]

end BellPoly

/-! ### Weighted small-`u` growth and perturbation bounds -/

/-- Uniform `O(u^n)` growth bound for `completeBellPoly n z` when `|z m| ≤ B * u^m`. -/
theorem exists_bound_completeBellPoly (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {u : ℝ}, 0 ≤ u →
      ∀ {z : ℕ → ℝ}, (∀ m : ℕ, 1 ≤ m → m ≤ n → |z m| ≤ B * u ^ m) →
        |completeBellPoly n z| ≤ M * u ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨1, zero_le_one, fun _ _ ↦ by simp⟩
    | succ k =>
      choose Mf hMf_nn hMf using fun j : Fin (k + 1) ↦ ih (k - j.1) (by omega)
      let Mf' : ℕ → ℝ := fun j ↦ if h : j < k + 1 then Mf ⟨j, h⟩ else 0
      refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B * Mf' j,
        Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
      · have hnn : 0 ≤ Mf' j := by
          dsimp only [Mf']
          split_ifs
          · exact hMf_nn _
          · exact le_rfl
        positivity
      · intro u hu z hz
        simp only [completeBellPoly_succ, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjk : j < k + 1 := Finset.mem_range.mp hj
        have hz1 : |z (j + 1)| ≤ B * u ^ (j + 1) := hz (j + 1) (by omega) (by omega)
        have hz2 : |completeBellPoly (k - j) z| ≤ Mf' j * u ^ (k - j) := by
          have hmf_eq : Mf' j = Mf ⟨j, hjk⟩ := by dsimp only [Mf']; split_ifs; rfl
          rw [hmf_eq]
          exact hMf ⟨j, hjk⟩ hu fun m hm1 hm2 ↦ hz m hm1 (by omega)
        have hexp : u ^ (j + 1) * u ^ (k - j) = u ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        have hnn' : 0 ≤ Mf' j := by dsimp only [Mf']; split_ifs; exact hMf_nn _
        calc |(k.choose j : ℝ) * z (j + 1) * completeBellPoly (k - j) z|
            = (k.choose j : ℝ) * |z (j + 1)| * |completeBellPoly (k - j) z| := by
                rw [abs_mul, abs_mul, Nat.abs_cast]
          _ ≤ (k.choose j : ℝ) * (B * u ^ (j + 1)) * (Mf' j * u ^ (k - j)) := by
                gcongr
          _ = (k.choose j : ℝ) * B * Mf' j * (u ^ (j + 1) * u ^ (k - j)) := by ring
          _ = (k.choose j : ℝ) * B * Mf' j * u ^ (k + 1) := by rw [hexp]

/-- Uniform `O(u^{n+1})` perturbation bound for `completeBellPoly n y - completeBellPoly n x` when
`|x m| ≤ M * u^m` and `|y m - x m| ≤ C * u^{m+1}` for `0 ≤ u ≤ 1`. -/
theorem exists_bound_completeBellPoly_sub (n : ℕ) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      ∀ {x y : ℕ → ℝ},
        (∀ m : ℕ, 1 ≤ m → m ≤ n → |x m| ≤ M * u ^ m) →
        (∀ m : ℕ, 1 ≤ m → m ≤ n → |y m - x m| ≤ C * u ^ (m + 1)) →
        |completeBellPoly n y - completeBellPoly n x| ≤ K * u ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩
    | succ k =>
      choose My hMy_nn hMy using fun j : Fin (k + 1) ↦
        exists_bound_completeBellPoly (k - j.1) (add_nonneg hM hC)
      choose Kf hKf_nn hKf using fun j : Fin (k + 1) ↦ ih (k - j.1) (by omega)
      let My' : ℕ → ℝ := fun j ↦ if h : j < k + 1 then My ⟨j, h⟩ else 0
      let Kf' : ℕ → ℝ := fun j ↦ if h : j < k + 1 then Kf ⟨j, h⟩ else 0
      refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (C * My' j + M * Kf' j),
        Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
      · have hnn1 : 0 ≤ My' j := by
          dsimp only [My']
          split_ifs
          · exact hMy_nn _
          · exact le_rfl
        have hnn2 : 0 ≤ Kf' j := by
          dsimp only [Kf']
          split_ifs
          · exact hKf_nn _
          · exact le_rfl
        positivity
      · intro u hu hu1 x y hx hy
        simp only [completeBellPoly_succ, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjk : j < k + 1 := Finset.mem_range.mp hj
        have hy_bound : ∀ m : ℕ, 1 ≤ m → m ≤ k - j → |y m| ≤ (M + C) * u ^ m := by
          intro m hm1 hm2
          have hxm := hx m hm1 (by omega)
          have hd := hy m hm1 (by omega)
          have hupow : u ^ (m + 1) ≤ u ^ m := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hu m) hu1
          calc |y m| = |x m + (y m - x m)| := by ring_nf
            _ ≤ |x m| + |y m - x m| := abs_add_le _ _
            _ ≤ M * u ^ m + C * u ^ (m + 1) := add_le_add hxm hd
            _ ≤ M * u ^ m + C * u ^ m := by gcongr
            _ = (M + C) * u ^ m := by ring
        have hBy : |completeBellPoly (k - j) y| ≤ My' j * u ^ (k - j) := by
          have hmy_eq : My' j = My ⟨j, hjk⟩ := by dsimp only [My']; split_ifs; rfl
          rw [hmy_eq]
          exact hMy ⟨j, hjk⟩ hu hy_bound
        have hBdiff : |completeBellPoly (k - j) y - completeBellPoly (k - j) x| ≤
            Kf' j * u ^ (k - j + 1) := by
          have hkf_eq : Kf' j = Kf ⟨j, hjk⟩ := by dsimp only [Kf']; split_ifs; rfl
          rw [hkf_eq]
          exact hKf ⟨j, hjk⟩ hu hu1 (fun m hm1 hm2 ↦ hx m hm1 (by omega))
            (fun m hm1 hm2 ↦ hy m hm1 (by omega))
        have hd1 : |y (j + 1) - x (j + 1)| ≤ C * u ^ (j + 2) := hy (j + 1) (by omega) (by omega)
        have hx1 : |x (j + 1)| ≤ M * u ^ (j + 1) := hx (j + 1) (by omega) (by omega)
        have hsplit :
            (k.choose j : ℝ) * y (j + 1) * completeBellPoly (k - j) y -
              (k.choose j : ℝ) * x (j + 1) * completeBellPoly (k - j) x =
            (k.choose j : ℝ) * ((y (j + 1) - x (j + 1)) * completeBellPoly (k - j) y +
              x (j + 1) * (completeBellPoly (k - j) y - completeBellPoly (k - j) x)) := by ring
        have hexp1 : u ^ (j + 2) * u ^ (k - j) = u ^ (k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hexp2 : u ^ (j + 1) * u ^ (k - j + 1) = u ^ (k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hnn1 : 0 ≤ My' j := by dsimp only [My']; split_ifs; exact hMy_nn _
        have hnn2 : 0 ≤ Kf' j := by dsimp only [Kf']; split_ifs; exact hKf_nn _
        rw [hsplit, abs_mul, Nat.abs_cast]
        calc (k.choose j : ℝ) *
              |(y (j + 1) - x (j + 1)) * completeBellPoly (k - j) y +
                x (j + 1) * (completeBellPoly (k - j) y - completeBellPoly (k - j) x)|
            ≤ (k.choose j : ℝ) *
                (|y (j + 1) - x (j + 1)| * |completeBellPoly (k - j) y| +
                  |x (j + 1)| * |completeBellPoly (k - j) y - completeBellPoly (k - j) x|) := by
                gcongr
                exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ (k.choose j : ℝ) *
                ((C * u ^ (j + 2)) * (My' j * u ^ (k - j)) +
                  (M * u ^ (j + 1)) * (Kf' j * u ^ (k - j + 1))) := by
                gcongr
          _ = (k.choose j : ℝ) * (C * My' j + M * Kf' j) * u ^ (k + 2) := by
                calc (k.choose j : ℝ) *
                      (C * u ^ (j + 2) * (My' j * u ^ (k - j)) +
                        M * u ^ (j + 1) * (Kf' j * u ^ (k - j + 1)))
                    = (k.choose j : ℝ) *
                        (C * My' j * (u ^ (j + 2) * u ^ (k - j)) +
                          M * Kf' j * (u ^ (j + 1) * u ^ (k - j + 1))) := by ring
                  _ = (k.choose j : ℝ) * (C * My' j + M * Kf' j) * u ^ (k + 2) := by
                        rw [hexp1, hexp2]; ring

/-! ### Exponential derivative formula -/

private lemma contDiffAt_deriv_of_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : 𝕜 → 𝕜} {w : 𝕜} {k : ℕ} (hg : ContDiffAt 𝕜 (k + 1) g w) :
    ContDiffAt 𝕜 k (deriv g) w := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hsu, hs_open, hws⟩ := mem_nhds_iff.mp hu
  have hgs : ContDiffOn 𝕜 (k + 1) g s := hgu.mono hsu
  have hle : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast le_rfl
  have hfw : ContDiffOn 𝕜 k (fderivWithin 𝕜 g s) s :=
    hgs.fderivWithin hs_open.uniqueDiffOn hle
  have hds : ContDiffOn 𝕜 k (deriv g) s := by
    refine (hfw.clm_apply (contDiffOn_const (c := (1 : 𝕜)))).congr fun x hx ↦ ?_
    rw [fderivWithin_of_isOpen hs_open hx]
    rfl
  exact hds.contDiffAt (hs_open.mem_nhds hws)

/-- **Exponential derivative formula** on `ℝ`: if `g : ℝ → ℝ` is `C^n` at `w`, then
`iteratedDeriv n (fun t ↦ Real.exp (g t)) w =
  Real.exp (g w) * completeBellPoly n (fun m ↦ iteratedDeriv m g w)`. -/
theorem iteratedDeriv_realExp_comp {g : ℝ → ℝ} {w : ℝ} {n : ℕ} (hg : ContDiffAt ℝ n g w) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (g t)) w =
      Real.exp (g w) * completeBellPoly n (fun m ↦ iteratedDeriv m g w) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hle_k : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ k
      have h1 : ContDiffAt ℝ k g w := hg.of_le hle_k
      have hne_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
      have hne_zero : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hderiv_ev : deriv (fun t : ℝ ↦ Real.exp (g t)) =ᶠ[𝓝 w]
          (deriv g * fun t : ℝ ↦ Real.exp (g t)) := by
        filter_upwards [hg.eventually hne_top] with t ht
        have hd : DifferentiableAt ℝ g t := ht.differentiableAt hne_zero
        simpa [Pi.mul_apply, mul_comm] using (hd.hasDerivAt.exp).deriv
      rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k hderiv_ev]
      have hcd_dg : ContDiffAt ℝ k (deriv g) w := contDiffAt_deriv_of_succ hg
      have hcd_eg : ContDiffAt ℝ k (fun t : ℝ ↦ Real.exp (g t)) w :=
        (Real.contDiff_exp.contDiffAt).comp w h1
      rw [iteratedDeriv_mul hcd_dg hcd_eg, completeBellPoly_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hsub : ((k - j : ℕ) : WithTop ℕ∞) ≤ ((k : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.sub_le k j
      have h1' : ContDiffAt ℝ (k - j) g w := h1.of_le hsub
      rw [← iteratedDeriv_succ', ih (k - j) (by omega) h1']
      ring

/-- **Exponential derivative formula** on `ℂ`: if `g : ℂ → ℂ` is `C^n` at `z`, then
`iteratedDeriv n (fun t ↦ Complex.exp (g t)) z =
  Complex.exp (g z) * completeBellPoly n (fun m ↦ iteratedDeriv m g z)`. -/
theorem iteratedDeriv_complexExp_comp {g : ℂ → ℂ} {z : ℂ} {n : ℕ} (hg : ContDiffAt ℂ n g z) :
    iteratedDeriv n (fun t : ℂ ↦ Complex.exp (g t)) z =
      Complex.exp (g z) * completeBellPoly n (fun m ↦ iteratedDeriv m g z) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hle_k : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ k
      have h1 : ContDiffAt ℂ k g z := hg.of_le hle_k
      have hne_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
      have hne_zero : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hderiv_ev : deriv (fun t : ℂ ↦ Complex.exp (g t)) =ᶠ[𝓝 z]
          (deriv g * fun t : ℂ ↦ Complex.exp (g t)) := by
        filter_upwards [hg.eventually hne_top] with t ht
        have hd : DifferentiableAt ℂ g t := ht.differentiableAt hne_zero
        simpa [Pi.mul_apply, mul_comm] using (hd.hasDerivAt.cexp).deriv
      rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k hderiv_ev]
      have hcd_dg : ContDiffAt ℂ k (deriv g) z := contDiffAt_deriv_of_succ hg
      have hcd_eg : ContDiffAt ℂ k (fun t : ℂ ↦ Complex.exp (g t)) z :=
        (Complex.contDiff_exp.contDiffAt).comp z h1
      rw [iteratedDeriv_mul hcd_dg hcd_eg, completeBellPoly_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hsub : ((k - j : ℕ) : WithTop ℕ∞) ≤ ((k : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.sub_le k j
      have h1' : ContDiffAt ℂ (k - j) g z := h1.of_le hsub
      rw [← iteratedDeriv_succ', ih (k - j) (by omega) h1']
      ring

/-! ### Analytic logarithm expansion of `₀F₁(; a; z)` -/

/-- Taylor coefficient `q_m` in `log ₀F₁(; a; z) = ∑_{m=1}^∞ q_m z^m` around `0`. -/
def logHypergeometric0F1Coeff (a : ℝ) (m : ℕ) : ℝ :=
  (iteratedDeriv m (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0).re /
    (m ! : ℝ)

private lemma ofReal_add_nat_ne_zero' {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (a : ℂ) + (n : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- First logarithm Taylor coefficient `q_1 = a⁻¹` for `a > 0` (`\label{eq:log-Fa}`). -/
theorem logHypergeometric0F1Coeff_one {a : ℝ} (ha : 0 < a) :
    logHypergeometric0F1Coeff a 1 = a⁻¹ := by
  rw [logHypergeometric0F1Coeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hd0 : HasDerivAt (Complex.hypergeometric0F1 (a : ℂ)) (a : ℂ)⁻¹ 0 := by
    simpa using Complex.hasDerivAt_hypergeometric0F1 (ofReal_add_nat_ne_zero' ha) 0
  have hslit : Complex.hypergeometric0F1 (a : ℂ) 0 ∈ Complex.slitPlane := by
    simp [Complex.mem_slitPlane_iff]
  have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z))
      ((a : ℂ)⁻¹ / Complex.hypergeometric0F1 (a : ℂ) 0) 0 :=
    HasDerivAt.clog hd0 hslit
  rw [hlog.deriv]
  simp

private lemma powerSeries_coeff_eq_zero_of_hasSum_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ x : ℝ, |x| < r → HasSum (fun m : ℕ ↦ c m * x ^ m) 0) (m : ℕ) :
    c m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let r₂ : ℝ := r / 2
    have hr₂ : 0 < r₂ := half_pos hr
    have hr₂_lt : r₂ < r := half_lt_self hr
    have hsumm_r₂ : Summable (fun k : ℕ ↦ |c k| * r₂ ^ k) := by
      have hs := (hsum r₂ (by rw [abs_of_pos hr₂]; exact hr₂_lt)).summable.abs
      refine hs.congr fun k ↦ ?_
      rw [abs_mul, abs_pow, abs_of_pos hr₂]
    have htail_summ : Summable (fun k : ℕ ↦ |c (m + 1 + k)| * r₂ ^ k) := by
      have hshift : Summable (fun k : ℕ ↦ |c (m + 1 + k)| * r₂ ^ (m + 1 + k)) :=
        hsumm_r₂.comp_injective (add_right_injective (m + 1))
      refine (hshift.mul_left (r₂ ^ (m + 1))⁻¹).congr fun k ↦ ?_
      rw [pow_add]
      have hrp : r₂ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr₂.ne'
      field_simp [hrp]
      ring
    let M : ℝ := ∑' k : ℕ, |c (m + 1 + k)| * r₂ ^ k
    have hM_nn : 0 ≤ M := tsum_nonneg fun k ↦ by positivity
    have hcm_bound : ∀ x : ℝ, 0 < x → x ≤ r₂ → |c m| ≤ M * x := by
      intro x hx hxr₂
      have hx_lt : |x| < r := by rw [abs_of_pos hx]; exact lt_of_le_of_lt hxr₂ hr₂_lt
      have hs0 := hsum x hx_lt
      have hsplit : (∑' k : ℕ, c k * x ^ k) =
          (∑ k ∈ Finset.range m, c k * x ^ k) + ∑' k : ℕ, c (m + k) * x ^ (m + k) := by
        rw [← hs0.summable.sum_add_tsum_nat_add m]
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [Nat.add_comm k m]
      have hhead : ∑ k ∈ Finset.range m, c k * x ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      have htail1 :
          (∑' k : ℕ, c (m + k) * x ^ (m + k)) =
            c m * x ^ m + ∑' k : ℕ, c (m + 1 + k) * x ^ (m + 1 + k) := by
        have hts : Summable (fun k : ℕ ↦ c (m + k) * x ^ (m + k)) :=
          hs0.summable.comp_injective (add_right_injective m)
        simpa [add_assoc, add_left_comm, add_comm] using hts.tsum_eq_zero_add
      have hfactor :
          (∑' k : ℕ, c (m + 1 + k) * x ^ (m + 1 + k)) =
            x ^ m * (x * ∑' k : ℕ, c (m + 1 + k) * x ^ k) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_add, pow_succ]
        ring
      have hzero : x ^ m * (c m + x * ∑' k : ℕ, c (m + 1 + k) * x ^ k) = 0 := by
        have hts := hs0.tsum_eq
        rw [hsplit, hhead, zero_add, htail1, hfactor] at hts
        linarith
      have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
      have hcm_eq : c m = -(x * ∑' k : ℕ, c (m + 1 + k) * x ^ k) := by
        have h1 := (mul_eq_zero.mp hzero).resolve_left hxm_ne
        linarith
      have hsub_summ : Summable (fun k : ℕ ↦ |c (m + 1 + k)| * x ^ k) :=
        htail_summ.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ by
          have : x ^ k ≤ r₂ ^ k := pow_le_pow_left₀ hx.le hxr₂ k
          gcongr
      have hsub_norm : Summable (fun k : ℕ ↦ ‖c (m + 1 + k) * x ^ k‖) :=
        hsub_summ.congr fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx]
      calc |c m| = x * |∑' k : ℕ, c (m + 1 + k) * x ^ k| := by
            rw [hcm_eq, abs_neg, abs_mul, abs_of_pos hx]
        _ ≤ x * ∑' k : ℕ, ‖c (m + 1 + k) * x ^ k‖ := by
            gcongr
            exact norm_tsum_le_tsum_norm hsub_norm
        _ = x * ∑' k : ℕ, |c (m + 1 + k)| * x ^ k := by
            congr 1
            refine tsum_congr fun k ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx]
        _ ≤ x * M := by
            gcongr
            refine hsub_summ.tsum_le_tsum (fun k ↦ ?_) htail_summ
            have : x ^ k ≤ r₂ ^ k := pow_le_pow_left₀ hx.le hxr₂ k
            gcongr
        _ = M * x := mul_comm _ _
    by_contra hne
    have hpos : 0 < |c m| := abs_pos.mpr hne
    let x₀ : ℝ := min r₂ (|c m| / (2 * (M + 1)))
    have hx₀_pos : 0 < x₀ := lt_min hr₂ (by positivity)
    have hx₀_le : x₀ ≤ r₂ := min_le_left _ _
    have hx₀_le2 : x₀ ≤ |c m| / (2 * (M + 1)) := min_le_right _ _
    have hb := hcm_bound x₀ hx₀_pos hx₀_le
    have hlt : M * x₀ < |c m| := by
      calc M * x₀ ≤ M * (|c m| / (2 * (M + 1))) := by gcongr
        _ < (M + 1) * (|c m| / (2 * (M + 1))) := by gcongr; linarith
        _ = |c m| / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
        _ < |c m| := half_lt_self hpos
    linarith

/-- Analyticity, local Taylor series, reality of coefficients, and radius of convergence for
`log ₀F₁(; a; z)` near `0` when `a > 0` (`\label{eq:log-Fa}`). -/
theorem exists_ball_log_hypergeometric0F1 {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z))
        (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        Complex.exp (Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) =
          Complex.hypergeometric0F1 (a : ℂ) z) ∧
      (∀ m : ℕ,
        ((logHypergeometric0F1Coeff a m : ℝ) : ℂ) =
          (m ! : ℂ)⁻¹ *
            iteratedDeriv m (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun m : ℕ ↦ (logHypergeometric0F1Coeff a m : ℂ) * z ^ m)
          (Complex.log (Complex.hypergeometric0F1 (a : ℂ) z))) ∧
      (∀ r' : ℝ, 0 ≤ r' → r' < r →
        Summable (fun m : ℕ ↦ |logHypergeometric0F1Coeff a m| * r' ^ m)) := by
  have hent : AnalyticOnNhd ℂ (Complex.hypergeometric0F1 (a : ℂ)) Set.univ :=
    Complex.analyticOnNhd_hypergeometric0F1 (ofReal_add_nat_ne_zero' ha)
  have hcont : Continuous (Complex.hypergeometric0F1 (a : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hent z trivial).continuousAt
  have hopen : IsOpen {z : ℂ | 0 < (Complex.hypergeometric0F1 (a : ℂ) z).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hcont)
  have h0 : (0 : ℂ) ∈ {z : ℂ | 0 < (Complex.hypergeometric0F1 (a : ℂ) z).re} := by
    simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.hypergeometric0F1 (a : ℂ) z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hball hz))
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.hypergeometric0F1 (a : ℂ) z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hslit z hz)
  have hdiff : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) (Metric.ball 0 r) :=
    fun z hz ↦ ((hent z trivial).differentiableAt.clog (hslit z hz)).differentiableWithinAt
  have hexp : ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.exp (Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) =
        Complex.hypergeometric0F1 (a : ℂ) z := fun z hz ↦
    Complex.exp_log (hne z hz)
  have hcoeff_real : ∀ m : ℕ,
      (iteratedDeriv m
        (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0).im = 0 := by
    have h_im_zero : ∀ x : ℝ, |x| < r →
        (Complex.log (Complex.hypergeometric0F1 (a : ℂ) (x : ℂ))).im = 0 := by
      intro x hx
      have hx_ball : (x : ℂ) ∈ Metric.ball 0 r := by simpa [Complex.norm_real] using hx
      have hre_pos : 0 < (Complex.hypergeometric0F1 (a : ℂ) (x : ℂ)).re := hball hx_ball
      have him_zero : (Complex.hypergeometric0F1 (a : ℂ) (x : ℂ)).im = 0 :=
        Complex.hypergeometric0F1_ofReal_im (fun n ↦ (by positivity : a + (n : ℝ) ≠ 0)) x
      have hofReal : Complex.hypergeometric0F1 (a : ℂ) (x : ℂ) =
          (((Complex.hypergeometric0F1 (a : ℂ) (x : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl him_zero
      rw [hofReal, ← Complex.ofReal_log hre_pos.le, Complex.ofReal_im]
    have h_sum_im : ∀ x : ℝ, |x| < r →
        HasSum
          (fun m : ℕ ↦
            ((m ! : ℝ)⁻¹ *
              (iteratedDeriv m (fun z : ℂ ↦
                Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0).im) * x ^ m)
          0 := by
      intro x hx
      have hx_ball : (x : ℂ) ∈ Metric.ball 0 r := by simpa [Complex.norm_real] using hx
      have ht := Complex.hasSum_im (Complex.hasSum_taylorSeries_on_ball hdiff hx_ball)
      rw [h_im_zero x hx] at ht
      refine ht.congr_fun fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    intro m
    have h0' := powerSeries_coeff_eq_zero_of_hasSum_zero hr h_sum_im m
    rcases mul_eq_zero.mp h0' with hinv | him
    · exact absurd (inv_eq_zero.mp hinv) (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    · exact him
  have hcast : ∀ m : ℕ,
      ((logHypergeometric0F1Coeff a m : ℝ) : ℂ) =
        (m ! : ℂ)⁻¹ *
          iteratedDeriv m (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0 := by
    intro m
    apply Complex.ext
    · simp [logHypergeometric0F1Coeff, div_eq_inv_mul]
    · simp [hcoeff_real m]
  refine ⟨r, hr, hdiff, hexp, hcast, ?_, ?_⟩
  · intro z hz
    have ht := Complex.hasSum_taylorSeries_on_ball hdiff hz
    refine ht.congr_fun fun m ↦ ?_
    simp only [sub_zero, smul_eq_mul, hcast m]
    ring
  · intro r' hr' hr'r
    have hr'_ball : (r' : ℂ) ∈ Metric.ball 0 r := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hr'] using hr'r
    have ht := Complex.hasSum_taylorSeries_on_ball hdiff hr'_ball
    refine (ht.summable.norm).congr fun m ↦ ?_
    have hterm :
        (m ! : ℂ)⁻¹ • ((r' : ℂ) - 0) ^ m •
          iteratedDeriv m (fun z : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) z)) 0 =
        ((logHypergeometric0F1Coeff a m * r' ^ m : ℝ) : ℂ) := by
      simp only [sub_zero, smul_eq_mul, hcast m, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr']

/-! ### Signed Bell generating function and generalized Laguerre bridge -/

/-- The obstruction sequence `d_1 = b (θ / a - 1)`, `d_m = m! q_m (b θ)^m` (`m ≥ 2`). -/
def bellObstructionSeq (a b θ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then b * (θ / a - 1)
  else (m ! : ℝ) * logHypergeometric0F1Coeff a m * (b * θ) ^ m

/-- Evaluation `d_1 = b (θ / a - 1)`. -/
@[simp, grind =]
theorem bellObstructionSeq_one (a b θ : ℝ) :
    bellObstructionSeq a b θ 1 = b * (θ / a - 1) := by
  simp [bellObstructionSeq]

/-- Evaluation `d_m = m! q_m (b θ)^m` for `m ≥ 2`. -/
theorem bellObstructionSeq_of_two_le (a b θ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    bellObstructionSeq a b θ m = (m ! : ℝ) * logHypergeometric0F1Coeff a m * (b * θ) ^ m := by
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  simp [bellObstructionSeq, h0, h1]

/-- Unified identity `d_m = (-b if m = 1 else 0) + m! q_m (b θ)^m` for `a > 0` and `m ≥ 1`. -/
theorem bellObstructionSeq_eq_sub_add {a : ℝ} (ha : 0 < a) (b θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    bellObstructionSeq a b θ m =
      (if m = 1 then -b else 0) + (m ! : ℝ) * logHypergeometric0F1Coeff a m * (b * θ) ^ m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [bellObstructionSeq_one, logHypergeometric0F1Coeff_one ha]
    field_simp [ha.ne']
    ring
  · rw [bellObstructionSeq_of_two_le a b θ hm2, ite_eq_right (by omega), zero_add]

private lemma completeBellPoly_ofReal (n : ℕ) (x : ℕ → ℝ) :
    completeBellPoly n (fun m ↦ (x m : ℂ)) =
      ((completeBellPoly (R := ℝ) n x : ℝ) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [completeBellPoly_succ]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hkm : k - j < k + 1 := by omega
      rw [ih (k - j) hkm]
      push_cast
      ring

/-- **Complex signed Bell generating function** (`\label{lem:bell-generating}`, Eq. (40)):
`∑_{n=0}^∞ ℬ_n(d_1, …, d_n) z^n / n! = e^{-bz} ₀F₁(; a; bθz)` for all `z : ℂ`. -/
theorem hasSum_completeBellPoly_bellObstructionSeq_complex {a b θ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hθ : 0 < θ) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        ((completeBellPoly (R := ℝ) n (bellObstructionSeq a b θ) : ℝ) : ℂ) * z ^ n / (n ! : ℂ))
      (Complex.exp (-(b : ℂ) * z) *
        Complex.hypergeometric0F1 (a : ℂ) ((b : ℂ) * (θ : ℂ) * z)) := by
  obtain ⟨r, hr, hdiff, hexp, hcast, _, _⟩ := exists_ball_log_hypergeometric0F1 ha
  let L : ℂ → ℂ := fun w : ℂ ↦ Complex.log (Complex.hypergeometric0F1 (a : ℂ) w)
  let g : ℂ → ℂ := fun w : ℂ ↦ -(b : ℂ) * w + L ((b : ℂ) * (θ : ℂ) * w)
  let F : ℂ → ℂ := fun w : ℂ ↦
    Complex.exp (-(b : ℂ) * w) * Complex.hypergeometric0F1 (a : ℂ) ((b : ℂ) * (θ : ℂ) * w)
  have hF_entire : Differentiable ℂ F := fun w ↦ by
    have hent := Complex.analyticOnNhd_hypergeometric0F1 (ofReal_add_nat_ne_zero' ha)
    exact ((differentiableAt_id.const_mul (-(b : ℂ))).cexp).mul
      ((hent _ trivial).differentiableAt.comp w (differentiableAt_id.const_mul _))
  have hbθ : 0 < b * θ := mul_pos hb hθ
  let r₀ : ℝ := r / (b * θ)
  have hr₀ : 0 < r₀ := div_pos hr hbθ
  have hmaps : MapsTo (fun w : ℂ ↦ (b : ℂ) * (θ : ℂ) * w) (Metric.ball 0 r₀) (Metric.ball 0 r) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hθ.le]
    exact (mul_lt_mul_of_pos_left hw hbθ).trans_eq (mul_div_cancel₀ r hbθ.ne')
  have hL_cd : ContDiffOn ℂ ∞ L (Metric.ball 0 r) := hdiff.contDiffOn Metric.isOpen_ball
  have hL_comp_cd : ContDiffOn ℂ ∞ (fun w : ℂ ↦ L ((b : ℂ) * (θ : ℂ) * w)) (Metric.ball 0 r₀) :=
    hL_cd.comp (differentiable_id.const_mul _).contDiff.contDiffOn hmaps
  have hg_cd : ContDiffOn ℂ ∞ g (Metric.ball 0 r₀) :=
    (differentiable_id.const_mul (-(b : ℂ))).contDiff.contDiffOn.add hL_comp_cd
  have hF_eq_exp_g : F =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ Complex.exp (g w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
    dsimp only [F, g]
    rw [Complex.exp_add, hexp _ (hmaps hw)]
  have hg_deriv : ∀ m : ℕ, 1 ≤ m →
      iteratedDeriv m g 0 = (bellObstructionSeq a b θ m : ℂ) := by
    intro m hm
    have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
    have hcd1 : ContDiffAt ℂ m (fun w : ℂ ↦ -(b : ℂ) * w) 0 :=
      ((differentiable_id.const_mul (-(b : ℂ))).contDiff.of_le hm_le).contDiffAt
    have hcd2 : ContDiffAt ℂ m (fun w : ℂ ↦ L ((b : ℂ) * (θ : ℂ) * w)) 0 :=
      (hL_comp_cd.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le hm_le
    have hadd : iteratedDeriv m g 0 =
        iteratedDeriv m (fun w : ℂ ↦ -(b : ℂ) * w) 0 +
          iteratedDeriv m (fun w : ℂ ↦ L ((b : ℂ) * (θ : ℂ) * w)) 0 := by
      change iteratedDeriv m ((fun w : ℂ ↦ -(b : ℂ) * w) +
        fun w : ℂ ↦ L ((b : ℂ) * (θ : ℂ) * w)) 0 = _
      exact iteratedDeriv_add hcd1 hcd2
    have hlin : iteratedDeriv m (fun w : ℂ ↦ -(b : ℂ) * w) 0 =
        if m = 1 then -(b : ℂ) else 0 := by
      have hlin' : (fun w : ℂ ↦ -(b : ℂ) * w) = fun w : ℂ ↦ -(b : ℂ) * id w := rfl
      rw [hlin', iteratedDeriv_const_mul_field, iteratedDeriv_id]
      rcases eq_or_lt_of_le hm with rfl | hm2
      · simp
      · have hne1 : m ≠ 1 := by omega
        simp [hne1]
    have hscale : iteratedDeriv m (fun w : ℂ ↦ L ((b : ℂ) * (θ : ℂ) * w)) 0 =
        ((b : ℂ) * (θ : ℂ)) ^ m * iteratedDeriv m L 0 := by
      have haux : ∀ (j : ℕ) (L' : ℂ → ℂ), ContDiffOn ℂ ∞ L' (Metric.ball 0 r) →
          iteratedDeriv j (fun w : ℂ ↦ L' ((b : ℂ) * (θ : ℂ) * w)) 0 =
            ((b : ℂ) * (θ : ℂ)) ^ j * iteratedDeriv j L' 0 := by
        intro j
        induction j with
        | zero => intro L' _; simp
        | succ k ih =>
          intro L' hL'
          have h1 : ContDiffOn ℂ ∞ (deriv L') (Metric.ball 0 r) := by
            have hfw : ContDiffOn ℂ ∞ (fderivWithin ℂ L' (Metric.ball 0 r)) (Metric.ball 0 r) :=
              hL'.fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)
            refine (hfw.clm_apply (contDiffOn_const (c := (1 : ℂ)))).congr fun w hw ↦ ?_
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
            rfl
          have hev : deriv (fun w : ℂ ↦ L' ((b : ℂ) * (θ : ℂ) * w)) =ᶠ[𝓝 (0 : ℂ)]
              fun w : ℂ ↦ ((b : ℂ) * (θ : ℂ)) * deriv L' ((b : ℂ) * (θ : ℂ) * w) := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
            have hd : DifferentiableAt ℂ L' ((b : ℂ) * (θ : ℂ) * w) :=
              (hL'.differentiableOn (by simp)).differentiableAt
                (Metric.isOpen_ball.mem_nhds (hmaps hw))
            have hlin_d : HasDerivAt (fun x : ℂ ↦ (b : ℂ) * (θ : ℂ) * x)
                ((b : ℂ) * (θ : ℂ)) w := by
              simpa using (hasDerivAt_id w).const_mul ((b : ℂ) * (θ : ℂ))
            exact (hd.hasDerivAt.comp w hlin_d).deriv.trans (mul_comm _ _)
          rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq k hev,
            iteratedDeriv_const_mul_field, ih (deriv L') h1, ← iteratedDeriv_succ', pow_succ]
          ring
      exact haux m L hL_cd
    have hL0 : iteratedDeriv m L 0 = (m ! : ℂ) * (logHypergeometric0F1Coeff a m : ℂ) := by
      have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [hcast m, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    rw [hadd, hlin, hscale, hL0, bellObstructionSeq_eq_sub_add ha b θ hm]
    split_ifs <;> push_cast <;> ring
  have hF_deriv : ∀ n : ℕ,
      iteratedDeriv n F 0 = ((completeBellPoly (R := ℝ) n (bellObstructionSeq a b θ) : ℝ) : ℂ) := by
    intro n
    have hn_le : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by simp
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hF_eq_exp_g,
      iteratedDeriv_complexExp_comp
        ((hg_cd.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le hn_le)]
    have hg0 : g 0 = 0 := by simp [g, L]
    rw [hg0, Complex.exp_zero, one_mul,
      completeBellPoly_congr fun m hm _ ↦ hg_deriv m hm, completeBellPoly_ofReal]
  have ht := Complex.hasSum_taylorSeries_of_entire hF_entire 0 z
  refine ht.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul, hF_deriv n]
  ring

/-- **Real signed Bell generating function** (`\label{lem:bell-generating}`, Eq. (41)):
`∑_{n=0}^∞ (-1)^n ℬ_n(d_1, …, d_n) t^n / n! = e^{bt} ₀F₁(; a; -bθt)` for all `t : ℝ`. -/
theorem hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq {a b θ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hθ : 0 < θ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ) * (t ^ n / (n ! : ℝ)))
      (Real.exp (b * t) *
        (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t) : ℝ) : ℂ)).re) := by
  have hc := Complex.hasSum_re
    (hasSum_completeBellPoly_bellObstructionSeq_complex ha hb hθ (-(t : ℂ)))
  have hrhs :
      (Complex.exp (-(b : ℂ) * -(t : ℂ)) *
        Complex.hypergeometric0F1 (a : ℂ) ((b : ℂ) * (θ : ℂ) * -(t : ℂ))).re =
      Real.exp (b * t) *
        (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t) : ℝ) : ℂ)).re := by
    have h1 : -(b : ℂ) * -(t : ℂ) = ((b * t : ℝ) : ℂ) := by push_cast; ring
    have h2 : (b : ℂ) * (θ : ℂ) * -(t : ℂ) = ((-(b * θ * t) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rw [hrhs] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hterm :
      ((completeBellPoly (R := ℝ) n (bellObstructionSeq a b θ) : ℝ) : ℂ) *
        (-(t : ℂ)) ^ n / (n ! : ℂ) =
        (((-1 : ℝ) ^ n * completeBellPoly (R := ℝ) n (bellObstructionSeq a b θ) *
          (t ^ n / (n ! : ℝ)) : ℝ) : ℂ) := by
    rw [neg_pow]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

private lemma descPochhammer_eval_add_one (x : ℝ) (r : ℕ) :
    (descPochhammer ℝ r).eval (x + 1) * (x + 1 - (r : ℝ)) =
      (x + 1) * (descPochhammer ℝ r).eval x := by
  induction r with
  | zero => simp
  | succ s ih =>
    rw [descPochhammer_succ_eval, descPochhammer_succ_eval, Nat.cast_succ]
    have hs : x + 1 - ((s : ℝ) + 1) = x - (s : ℝ) := by ring
    rw [hs, ← mul_assoc, ih]

private lemma ascPochhammer_eval_eq_mul_descPochhammer {a : ℝ} (n k : ℕ) (hk : k ≤ n) :
    (ascPochhammer ℝ n).eval a =
      (ascPochhammer ℝ k).eval a *
        (descPochhammer ℝ (n - k)).eval (a - 1 + n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, descPochhammer_succ_eval]
    simp only [Nat.cast_add, Nat.cast_succ]
    have hstep : a - 1 + ((k : ℝ) + (r : ℝ) + 1) = (a - 1 + ((k : ℝ) + (r : ℝ))) + 1 := by ring
    rw [hstep, descPochhammer_eval_add_one, ← Nat.cast_add, ih (Nat.le_add_right k r)]
    ring

private lemma descPochhammer_smeval_int_eq_eval (x : ℝ) (r : ℕ) :
    (descPochhammer ℤ r).smeval x = (descPochhammer ℝ r).eval x := by
  induction r with
  | zero => simp
  | succ s ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_eval]
    simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, ih]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma range_exp_hypergeometric0F1_eq_genLaguerre {a b θ t : ℝ} (ha : 0 < a) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((b * t) ^ (n - k) / ((n - k)! : ℝ)) *
        ((-(b * θ * t)) ^ k / ((ascPochhammer ℝ k).eval a * (k ! : ℝ)))) =
      (b ^ n / (ascPochhammer ℝ n).eval a) *
        (Polynomial.genLaguerre ℝ (a - 1) n).eval θ * t ^ n := by
  rw [Polynomial.genLaguerre_def, eval_finset_sum_poly, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_int_eq_eval]
  have hpoch_n : (ascPochhammer ℝ n).eval a ≠ 0 := by
    intro h0
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpoch_k : (ascPochhammer ℝ k).eval a ≠ 0 := by
    intro h0
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hf1 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hf2 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hbp : b ^ (n - k) * b ^ k = b ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  have htp : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [ascPochhammer_eval_eq_mul_descPochhammer n k hkn]
  have hdesc : (descPochhammer ℝ (n - k)).eval (a - 1 + n) ≠ 0 := by
    intro h0
    rw [ascPochhammer_eval_eq_mul_descPochhammer n k hkn, h0, mul_zero] at hpoch_n
    exact hpoch_n rfl
  rw [mul_pow, show -(b * θ * t) = (-1 : ℝ) * b * θ * t by ring, mul_pow, mul_pow, mul_pow]
  field_simp [hpoch_k, hdesc, hf1, hf2]
  calc b ^ (n - k) * t ^ (n - k) * b ^ k * θ ^ k * t ^ k
      = (b ^ (n - k) * b ^ k) * θ ^ k * (t ^ (n - k) * t ^ k) := by ring
    _ = θ ^ k * b ^ n * t ^ n := by rw [hbp, htp]; ring

private lemma ofReal_ascPochhammer_eval' (a : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval a : ℝ) : ℂ) =
      (ascPochhammer ℂ k).eval (a : ℂ) := by
  induction k with
  | zero => simp
  | succ m ih => simp [ascPochhammer_succ_eval, ih]

/-- **Generalized Laguerre series for the signed Bell generator** (`\label{lem:bell-generating}`,
Eq. (42)): `e^{bt} ₀F₁(; a; -bθt) = ∑_{n=0}^∞ (b^n / (a)_n) L_n^{(a-1)}(θ) t^n` for all `t : ℝ`. -/
theorem hasSum_genLaguerre_bellGenerator {a b θ : ℝ} (ha : 0 < a) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (b ^ n / (ascPochhammer ℝ n).eval a) *
          (Polynomial.genLaguerre ℝ (a - 1) n).eval θ * t ^ n)
      (Real.exp (b * t) *
        (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t) : ℝ) : ℂ)).re) := by
  have hexp : HasSum (fun r : ℕ ↦ (b * t) ^ r / (r ! : ℝ)) (Real.exp (b * t)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (b * t)).hasSum
  have hexp_norm : Summable (fun r : ℕ ↦ ‖(b * t) ^ r / (r ! : ℝ)‖) :=
    (Real.summable_pow_div_factorial (b * t)).norm
  have h0f1 : HasSum
      (fun k : ℕ ↦ (-(b * θ * t)) ^ k / ((ascPochhammer ℝ k).eval a * (k ! : ℝ)))
      (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t) : ℝ) : ℂ)).re :=
    Complex.hasSum_hypergeometric0F1_ofReal (fun n ↦ (by positivity : a + (n : ℝ) ≠ 0))
      (-(b * θ * t))
  have h0f1_norm : Summable
      (fun k : ℕ ↦
        ‖(-(b * θ * t)) ^ k / ((ascPochhammer ℝ k).eval a * (k ! : ℝ))‖) := by
    refine (Complex.hasSum_hypergeometric0F1
      (ofReal_add_nat_ne_zero' ha) (((-(b * θ * t) : ℝ) : ℂ))).summable.norm.congr fun k ↦ ?_
    have hc :
        (((-(b * θ * t) : ℝ) : ℂ)) ^ k /
          ((ascPochhammer ℂ k).eval (a : ℂ) * (k ! : ℂ)) =
        (((-(b * θ * t)) ^ k /
          ((ascPochhammer ℝ k).eval a * (k ! : ℝ)) : ℝ) : ℂ) := by
      push_cast [ofReal_ascPochhammer_eval']
      rfl
    rw [hc, Complex.norm_real]
  have hprod := hasSum_sum_range_mul_of_summable_norm hexp_norm h0f1_norm
  rw [hexp.tsum_eq, h0f1.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [← Finset.sum_range_reflect (fun k ↦
    ((b * t) ^ k / (k ! : ℝ)) *
      ((-(b * θ * t)) ^ (n - k) / ((ascPochhammer ℝ (n - k)).eval a * ((n - k)! : ℝ)))) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  have hrefl :
      (∑ x ∈ Finset.range (n + 1),
        ((b * t) ^ (n - x) / ((n - x)! : ℝ)) *
          ((-(b * θ * t)) ^ (n - (n - x)) /
            ((ascPochhammer ℝ (n - (n - x))).eval a * ((n - (n - x))! : ℝ)))) =
      ∑ k ∈ Finset.range (n + 1),
        ((b * t) ^ (n - k) / ((n - k)! : ℝ)) *
          ((-(b * θ * t)) ^ k / ((ascPochhammer ℝ k).eval a * (k ! : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [hrefl]
  exact (range_exp_hypergeometric0F1_eq_genLaguerre ha n).symm

/-- **Laguerre polynomial identity for signed Bell numbers** (`\label{lem:bell-generating}`,
Eq. (44)): `(-1)^n ℬ_n(d_1, …, d_n) = (n! b^n / (a)_n) L_n^{(a-1)}(θ)` for all `a, b, θ > 0`. -/
theorem neg_one_pow_completeBellPoly_eq_genLaguerre {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (n : ℕ) :
    (-1 : ℝ) ^ n * completeBellPoly n (bellObstructionSeq a b θ) =
      (n ! : ℝ) * b ^ n / (ascPochhammer ℝ n).eval a *
        (Polynomial.genLaguerre ℝ (a - 1) n).eval θ := by
  have hdiff_zero : ∀ t : ℝ, |t| < 1 →
      HasSum
        (fun k : ℕ ↦
          ((-1 : ℝ) ^ k * completeBellPoly k (bellObstructionSeq a b θ) / (k ! : ℝ) -
            (b ^ k / (ascPochhammer ℝ k).eval a) *
              (Polynomial.genLaguerre ℝ (a - 1) k).eval θ) * t ^ k)
        0 := by
    intro t _
    have h1 := hasSum_neg_one_pow_completeBellPoly_bellObstructionSeq ha hb hθ t
    have h2 := hasSum_genLaguerre_bellGenerator ha (b := b) (θ := θ) t
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr_fun fun k ↦ by ring
  have h0 := powerSeries_coeff_eq_zero_of_hasSum_zero zero_lt_one hdiff_zero n
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [sub_eq_zero, div_eq_iff hfac] at h0
  linarith [show (b ^ n / (ascPochhammer ℝ n).eval a) *
      (Polynomial.genLaguerre ℝ (a - 1) n).eval θ * (n ! : ℝ) =
      (n ! : ℝ) * b ^ n / (ascPochhammer ℝ n).eval a *
        (Polynomial.genLaguerre ℝ (a - 1) n).eval θ by ring]

/-- **Positive real zero of the signed generator** (`\label{lem:positive-zero}`): for every
`a, b, θ > 0`, the function `t ↦ e^{bt} ₀F₁(; a; -bθt)` vanishes at
`t_0 = j_{a - 1, 1}^2 / (4 b θ) > 0`. -/
theorem exists_pos_zero_signedBellGenerator {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      Real.exp (b * t₀) *
        (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t₀) : ℝ) : ℂ)).re = 0 := by
  have ha1 : -1 < a - 1 := by linarith
  let j₁ : ℝ := Real.besselJOrderZero (a - 1) 1
  have hj₁_pos : 0 < j₁ := Real.besselJOrderZero_pos ha1 (m := 1) le_rfl
  have hj₁_zero : Real.besselJ (a - 1) j₁ = 0 := Real.besselJ_besselJOrderZero ha1 (m := 1) le_rfl
  let t₀ : ℝ := j₁ ^ 2 / (4 * b * θ)
  have ht₀_pos : 0 < t₀ := by positivity
  have hbθt₀ : -(b * θ * t₀) = -(j₁ ^ 2 / 4) := by
    dsimp only [t₀]
    field_simp [hb.ne', hθ.ne']
  have hν : ∀ n : ℕ, (a - 1) + 1 + (n : ℝ) ≠ 0 := fun n ↦ by
    have : 0 < (a - 1) + 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact this.ne'
  have h0f1_zero :
      (Complex.hypergeometric0F1 (a : ℂ) ((-(b * θ * t₀) : ℝ) : ℂ)).re = 0 := by
    rw [hbθt₀, show (a : ℂ) = (((a - 1 + 1 : ℝ) : ℂ)) by push_cast; ring,
      Real.hypergeometric0F1_re_neg_sq_div_four_eq_Gamma_mul_besselJ hν hj₁_pos,
      hj₁_zero, mul_zero]
  exact ⟨t₀, ht₀_pos, by rw [h0f1_zero, mul_zero]⟩

end Papers.arxiv_2606_22066

end
