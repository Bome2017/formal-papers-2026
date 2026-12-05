module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# 1D-1V Microscopic Source, Transport Commutators, and Differentiated PDEs

Formalization of Steps 1 and 2a of Lemma 2.2 (Appendix A of `arXiv:2608.07197`):
exact microscopic source cancellation `S_e = -M Σ`, Gaussian weighted bounds, spatial and velocity
transport commutators `[∂_x, T]`, `[∂_v, T]`, and the `x`- and `v`-differentiated microscopic
equations under standard Lean axioms.

## Main declarations

- `microSigma1D`, `hasDerivAt_dimlessMaxwellian1D_x`, `microSource1D_eq_deriv_maxwellian`,
  `microSource1D_eq_sigma`, `kappa_div_mach_mul_microSource1D`, `hasDerivAt_microSigma1D_v`,
  `hasDerivAt_microSigma1D_x`.
- `pow_mul_exp_neg_le`, `abs_sub_pow_mul_maxwellian1D_le`.
- `spatialDeriv1D`, `velDeriv1D`, `microTransportOp1D`.
- `hasDerivAt_maxwellianProj1D_param_integrand`, `commutator_x_microTransport1D`,
  `commutator_x_moment_zeroMoments`, `commutator_v_microTransport1D`.
- `microBalance1D_of_solvesMicroMacro1D`, `ge_implicit_of_microBalance1D`,
  `dx_equation_general`, `dv_equation_general`.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Real Topology

/-! ### 1. Exact Microscopic Source `S_e = -M Σ` and Gaussian Bounds -/

section MicroSource

/-- Rescaled source profile `Σ(v) = (∂_x u / T0) * ((v - M u)^2 - T0) * M_e(v)`. -/
@[expose] noncomputable def microSigma1D (M T0 n u dxU v : ℝ) : ℝ :=
  (dxU / T0) * ((v - M * u) ^ 2 - T0) * maxwellian1D n (M * u) T0 v

theorem microSigma1D_def (M T0 n u dxU : ℝ) : microSigma1D M T0 n u dxU =
    fun v ↦ (dxU / T0) * ((v - M * u) ^ 2 - T0) * maxwellian1D n (M * u) T0 v :=
  funext fun _ ↦ by rw [microSigma1D]

@[simp, grind =] theorem microSigma1D_apply (M T0 n u dxU v : ℝ) : microSigma1D M T0 n u dxU v =
    (dxU / T0) * ((v - M * u) ^ 2 - T0) * maxwellian1D n (M * u) T0 v := by rw [microSigma1D]

/-- Spatial derivative of `maxwellian1D (n y) (M * u y) T0 v` at `x`. -/
theorem hasDerivAt_dimlessMaxwellian1D_x {n u : ℝ → ℝ} {dxN dxU x M T0 : ℝ}
    (hn : HasDerivAt n dxN x) (hu : HasDerivAt u dxU x) (hnx : n x ≠ 0) (hT : T0 ≠ 0) (v : ℝ) :
    HasDerivAt (fun y : ℝ ↦ maxwellian1D (n y) (M * u y) T0 v)
      ((dxN / n x + M * dxU * (v - M * u x) / T0) * maxwellian1D (n x) (M * u x) T0 v) x := by
  simpa only [mul_assoc] using hasDerivAt_maxwellian1D_param_mul hn (hu.const_mul M) hnx hT v

/-- Connection between `deriv` of `maxwellian1D` in `SolvesMicroMacro1D` and `microSource1D`. -/
theorem microSource1D_eq_deriv_maxwellian {n u : ℝ → ℝ} {dxN dxU x M T0 : ℝ}
    (hn : HasDerivAt n dxN x) (hu : HasDerivAt u dxU x) (hnx : n x ≠ 0) (hT : T0 ≠ 0) (v : ℝ) :
    -(maxwellianProjPerp1D (n x) (M * u x) T0
      (fun w ↦ w * deriv (fun y ↦ maxwellian1D (n y) (M * u y) T0 w) x) v) =
      microSource1D M T0 (n x) (u x) dxN dxU v := by
  rw [microSource1D_apply]; congr 2; funext w
  rw [(hasDerivAt_dimlessMaxwellian1D_x hn hu hnx hT w).deriv]

private lemma int_poly3_maxw (n c : ℝ) {T0 : ℝ} (hT : 0 < T0) (a0 a1 a2 a3 : ℝ) :
    Integrable (fun w ↦ (a0 + a1 * w + a2 * w ^ 2 + a3 * w ^ 3) * maxwellian1D n c T0 w)
      volume :=
  (((((integrable_maxwellian1D n c hT).const_mul a0).add
    (((integrable_pow_mul_maxwellian1D n c hT 1).const_mul a1).congr
      (Eventually.of_forall fun _ ↦ by simp only [pow_one]; rfl))).add
    ((integrable_pow_mul_maxwellian1D n c hT 2).const_mul a2)).add
    ((integrable_pow_mul_maxwellian1D n c hT 3).const_mul a3)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Exact microscopic source cancellation: `S_e = -M Σ`. -/
theorem microSource1D_eq_sigma (M : ℝ) {T0 n : ℝ} (hT : 0 < T0) (hn : n ≠ 0) (u dxN dxU v : ℝ) :
    microSource1D M T0 n u dxN dxU v = -M * microSigma1D M T0 n u dxU v := by
  let c := M * u; let Mfn := maxwellian1D n c T0; let hi := int_poly3_maxw n c hT
  let φ : ℝ → ℝ := fun w ↦ (dxN / n) * (w * Mfn w)
  let ψ : ℝ → ℝ := fun w ↦ (M * dxU / T0) * (w * (w - c) * Mfn w)
  have h0 : Integrable φ volume :=
    (hi 0 (dxN / n) 0 0).congr (Eventually.of_forall fun _ ↦ by dsimp only [φ]; ring)
  have h1 : Integrable ψ volume :=
    (hi 0 (-(M * dxU * c / T0)) (M * dxU / T0) 0).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [ψ]; ring)
  have h2 : Integrable (fun w ↦ (w - c) * φ w) volume :=
    (hi 0 (-(dxN * c / n)) (dxN / n) 0).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [φ]; ring)
  have h3 : Integrable (fun w ↦ (w - c) * ψ w) volume :=
    (hi 0 (M * dxU * c ^ 2 / T0) (-(2 * (M * dxU * c / T0))) (M * dxU / T0)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [ψ]; ring)
  rw [microSource1D_apply, show (fun w ↦ w * ((dxN / n + M * dxU * (w - c) / T0) * Mfn w)) =
    fun w ↦ φ w + ψ w from funext fun _ ↦ by dsimp only [φ, ψ]; ring,
    maxwellianProjPerp1D_add n c T0 h0 h1 h2 h3,
    show maxwellianProjPerp1D n c T0 φ v = 0 from by
      dsimp only [φ]; rw [maxwellianProjPerp1D_smul, maxwellianProjPerp1D_apply,
        maxwellianProj1D_mul_self hn c hT v, sub_self, mul_zero], zero_add,
    show maxwellianProjPerp1D n c T0 ψ v = (M * dxU / T0) * (((v - c) ^ 2 - T0) * Mfn v) from by
      dsimp only [ψ]
      rw [maxwellianProjPerp1D_smul, maxwellianProjPerp1D_mul_sub_mul_self hn c hT v],
    microSigma1D_apply]; dsimp only [c, Mfn]; ring

/-- Rescaled microscopic source `(κ / M) * S_e = -κ * Σ`, independent of `M ≠ 0`. -/
theorem kappa_div_mach_mul_microSource1D {M kappa T0 n : ℝ} (hM : M ≠ 0) (hT : 0 < T0)
    (hn : n ≠ 0) (u dxN dxU v : ℝ) :
    (kappa / M) * microSource1D M T0 n u dxN dxU v = -kappa * microSigma1D M T0 n u dxU v := by
  rw [microSource1D_eq_sigma M hT hn u dxN dxU v]; field_simp [hM]

/-- Velocity derivative of `microSigma1D`. -/
theorem hasDerivAt_microSigma1D_v (M : ℝ) {T0 : ℝ} (hT : T0 ≠ 0) (n u dxU v : ℝ) :
    HasDerivAt (fun w ↦ microSigma1D M T0 n u dxU w)
      ((dxU / T0) * (3 * (v - M * u) - (v - M * u) ^ 3 / T0) *
        maxwellian1D n (M * u) T0 v) v := by
  have h1 : HasDerivAt (fun w ↦ (w - M * u) ^ 2 - T0) (2 * (v - M * u) * 1) v := by
    simpa [pow_one] using (((hasDerivAt_id v).sub_const (M * u)).fun_pow 2).sub_const T0
  rw [show (fun w ↦ microSigma1D M T0 n u dxU w) = fun w ↦ (dxU / T0) * (((w - M * u) ^ 2 - T0) *
      maxwellian1D n (M * u) T0 w) from funext fun _ ↦ by rw [microSigma1D_apply]; ring]
  convert (h1.fun_mul (hasDerivAt_maxwellian1D_vel n (M * u) hT v)).const_mul (dxU / T0) using 1
  field_simp [hT]; ring

/-- Spatial derivative of `microSigma1D`. -/
theorem hasDerivAt_microSigma1D_x {n u dxU : ℝ → ℝ} {dxN dxxU : ℝ} {x M T0 : ℝ}
    (hn : HasDerivAt n dxN x) (hu : HasDerivAt u (dxU x) x) (hdu : HasDerivAt dxU dxxU x)
    (hnx : n x ≠ 0) (hT : T0 ≠ 0) (v : ℝ) :
    HasDerivAt (fun y ↦ microSigma1D M T0 (n y) (u y) (dxU y) v)
      (((dxxU / T0) * ((v - M * u x) ^ 2 - T0) + (dxU x / T0) * (-2 * M * dxU x * (v - M * u x))
        + (dxU x / T0) * ((v - M * u x) ^ 2 - T0) * (dxN / n x + M * dxU x * (v - M * u x) / T0))
        * maxwellian1D (n x) (M * u x) T0 v) x := by
  have hp : HasDerivAt (fun y ↦ (v - M * u y) ^ 2 - T0) (2 * (v - M * u x) * (-(M * dxU x))) x := by
    simpa [pow_one] using (((hu.const_mul M).const_sub v).fun_pow 2).sub_const T0
  rw [show (fun y ↦ microSigma1D M T0 (n y) (u y) (dxU y) v) = fun y ↦
      ((dxU y / T0) * ((v - M * u y) ^ 2 - T0)) * maxwellian1D (n y) (M * u y) T0 v from
    funext fun y ↦ microSigma1D_apply M T0 (n y) (u y) (dxU y) v]
  convert ((hdu.div_const T0).fun_mul hp).fun_mul
    (hasDerivAt_dimlessMaxwellian1D_x (M := M) hn hu hnx hT v) using 1; ring

/-- Elementary polynomial-exponential bound: `y ^ k * exp (-y) ≤ (k : ℝ) ^ k` for `y ≥ 0`. -/
theorem pow_mul_exp_neg_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : y ^ k * Real.exp (-y) ≤ (k : ℝ) ^ k := by
  cases k with
  | zero => simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  | succ m =>
    let r : ℝ := ((m + 1 : ℕ) : ℝ); have hk : 0 < r := by positivity
    have hp := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (y / r)] : y / r ≤ Real.exp (y / r)) (m + 1)
    rw [div_pow, show (Real.exp (y / r)) ^ (m + 1) = Real.exp y from by
      rw [← Real.exp_nat_mul]; congr 1; exact mul_div_cancel₀ y hk.ne',
      div_le_iff₀ (by positivity), mul_comm] at hp
    calc _ ≤ (r ^ (m + 1) * Real.exp y) * Real.exp (-y) := by gcongr
      _ = r ^ (m + 1) := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Pointwise bound on `|v - c| ^ m * |maxwellian1D n c T0 v|` uniform over `v, c : ℝ`. -/
theorem abs_sub_pow_mul_maxwellian1D_le (m : ℕ) {n T0 : ℝ} (hT : 0 < T0) (c v : ℝ) :
    |v - c| ^ m * |maxwellian1D n c T0 v| ≤
      (|n| / Real.sqrt (2 * Real.pi * T0)) * (1 + (2 * T0) ^ m * (m : ℝ) ^ m) := by
  rw [maxwellian1D_apply, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_pos (Real.exp_pos _)]
  have hexp : |v - c| ^ m * Real.exp (-((v - c) ^ 2) / (2 * T0)) ≤
      1 + (2 * T0) ^ m * (m : ℝ) ^ m := by
    set y : ℝ := (v - c) ^ 2 / (2 * T0); have hy : 0 ≤ y := by positivity
    rw [show -((v - c) ^ 2) / (2 * T0) = -y by simp only [y]; ring]
    by_cases hv : |v - c| ≤ 1
    · have h1 := (mul_le_of_le_one_left (Real.exp_pos (-y)).le
        (pow_le_one₀ (n := m) (abs_nonneg _) hv)).trans
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
      linarith [h1, (by positivity : 0 ≤ (2 * T0) ^ m * (m : ℝ) ^ m)]
    · push Not at hv
      have hm1 : |v - c| ^ m ≤ (2 * T0) ^ m * y ^ m := by
        rw [← mul_pow, show (2 * T0) * y = |v - c| ^ 2 from (by
          simp only [y, sq_abs]; field_simp [hT.ne'])]
        exact (pow_le_pow_left₀ (abs_nonneg _)
          (le_mul_of_one_le_right (abs_nonneg _) hv.le) m).trans_eq (by rw [sq])
      have h2 : |v - c| ^ m * Real.exp (-y) ≤ (2 * T0) ^ m * (y ^ m * Real.exp (-y)) :=
        (mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-y)).le).trans_eq (by ring)
      linarith [h2.trans (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le m hy) (by positivity))]
  exact (by ring : _ = (|n| / Real.sqrt (2 * Real.pi * T0)) *
    (|v - c| ^ m * Real.exp (-((v - c) ^ 2) / (2 * T0)))).trans_le (by gcongr)

/-- Uniform pointwise constant bounding `|v - c| ^ m * |maxwellian1D n c T0 v|` for `|n| ≤ Bn`. -/
@[expose] noncomputable def maxwellianMomentBound1D (T0 Bn : ℝ) (m : ℕ) : ℝ :=
  (Bn / Real.sqrt (2 * Real.pi * T0)) * (1 + (2 * T0) ^ m * (m : ℝ) ^ m)

/-- Uniform weighted constant bounding `(1 + v^2)^3 * |(v - c)^k * maxwellian1D n c T0 v|`. -/
@[expose] noncomputable def gaussianWeightedBound1D (T0 Bn Bc : ℝ) (k : ℕ) : ℝ :=
  (1 + 2 * Bc ^ 2) ^ 3 * (maxwellianMomentBound1D T0 Bn k +
    6 * maxwellianMomentBound1D T0 Bn (k + 2) + 12 * maxwellianMomentBound1D T0 Bn (k + 4) +
    8 * maxwellianMomentBound1D T0 Bn (k + 6))

/-- Nonnegativity of `gaussianWeightedBound1D` for `0 < T0`, `0 ≤ Bn`. -/
theorem gaussianWeightedBound1D_nonneg {T0 Bn Bc : ℝ} (hT : 0 < T0) (hBn : 0 ≤ Bn) (k : ℕ) :
    0 ≤ gaussianWeightedBound1D T0 Bn Bc k := by
  unfold gaussianWeightedBound1D maxwellianMomentBound1D; positivity

/-- Weighted polynomial-Gaussian bound `(1 + v^2)^3 * |(v - c)^k * M_e(v)| ≤ gBd`. -/
theorem abs_weighted_sub_pow_mul_maxwellian1D_le (k : ℕ) {n c T0 Bn Bc : ℝ}
    (hT : 0 < T0) (hn : |n| ≤ Bn) (hc : |c| ≤ Bc) (v : ℝ) :
    (1 + v ^ 2) ^ 3 * |((v - c) ^ k) * maxwellian1D n c T0 v| ≤
      gaussianWeightedBound1D T0 Bn Bc k := by
  have hcsq : c ^ 2 ≤ Bc ^ 2 := by nlinarith [abs_nonneg c, sq_abs c]
  have hv2 : 1 + v ^ 2 ≤ (1 + 2 * Bc ^ 2) * (1 + 2 * (v - c) ^ 2) := by
    have : v ^ 2 ≤ 2 * (v - c) ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg ((v - c) - c)]
    nlinarith [sq_nonneg (v - c)]
  have hm : ∀ m, |v - c| ^ m * |maxwellian1D n c T0 v| ≤ maxwellianMomentBound1D T0 Bn m :=
    fun m ↦ (abs_sub_pow_mul_maxwellian1D_le m hT c v).trans
      (by unfold maxwellianMomentBound1D; gcongr)
  have hpow : ∀ j, (v - c) ^ (2 * j) * |v - c| ^ k = |v - c| ^ (k + 2 * j) :=
    fun j ↦ by rw [pow_mul, ← sq_abs (v - c), ← pow_mul, mul_comm, ← pow_add]
  have h0 := hm k; have h2 := hm (k + 2); have h4 := hm (k + 4); have h6 := hm (k + 6)
  rw [abs_mul, abs_pow]; have hbc : 0 ≤ (1 + 2 * Bc ^ 2) ^ 3 := by positivity
  calc _ ≤ ((1 + 2 * Bc ^ 2) ^ 3 * (1 + 6 * (v - c) ^ 2 + 12 * (v - c) ^ 4 + 8 * (v - c) ^ 6)) *
          (|v - c| ^ k * |maxwellian1D n c T0 v|) :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hv2 3).trans_eq (by ring))
          (by positivity)
    _ = (1 + 2 * Bc ^ 2) ^ 3 * (|v - c| ^ k * |maxwellian1D n c T0 v| +
          6 * (|v - c| ^ (k + 2) * |maxwellian1D n c T0 v|) +
          12 * (|v - c| ^ (k + 4) * |maxwellian1D n c T0 v|) +
          8 * (|v - c| ^ (k + 6) * |maxwellian1D n c T0 v|)) := by
        rw [← hpow 1, ← hpow 2, ← hpow 3]; ring
    _ ≤ gaussianWeightedBound1D T0 Bn Bc k := by unfold gaussianWeightedBound1D; gcongr

end MicroSource

/-! ### 2. Partial Derivatives, Transport Commutators, and Differentiated PDEs -/

section Commutators

/-- Spatial partial derivative `∂_x g(x, v)` of a 1D-1V profile `g : ℝ → ℝ → ℝ`. -/
noncomputable def spatialDeriv1D (g : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ := deriv (fun y ↦ g y v) x

theorem spatialDeriv1D_def (g : ℝ → ℝ → ℝ) (x : ℝ) :
    spatialDeriv1D g x = fun v ↦ deriv (fun y ↦ g y v) x := funext fun _ ↦ by rw [spatialDeriv1D]

@[simp, grind =] theorem spatialDeriv1D_apply (g : ℝ → ℝ → ℝ) (x v : ℝ) :
    spatialDeriv1D g x v = deriv (fun y ↦ g y v) x := by rw [spatialDeriv1D]

/-- Velocity partial derivative `∂_v g(x, v)` of a 1D-1V profile `g : ℝ → ℝ → ℝ`. -/
noncomputable def velDeriv1D (g : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ := deriv (fun w ↦ g x w) v

theorem velDeriv1D_def (g : ℝ → ℝ → ℝ) (x : ℝ) :
    velDeriv1D g x = fun v ↦ deriv (fun w ↦ g x w) v := funext fun _ ↦ by rw [velDeriv1D]

@[simp, grind =] theorem velDeriv1D_apply (g : ℝ → ℝ → ℝ) (x v : ℝ) :
    velDeriv1D g x v = deriv (fun w ↦ g x w) v := by rw [velDeriv1D]

/-- Microscopic transport operator `T(g)(x, v) = -(I - Π_M)(v ∂_x g) + η E ∂_v g`. -/
noncomputable def microTransportOp1D (M T0 eta : ℝ) (n u E : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (x v : ℝ) : ℝ :=
  microTransport1D M T0 eta (n x) (u x) (E x) (spatialDeriv1D g x) (velDeriv1D g x) v

theorem microTransportOp1D_def (M T0 eta : ℝ) (n u E : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (x : ℝ) :
    microTransportOp1D M T0 eta n u E g x = fun v ↦
      microTransport1D M T0 eta (n x) (u x) (E x) (spatialDeriv1D g x) (velDeriv1D g x) v :=
  funext fun _ ↦ by rw [microTransportOp1D]

@[simp, grind =] theorem microTransportOp1D_apply (M T0 eta : ℝ) (n u E : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (x v : ℝ) : microTransportOp1D M T0 eta n u E g x v =
      microTransport1D M T0 eta (n x) (u x) (E x) (spatialDeriv1D g x) (velDeriv1D g x) v := by
  rw [microTransportOp1D]

/-- Differentiating `y ↦ maxwellianProj1D (n y) (c y) T0 (φ y) v` wrt `(n, c)` and `φ`. -/
theorem hasDerivAt_maxwellianProj1D_param_integrand {n c : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {φ' : ℝ → ℝ} {n' c' x T0 : ℝ}
    (hn : HasDerivAt n n' x) (hc : HasDerivAt c c' x) (hnx : n x ≠ 0) (hT : T0 ≠ 0)
    (hφ_int : ∀ᶠ y in 𝓝 x, Integrable (φ y) volume ∧ Integrable (fun w ↦ w * φ y w) volume)
    (hI0 : HasDerivAt (fun y ↦ ∫ w : ℝ, φ y w) (∫ w : ℝ, φ' w) x)
    (hJ1 : HasDerivAt (fun y ↦ ∫ w : ℝ, w * φ y w) (∫ w : ℝ, w * φ' w) x)
    (hφ'_0 : Integrable φ' volume) (hφ'_1 : Integrable (fun w ↦ w * φ' w) volume) (v : ℝ) :
    HasDerivAt (fun y ↦ maxwellianProj1D (n y) (c y) T0 (φ y) v)
      ((c' / (n x * T0)) * (((v - c x) ^ 2 / T0 - 1) * (∫ w : ℝ, (w - c x) * φ x w)) *
          maxwellian1D (n x) (c x) T0 v + maxwellianProj1D (n x) (c x) T0 φ' v) x := by
  have hx := hφ_int.self_of_nhds
  have hI1 : ∀ (ψ : ℝ → ℝ) (a : ℝ), Integrable ψ volume → Integrable (fun w ↦ w * ψ w) volume →
      (∫ w : ℝ, (w - a) * ψ w) = (∫ w, w * ψ w) - a * ∫ w, ψ w := fun ψ a h0 h1 ↦ by
    rw [show (fun w ↦ (w - a) * ψ w) = fun w ↦ w * ψ w - a * ψ w from funext fun _ ↦ by ring,
      integral_sub h1 (h0.const_mul a), integral_const_mul]
  have hprod := ((by simpa [one_div] using (hn.fun_inv hnx).congr_deriv (by ring) :
    HasDerivAt (fun y ↦ 1 / n y) (-(n' / n x ^ 2)) x).fun_mul (hI0.fun_add ((by
    simpa using (hc.const_sub v).div_const T0 : HasDerivAt (fun y ↦ (v - c y) / T0)
      (-c' / T0) x).fun_mul (hJ1.fun_sub (hc.fun_mul hI0))))).fun_mul
    (hasDerivAt_maxwellian1D_param_mul hn hc hnx hT v)
  refine (hprod.congr_of_eventuallyEq (by
    filter_upwards [hφ_int] with y hy
    rw [maxwellianProj1D_apply, hI1 (φ y) (c y) hy.1 hy.2])).congr_deriv ?_
  rw [maxwellianProj1D_apply, hI1 (φ x) (c x) hx.1 hx.2, hI1 φ' (c x) hφ'_0 hφ'_1]
  field_simp [hnx, hT]; ring

/-- Spatial commutator `[∂_x, T]` in derivative form. -/
theorem commutator_x_microTransport1D {M T0 : ℝ} (eta : ℝ) {n u E : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {dxN dxU dxE x v : ℝ}
    (hn : HasDerivAt n dxN x) (hu : HasDerivAt u dxU x) (hE : HasDerivAt E dxE x)
    (hnx : n x ≠ 0) (hT : T0 ≠ 0)
    (hdx : HasDerivAt (fun y ↦ spatialDeriv1D g y v) (spatialDeriv1D (spatialDeriv1D g) x v) x)
    (hdv : HasDerivAt (fun y ↦ velDeriv1D g y v) (velDeriv1D (spatialDeriv1D g) x v) x)
    (hφ_int : ∀ᶠ y in 𝓝 x, Integrable (fun w ↦ w * spatialDeriv1D g y w) volume ∧
      Integrable (fun w ↦ w ^ 2 * spatialDeriv1D g y w) volume)
    (hI0 : HasDerivAt (fun y ↦ ∫ w : ℝ, w * spatialDeriv1D g y w)
      (∫ w : ℝ, w * spatialDeriv1D (spatialDeriv1D g) x w) x)
    (hJ1 : HasDerivAt (fun y ↦ ∫ w : ℝ, w ^ 2 * spatialDeriv1D g y w)
      (∫ w : ℝ, w ^ 2 * spatialDeriv1D (spatialDeriv1D g) x w) x)
    (hφ'_0 : Integrable (fun w ↦ w * spatialDeriv1D (spatialDeriv1D g) x w) volume)
    (hφ'_1 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D (spatialDeriv1D g) x w) volume) :
    HasDerivAt (fun y ↦ microTransportOp1D M T0 eta n u E g y v)
      (microTransportOp1D M T0 eta n u E (spatialDeriv1D g) x v + M * (dxU / T0) *
        (((v - M * u x) ^ 2 / T0 - 1) * (maxwellian1D (n x) (M * u x) T0 v / n x) *
          ∫ w : ℝ, (w - M * u x) * (w * spatialDeriv1D g x w)) +
        eta * dxE * velDeriv1D g x v) x := by
  have hproj := hasDerivAt_maxwellianProj1D_param_integrand hn (hu.const_mul M) hnx hT
    (hφ_int.mono fun _ hy ↦ ⟨hy.1, hy.2.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)⟩)
    hI0 (by simpa [sq, mul_assoc] using hJ1) hφ'_0
    (hφ'_1.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)) v
  have hforce : HasDerivAt (fun y ↦ eta * E y * velDeriv1D g y v)
      (eta * dxE * velDeriv1D g x v + eta * E x * velDeriv1D (spatialDeriv1D g) x v) x := by
    simpa only [mul_assoc] using ((hE.const_mul eta).fun_mul hdv)
  rw [show (fun y ↦ microTransportOp1D M T0 eta n u E g y v) = fun y ↦
      -(v * spatialDeriv1D g y v) + maxwellianProj1D (n y) (M * u y) T0
        (fun w ↦ w * spatialDeriv1D g y w) v + eta * E y * velDeriv1D g y v from funext fun y ↦ by
      rw [microTransportOp1D_apply, microTransport1D_apply, maxwellianProjPerp1D_apply]; ring]
  refine (((hdx.const_mul v).neg.fun_add hproj).fun_add hforce).congr_deriv ?_
  rw [microTransportOp1D_apply, microTransport1D_apply, maxwellianProjPerp1D_apply]
  field_simp [hnx, hT]; ring

/-- Simplification of the spatial commutator moment integral under `HasZeroMoments1D`. -/
theorem commutator_x_moment_zeroMoments (c : ℝ) {dxG : ℝ → ℝ}
    (hmom1 : (∫ w : ℝ, w * dxG w) = 0) (hint1 : Integrable (fun w : ℝ ↦ w * dxG w) volume)
    (hint2 : Integrable (fun w : ℝ ↦ w ^ 2 * dxG w) volume) :
    (∫ w : ℝ, (w - c) * (w * dxG w)) = ∫ w : ℝ, w ^ 2 * dxG w := by
  rw [show (fun w ↦ (w - c) * (w * dxG w)) = fun w ↦ w ^ 2 * dxG w - c * (w * dxG w) from
    funext fun _ ↦ by ring, integral_sub hint2 (hint1.const_mul c), integral_const_mul,
    hmom1, mul_zero, sub_zero]

/-- Velocity commutator `[∂_v, T]` in derivative form under zero moments. -/
theorem commutator_v_microTransport1D {M T0 : ℝ} (eta : ℝ) {n u E : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ} {x v : ℝ} (hnx : n x ≠ 0) (hT : 0 < T0)
    (hdx : HasDerivAt (fun w ↦ spatialDeriv1D g x w) (spatialDeriv1D (velDeriv1D g) x v) v)
    (hdv : HasDerivAt (fun w ↦ velDeriv1D g x w) (velDeriv1D (velDeriv1D g) x v) v)
    (hmixed : ∀ w : ℝ, HasDerivAt (fun ξ ↦ spatialDeriv1D g x ξ)
      (spatialDeriv1D (velDeriv1D g) x w) w)
    (hmom0 : (∫ w : ℝ, spatialDeriv1D g x w) = 0)
    (hmom1 : (∫ w : ℝ, w * spatialDeriv1D g x w) = 0)
    (hint0 : Integrable (fun w ↦ spatialDeriv1D g x w) volume)
    (hint1 : Integrable (fun w ↦ w * spatialDeriv1D g x w) volume)
    (hint2 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D g x w) volume)
    (hint_v1 : Integrable (fun w ↦ w * spatialDeriv1D (velDeriv1D g) x w) volume)
    (hint_v2 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D (velDeriv1D g) x w) volume) :
    HasDerivAt (fun w ↦ microTransportOp1D M T0 eta n u E g x w)
      (microTransportOp1D M T0 eta n u E (velDeriv1D g) x v -
        maxwellianProjPerp1D (n x) (M * u x) T0 (spatialDeriv1D g x) v +
        ((∫ w : ℝ, w ^ 2 * spatialDeriv1D g x w) / (n x * T0)) *
          (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v) v := by
  let c := M * u x
  have hsum := (((hasDerivAt_id v).fun_mul hdx).neg.fun_add
    (hasDerivAt_maxwellianProj1D_vel (n x) c hT.ne' (fun w ↦ w * spatialDeriv1D g x w) v)).fun_add
    (hdv.const_mul (eta * E x))
  have hibp1 : (∫ w : ℝ, w * spatialDeriv1D (velDeriv1D g) x w) = 0 := by
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (fun w ↦ by
      simpa [one_mul] using (hasDerivAt_id w).fun_mul (hmixed w)) (hint0.add hint_v1) hint1
    change (∫ w, spatialDeriv1D g x w + w * spatialDeriv1D (velDeriv1D g) x w) = 0 at h0
    rwa [integral_add hint0 hint_v1, hmom0, zero_add] at h0
  have hibp2 : (∫ w : ℝ, (w - c) * (w * spatialDeriv1D (velDeriv1D g) x w)) = 0 := by
    have ha : Integrable (fun w ↦ (2 * w - c) * spatialDeriv1D g x w) volume :=
      ((hint1.const_mul 2).sub (hint0.const_mul c)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hb : Integrable (fun w ↦ (w - c) * (w * spatialDeriv1D (velDeriv1D g) x w)) volume :=
      (hint_v2.sub (hint_v1.const_mul c)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable (fun w ↦
      ((((hasDerivAt_id w).sub_const c).fun_mul (hasDerivAt_id w)).fun_mul
        (hmixed w)).congr_deriv (by simp only [id_eq]; dsimp only [Pi.add_apply]; ring))
      (ha.add hb) ((hint2.sub (hint1.const_mul c)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, id]; ring))
    have ha0 : (∫ w, (2 * w - c) * spatialDeriv1D g x w) = 0 := by
      rw [show (fun w ↦ (2 * w - c) * spatialDeriv1D g x w) = fun w ↦ 2 * (w * spatialDeriv1D g x w)
          - c * spatialDeriv1D g x w from funext fun _ ↦ by ring,
        integral_sub (hint1.const_mul 2) (hint0.const_mul c),
        integral_const_mul, integral_const_mul, hmom1, hmom0]; ring
    change (∫ w, (2 * w - c) * spatialDeriv1D g x w +
      (w - c) * (w * spatialDeriv1D (velDeriv1D g) x w)) = 0 at h0
    rwa [integral_add ha hb, ha0, zero_add] at h0
  have hproj_dx : maxwellianProj1D (n x) c T0 (spatialDeriv1D g x) v = 0 :=
    maxwellianProj1D_eq_zero_of_moments_zero (n x) c T0 hmom0 (by
      rw [show (fun w ↦ (w - c) * spatialDeriv1D g x w) = fun w ↦ w * spatialDeriv1D g x w -
          c * spatialDeriv1D g x w from funext fun _ ↦ by ring,
        integral_sub hint1 (hint0.const_mul c), integral_const_mul, hmom1, hmom0]; ring) v
  rw [show (fun w ↦ microTransportOp1D M T0 eta n u E g x w) = fun w ↦ -(w * spatialDeriv1D g x w) +
      maxwellianProj1D (n x) c T0 (fun z ↦ z * spatialDeriv1D g x z) w +
      eta * E x * velDeriv1D g x w from funext fun w ↦ by
    rw [microTransportOp1D_apply, microTransport1D_apply, maxwellianProjPerp1D_apply]; ring]
  refine hsum.congr_deriv ?_
  rw [microTransportOp1D_apply, microTransport1D_apply, maxwellianProjPerp1D_apply,
    maxwellianProjPerp1D_apply, maxwellianProj1D_eq_zero_of_moments_zero (n x) c T0 hibp1 hibp2 v,
    hproj_dx, commutator_x_moment_zeroMoments c hmom1 hint1 hint2, hmom1]
  dsimp only [c, id]; field_simp [hnx, hT.ne']; ring

/-- Fixed-time equivalence between `SolvesMicroMacro1D` and the rescaled microscopic balance. -/
theorem microBalance1D_of_solvesMicroMacro1D {M lam eta kappa T0 : ℝ}
    {nE uE phi : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ} {nuEE : ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    (hsol : SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI)
    (hM : M ≠ 0) (hT : 0 < T0) {t : ℝ}
    (hn : ∀ x, HasDerivAt (nE t) (deriv (nE t) x) x ∧ nE t x ≠ 0)
    (hu : ∀ x, HasDerivAt (uE t) (deriv (uE t) x) x)
    (hdx_int : ∀ x, Integrable (fun w ↦ w * spatialDeriv1D (gE t) x w) volume ∧
      Integrable (fun w ↦ w ^ 2 * spatialDeriv1D (gE t) x w) volume) :
    ∀ x v, nuEE t x * gE t x v + kappa * deriv (fun τ ↦ gE τ x v) t -
        (kappa / M) * microTransportOp1D M T0 eta (nE t) (uE t)
          (fun y ↦ -(deriv (phi t) y)) (gE t) x v =
        -kappa * microSigma1D M T0 (nE t x) (uE t x) (deriv (uE t) x) v := by
  intro x v
  have hpde := ((solvesMicroMacro1D_iff M lam eta kappa T0 nE uE phi gE nuEE nI).mp hsol).2.2.1
    t x v
  obtain ⟨hdn, hnx⟩ := hn x; have hdu := hu x; obtain ⟨hg1, hg2⟩ := hdx_int x
  let c := M * uE t x; let a := deriv (nE t) x / nE t x; let b := M * deriv (uE t) x / T0
  let dxM : ℝ → ℝ := fun w ↦ (a + b * (w - c)) * maxwellian1D (nE t x) c T0 w
  have hint := int_poly3_maxw (nE t x) c hT
  rw [show (fun w ↦ w * (deriv (fun y ↦ gE t y w) x +
      deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x)) =
      fun w ↦ w * spatialDeriv1D (gE t) x w + w * dxM w from funext fun w ↦ by
    rw [spatialDeriv1D_apply, (hasDerivAt_dimlessMaxwellian1D_x hdn hdu hnx hT.ne' w).deriv]
    dsimp only [dxM, a, b, c]; ring,
    maxwellianProjPerp1D_add (nE t x) c T0 hg1 ((hint 0 (a - b * c) b 0).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [dxM]; ring))
      ((hg2.sub (hg1.const_mul c)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
      ((hint 0 (-(a * c - b * c ^ 2)) (a - 2 * b * c) b).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [dxM]; ring))] at hpde
  have hsrc : -(maxwellianProjPerp1D (nE t x) c T0 (fun w ↦ w * dxM w) v) =
      -M * microSigma1D M T0 (nE t x) (uE t x) (deriv (uE t) x) v := by
    rw [show -(maxwellianProjPerp1D (nE t x) c T0 (fun w ↦ w * dxM w) v) = microSource1D M T0
      (nE t x) (uE t x) (deriv (nE t) x) (deriv (uE t) x) v from by
      rw [microSource1D_apply]; dsimp only [dxM, a, b, c]; congr 2; funext w; ring,
      microSource1D_eq_sigma M hT hnx]
  rw [microTransportOp1D_apply, microTransport1D_apply, velDeriv1D_apply]
  have heq1 : M * ((kappa / M) * (-(maxwellianProjPerp1D (nE t x) c T0
      (fun w ↦ w * spatialDeriv1D (gE t) x w) v) +
      eta * (-(deriv (phi t) x)) * deriv (gE t x) v)) =
      -(kappa * maxwellianProjPerp1D (nE t x) c T0 (fun w ↦ w * spatialDeriv1D (gE t) x w) v) -
      kappa * eta * deriv (phi t) x * deriv (gE t x) v := by field_simp [hM]; ring
  exact mul_left_cancel₀ hM (by linarith [hpde, congrArg (kappa * ·) hsrc])

/-- Implicit fixed-time representation from the microscopic balance. -/
theorem ge_implicit_of_microBalance1D {M T0 eta kappa : ℝ} {n u E nuEE : ℝ → ℝ}
    {g dtG : ℝ → ℝ → ℝ} {dxU : ℝ} {x v : ℝ} (hnu : nuEE x ≠ 0)
    (hbal : nuEE x * g x v + kappa * dtG x v -
        (kappa / M) * microTransportOp1D M T0 eta n u E g x v =
      -kappa * microSigma1D M T0 (n x) (u x) dxU v) :
    g x v = (1 / nuEE x) * (-kappa * dtG x v +
      (kappa / M) * microTransportOp1D M T0 eta n u E g x v -
      kappa * microSigma1D M T0 (n x) (u x) dxU v) := by
  rw [show g x v = (1 / nuEE x) * (nuEE x * g x v) from (by field_simp [hnu])]
  congr 1; linarith

/-- General `x`-differentiated equation for `(ν_ee + κ ∂_t - (κ/M) T) h = R`. -/
theorem dx_equation_general {M T0 eta kappa : ℝ} {n u E nuEE : ℝ → ℝ}
    {h dtH R : ℝ → ℝ → ℝ} {dxNu dxN dxU dxE dtxH dxR x v : ℝ}
    (hnu : HasDerivAt nuEE dxNu x) (hn : HasDerivAt n dxN x) (hu : HasDerivAt u dxU x)
    (hE : HasDerivAt E dxE x) (hnx : n x ≠ 0) (hT : T0 ≠ 0)
    (hh : HasDerivAt (fun y ↦ h y v) (spatialDeriv1D h x v) x)
    (hdt : HasDerivAt (fun y ↦ dtH y v) dtxH x) (hdR : HasDerivAt (fun y ↦ R y v) dxR x)
    (hdx : HasDerivAt (fun y ↦ spatialDeriv1D h y v) (spatialDeriv1D (spatialDeriv1D h) x v) x)
    (hdv : HasDerivAt (fun y ↦ velDeriv1D h y v) (velDeriv1D (spatialDeriv1D h) x v) x)
    (hφ_int : ∀ᶠ y in 𝓝 x, Integrable (fun w ↦ w * spatialDeriv1D h y w) volume ∧
      Integrable (fun w ↦ w ^ 2 * spatialDeriv1D h y w) volume)
    (hI0 : HasDerivAt (fun y ↦ ∫ w : ℝ, w * spatialDeriv1D h y w)
      (∫ w : ℝ, w * spatialDeriv1D (spatialDeriv1D h) x w) x)
    (hJ1 : HasDerivAt (fun y ↦ ∫ w : ℝ, w ^ 2 * spatialDeriv1D h y w)
      (∫ w : ℝ, w ^ 2 * spatialDeriv1D (spatialDeriv1D h) x w) x)
    (hφ'_0 : Integrable (fun w ↦ w * spatialDeriv1D (spatialDeriv1D h) x w) volume)
    (hφ'_1 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D (spatialDeriv1D h) x w) volume)
    (heq : ∀ y, nuEE y * h y v + kappa * dtH y v -
      (kappa / M) * microTransportOp1D M T0 eta n u E h y v = R y v) :
    nuEE x * spatialDeriv1D h x v + kappa * dtxH -
        (kappa / M) * microTransportOp1D M T0 eta n u E (spatialDeriv1D h) x v =
      dxR - dxNu * h x v + (kappa / M) * (M * (dxU / T0) * (((v - M * u x) ^ 2 / T0 - 1) *
          (maxwellian1D (n x) (M * u x) T0 v / n x) *
          ∫ w : ℝ, (w - M * u x) * (w * spatialDeriv1D h x w)) + eta * dxE * velDeriv1D h x v) := by
  have hT_d := commutator_x_microTransport1D (M := M) (T0 := T0) eta hn hu hE hnx hT
    hdx hdv hφ_int hI0 hJ1 hφ'_0 hφ'_1
  have hLHS := (((hnu.fun_mul hh).fun_add (hdt.const_mul kappa)).fun_sub
    (hT_d.const_mul (kappa / M))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (heq y).symm)
  linarith [hLHS.deriv.symm.trans hdR.deriv]

/-- General `v`-differentiated equation for `(ν_ee + κ ∂_t - (κ/M) T) h = R` under zero moments. -/
theorem dv_equation_general {M T0 eta kappa : ℝ} {n u E nuEE : ℝ → ℝ}
    {h dtH R : ℝ → ℝ → ℝ} {dtvH dvR x v : ℝ} (hnx : n x ≠ 0) (hT : 0 < T0)
    (hh : HasDerivAt (fun w ↦ h x w) (velDeriv1D h x v) v)
    (hdt : HasDerivAt (fun w ↦ dtH x w) dtvH v) (hdR : HasDerivAt (fun w ↦ R x w) dvR v)
    (hdx : HasDerivAt (fun w ↦ spatialDeriv1D h x w) (spatialDeriv1D (velDeriv1D h) x v) v)
    (hdv : HasDerivAt (fun w ↦ velDeriv1D h x w) (velDeriv1D (velDeriv1D h) x v) v)
    (hmixed : ∀ w : ℝ, HasDerivAt (fun ξ ↦ spatialDeriv1D h x ξ)
      (spatialDeriv1D (velDeriv1D h) x w) w)
    (hmom0 : (∫ w : ℝ, spatialDeriv1D h x w) = 0)
    (hmom1 : (∫ w : ℝ, w * spatialDeriv1D h x w) = 0)
    (hint0 : Integrable (fun w ↦ spatialDeriv1D h x w) volume)
    (hint1 : Integrable (fun w ↦ w * spatialDeriv1D h x w) volume)
    (hint2 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D h x w) volume)
    (hint_v1 : Integrable (fun w ↦ w * spatialDeriv1D (velDeriv1D h) x w) volume)
    (hint_v2 : Integrable (fun w ↦ w ^ 2 * spatialDeriv1D (velDeriv1D h) x w) volume)
    (heq : ∀ w, nuEE x * h x w + kappa * dtH x w -
      (kappa / M) * microTransportOp1D M T0 eta n u E h x w = R x w) :
    nuEE x * velDeriv1D h x v + kappa * dtvH -
        (kappa / M) * microTransportOp1D M T0 eta n u E (velDeriv1D h) x v =
      dvR + (kappa / M) * (-maxwellianProjPerp1D (n x) (M * u x) T0 (spatialDeriv1D h x) v +
        ((∫ w : ℝ, w ^ 2 * spatialDeriv1D h x w) / (n x * T0)) *
          (1 - (v - M * u x) ^ 2 / T0) * maxwellian1D (n x) (M * u x) T0 v) := by
  have hT_d := commutator_v_microTransport1D (M := M) (T0 := T0) (n := n) (u := u) (E := E) eta
    hnx hT hdx hdv hmixed hmom0 hmom1 hint0 hint1 hint2 hint_v1 hint_v2
  have hLHS := (((hh.const_mul (nuEE x)).fun_add (hdt.const_mul kappa)).fun_sub
    (hT_d.const_mul (kappa / M))).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (heq w).symm)
  linarith [hLHS.deriv.symm.trans hdR.deriv]

end Commutators

end Papers.arxiv_2608_07197
